import GaloisGroups.E2E.Geometry.OrthInv
import GaloisGroups.E2E.Geometry.RecognizeL2

/-!
# Proposition 4.8, families (L) and (Y): the affine recognition

After the affine coordinatization `ι'` (Lemma 4.7), the algorithm looks for a nondegenerate
alternating form `B'` whose zero set, read through `ι'` on triples (`B'(y - x, z - x) = 0`), is
`G`-invariant (`OrthInvG`), i.e. a union of orbits on `3`-sets.

* In family (Y) such forms exist (the transported form `B''`), and every one is a multiple of `B''`
  (`prop_of_inv`); the output is `S = ι'⁻¹ (V ⋊ Sp(B')) ι'`, `A = ι'⁻¹ (V ⋊ ΓSp(B')) ι'`, which are
  `ι⁻¹ (V ⋊ Sp(B)) ι ≤ G ≤ ι⁻¹ (V ⋊ ΓSp(B)) ι` (`recogAff_Y`).
* In family (L) no such form exists, since `SL_a(q)` (`a ≥ 3`) is transitive on independent pairs
  (`no_form_L`); the output is `ASL ≤ G ≤ AΓL` (`recogAff_L`).

This decides between (L) and (Y) without counting orbits; the paper's test "the non-collinear triples
form a single orbit" is equivalent here.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

open scoped LinearAlgebra.Projectivization

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The zero set of `B'`, read through the coordinates `a`, is `G`-invariant. -/
def OrthInvG (G : Subgroup (Perm Ω)) {F₀ : Type} [Field F₀] {m : ℕ} (a : Ω → Fin m → F₀)
    (B' : LinearMap.BilinForm F₀ (Fin m → F₀)) : Prop :=
  ∀ g ∈ G, ∀ x y z, B' (a y - a x) (a z - a x) = 0 → B' (a (g y) - a (g x)) (a (g z) - a (g x)) = 0

section Lemmas

variable {F₀ : Type} [Field F₀] {m : ℕ} {G : Subgroup (Perm Ω)}

theorem gammaSp_sub {B : LinearMap.BilinForm F₀ (Fin m → F₀)} {h : Perm (Fin m → F₀)}
    (hh : h ∈ GammaSp F₀ _ B) (x y : Fin m → F₀) : h y - h x = h (y - x) := by
  have := GammaSp_add F₀ B hh (y - x) x
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

/-- The transported form has a `G`-invariant zero set. -/
theorem orthInv_of_le (ι' : Ω ≃ (Fin m → F₀)) {B : LinearMap.BilinForm F₀ (Fin m → F₀)}
    (hA : tr ι' G ≤ AGammaSp F₀ B) : OrthInvG G ι' B := by
  intro g hg x y z hxyz
  obtain ⟨h, hh, b, hb⟩ := hA (permCongr_mem_tr hg)
  have hι : ∀ w, ι' (g w) = h (ι' w) + b := fun w => by
    have := hb (ι' w); simpa using this
  rw [hι, hι, hι, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, gammaSp_sub hh,
    gammaSp_sub hh]
  obtain ⟨σ, c, -, -, -, hB⟩ := hh
  rw [hB, hxyz, map_zero, mul_zero]

/-- A `G`-invariant zero set is `Sp(B'')`-invariant when `V ⋊ Sp(B'') ≤ ι' G ι'⁻¹`. -/
theorem sp_inv_of_le (ι' : Ω ≃ (Fin m → F₀)) {B' B'' : LinearMap.BilinForm F₀ (Fin m → F₀)}
    (hS : ASp F₀ B'' ≤ tr ι' G) (hinv : OrthInvG G ι' B') :
    ∀ h ∈ Sp F₀ (Fin m → F₀) B'', ∀ u w, B' u w = 0 → B' (h u) (h w) = 0 := by
  intro h hh u w huw
  obtain ⟨g, hg, hgh⟩ := exists_of_mem_tr (hS (mem_affineImage_of_mem _ _ hh))
  have h0 : h 0 = 0 := GammaL_map_zero F₀ _ (GLV_le_GammaL F₀ _ (Sp_le_GLV F₀ _ B'' hh))
  have := hinv g hg (ι'.symm 0) (ι'.symm u) (ι'.symm w) (by simpa using huw)
  rw [← hgh, ← hgh, ← hgh] at this
  simpa [h0] using this

/-- **In family (L) no form qualifies.** -/
theorem no_form_L (hSL : SLTransIndepPairs) [Finite F₀] (hm : 3 ≤ m) (ι' : Ω ≃ (Fin m → F₀))
    (hS : ASL F₀ (Fin m → F₀) ≤ tr ι' G) :
    ¬ ∃ B' : LinearMap.BilinForm F₀ (Fin m → F₀), B'.IsAlt ∧ B'.Nondegenerate ∧
      OrthInvG G ι' B' := by
  rintro ⟨B', hBa, hBn, hinv⟩
  set u : Fin m → F₀ := Pi.single ⟨0, by omega⟩ 1
  have hu : u ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [u] at this
  -- a vector of `ker B'(u, ·)` off the line `F u`
  have hq : 2 ≤ Nat.card F₀ := Finite.one_lt_card
  obtain ⟨w, hw, hwl⟩ : ∃ w, B' u w = 0 ∧ w ∉ {w | ∃ t : F₀, w = t • u} := by
    by_contra h
    push Not at h
    have hsub : {w | B' u w = 0} ⊆ {w | ∃ t : F₀, w = t • u} := fun w hw => h w hw
    have := Set.ncard_le_ncard hsub
    rw [ncard_fiber B' hBn hu, ncard_line u hu] at this
    have h2 : Nat.card F₀ ^ 2 ≤ Nat.card F₀ ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  obtain ⟨w', hw'⟩ : ∃ w', B' u w' ≠ 0 := by
    by_contra h; push Not at h; exact hu (hBn.1 u h)
  have hind : ∀ v, B' u v ≠ 0 ∨ v ∉ {w | ∃ t : F₀, w = t • u} → LinearIndependent F₀ ![u, v] := by
    intro v hv
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right hu, rfl⟩
    · exfalso
      have hv' : v = (-(t⁻¹ * s)) • u := by
        have h1 : t • v = -(s • u) := eq_neg_of_add_eq_zero_right hst
        calc v = t⁻¹ • (t • v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = (-(t⁻¹ * s)) • u := by rw [h1, smul_neg, smul_smul, neg_smul]
      rcases hv with hv | hv
      · apply hv; rw [hv', map_smul, hBa, smul_zero]
      · exact hv ⟨_, hv'⟩
  obtain ⟨g, hg, hgu, hgw⟩ := hSL F₀ m hm u w u w' (hind w (Or.inr hwl)) (hind w' (Or.inl hw'))
  -- `g ∈ SL ⊆ ASL` preserves the zero set of `B'`
  have hgA : g ∈ ASL F₀ (Fin m → F₀) := mem_affineImage_of_mem _ _ hg
  obtain ⟨g', hg', hgg'⟩ := exists_of_mem_tr (hS hgA)
  have h0 : g 0 = 0 := GammaL_map_zero F₀ _ (GLV_le_GammaL F₀ _ (SLV_le_GLV F₀ _ hg))
  have := hinv g' hg' (ι'.symm 0) (ι'.symm u) (ι'.symm w) (by simpa using hw)
  rw [← hgg', ← hgg', ← hgg'] at this
  simp only [Equiv.apply_symm_apply, h0, sub_zero, hgu, hgw] at this
  exact hw' this

end Lemmas

section Algorithm

open Classical in
/-- **The affine recognition**, for dimension `k + 2`, origin `o` and reference field `F₀`. -/
noncomputable def recogAff (G : Subgroup (Perm Ω)) (k : ℕ) (o : Ω) (F₀ : Type) [Field F₀] :
    Option (Subgroup (Perm Ω) × Subgroup (Perm Ω)) :=
  if h1 : ∃ e u : Fin (k + 3) → Hat (lineRel G) o, IsAffFrame (lineRel G) o e u then
    if h2 : ∃ yf, ThirdPts (LHat (lineRel G) o) h1.choose yf then
      if h3 : ∃ σ : Hat (lineRel G) o → F₀,
          IsTableIso (LHat (lineRel G) o) h1.choose h1.choose_spec.choose σ then
        if hb : Function.Bijective
            (affMap (lineRel G) o h1.choose h1.choose_spec.choose h2.choose h3.choose) then
          if h4 : ∃ B' : LinearMap.BilinForm F₀ (Fin (k + 2) → F₀), B'.IsAlt ∧ B'.Nondegenerate ∧
              OrthInvG G (Equiv.ofBijective _ hb) B' then
            some (tr (Equiv.ofBijective _ hb).symm (ASp F₀ h4.choose),
              tr (Equiv.ofBijective _ hb).symm (AGammaSp F₀ h4.choose))
          else
            some (tr (Equiv.ofBijective _ hb).symm (ASL F₀ (Fin (k + 2) → F₀)),
              tr (Equiv.ofBijective _ hb).symm (AGammaL F₀ (Fin (k + 2) → F₀)))
        else none
      else none
    else none
  else none

theorem exists_lin_of_AGL {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {α : Perm V}
    (hα : α ∈ AGL K V) : ∃ (M : V ≃ₗ[K] V) (b : V), α = Equiv.addRight b * linearToPerm K V M := by
  obtain ⟨g, ⟨M, rfl⟩, b, hb⟩ := hα
  exact ⟨M, b, Equiv.ext fun x => by rw [hb]; rfl⟩

/-- The common part of the affine recognition: the choices exist and the coordinates are
`vmap ρ ∘ α ∘ ι`. -/
theorem recogAff_setup {G : Subgroup (Perm Ω)} {K : Type} [Field K] [Finite K] {k : ℕ}
    (hK : 3 ≤ Nat.card K) (ι : Ω ≃ (Fin (k + 2) → K))
    (hι : IsLineIso (lineRel G) (AffOnLine (K := K)) ι) (o : Ω) {F₀ : Type} [Field F₀]
    (ρ₀ : K ≃+* F₀) :
    ∃ (h1 : ∃ e u : Fin (k + 3) → Hat (lineRel G) o, IsAffFrame (lineRel G) o e u)
      (h2 : ∃ yf, ThirdPts (LHat (lineRel G) o) h1.choose yf)
      (h3 : ∃ σ : Hat (lineRel G) o → F₀,
        IsTableIso (LHat (lineRel G) o) h1.choose h1.choose_spec.choose σ)
      (hb : Function.Bijective
        (affMap (lineRel G) o h1.choose h1.choose_spec.choose h2.choose h3.choose)),
      ∃ (ρ : K ≃+* F₀) (α : Perm (Fin (k + 2) → K)), α ∈ AGL K _ ∧
        Equiv.ofBijective _ hb = (ι.trans α).trans (vmap ρ (k + 2)) := by
  classical
  have h3K := exists_three_of_card hK
  set Φ : Hat (lineRel G) o ≃ ℙ K (Fin (k + 3) → K) := (hι.hatMap o).trans (psiHat (o := ι o))
  have hΦ : IsLineIso (LHat (lineRel G) o) OnLine Φ :=
    (hι.isLineIso_hat o).trans (isLineIso_psiHat h3K)
  have h1 : ∃ e u : Fin (k + 3) → Hat (lineRel G) o, IsAffFrame (lineRel G) o e u :=
    exists_affFrame h3K ι hι o
  have hfr := h1.choose_spec.choose_spec
  have h2 : ∃ yf, ThirdPts (LHat (lineRel G) o) h1.choose yf := exists_thirdPts' Φ hΦ hfr.1
  have : Fintype (Hat (lineRel G) o) := Fintype.ofFinite _
  have h3 : ∃ σ : Hat (lineRel G) o → F₀,
      IsTableIso (LHat (lineRel G) o) h1.choose h1.choose_spec.choose σ :=
    exists_tableIso Φ hΦ hfr.1 ρ₀
  obtain ⟨ρ, α, hα, haff⟩ := affMap_eq h3K ι hι o hfr h2.choose_spec h3.choose_spec
  have hfun : affMap (lineRel G) o h1.choose h1.choose_spec.choose h2.choose h3.choose =
      ((ι.trans α).trans (vmap ρ (k + 2))) := funext haff
  have hb : Function.Bijective
      (affMap (lineRel G) o h1.choose h1.choose_spec.choose h2.choose h3.choose) := by
    rw [hfun]; exact Equiv.bijective _
  exact ⟨h1, h2, h3, hb, ρ, α, hα, Equiv.ext haff⟩

/-- **Proposition 4.8, family (L)** (affine recognition). -/
theorem recogAff_L (hSL : SLTransIndepPairs) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {k : ℕ} (hk : 1 ≤ k) (hK : 3 ≤ Nat.card K) (ι : Ω ≃ (Fin (k + 2) → K))
    (hS : ASL K _ ≤ tr ι G) (hA : tr ι G ≤ AGammaL K _) (o : Ω) {F₀ : Type} [Field F₀]
    (ρ₀ : K ≃+* F₀) :
    recogAff G k o F₀ = some (tr ι.symm (ASL K (Fin (k + 2) → K)),
      tr ι.symm (AGammaL K (Fin (k + 2) → K))) := by
  have hι : IsLineIso (lineRel G) (AffOnLine (K := K)) ι :=
    isLineIso_aff ι fun x y z hxy hxz hyz => cstar_iff_L hSL (by omega) ι hS hA hxy hxz hyz
  obtain ⟨h1, h2, h3, hb, ρ, α, hα, hι'⟩ := recogAff_setup hK ι hι o ρ₀
  have : Finite F₀ := Finite.of_equiv K ρ₀.toEquiv
  have hαs : α.symm ∈ AGL K (Fin (k + 2) → K) := (AGL K _).inv_mem hα
  have hs : (Equiv.ofBijective _ hb).symm = (vmap ρ (k + 2)).symm.trans (α.symm.trans ι.symm) := by
    rw [hι']; exact Equiv.ext fun x => rfl
  have hSF : ASL F₀ (Fin (k + 2) → F₀) ≤ tr (Equiv.ofBijective _ hb) G := by
    rw [hι', ← tr_trans, ← tr_trans, ← tr_vmap_ASL ρ (k + 2)]
    refine tr_mono ?_
    rw [← tr_ASL_of_AGL hα]
    exact tr_mono hS
  have h4 := no_form_L hSL (by omega) (Equiv.ofBijective _ hb) hSF
  unfold recogAff
  rw [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos hb, dif_neg h4, hs, ← tr_trans, ← tr_trans,
    ← tr_trans, ← tr_trans, ← (tr_eq_iff).1 (tr_vmap_ASL ρ (k + 2)),
    ← (tr_eq_iff).1 (tr_vmap_AGammaL ρ (k + 2)), tr_ASL_of_AGL hαs, tr_AGammaL_of_AGL hαs]

theorem affineImage_congr {V : Type*} [AddCommGroup V] {S S' : Subgroup (Perm V)} (h : S = S')
    (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) (hS' : ∀ g ∈ S', ∀ x y, g (x + y) = g x + g y) :
    affineImage S hS = affineImage S' hS' := by
  subst h; rfl

/-- **Proposition 4.8, family (Y)**, `q ≥ 3` (affine recognition): the output is
`ι⁻¹ (V ⋊ Sp(B)) ι ≤ G ≤ ι⁻¹ (V ⋊ ΓSp(B)) ι`. -/
theorem recogAff_Y (hSp : SpTransPairs) {G : Subgroup (Perm Ω)} {K : Type} [Field K] [Finite K]
    {k : ℕ} (hk : 2 ≤ k) (hK : 3 ≤ Nat.card K) {B : LinearMap.BilinForm K (Fin (k + 2) → K)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate) (ι : Ω ≃ (Fin (k + 2) → K))
    (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B) (o : Ω) {F₀ : Type} [Field F₀]
    (ρ₀ : K ≃+* F₀) :
    recogAff G k o F₀ = some (tr ι.symm (ASp K B), tr ι.symm (AGammaSp K B)) := by
  have hι : IsLineIso (lineRel G) (AffOnLine (K := K)) ι :=
    isLineIso_aff ι fun x y z hxy hxz hyz => cstar_iff_Y hSp (by omega) hBa hBn ι hS hA hxy hxz hyz
  obtain ⟨h1, h2, h3, hb, ρ, α, hα, hι'⟩ := recogAff_setup hK ι hι o ρ₀
  have : Finite F₀ := Finite.of_equiv K ρ₀.toEquiv
  obtain ⟨M, b, rfl⟩ := exists_lin_of_AGL hα
  set ι' := Equiv.ofBijective _ hb
  set B'' := formMap ρ (formComp B M)
  -- `V ⋊ Sp`, `V ⋊ ΓSp` in the computed coordinates
  have hASp : tr (vmap ρ (k + 2)) (tr (Equiv.addRight b * linearToPerm K _ M) (ASp K B)) =
      ASp F₀ B'' := by
    unfold ASp
    rw [tr_affine_conj]
    simp only [tr_lin_Sp B M]
    exact tr_vmap_ASp ρ (formComp B M)
  have hAGSp : tr (vmap ρ (k + 2)) (tr (Equiv.addRight b * linearToPerm K _ M) (AGammaSp K B)) =
      AGammaSp F₀ B'' := by
    unfold AGammaSp
    rw [tr_affine_conj]
    simp only [tr_lin_GammaSp B M]
    exact tr_vmap_AGammaSp ρ (formComp B M)
  have htr : ∀ H : Subgroup (Perm Ω), tr ι' H =
      tr (vmap ρ (k + 2)) (tr (Equiv.addRight b * linearToPerm K _ M) (tr ι H)) := by
    intro H; rw [hι', tr_trans, tr_trans, Equiv.trans_assoc]
  have hS'' : ASp F₀ B'' ≤ tr ι' G := by rw [htr, ← hASp]; exact tr_mono (tr_mono hS)
  have hA'' : tr ι' G ≤ AGammaSp F₀ B'' := by rw [htr, ← hAGSp]; exact tr_mono (tr_mono hA)
  have hB''a : B''.IsAlt := formMap_isAlt ρ (formComp_isAlt hBa M)
  have hB''n : B''.Nondegenerate := formMap_nondegenerate ρ (formComp_nondegenerate hBn M)
  have h4 : ∃ B' : LinearMap.BilinForm F₀ (Fin (k + 2) → F₀), B'.IsAlt ∧ B'.Nondegenerate ∧
      OrthInvG G ι' B' := ⟨B'', hB''a, hB''n, orthInv_of_le ι' hA''⟩
  obtain ⟨hB'a, hB'n, hinv⟩ := h4.choose_spec
  obtain ⟨c, hc, hcB⟩ := prop_of_inv hSp hB'a hB'n hB''a hB''n (sp_inv_of_le ι' hS'' hinv)
  have hS1 : tr ι'.symm (ASp F₀ h4.choose) = tr ι.symm (ASp K B) := by
    rw [hcB, ASp_smul _ hc, tr_eq_iff, Equiv.symm_symm, htr, tr_tr_symm, hASp]
  have hA1 : tr ι'.symm (AGammaSp F₀ h4.choose) = tr ι.symm (AGammaSp K B) := by
    rw [hcB, AGammaSp_smul _ hc, tr_eq_iff, Equiv.symm_symm, htr, tr_tr_symm, hAGSp]
  unfold recogAff
  rw [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos hb, dif_pos h4, hS1, hA1]

end Algorithm

end GaloisGroups.E2E.Geometry

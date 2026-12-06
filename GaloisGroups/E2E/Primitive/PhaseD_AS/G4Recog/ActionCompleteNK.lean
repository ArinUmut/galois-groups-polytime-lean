import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKJoinComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenSp
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenSU
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenOrth

/-!
# `N_k` Action Completeness (`g4RecogCandsP_complete_nondeg`)
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ActionCompleteNK`)

Combines:
- `Nondeg1Bounds` + `Bounds` (`k = 1` for `SU` and `O`) and `NondegBoundsSpU` / `NondegBoundsOrth`
  (`k ≥ 2`) to deduce `24 ≤ d`, `4 * k + 10 ≤ d`, and `|S| ≤ 6 * n`,
- `nk_partner_and_gens_{sp,su,orth}` (`≤ 5` or `≤ 7 = nKJoinDepth` generators of `Stab_H(s₀)` over
  `Stab_H(W₀, W₁)`, incidence equivalence, and point/block separation),
- `nKBlockCands_mem_of_orbit_gen` + `nKBlockCands_sound`,
- `trySingCandP_of_sing_match_{sp,su,orth}` + `g4RecogCandsP_mem_of_nkCand`,

to establish `g4RecogCandsP_complete_nondeg` for all `PSp`, `PSU`, and `PΩ` actions on `N_k`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4ActionCompleteNK

/-- Shared isomorphism `GalLab f ℓ ≃* H` extracted from `MatchesSubspaceAction`, together with
action equivariance, transitivity on `Ω_sub` (from primitivity), and `|GalLab f ℓ| = |H|`. -/
private lemma gal_equiv_of_matches {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] {h2 : 2 ≤ Module.finrank K V}
    {H : Subgroup (Perm (ℙ K V))} {hH_PG : H ≤ PGammaL K V}
    {k n : ℕ} {Ω_sub : Set (SubspaceK K V k)} {G : Subgroup (Perm (Fin n))}
    (hprim : IsPreprimitive G (Fin n))
    (hM : MatchesSubspaceAction h2 H hH_PG k Ω_sub G) :
    let actH : H →* Perm (SubspaceK K V k) :=
      (subspaceActHom K V h2 k).comp (Subgroup.inclusion hH_PG)
    ∃ (hinv : ∀ σ ∈ (H.subgroupOf (PGammaL K V)).map (subspaceActHom K V h2 k), ∀ W, W ∈ Ω_sub ↔ σ W ∈ Ω_sub)
      (eΩ : Fin n ≃ {W : SubspaceK K V k // W ∈ Ω_sub})
      (isoGH : G ≃* H),
      (∀ (π : G) (x : Fin n), (eΩ (π.1 x)).1 = actH (isoGH π) (eΩ x).1) ∧
      (∀ W₁ W₂ : {W : SubspaceK K V k // W ∈ Ω_sub}, ∃ π : H, actH π W₁.1 = W₂.1) ∧
      Nat.card G = Nat.card H := by
  classical
  let actH : H →* Perm (SubspaceK K V k) :=
    (subspaceActHom K V h2 k).comp (Subgroup.inclusion hH_PG)
  obtain ⟨hinv, eΩ, hGmap, hinjH⟩ := hM
  let Hsub := (H.subgroupOf (PGammaL K V)).map (subspaceActHom K V h2 k)
  let φH : H →* (restrictPermSub (H := Hsub) Ω_sub hinv).range :=
    { toFun := fun π =>
        ⟨restrictPermSub (H := Hsub) Ω_sub hinv
          ⟨actH π, Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 π.2)⟩, ⟨_, rfl⟩⟩
      map_one' := Subtype.ext (Equiv.ext fun W => Subtype.ext (by simp [actH]))
      map_mul' := fun a b => Subtype.ext (Equiv.ext fun W => Subtype.ext (by simp [actH])) }
  have hφH_bij : Function.Bijective φH :=
    ⟨fun a b hab => hinjH (Subtype.ext_iff.1 hab),
     fun y => by
       obtain ⟨τ, hτmem⟩ := y
       obtain ⟨⟨σ, hσ⟩, hστ⟩ := hτmem
       obtain ⟨π, hπ, hπσ⟩ := Subgroup.mem_map.1 hσ
       refine ⟨⟨π.1, Subgroup.mem_subgroupOf.1 hπ⟩, ?_⟩
       apply Subtype.ext
       have harg : (⟨actH ⟨π.1, Subgroup.mem_subgroupOf.1 hπ⟩,
           Subgroup.mem_map_of_mem _
             (Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 hπ))⟩ : Hsub) = ⟨σ, hσ⟩ := by
         apply Subtype.ext
         change subspaceActHom K V h2 k
           (Subgroup.inclusion hH_PG ⟨π.1, Subgroup.mem_subgroupOf.1 hπ⟩) = σ
         rw [show Subgroup.inclusion hH_PG ⟨π.1, Subgroup.mem_subgroupOf.1 hπ⟩ = π from Subtype.ext rfl]
         exact hπσ
       exact (congrArg (restrictPermSub (H := Hsub) Ω_sub hinv) harg).trans hστ⟩
  let eφH : H ≃* (restrictPermSub (H := Hsub) Ω_sub hinv).range := MulEquiv.ofBijective φH hφH_bij
  let φG : G →* (restrictPermSub (H := Hsub) Ω_sub hinv).range :=
    { toFun := fun g => ⟨Equiv.permCongr eΩ g.1, hGmap ▸ Subgroup.mem_map_of_mem _ g.2⟩
      map_one' := Subtype.ext (Equiv.ext fun x => by simp [Equiv.permCongr_apply])
      map_mul' := fun a b => Subtype.ext (Equiv.ext fun x => by simp [Equiv.permCongr_apply]) }
  have hφG_bij : Function.Bijective φG :=
    ⟨fun a b hab => Subtype.ext ((Equiv.permCongrHom eΩ).injective (Subtype.ext_iff.1 hab)),
     fun ⟨y, hy⟩ => by
       rw [← hGmap] at hy
       obtain ⟨g, hg, hgy⟩ := hy
       exact ⟨⟨g, hg⟩, Subtype.ext hgy⟩⟩
  let eφG : G ≃* (restrictPermSub (H := Hsub) Ω_sub hinv).range := MulEquiv.ofBijective φG hφG_bij
  let isoGH : G ≃* H := eφG.trans eφH.symm
  have hiso_app : ∀ (π : G) (x : Fin n), (eΩ (π.1 x)).1 = actH (isoGH π) (eΩ x).1 := fun π x => by
    have h1 : φH (isoGH π) = φG π := eφH.apply_symm_apply (φG π)
    have h2' := Equiv.congr_fun (congrArg Subtype.val h1) (eΩ x)
    have h3 : (eΩ (π.1 x)).1 = ((φG π).1 (eΩ x)).1 := by simp [φG, Equiv.permCongr_apply]
    exact h3.trans (congrArg Subtype.val h2'.symm)
  have htransΩ : ∀ W₁ W₂ : {W : SubspaceK K V k // W ∈ Ω_sub}, ∃ π : H, actH π W₁.1 = W₂.1 := fun W₁ W₂ => by
    obtain ⟨g, hg⟩ := hprim.toIsPretransitive.exists_smul_eq (eΩ.symm W₁) (eΩ.symm W₂)
    refine ⟨isoGH g, ?_⟩
    have h1 := hiso_app g (eΩ.symm W₁)
    rw [Equiv.apply_symm_apply] at h1
    have h2' : g.1 (eΩ.symm W₁) = eΩ.symm W₂ := hg
    rw [h2', Equiv.apply_symm_apply] at h1
    exact h1.symm
  exact ⟨hinv, eΩ, isoGH, hiso_app, htransΩ, Nat.card_congr isoGH.toEquiv⟩

/-- Transport a `GenOverLE A_sub B_sub m` (`m ≤ nKJoinDepth`) witness on `H` along `isoGH : G ≃* H`
into an explicit generator list `gs : List (Perm (Fin n))` for `nKBlockCands_mem_of_orbit_gen`. -/
private lemma transport_genOverLE {n : ℕ} {G : Subgroup (Perm (Fin n))} {H : Type*} [Group H]
    (isoGH : G ≃* H) {S : Type*} (actH_S : H →* Perm S) (s₀ : S)
    {ω₀ : Fin 2 ↪ Fin n} {A_sub B_sub : Subgroup H} {m : ℕ} (hm : m ≤ nKJoinDepth)
    (hgen : GenOverLE A_sub B_sub m)
    (hA_eq : ∀ π : G, isoGH π ∈ A_sub → ω₀.trans π.1.toEmbedding = ω₀)
    (hB_eq : ∀ h : H, h ∈ B_sub ↔ actH_S h s₀ = s₀) :
    ∃ gs : List (Perm (Fin n)), gs.length ≤ nKJoinDepth ∧
      (∀ g ∈ gs, ∃ hg : g ∈ G, actH_S (isoGH ⟨g, hg⟩) s₀ = s₀) ∧
      (∀ (π : Perm (Fin n)) (hπ : π ∈ G), actH_S (isoGH ⟨π, hπ⟩) s₀ = s₀ →
        π ∈ Subgroup.closure ({h | h ∈ G ∧ ω₀.trans h.toEmbedding = ω₀} ∪ {g | g ∈ gs})) := by
  classical
  obtain ⟨hs, hlen, hsB, hcl⟩ := hgen
  let gs : List (Perm (Fin n)) := hs.map fun h => (isoGH.symm h).1
  refine ⟨gs, by simp [gs]; omega, ?_, ?_⟩
  · intro g hg
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hg
    refine ⟨(isoGH.symm h).2, ?_⟩
    have h1 : isoGH (isoGH.symm h) = h := isoGH.apply_symm_apply h
    rw [show (⟨(isoGH.symm h).1, (isoGH.symm h).2⟩ : G) = isoGH.symm h from rfl, h1]
    exact (hB_eq h).1 (hsB h hh)
  · intro π hπ hπs
    have hmem : isoGH ⟨π, hπ⟩ ∈ Subgroup.closure ((A_sub : Set H) ∪ {h | h ∈ hs}) :=
      hcl ((hB_eq _).2 hπs)
    have hpush : ∀ x ∈ Subgroup.closure ((A_sub : Set H) ∪ {h | h ∈ hs}),
        (isoGH.symm x).1 ∈ Subgroup.closure ({h | h ∈ G ∧ ω₀.trans h.toEmbedding = ω₀} ∪ {g | g ∈ gs}) := by
      intro x hx
      refine Subgroup.closure_induction
        (p := fun x _ => (isoGH.symm x).1 ∈ Subgroup.closure ({h | h ∈ G ∧ ω₀.trans h.toEmbedding = ω₀} ∪ {g | g ∈ gs}))
        ?_ ?_ ?_ ?_ hx
      · rintro x (hxA | hxhs)
        · refine Subgroup.subset_closure (Or.inl ⟨(isoGH.symm x).2, hA_eq (isoGH.symm x) ?_⟩)
          rwa [isoGH.apply_symm_apply]
        · exact Subgroup.subset_closure (Or.inr (List.mem_map.2 ⟨x, hxhs, rfl⟩))
      · rw [map_one]; exact Subgroup.one_mem _
      · intro x y _ _ ihx ihy; rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy
      · intro x _ ihx; rw [map_inv]; exact Subgroup.inv_mem _ ihx
    have hback := hpush (isoGH ⟨π, hπ⟩) hmem
    rwa [isoGH.symm_apply_apply] at hback

/-- Build `hconj` (`(subsetFamilyHom ℓ hBf).range.map (permCongrHom φ) = H_target`) from
`G`-equivariance `hequiv` of `φ : Fin M ≃ S` against `actS := actH_S.comp isoGH`. -/
private lemma conj_eq_of_equiv {f : ℤ[X]} {ℓ : Labelling f} {M : ℕ}
    {B_pts : Fin M → List (Fin f.natDegree)} (hBf : IsSubsetFamily (GalLab f ℓ) B_pts)
    {S : Type*} {H : Type*} [Group H] (isoGH : GalLab f ℓ ≃* H)
    (actH_S : H →* Perm S) (φ : Fin M ≃ S)
    (hequiv : ∀ (π : Perm (Fin f.natDegree)) (hπ : π ∈ GalLab f ℓ) (i : Fin M),
      φ (permOnSubsetFamily B_pts π i) = actH_S (isoGH ⟨π, hπ⟩) (φ i)) :
    (subsetFamilyHom ℓ hBf).range.map (Equiv.permCongrHom φ).toMonoidHom = actH_S.range := by
  ext σ
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
  constructor
  · rintro ⟨_, ⟨⟨π, hπ⟩, rfl⟩, rfl⟩
    refine ⟨isoGH ⟨π, hπ⟩, Equiv.ext fun s => ?_⟩
    change actH_S (isoGH ⟨π, hπ⟩) s = φ (permOnSubsetFamily B_pts π (φ.symm s))
    rw [hequiv π hπ (φ.symm s), Equiv.apply_symm_apply]
  · rintro ⟨h, rfl⟩
    let g := isoGH.symm h
    refine ⟨subsetFamilyHom ℓ hBf g, ⟨g, rfl⟩, Equiv.ext fun s => ?_⟩
    change φ (permOnSubsetFamily B_pts g.1 (φ.symm s)) = actH_S h s
    rw [hequiv g.1 g.2 (φ.symm s), Equiv.apply_symm_apply,
      show (⟨g.1, g.2⟩ : GalLab f ℓ) = isoGH.symm h from rfl, isoGH.apply_symm_apply]

/-- Full completeness of `g4RecogCandsP` on non-degenerate `k`-subspace actions `N_k`
(`Sp`, `SU`, `O`, covering both `k = 1` and `k ≥ 2`). -/
theorem g4RecogCandsP_complete_nondeg (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ))
    {kind : G4Kind} {p e d k : ℕ} [Fact p.Prime]
    (hinst : IsG4Instance kind .nondeg p e d k f.natDegree (GalLab f ℓ)) :
    ∃ mdl ∈ (g4RecogCandsP f a).run O,
      mdl.data.kind = kind ∧ mdl.data.p = p ∧ mdl.data.e = e ∧ mdl.data.d = d := by
  classical
  set n := f.natDegree
  have hn4 := four_le_deg_of_g4Cutoff_lt hg hbig
  rcases hinst with ⟨hprim, he, hd4, hbody⟩
  cases kind with
  | sp =>
    let K := GaloisField p e; let V := Fin d → K
    letI : Fintype K := Fintype.ofFinite K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    have h2 : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; omega
    rcases hbody with ⟨hEven, B, hAlt, hNd, H, hPSp, hH_le, hkEven, hk2, h2k, Ω_sub, hΩ_sub, hM⟩
    obtain ⟨hinv, eΩ, isoGH, hiso_app, htransΩ, hcard_eq⟩ := gal_equiv_of_matches hprim hM
    let actH : H →* Perm (SubspaceK K V k) :=
      (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaSp_le_PGammaL B)))
    have hneΩ : Ω_sub.Nonempty := ⟨(eΩ ⟨0, by omega⟩).1, (eΩ ⟨0, by omega⟩).2⟩
    have hbigPG : g4Cutoff n < Nat.card (PGammaSp K V B) := by
      rw [hcard_eq] at hbig
      exact hbig.trans_le (Nat.card_le_card_of_injective (Subgroup.inclusion hH_le) (Subgroup.inclusion_injective hH_le))
    obtain ⟨hd24, h4k10, hS_le⟩ :=
      nondeg_bounds_of_large_sp he hd4 hk2 h2k B hAlt hNd H hPSp hH_le Ω_sub hΩ_sub hneΩ h2 hM hbigPG
    let W₀ := eΩ ⟨0, by omega⟩
    obtain ⟨s₀, W₁, hW₁_ne, hstab_s0, hgen5, hinc_iff, hpt_sep, hblk_sep⟩ :=
      nk_partner_and_gens_sp hLit hPrimLit he hd24 hEven hk2 h4k10 B hAlt hNd H hPSp hH_le Ω_sub hΩ_sub h2 hinv htransΩ W₀
    let x₀ : Fin n := ⟨0, by omega⟩
    let x₁ : Fin n := eΩ.symm W₁
    have hx01 : x₀ ≠ x₁ := fun h => hW₁_ne (by simpa [x₀, x₁, W₀] using congrArg eΩ h.symm)
    let ω₀ : Fin 2 ↪ Fin n := ⟨![x₀, x₁], fun i j h => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h hx01
        | exact absurd h.symm hx01⟩
    let actS : GalLab f ℓ →* Perm (ℙ K V) := H.subtype.comp isoGH.toMonoidHom
    have hactS_trans : ∀ P₁ P₂ : ℙ K V, ∃ g : GalLab f ℓ, actS g P₁ = P₂ := fun P₁ P₂ => by
      let ψ : (K ∙ P₁.rep) ≃ₗ[K] (K ∙ P₂.rep) :=
        (LinearEquiv.toSpanNonzeroSingleton K V P₁.rep P₁.rep_ne_zero).symm.trans
          (LinearEquiv.toSpanNonzeroSingleton K V P₂.rep P₂.rep_ne_zero)
      have hψB : ∀ u v : (K ∙ P₁.rep), B (ψ u).1 (ψ v).1 = B u.1 v.1 := fun u v => by
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 u.2
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 v.2
        have h1 : B u.1 v.1 = 0 := by rw [← ha, ← hb, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hAlt, mul_zero, mul_zero]
        obtain ⟨a', ha'⟩ := Submodule.mem_span_singleton.1 (ψ u).2
        obtain ⟨b', hb'⟩ := Submodule.mem_span_singleton.1 (ψ v).2
        have h2' : B (ψ u).1 (ψ v).1 = 0 := by rw [← ha', ← hb', LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hAlt, mul_zero, mul_zero]
        rw [h1, h2']
      obtain ⟨gL, hgB, hgU⟩ := hLit.wittSymplectic K d B hAlt hNd (K ∙ P₁.rep) (K ∙ P₂.rep) ψ hψB
      have hgSp : gL.toEquiv ∈ Sp K V B := ⟨gL, hgB, rfl⟩
      let gG : GammaL K V := ⟨gL.toEquiv, GLV_le_GammaL K V (Sp_le_GLV K V B hgSp)⟩
      have hπH : projHom K V gG ∈ H := hPSp ⟨gL.toEquiv, hgSp, fun v hv =>
        ⟨GammaL_apply_ne_zero gG hv, projPerm_mk gG v hv _⟩⟩
      refine ⟨isoGH.symm ⟨projHom K V gG, hπH⟩, ?_⟩
      change (isoGH (isoGH.symm ⟨projHom K V gG, hπH⟩)).1 P₁ = P₂
      rw [isoGH.apply_symm_apply]
      change projPerm gG P₁ = P₂
      have hP1 := projPerm_mk gG P₁.rep P₁.rep_ne_zero (GammaL_apply_ne_zero gG P₁.rep_ne_zero)
      rw [Projectivization.mk_rep] at hP1
      rw [hP1]
      have hgu : gL P₁.rep = P₂.rep := by
        have h1 := hgU ⟨P₁.rep, Submodule.mem_span_singleton_self _⟩
        have h2' : (ψ ⟨P₁.rep, Submodule.mem_span_singleton_self _⟩).1 = P₂.rep := by
          have e1 : (LinearEquiv.toSpanNonzeroSingleton K V P₁.rep P₁.rep_ne_zero).symm
              ⟨P₁.rep, Submodule.mem_span_singleton_self _⟩ = 1 := by
            rw [LinearEquiv.symm_apply_eq]
            exact Subtype.ext (by simp [LinearEquiv.toSpanNonzeroSingleton])
          simp only [ψ, LinearEquiv.trans_apply, e1]
          simp [LinearEquiv.toSpanNonzeroSingleton]
        exact h1.trans h2'
      rw [← Projectivization.mk_rep P₂]; exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by simpa using (show P₂.rep = (gG : Perm V) P₁.rep from hgu.symm)⟩
    have hstab_ω : ∀ (π : Perm (Fin n)) (hπ : π ∈ GalLab f ℓ), ω₀.trans π.toEmbedding = ω₀ → actS ⟨π, hπ⟩ s₀ = s₀ := fun π hπ hfix => by
      have h0 : π x₀ = x₀ := congrArg (fun e : Fin 2 ↪ Fin n => e 0) hfix
      have h1 : π x₁ = x₁ := congrArg (fun e : Fin 2 ↪ Fin n => e 1) hfix
      have hW0f : actH (isoGH ⟨π, hπ⟩) W₀.1 = W₀.1 := by
        have := hiso_app ⟨π, hπ⟩ x₀; rw [h0] at this; exact this.symm
      have hW1f : actH (isoGH ⟨π, hπ⟩) W₁.1 = W₁.1 := by
        have := hiso_app ⟨π, hπ⟩ x₁; rw [h1, Equiv.apply_symm_apply] at this; exact this.symm
      exact hstab_s0 (isoGH ⟨π, hπ⟩) hW0f hW1f
    obtain ⟨gs, hgs_len, hgs_mem, hgs_gen⟩ := transport_genOverLE isoGH H.subtype s₀ (ω₀ := ω₀)
      (by unfold nKJoinDepth; omega) hgen5
      (fun π hA => by
        ext i; fin_cases i
        · apply congrArg Fin.val; change π.1 x₀ = x₀
          apply eΩ.injective; apply Subtype.ext; rw [hiso_app π x₀]; exact hA.1
        · apply congrArg Fin.val; change π.1 x₁ = x₁
          apply eΩ.injective; apply Subtype.ext; rw [hiso_app π x₁, Equiv.apply_symm_apply]; exact hA.2)
      (fun _ => Iff.rfl)
    let rel : ℙ K V → Fin n → Prop := fun P x => ∀ u ∈ (eΩ x).1.1, B P.rep u = 0
    have hrel_eq : ∀ x : Fin n, rel s₀ x ↔ ∃ (π : Perm (Fin n)) (hπ : π ∈ GalLab f ℓ),
        actS ⟨π, hπ⟩ s₀ = s₀ ∧ π (ω₀ ⟨0, by omega⟩) = x := fun x => by
      rw [show rel s₀ x ↔ ∀ u ∈ (eΩ x).1.1, B s₀.rep u = 0 from Iff.rfl, hinc_iff (eΩ x)]
      constructor
      · rintro ⟨h, hhs, hhW⟩
        let g := isoGH.symm h
        refine ⟨g.1, g.2, by change (isoGH (isoGH.symm h)).1 s₀ = s₀; rw [isoGH.apply_symm_apply]; exact hhs, ?_⟩
        apply eΩ.injective; apply Subtype.ext
        change (eΩ (g.1 x₀)).1 = (eΩ x).1
        rw [hiso_app g x₀, isoGH.apply_symm_apply]; exact hhW
      · rintro ⟨π, hπ, hπs, hπx⟩
        refine ⟨isoGH ⟨π, hπ⟩, hπs, ?_⟩
        have := hiso_app ⟨π, hπ⟩ x₀; rw [show π x₀ = x from hπx] at this; exact this.symm
    have hrel_inv : ∀ (π : Perm (Fin n)) (hπ : π ∈ GalLab f ℓ) (P : ℙ K V) (x : Fin n),
        rel (actS ⟨π, hπ⟩ P) (π x) ↔ rel P x := fun π hπ P x => by
      obtain ⟨g, ⟨τ, c, hc0, hadd, hsmul, hgB⟩, hproj⟩ := hH_le (isoGH ⟨π, hπ⟩).2
      have hgGL : g ∈ GammaL K V := ⟨τ, hadd, hsmul⟩
      have hπ_eq : (isoGH ⟨π, hπ⟩).1 = projHom K V ⟨g, hgGL⟩ := Equiv.ext fun Q => by
        induction Q using Projectivization.ind with
        | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; rw [hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne').symm
      have hsub : (eΩ (π x)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eΩ x).1.1 := by
        rw [hiso_app ⟨π, hπ⟩ x]; exact subspaceActHom_apply_of_eq h2 k hπ_eq (eΩ x).1
      obtain ⟨hne', hmk⟩ := hproj P.rep P.rep_ne_zero
      have h2' : Projectivization.mk K (actS ⟨π, hπ⟩ P).rep (actS ⟨π, hπ⟩ P).rep_ne_zero = Projectivization.mk K (g P.rep) hne' := by
        rw [Projectivization.mk_rep]; conv_lhs => rw [← Projectivization.mk_rep P]; exact hmk
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2'
      simp only [rel, hsub, mem_gammaMapSubspace]
      constructor
      · intro h u hu
        have hu' : g⁻¹ (g u) ∈ (eΩ x).1.1 := by rwa [perm_inv_apply_self g]
        have h1 := h (g u) hu'
        rw [← ht, Units.smul_def, LinearMap.BilinForm.smul_left] at h1
        have h2'' : B (g P.rep) (g u) = 0 := (mul_eq_zero.1 h1).resolve_left t.ne_zero
        rw [hgB] at h2''
        exact τ.injective (((mul_eq_zero.1 h2'').resolve_left hc0).trans (map_zero τ).symm)
      · intro h v hv
        have hv' : B (g P.rep) v = 0 := by
          rw [← perm_apply_inv_self g v, hgB, h (g⁻¹ v) hv, map_zero, mul_zero]
        rw [← ht, Units.smul_def, LinearMap.BilinForm.smul_left, hv', mul_zero]
    have hS4 : 4 ≤ Nat.card (ℙ K V) := by
      let _ : Fintype K := Fintype.ofFinite K
      have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
      have := card_PG_ge (K := K) (d := d) (by omega)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ Fintype.card K ^ (d - 1) := Nat.pow_le_pow_left hq2 _
        _ ≤ Nat.card (ℙ K V) := this
    obtain ⟨M, B_pts, φ, hcand_mem, hM4, hM6n, -, hequiv⟩ :=
      nKBlockCands_mem_of_orbit_gen hO hg actS hactS_trans s₀ ω₀ hstab_ω gs hgs_len hgs_mem hgs_gen
        rel hrel_eq hrel_inv
        (fun P₁ P₂ hEq => hpt_sep P₁ P₂ fun W => by simpa [rel] using hEq (eΩ.symm W))
        (fun x₁ x₂ hEq => eΩ.injective (hblk_sep (eΩ x₁) (eΩ x₂) hEq)) hS4 hS_le
    have hcs := nKBlockCands_sound hO hg hcand_mem
    have hinc_b : isIncInjectiveB B_pts = true := (isIncInjectiveB_iff_nodup B_pts).2 hcs.2.2.2
    have hconj : (subsetFamilyHom ℓ hcs.2.2.1).range.map (Equiv.permCongrHom φ).toMonoidHom = H := by
      rw [conj_eq_of_equiv hcs.2.2.1 isoGH H.subtype φ hequiv]; exact Subgroup.range_subtype H
    obtain ⟨mdl, hmdl, hk', hp', he', hd'⟩ :=
      trySingCandP_of_sing_match_sp hLit hO hg he (by omega) hEven B hAlt hNd hPSp hH_le hcs.2.2.1 hM4 hM6n hinc_b φ hconj
    exact ⟨mdl, g4RecogCandsP_mem_of_nkCand hO hg hbig hcand_mem hmdl, hk', hp', he', hd'⟩
  | su =>
    let K := GaloisField p e; let V := Fin d → K
    letI : Fintype K := Fintype.ofFinite K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    have h2 : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; omega
    rcases hbody with ⟨f0, rfl, hf0, σ, B, hσ, hne, hB, H, hPSU, hH_le, hk1, h2k, Ω_sub, hΩ_sub, hM⟩
    obtain ⟨hinv, eΩ, isoGH, hiso_app, htransΩ, hcard_eq⟩ := gal_equiv_of_matches hprim hM
    let actH : H →* Perm (SubspaceK K V k) :=
      (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaU_le_PGammaL B)))
    have hneΩ : Ω_sub.Nonempty := ⟨(eΩ ⟨0, by omega⟩).1, (eΩ ⟨0, by omega⟩).2⟩
    have hbigPG : g4Cutoff n < Nat.card (PGammaU K V B) := by
      rw [hcard_eq] at hbig
      exact hbig.trans_le (Nat.card_le_card_of_injective (Subgroup.inclusion hH_le) (Subgroup.inclusion_injective hH_le))
    obtain ⟨hd24, h4k10, hS_le⟩ :
        24 ≤ d ∧ 4 * k + 10 ≤ d ∧ Nat.card {P : ℙ K V // B P.rep P.rep = 0} ≤ 6 * n := by
      by_cases hk1_eq : k = 1
      · subst hk1_eq
        have hS6 := card_S_le_six_mul_nondeg1_su hPrimLit hf0 hd4 σ hσ hne B hB H hPSU hH_le Ω_sub hΩ_sub hneΩ h2 hM
        have hd24 := dim_ge_24_of_large_su hf0 (by omega) σ hσ hne B hB hS6 hbigPG
        exact ⟨hd24, by omega, hS6⟩
      · exact nondeg_bounds_of_large_su hf0 hd4 (by omega) h2k σ hσ hne B hB H hPSU hH_le Ω_sub hΩ_sub hneΩ h2 hM hbigPG
    let W₀ := eΩ ⟨0, by omega⟩
    obtain ⟨s₀, W₁, hW₁_ne, hstab_s0, hgen5, hinc_iff, hpt_sep, hblk_sep⟩ :=
      nk_partner_and_gens_su hPrimLit hf0 hd24 hk1 h4k10 σ hσ hne B hB H hPSU hH_le Ω_sub hΩ_sub h2 hinv htransΩ W₀
    have hinvS : ∀ π ∈ H, ∀ P, P ∈ SingPtsU B ↔ π P ∈ SingPtsU B := fun π hπ P => by
      obtain ⟨g, ⟨_, τ, c, hc0, _, hgB⟩, hproj⟩ := hH_le hπ
      obtain ⟨hne', hmk⟩ := hproj P.rep P.rep_ne_zero
      have h2' : Projectivization.mk K (π P).rep (π P).rep_ne_zero = Projectivization.mk K (g P.rep) hne' := by
        rw [Projectivization.mk_rep]; conv_lhs => rw [← Projectivization.mk_rep P]; exact hmk
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2'
      have hB_eq : B (π P).rep (π P).rep = σ (t : K) * ((t : K) * (c * τ (B P.rep P.rep))) := by
        rw [← ht, Units.smul_def, hermitian_smul_left hB, hB.2.1, hgB]
      have ht0 : σ (t : K) ≠ 0 := fun h0 => t.ne_zero (σ.injective (h0.trans (map_zero σ).symm))
      simp only [SingPtsU, Set.mem_setOf_eq]
      constructor
      · intro h0
        rw [hB_eq, h0, map_zero, mul_zero, mul_zero, mul_zero]
      · intro h0
        have h1 : σ (t : K) * ((t : K) * (c * τ (B P.rep P.rep))) = 0 := by
          rw [← hB_eq]; exact h0
        have h2 : (t : K) * (c * τ (B P.rep P.rep)) = 0 :=
          (mul_eq_zero.1 h1).resolve_left ht0
        have h3 : c * τ (B P.rep P.rep) = 0 := (mul_eq_zero.1 h2).resolve_left t.ne_zero
        have h4 : τ (B P.rep P.rep) = 0 := (mul_eq_zero.1 h3).resolve_left hc0
        exact τ.injective (h4.trans (map_zero τ).symm)
    let actH_S : H →* Perm {P : ℙ K V // P ∈ SingPtsU B} := restrictPermSub (H := H) (SingPtsU B) hinvS
    let actS : GalLab f ℓ →* Perm {P : ℙ K V // P ∈ SingPtsU B} := actH_S.comp isoGH.toMonoidHom
    have hactS_trans : ∀ P₁ P₂ : {P : ℙ K V // P ∈ SingPtsU B}, ∃ g : GalLab f ℓ, actS g P₁ = P₂ := fun P₁ P₂ => by
      obtain ⟨g0, hg0SU, hg0eq⟩ := (hPrimLit.classicalPolarTrans.1 p f0 d σ B hf0 (by omega) hσ hne hB).1
        P₁.1.rep P₂.1.rep P₁.1.rep_ne_zero P₂.1.rep_ne_zero P₁.2 P₂.2
      have hgGL : g0 ∈ GammaL K V := GLV_le_GammaL K V (SLV_le_GLV K V hg0SU.2)
      let gG : GammaL K V := ⟨g0, hgGL⟩
      have hπH : projHom K V gG ∈ H := hPSU ⟨g0, hg0SU, fun v hv =>
        ⟨GammaL_apply_ne_zero gG hv, projPerm_mk gG v hv _⟩⟩
      refine ⟨isoGH.symm ⟨projHom K V gG, hπH⟩, Subtype.ext ?_⟩
      change (isoGH (isoGH.symm ⟨projHom K V gG, hπH⟩)).1 P₁.1 = P₂.1
      have hs : isoGH (isoGH.symm (⟨projHom K V gG, hπH⟩ : H)) = ⟨projHom K V gG, hπH⟩ :=
        isoGH.apply_symm_apply _
      rw [hs]
      change projPerm gG P₁.1 = P₂.1
      have hP1 := projPerm_mk gG P₁.1.rep P₁.1.rep_ne_zero (GammaL_apply_ne_zero gG P₁.1.rep_ne_zero)
      rw [Projectivization.mk_rep] at hP1
      rw [hP1]
      rw [← Projectivization.mk_rep P₂.1]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by simpa using hg0eq.symm⟩
    let x₀ : Fin n := ⟨0, by omega⟩
    let x₁ : Fin n := eΩ.symm W₁
    have hx01 : x₀ ≠ x₁ := fun h => hW₁_ne (by simpa [x₀, x₁, W₀] using congrArg eΩ h.symm)
    let ω₀ : Fin 2 ↪ Fin n := ⟨![x₀, x₁], fun i j h => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h hx01
        | exact absurd h.symm hx01⟩
    have hstab_ω : ∀ (π : Perm (Fin n)) (hπ : π ∈ GalLab f ℓ), ω₀.trans π.toEmbedding = ω₀ → actS ⟨π, hπ⟩ s₀ = s₀ := fun π hπ hfix => by
      have h0 : π x₀ = x₀ := congrArg (fun e : Fin 2 ↪ Fin n => e 0) hfix
      have h1 : π x₁ = x₁ := congrArg (fun e : Fin 2 ↪ Fin n => e 1) hfix
      have hW0f : actH (isoGH ⟨π, hπ⟩) W₀.1 = W₀.1 := by
        have := hiso_app ⟨π, hπ⟩ x₀; rw [h0] at this; exact this.symm
      have hW1f : actH (isoGH ⟨π, hπ⟩) W₁.1 = W₁.1 := by
        have := hiso_app ⟨π, hπ⟩ x₁; rw [h1, Equiv.apply_symm_apply] at this; exact this.symm
      exact Subtype.ext (hstab_s0 (isoGH ⟨π, hπ⟩) hW0f hW1f)
    obtain ⟨gs, hgs_len, hgs_mem, hgs_gen⟩ := transport_genOverLE isoGH actH_S s₀ (ω₀ := ω₀)
      (by unfold nKJoinDepth; omega) hgen5
      (fun π hA => by
        ext i; fin_cases i
        · apply congrArg Fin.val; change π.1 x₀ = x₀
          apply eΩ.injective; apply Subtype.ext; rw [hiso_app π x₀]; exact hA.1
        · apply congrArg Fin.val; change π.1 x₁ = x₁
          apply eΩ.injective; apply Subtype.ext; rw [hiso_app π x₁, Equiv.apply_symm_apply]; exact hA.2)
      (fun h => ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩)
    let rel : {P : ℙ K V // P ∈ SingPtsU B} → Fin n → Prop := fun P x => ∀ u ∈ (eΩ x).1.1, B P.1.rep u = 0
    have hrel_eq : ∀ x : Fin n, rel s₀ x ↔ ∃ (π : Perm (Fin n)) (hπ : π ∈ GalLab f ℓ),
        actS ⟨π, hπ⟩ s₀ = s₀ ∧ π (ω₀ ⟨0, by omega⟩) = x := fun x => by
      rw [show rel s₀ x ↔ ∀ u ∈ (eΩ x).1.1, B s₀.1.rep u = 0 from Iff.rfl, hinc_iff (eΩ x)]
      constructor
      · rintro ⟨h, hhs, hhW⟩
        let g := isoGH.symm h
        refine ⟨g.1, g.2, Subtype.ext (by change (isoGH (isoGH.symm h)).1 s₀.1 = s₀.1; rw [isoGH.apply_symm_apply]; exact hhs), ?_⟩
        apply eΩ.injective; apply Subtype.ext
        change (eΩ (g.1 x₀)).1 = (eΩ x).1
        rw [hiso_app g x₀, isoGH.apply_symm_apply]; exact hhW
      · rintro ⟨π, hπ, hπs, hπx⟩
        refine ⟨isoGH ⟨π, hπ⟩, congrArg Subtype.val hπs, ?_⟩
        have := hiso_app ⟨π, hπ⟩ x₀; rw [show π x₀ = x from hπx] at this; exact this.symm
    have hrel_inv : ∀ (π : Perm (Fin n)) (hπ : π ∈ GalLab f ℓ) (P : {P : ℙ K V // P ∈ SingPtsU B}) (x : Fin n),
        rel (actS ⟨π, hπ⟩ P) (π x) ↔ rel P x := fun π hπ P x => by
      obtain ⟨g, ⟨hgGL, τ, c, hc0, hsmul, hgB⟩, hproj⟩ := hH_le (isoGH ⟨π, hπ⟩).2
      have hπ_eq : (isoGH ⟨π, hπ⟩).1 = projHom K V ⟨g, hgGL⟩ := Equiv.ext fun Q => by
        induction Q using Projectivization.ind with
        | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; rw [hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne').symm
      have hsub : (eΩ (π x)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eΩ x).1.1 := by
        rw [hiso_app ⟨π, hπ⟩ x]; exact subspaceActHom_apply_of_eq h2 k hπ_eq (eΩ x).1
      obtain ⟨hne', hmk⟩ := hproj P.1.rep P.1.rep_ne_zero
      have h2' : Projectivization.mk K (actS ⟨π, hπ⟩ P).1.rep (actS ⟨π, hπ⟩ P).1.rep_ne_zero = Projectivization.mk K (g P.1.rep) hne' := by
        rw [Projectivization.mk_rep]
        change (isoGH ⟨π, hπ⟩).1 P.1 = Projectivization.mk K (g P.1.rep) hne'
        have hmk' := hmk
        rw [Projectivization.mk_rep] at hmk'
        exact hmk'
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2'
      have ht0 : σ (t : K) ≠ 0 := fun h0 => t.ne_zero (σ.injective (h0.trans (map_zero σ).symm))
      simp only [rel, hsub, mem_gammaMapSubspace]
      constructor
      · intro h u hu
        have hu' : g⁻¹ (g u) ∈ (eΩ x).1.1 := by rwa [perm_inv_apply_self g]
        have h1 := h (g u) hu'
        rw [← ht, Units.smul_def, hermitian_smul_left hB] at h1
        have h2'' : B (g P.1.rep) (g u) = 0 := (mul_eq_zero.1 h1).resolve_left ht0
        rw [hgB] at h2''
        exact τ.injective (((mul_eq_zero.1 h2'').resolve_left hc0).trans (map_zero τ).symm)
      · intro h v hv
        have hv' : B (g P.1.rep) v = 0 := by
          rw [← perm_apply_inv_self g v, hgB, h (g⁻¹ v) hv, map_zero, mul_zero]
        rw [← ht, Units.smul_def, hermitian_smul_left hB, hv', mul_zero]
    have hS4 : 4 ≤ Nat.card {P : ℙ K V // P ∈ SingPtsU B} := by
      have hq0 : 2 ≤ p ^ f0 := le_trans (Fact.out : p.Prime).two_le
        (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf0)
      have h1 := card_S_unitary_ge hf0 (by omega) σ hσ hne B hB
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * d - 3) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (p ^ f0) ^ (2 * d - 3) := Nat.pow_le_pow_left hq0 _
        _ ≤ Nat.card {P : ℙ K V // B P.rep P.rep = 0} := h1
    obtain ⟨M, B_pts, φ, hcand_mem, hM4, hM6n, -, hequiv⟩ :=
      nKBlockCands_mem_of_orbit_gen hO hg actS hactS_trans s₀ ω₀ hstab_ω gs hgs_len hgs_mem hgs_gen
        rel hrel_eq hrel_inv
        (fun P₁ P₂ hEq => hpt_sep P₁ P₂ fun W => by simpa [rel] using hEq (eΩ.symm W))
        (fun x₁ x₂ hEq => eΩ.injective (hblk_sep (eΩ x₁) (eΩ x₂) hEq)) hS4 hS_le
    have hcs := nKBlockCands_sound hO hg hcand_mem
    have hinc_b : isIncInjectiveB B_pts = true := (isIncInjectiveB_iff_nodup B_pts).2 hcs.2.2.2
    have hconj := conj_eq_of_equiv hcs.2.2.1 isoGH actH_S φ hequiv
    obtain ⟨mdl, hmdl, hk', hp', he', hd'⟩ :=
      trySingCandP_of_sing_match_su hPrimLit hO hg hf0 (by omega) σ hσ hne B hB hPSU hH_le hinvS hcs.2.2.1 hM4 hM6n hinc_b φ hconj
    exact ⟨mdl, g4RecogCandsP_mem_of_nkCand hO hg hbig hcand_mem hmdl, hk', hp', he', hd'⟩
  | orth =>
    let K := GaloisField p e; let V := Fin d → K
    letI : Fintype K := Fintype.ofFinite K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    have h2 : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; omega
    rcases hbody with ⟨hd5, Q, hQ, H, hPOm, hH_le, hk1, h2k, Ω_sub, hΩ_sub, hM⟩
    obtain ⟨hinv, eΩ, isoGH, hiso_app, htransΩ, hcard_eq⟩ := gal_equiv_of_matches hprim hM
    let actH : H →* Perm (SubspaceK K V k) :=
      (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaO_le_PGammaL Q)))
    have hneΩ : Ω_sub.Nonempty := ⟨(eΩ ⟨0, by omega⟩).1, (eΩ ⟨0, by omega⟩).2⟩
    have hbigPG : g4Cutoff n < Nat.card (PGammaO K V Q) := by
      rw [hcard_eq] at hbig
      exact hbig.trans_le (Nat.card_le_card_of_injective (Subgroup.inclusion hH_le) (Subgroup.inclusion_injective hH_le))
    obtain ⟨hd24, h4k10, hS_le⟩ :
        24 ≤ d ∧ 4 * k + 10 ≤ d ∧ Nat.card {P : ℙ K V // Q P.rep = 0} ≤ 6 * n := by
      by_cases hk1_eq : k = 1
      · subst hk1_eq
        have hS6 := card_S_le_six_mul_nondeg1_orth hPrimLit he hd5 Q hQ H hPOm hH_le Ω_sub hΩ_sub hneΩ h2 hM
        have hd24 := dim_ge_24_of_large_orth he (by omega) Q hQ hS6 hbigPG
        exact ⟨hd24, by omega, hS6⟩
      · exact nondeg_bounds_of_large_orth hPrimLit he hd5 (by omega) h2k Q hQ H hPOm hH_le Ω_sub hΩ_sub hneΩ h2 hM hbigPG
    let W₀ := eΩ ⟨0, by omega⟩
    obtain ⟨s₀, W₁, hW₁_ne, hstab_s0, hgen7, hinc_iff, hpt_sep, hblk_sep⟩ :=
      nk_partner_and_gens_orth hPrimLit he hd24 hk1 h4k10 Q hQ H hPOm hH_le Ω_sub hΩ_sub h2 hinv htransΩ W₀
    have hinvS : ∀ π ∈ H, ∀ P, P ∈ SingPtsO Q ↔ π P ∈ SingPtsO Q := fun π hπ P => by
      obtain ⟨g, ⟨_, τ, c, hc0, _, hgQ⟩, hproj⟩ := hH_le hπ
      obtain ⟨hne', hmk⟩ := hproj P.rep P.rep_ne_zero
      have h2' : Projectivization.mk K (π P).rep (π P).rep_ne_zero = Projectivization.mk K (g P.rep) hne' := by
        rw [Projectivization.mk_rep]; conv_lhs => rw [← Projectivization.mk_rep P]; exact hmk
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2'
      have hQ_eq : Q (π P).rep = (t : K) * (t : K) * (c * τ (Q P.rep)) := by
        rw [← hgQ, ← ht, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul]
      have ht0 : (t : K) * (t : K) ≠ 0 := mul_ne_zero t.ne_zero t.ne_zero
      simp only [SingPtsO, Set.mem_setOf_eq]
      constructor
      · intro h0; rw [h0, map_zero, mul_zero, mul_zero] at hQ_eq
        exact hQ_eq
      · intro h0; rw [h0] at hQ_eq
        exact τ.injective (((mul_eq_zero.1 ((mul_eq_zero.1 hQ_eq.symm).resolve_left ht0)).resolve_left hc0).trans (map_zero τ).symm)
    let actH_S : H →* Perm {P : ℙ K V // P ∈ SingPtsO Q} := restrictPermSub (H := H) (SingPtsO Q) hinvS
    let actS : GalLab f ℓ →* Perm {P : ℙ K V // P ∈ SingPtsO Q} := actH_S.comp isoGH.toMonoidHom
    have hactS_trans : ∀ P₁ P₂ : {P : ℙ K V // P ∈ SingPtsO Q}, ∃ g : GalLab f ℓ, actS g P₁ = P₂ := fun P₁ P₂ => by
      obtain ⟨g0, hg0Om, hg0eq⟩ := (hPrimLit.classicalPolarTrans.2 p e d Q he (by omega) hQ).1
        P₁.1.rep P₂.1.rep P₁.1.rep_ne_zero P₂.1.rep_ne_zero P₁.2 P₂.2
      have hgGL : g0 ∈ GammaL K V := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hg0Om)
      have hπH : projHom K V ⟨g0, hgGL⟩ ∈ H := hPOm ⟨g0, hg0Om, fun v hv =>
        ⟨GammaL_apply_ne_zero ⟨g0, hgGL⟩ hv, projPerm_mk ⟨g0, hgGL⟩ v hv _⟩⟩
      refine ⟨isoGH.symm ⟨projHom K V ⟨g0, hgGL⟩, hπH⟩, Subtype.ext ?_⟩
      change (isoGH (isoGH.symm ⟨projHom K V ⟨g0, hgGL⟩, hπH⟩)).1 P₁.1 = P₂.1
      rw [isoGH.apply_symm_apply]
      change projPerm ⟨g0, hgGL⟩ P₁.1 = P₂.1
      have hP1 := projPerm_mk (⟨g0, hgGL⟩ : GammaL K V) P₁.1.rep P₁.1.rep_ne_zero
        (GammaL_apply_ne_zero (⟨g0, hgGL⟩ : GammaL K V) P₁.1.rep_ne_zero)
      rw [Projectivization.mk_rep] at hP1
      rw [hP1]
      rw [← Projectivization.mk_rep P₂.1]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by simpa using hg0eq.symm⟩
    let x₀ : Fin n := ⟨0, by omega⟩
    let x₁ : Fin n := eΩ.symm W₁
    have hx01 : x₀ ≠ x₁ := fun h => hW₁_ne (by simpa [x₀, x₁, W₀] using congrArg eΩ h.symm)
    let ω₀ : Fin 2 ↪ Fin n := ⟨![x₀, x₁], fun i j h => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h hx01
        | exact absurd h.symm hx01⟩
    have hstab_ω : ∀ (π : Perm (Fin n)) (hπ : π ∈ GalLab f ℓ), ω₀.trans π.toEmbedding = ω₀ → actS ⟨π, hπ⟩ s₀ = s₀ := fun π hπ hfix => by
      have h0 : π x₀ = x₀ := congrArg (fun e : Fin 2 ↪ Fin n => e 0) hfix
      have h1 : π x₁ = x₁ := congrArg (fun e : Fin 2 ↪ Fin n => e 1) hfix
      have hW0f : actH (isoGH ⟨π, hπ⟩) W₀.1 = W₀.1 := by
        have := hiso_app ⟨π, hπ⟩ x₀; rw [h0] at this; exact this.symm
      have hW1f : actH (isoGH ⟨π, hπ⟩) W₁.1 = W₁.1 := by
        have := hiso_app ⟨π, hπ⟩ x₁; rw [h1, Equiv.apply_symm_apply] at this; exact this.symm
      exact Subtype.ext (hstab_s0 (isoGH ⟨π, hπ⟩) hW0f hW1f)
    obtain ⟨gs, hgs_len, hgs_mem, hgs_gen⟩ := transport_genOverLE isoGH actH_S s₀ (ω₀ := ω₀)
      (by unfold nKJoinDepth; omega) hgen7
      (fun π hA => by
        ext i; fin_cases i
        · apply congrArg Fin.val; change π.1 x₀ = x₀
          apply eΩ.injective; apply Subtype.ext; rw [hiso_app π x₀]; exact hA.1
        · apply congrArg Fin.val; change π.1 x₁ = x₁
          apply eΩ.injective; apply Subtype.ext; rw [hiso_app π x₁, Equiv.apply_symm_apply]; exact hA.2)
      (fun h => ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩)
    let rel : {P : ℙ K V // P ∈ SingPtsO Q} → Fin n → Prop :=
      fun P x => ∀ u ∈ (eΩ x).1.1, QuadraticMap.polarBilin Q P.1.rep u = 0
    have hrel_eq : ∀ x : Fin n, rel s₀ x ↔ ∃ (π : Perm (Fin n)) (hπ : π ∈ GalLab f ℓ),
        actS ⟨π, hπ⟩ s₀ = s₀ ∧ π (ω₀ ⟨0, by omega⟩) = x := fun x => by
      rw [show rel s₀ x ↔ ∀ u ∈ (eΩ x).1.1, QuadraticMap.polarBilin Q s₀.1.rep u = 0 from Iff.rfl, hinc_iff (eΩ x)]
      constructor
      · rintro ⟨h, hhs, hhW⟩
        let g := isoGH.symm h
        refine ⟨g.1, g.2, Subtype.ext (by change (isoGH (isoGH.symm h)).1 s₀.1 = s₀.1; rw [isoGH.apply_symm_apply]; exact hhs), ?_⟩
        apply eΩ.injective; apply Subtype.ext
        change (eΩ (g.1 x₀)).1 = (eΩ x).1
        rw [hiso_app g x₀, isoGH.apply_symm_apply]; exact hhW
      · rintro ⟨π, hπ, hπs, hπx⟩
        refine ⟨isoGH ⟨π, hπ⟩, congrArg Subtype.val hπs, ?_⟩
        have := hiso_app ⟨π, hπ⟩ x₀; rw [show π x₀ = x from hπx] at this; exact this.symm
    have hrel_inv : ∀ (π : Perm (Fin n)) (hπ : π ∈ GalLab f ℓ) (P : {P : ℙ K V // P ∈ SingPtsO Q}) (x : Fin n),
        rel (actS ⟨π, hπ⟩ P) (π x) ↔ rel P x := fun π hπ P x => by
      obtain ⟨g, ⟨hgGL, τ, c, hc0, hsmul, hgQ⟩, hproj⟩ := hH_le (isoGH ⟨π, hπ⟩).2
      obtain ⟨_, hadd, _⟩ := id hgGL
      have hgB : ∀ u v : V, QuadraticMap.polarBilin Q (g u) (g v) = c * τ (QuadraticMap.polarBilin Q u v) := fun u v => by
        simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← hadd, hgQ, map_sub, map_add]; ring
      have hπ_eq : (isoGH ⟨π, hπ⟩).1 = projHom K V ⟨g, hgGL⟩ := Equiv.ext fun Q' => by
        induction Q' using Projectivization.ind with
        | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; rw [hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne').symm
      have hsub : (eΩ (π x)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eΩ x).1.1 := by
        rw [hiso_app ⟨π, hπ⟩ x]; exact subspaceActHom_apply_of_eq h2 k hπ_eq (eΩ x).1
      obtain ⟨hne', hmk⟩ := hproj P.1.rep P.1.rep_ne_zero
      have h2' : Projectivization.mk K (actS ⟨π, hπ⟩ P).1.rep (actS ⟨π, hπ⟩ P).1.rep_ne_zero = Projectivization.mk K (g P.1.rep) hne' := by
        rw [Projectivization.mk_rep]
        change (isoGH ⟨π, hπ⟩).1 P.1 = Projectivization.mk K (g P.1.rep) hne'
        have hmk' := hmk
        rw [Projectivization.mk_rep] at hmk'
        exact hmk'
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2'
      simp only [rel, hsub, mem_gammaMapSubspace]
      constructor
      · intro h u hu
        have hgu : g u ∈ gammaMapSubspace ⟨g, hgGL⟩ (eΩ x).1.1 := by
          rw [mem_gammaMapSubspace, perm_inv_apply_self g]; exact hu
        have h1 := h (g u) (by rwa [mem_gammaMapSubspace] at hgu)
        rw [← ht, Units.smul_def, LinearMap.BilinForm.smul_left] at h1
        have h2' : QuadraticMap.polarBilin Q (g P.1.rep) (g u) = 0 :=
          (mul_eq_zero.1 h1).resolve_left t.ne_zero
        rw [hgB] at h2'
        exact τ.injective (((mul_eq_zero.1 h2').resolve_left hc0).trans (map_zero τ).symm)
      · intro h u hu
        have h1 : QuadraticMap.polarBilin Q (g P.1.rep) u = 0 := by
          have := hgB P.1.rep (g⁻¹ u); rw [perm_apply_inv_self g, h (g⁻¹ u) hu, map_zero, mul_zero] at this; exact this
        rw [← ht, Units.smul_def, LinearMap.BilinForm.smul_left, h1, mul_zero]
    have hS4 : 4 ≤ Nat.card {P : ℙ K V // P ∈ SingPtsO Q} := by
      have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
        (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
      have h1 := card_S_orth_ge he (by omega) Q hQ
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (p ^ e) ^ (d - 2) := Nat.pow_le_pow_left hq2 _
        _ ≤ Nat.card {P : ℙ K V // Q P.rep = 0} := h1
    obtain ⟨M, B_pts, φ, hcand_mem, hM4, hM6n, -, hequiv⟩ :=
      nKBlockCands_mem_of_orbit_gen hO hg actS hactS_trans s₀ ω₀ hstab_ω gs hgs_len hgs_mem hgs_gen
        rel hrel_eq hrel_inv
        (fun P₁ P₂ hEq => hpt_sep P₁ P₂ fun W => by simpa [rel] using hEq (eΩ.symm W))
        (fun x₁ x₂ hEq => eΩ.injective (hblk_sep (eΩ x₁) (eΩ x₂) hEq)) hS4 hS_le
    have hcs := nKBlockCands_sound hO hg hcand_mem
    have hinc_b : isIncInjectiveB B_pts = true := (isIncInjectiveB_iff_nodup B_pts).2 hcs.2.2.2
    have hconj := conj_eq_of_equiv hcs.2.2.1 isoGH actH_S φ hequiv
    obtain ⟨mdl, hmdl, hk', hp', he', hd'⟩ :=
      trySingCandP_of_sing_match_orth hPrimLit hO hg he (by omega) Q hQ hPOm hH_le hinvS hcs.2.2.1 hM4 hM6n hinc_b φ hconj
    exact ⟨mdl, g4RecogCandsP_mem_of_nkCand hO hg hbig hcand_mem hmdl, hk', hp', he', hd'⟩

end G4ActionCompleteNK

end GaloisGroups.E2E.Primitive

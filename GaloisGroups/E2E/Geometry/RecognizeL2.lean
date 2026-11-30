import GaloisGroups.E2E.Geometry.RecognizeL

/-!
# Proposition 4.8, case (L): the algorithm

* `isLineIso_aff`: in the affine families the lines read off `C_*` are the affine lines (Lemma 4.6).
* `exists_affFrame`: affine frames of the closure exist.
* `recogL`, `recogL_correct`: the recognition of family (L).
* `VYHolds`: the Veblen–Young axiom as a test on a line structure; it holds in `PG(d - 1, K)`
  (`vy_proj`) and fails in `AG(a, K)` for `a ≥ 2`, `|K| ≥ 3` (`not_vy_aff`), so it decides which form
  of Lemma 4.7 applies.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- In the affine families, `ℓ` is the line structure of the affine space (Lemma 4.6). -/
theorem isLineIso_aff {G : Subgroup (Perm Ω)} {K : Type} [Field K] {m : ℕ} (ι : Ω ≃ (Fin m → K))
    (hcs : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      (({x, y, z} : Finset Ω) ∈ Cstar G ↔ AffOnLine (K := K) (ι x) (ι y) (ι z))) :
    IsLineIso (lineRel G) (AffOnLine (K := K)) ι := by
  intro x y z hxy
  by_cases hzx : z = x
  · subst hzx
    simp only [lineRel, true_or, true_iff]
    exact ⟨0, by simp⟩
  by_cases hzy : z = y
  · subst hzy
    simp only [lineRel, true_or, or_true, true_iff]
    exact ⟨1, by simp⟩
  rw [lineRel, or_iff_right hzx, or_iff_right hzy, hcs x y z hxy (Ne.symm hzx) (Ne.symm hzy)]

theorem exists_three_of_card {K : Type} [Field K] [Finite K] (hK : 3 ≤ Nat.card K) :
    ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun x _ => by
    by_cases hx : x = 0
    · simp [hx]
    · simp [h x hx]
  have h1 := Finset.card_le_card hsub
  have h2 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_eq_nat_card] at h1
  omega
section AffFrame

variable {L : Ω → Ω → Ω → Prop} {K : Type} [Field K] {k : ℕ}

theorem exists_affFrame (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) (ι : Ω ≃ (Fin (k + 2) → K))
    (hι : IsLineIso L (AffOnLine (K := K)) ι) (o : Ω) :
    ∃ e u : Fin (k + 3) → Hat L o, IsAffFrame L o e u := by
  set Φ : Hat L o ≃ ℙ K (Fin (k + 3) → K) := (hι.hatMap o).trans (psiHat (o := ι o))
  have hΦ : IsLineIso (LHat L o) OnLine Φ := (hι.isLineIso_hat o).trans (isLineIso_psiHat h3)
  refine ⟨Φ.symm ∘ stdE K k, Φ.symm ∘ stdU K k, hΦ.symm.isFrame isFrame_std, ⟨o, ?_⟩,
    fun j hj => ?_⟩
  · simp only [Function.comp_apply, Equiv.symm_apply_eq]
    show stdE K k (i0 k) = psiHat (Sum.inl (ι o))
    rw [psiHat_inl]
    unfold stdE
    congr 1
    rw [sub_self, ev_i0_eq]
  · rcases h : Φ.symm (stdE K k j) with x | S
    · exfalso
      have h' : stdE K k j = Φ (Sum.inl x) := by rw [← h]; simp
      have hx : Φ (Sum.inl x) = mk K (Fin.cons 1 (ι x - ι o)) (cons_one_ne_zero _) := rfl
      rw [hx, stdE, mk_eq_mk_iff'] at h'
      obtain ⟨c, hc⟩ := h'
      have h0 := congrFun hc 0
      have hj0 : (0 : Fin (k + 3)) ≠ j := by rw [← i0_eq_zero]; exact Ne.symm hj
      simp only [Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one] at h0
      rw [ev, Pi.single_apply, if_neg hj0] at h0
      rw [h0, zero_smul] at hc
      exact ev_ne_zero K k j hc.symm
    · exact ⟨S, by simp [h]⟩

end AffFrame

section Algorithm

open Classical in
/-- **The recognition of family (L)**, for dimension `k + 2`, origin `o` and reference field `F₀`. -/
noncomputable def recogL (G : Subgroup (Perm Ω)) (k : ℕ) (o : Ω) (F₀ : Type) [Field F₀] :
    Option (Subgroup (Perm Ω) × Subgroup (Perm Ω)) :=
  if h1 : ∃ e u : Fin (k + 3) → Hat (lineRel G) o, IsAffFrame (lineRel G) o e u then
    if h2 : ∃ yf, ThirdPts (LHat (lineRel G) o) h1.choose yf then
      if h3 : ∃ σ : Hat (lineRel G) o → F₀,
          IsTableIso (LHat (lineRel G) o) h1.choose h1.choose_spec.choose σ then
        if hb : Function.Bijective
            (affMap (lineRel G) o h1.choose h1.choose_spec.choose h2.choose h3.choose) then
          some (tr (Equiv.ofBijective _ hb).symm (ASL F₀ (Fin (k + 2) → F₀)),
            tr (Equiv.ofBijective _ hb).symm (AGammaL F₀ (Fin (k + 2) → F₀)))
        else none
      else none
    else none
  else none

/-- **Proposition 4.8, case (L)**: the recognition returns `S = ι⁻¹ ASL_a(K) ι ≤ G` and
`A = ι⁻¹ AΓL_a(K) ι ≥ G`. -/
theorem recogL_correct (hSL : SLTransIndepPairs) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {k : ℕ} (hk : 1 ≤ k) (hK : 3 ≤ Nat.card K) (ι : Ω ≃ (Fin (k + 2) → K))
    (hS : ASL K _ ≤ tr ι G) (hA : tr ι G ≤ AGammaL K _) (o : Ω) {F₀ : Type} [Field F₀]
    (ρ₀ : K ≃+* F₀) :
    recogL G k o F₀ = some (tr ι.symm (ASL K (Fin (k + 2) → K)),
      tr ι.symm (AGammaL K (Fin (k + 2) → K))) := by
  classical
  have h3K := exists_three_of_card hK
  have hι : IsLineIso (lineRel G) (AffOnLine (K := K)) ι :=
    isLineIso_aff ι fun x y z hxy hxz hyz => cstar_iff_L hSL (by omega) ι hS hA hxy hxz hyz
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
  have hs : (Equiv.ofBijective _ hb).symm = (vmap ρ (k + 2)).symm.trans (α.symm.trans ι.symm) := by
    have hι' : Equiv.ofBijective _ hb = (ι.trans α).trans (vmap ρ (k + 2)) := Equiv.ext haff
    rw [hι']; exact Equiv.ext fun x => rfl
  have hαs : α.symm ∈ AGL K (Fin (k + 2) → K) := (AGL K _).inv_mem hα
  unfold recogL
  rw [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos hb, hs, ← tr_trans, ← tr_trans, ← tr_trans,
    ← tr_trans, ← (tr_eq_iff).1 (tr_vmap_ASL ρ (k + 2)), ← (tr_eq_iff).1 (tr_vmap_AGammaL ρ (k + 2)),
    tr_ASL_of_AGL hαs, tr_AGammaL_of_AGL hαs]

end Algorithm

section VY

variable {Ω' : Type*}

/-- The Veblen–Young axiom: if the lines `ac` and `bd` meet, then so do `ab` and `cd`. -/
def VYHolds {X : Type*} (L : X → X → X → Prop) : Prop :=
  ∀ a b c d : X, a ≠ b → c ≠ d → (∃ p, OnJ L a c p ∧ OnJ L b d p) → ∃ p, OnJ L a b p ∧ OnJ L c d p

theorem IsLineIso.vy_iff {X : Type*} {L : X → X → X → Prop} {L' : Ω' → Ω' → Ω' → Prop} {ψ : X ≃ Ω'}
    (h : IsLineIso L L' ψ) : VYHolds L ↔ VYHolds L' := by
  constructor
  · intro hv a b c d hab hcd ⟨p, hp1, hp2⟩
    have := hv (ψ.symm a) (ψ.symm b) (ψ.symm c) (ψ.symm d) (by simpa using hab) (by simpa using hcd)
      ⟨ψ.symm p, (h.onJ _ _ _).2 (by simpa using hp1), (h.onJ _ _ _).2 (by simpa using hp2)⟩
    obtain ⟨q, hq1, hq2⟩ := this
    exact ⟨ψ q, by simpa using (h.onJ _ _ _).1 hq1, by simpa using (h.onJ _ _ _).1 hq2⟩
  · intro hv a b c d hab hcd ⟨p, hp1, hp2⟩
    obtain ⟨q, hq1, hq2⟩ := hv (ψ a) (ψ b) (ψ c) (ψ d) (ψ.injective.ne hab) (ψ.injective.ne hcd)
      ⟨ψ p, (h.onJ _ _ _).1 hp1, (h.onJ _ _ _).1 hp2⟩
    exact ⟨ψ.symm q, (h.onJ _ _ _).2 (by simpa using hq1), (h.onJ _ _ _).2 (by simpa using hq2)⟩

theorem vy_proj {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    VYHolds (OnLine (K := K) (V := V)) := by
  intro a b c d hab hcd ⟨p, hp1, hp2⟩
  obtain ⟨q, hq1, hq2⟩ := veblen_young hab hcd ⟨p, onJ_proj_iff.1 hp1, onJ_proj_iff.1 hp2⟩
  exact ⟨q, onJ_proj_iff.2 hq1, onJ_proj_iff.2 hq2⟩

theorem not_vy_aff {K : Type*} [Field K] (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) {m : ℕ} (hm : 2 ≤ m) :
    ¬ VYHolds (AffOnLine (K := K) (V := Fin m → K)) := by
  obtain ⟨μ, hμ0, hμ1⟩ := h3
  set u : Fin m → K := Pi.single ⟨0, by omega⟩ 1
  set w : Fin m → K := Pi.single ⟨1, by omega⟩ 1
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hu0 : u ⟨0, by omega⟩ = 1 := by simp [u]
  have hu1 : u ⟨1, by omega⟩ = 0 := by simp [u, Pi.single_apply, Ne.symm h01]
  have hw0 : w ⟨0, by omega⟩ = 0 := by simp [w, Pi.single_apply, h01]
  have hw1 : w ⟨1, by omega⟩ = 1 := by simp [w]
  intro hv
  have hu : (0 : Fin m → K) ≠ u := fun h => by have := congrFun h ⟨0, by omega⟩; simp [hu0] at this
  have hcd : w ≠ w + μ • u := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [hu0, hw0] at this; exact hμ0 this.symm
  have hμ1' : 1 - μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμ1)
  obtain ⟨q, hq1, hq2⟩ := hv 0 u w (w + μ • u) hu hcd ⟨(1 - μ)⁻¹ • w,
    onJ_aff_iff.2 ⟨(1 - μ)⁻¹, by simp⟩, onJ_aff_iff.2 ⟨(1 - μ)⁻¹, by
      rw [show w + μ • u - u = w - (1 - μ) • u by module, smul_sub, smul_smul,
        inv_mul_cancel₀ hμ1', one_smul]; abel⟩⟩
  obtain ⟨s, rfl⟩ := onJ_aff_iff.1 hq1
  obtain ⟨t, ht⟩ := onJ_aff_iff.1 hq2
  have e1 := congrFun ht ⟨1, by omega⟩
  simp [hu1, hw1] at e1

end VY

end GaloisGroups.E2E.Geometry

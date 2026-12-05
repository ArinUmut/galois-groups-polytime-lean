import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompNorm
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetAOrth
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolar

/-!
# Projective Primitivity of Classical Groups `SL`, `Sp`, `SU`, `Ω`

Proves `IsPreprimitive` on `PG_Q(S_A)` for all four classical families (`SL`, `Sp`, `SU`, `Ω`),
for every prime `p` including `p = 2`, directly from elementary transvections and Eichler maps.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial LinearAlgebra.Projectivization Pointwise commutatorElement
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Determinant `1` for Eichler maps and transvections -/

/-- Determinant of any generalized Eichler map `E x = x + f(x) • z + g(x) • u` with `u ≠ 0`,
`f u = 0`, `f z = 0`, `g u = 0` is `1`. -/
lemma c2_det_eichler_eq_one {K : Type*} [Field K] {a₀ : ℕ} (ha0 : 3 ≤ a₀)
    (u z : Fin a₀ → K) (hu : u ≠ 0) (f g : (Fin a₀ → K) →ₗ[K] K)
    (hfu : f u = 0) (hfz : f z = 0) (hgu : g u = 0) :
    LinearMap.det
      ({ toFun := fun x => x + f x • z + g x • u
         map_add' := fun x y => by simp [map_add, add_smul]; abel
         map_smul' := fun r x => by simp [map_smul, smul_add, smul_smul] } :
        (Fin a₀ → K) →ₗ[K] (Fin a₀ → K)) = 1 := by
  classical
  let A := Fin a₀ → K
  let E : A →ₗ[K] A :=
    { toFun := fun x => x + f x • z + g x • u
      map_add' := fun x y => by simp [map_add, add_smul]; abel
      map_smul' := fun r x => by simp [map_smul, smul_add, smul_smul] }
  -- Helper for rank-1 transvection `x ↦ x + h(x) • u` with `h u = 0`:
  have hcase1 : ∀ (h : A →ₗ[K] K), h u = 0 →
      LinearMap.det
        ({ toFun := fun x => x + h x • u
           map_add' := fun x y => by simp [map_add, add_smul]; abel
           map_smul' := fun r x => by simp [map_smul, smul_add, smul_smul] } : A →ₗ[K] A) = 1 := by
    intro h hhu
    let T : A →ₗ[K] A :=
      { toFun := fun x => x + h x • u
        map_add' := fun x y => by simp [map_add, add_smul]; abel
        map_smul' := fun r x => by simp [map_smul, smul_add, smul_smul] }
    let s0 : Set A := {u}
    have hli0 : LinearIndepOn K id s0 := by
      change LinearIndependent K (fun x : s0 => (x : A))
      rw [linearIndependent_iff']; intro t c hsum i hi
      have hcard : ∀ j ∈ t, j = i := fun j _ => Subtype.ext (j.2.trans i.2.symm)
      rw [Finset.sum_eq_single i (fun j _ hne => absurd (hcard j ‹_›) hne) (fun h' => absurd hi h')] at hsum
      have hi_eq : (i : A) = u := i.2
      rw [hi_eq] at hsum
      exact (smul_eq_zero.1 hsum).resolve_right hu
    let bExt := Module.Basis.extend hli0
    haveI : Fintype (LinearIndepOn.extend hli0 (Set.subset_univ s0)) := Fintype.ofFinite _
    have hcard_ext : Fintype.card (LinearIndepOn.extend hli0 (Set.subset_univ s0)) = a₀ := by
      have h1 := Module.finrank_eq_card_basis bExt; rw [Module.finrank_fin_fun] at h1; exact h1.symm
    let uEl : LinearIndepOn.extend hli0 (Set.subset_univ s0) := ⟨u, LinearIndepOn.subset_extend hli0 (Set.subset_univ s0) (Set.mem_singleton u)⟩
    let e0 := (Fintype.equivFinOfCardEq hcard_ext).symm
    let bas : Module.Basis (Fin a₀) K A := bExt.reindex (Equiv.swap ⟨0, by omega⟩ (e0.symm uEl) |>.trans e0).symm
    have hbas0 : bas ⟨0, by omega⟩ = u := by
      simp only [bas, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply,
        Equiv.swap_apply_left, Equiv.apply_symm_apply]
      exact Module.Basis.extend_apply_self hli0 uEl
    let M := LinearMap.toMatrix bas bas T
    have hM : ∀ i j : Fin a₀, M i j = (if i = j then 1 else 0) + (if i = ⟨0, by omega⟩ then h (bas j) else 0) := fun i j => by
      dsimp only [M]; rw [LinearMap.toMatrix_apply]
      change bas.repr (bas j + h (bas j) • u) i = _
      have hu_r : bas.repr u = Finsupp.single ⟨0, by omega⟩ 1 := (congrArg bas.repr hbas0.symm).trans (bas.repr_self _)
      rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        bas.repr_self, hu_r, Finsupp.single_apply, Finsupp.single_apply]
      simp only [eq_comm (a := j), eq_comm (a := (⟨0, by omega⟩ : Fin a₀))]
      split_ifs <;> ring
    have hut : M.BlockTriangular id := fun i j hlt => by
      have hne : i ≠ j := Fin.ne_of_val_ne (ne_of_gt hlt)
      have hi0 : i ≠ ⟨0, by omega⟩ := fun h0 => by have hlt' : j.1 < i.1 := hlt; rw [h0] at hlt'; simp at hlt'
      simp [hM i j, hne, hi0]
    rw [← LinearMap.det_toMatrix bas, Matrix.det_of_upperTriangular hut]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [hM j j, if_pos rfl]
    by_cases hj0 : j = ⟨0, by omega⟩
    · subst hj0; rw [if_pos rfl, hbas0, hhu, add_zero]
    · rw [if_neg hj0, add_zero]
  by_cases hdep : ∃ c : K, z = c • u
  · rcases hdep with ⟨c, rfl⟩
    have hEq : E =
        { toFun := fun x => x + (c • f + g) x • u
          map_add' := fun x y => by simp [map_add, add_smul]; abel
          map_smul' := fun r x => by simp [map_smul, smul_add, smul_smul] } :=
      LinearMap.ext fun x => by
        change x + f x • (c • u) + g x • u = x + (c * f x + g x) • u
        rw [smul_smul, add_assoc, ← add_smul, mul_comm]
    change LinearMap.det E = 1; rw [hEq]; exact hcase1 (c • f + g) (by simp [hfu, hgu])
  · push Not at hdep
    by_cases hf0 : f = 0
    · have hEq : E =
          { toFun := fun x => x + g x • u
            map_add' := fun x y => by simp [map_add, add_smul]; abel
            map_smul' := fun r x => by simp [map_smul, smul_add, smul_smul] } :=
        LinearMap.ext fun x => by change x + f x • z + g x • u = x + g x • u; simp [hf0]
      change LinearMap.det E = 1; rw [hEq]; exact hcase1 g hgu
    · obtain ⟨v0, hv0⟩ : ∃ v0 : A, f v0 ≠ 0 := by by_contra h; push Not at h; exact hf0 (LinearMap.ext h)
      let v : A := (f v0)⁻¹ • v0
      have hfv : f v = 1 := by simp [v, hv0]
      let W : Submodule K A := LinearMap.ker f
      have huW : u ∈ W := hfu; have hzW : z ∈ W := hfz
      have hW_dim : Module.finrank K W = a₀ - 1 := by
        have hsurj : Function.Surjective f := fun r => ⟨r • v, by simp [hfv]⟩
        have hrk := LinearMap.finrank_range_add_finrank_ker f
        rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrk
        change 1 + Module.finrank K W = a₀ at hrk; omega
      let s0 : Set W := {⟨u, huW⟩, ⟨z, hzW⟩}
      have hli0 : LinearIndepOn K id s0 := by
        change LinearIndependent K (fun x : s0 => (x : W))
        rw [linearIndependent_iff']; intro t c hsum i hi
        have hsumA : ∑ j ∈ t, c j • (j.1 : A) = 0 := congrArg Subtype.val hsum |> fun h => by
          simpa [Submodule.coe_sum] using h
        have hsub : ∀ j ∈ t, j.1 = ⟨u, huW⟩ ∨ j.1 = ⟨z, hzW⟩ := fun j _ => j.2
        have hne_uz : (⟨u, huW⟩ : W) ≠ ⟨z, hzW⟩ := fun h => hdep 1 (by simpa using congrArg Subtype.val h.symm)
        let u' : s0 := ⟨⟨u, huW⟩, Set.mem_insert _ _⟩
        let z' : s0 := ⟨⟨z, hzW⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
        have hcu_cz : (if u' ∈ t then c u' else 0) • u + (if z' ∈ t then c z' else 0) • z = 0 := by
          rw [← hsumA]
          have htsub : t ⊆ {u', z'} := fun j _ => by
            rcases j.2 with h1 | h2
            · exact Finset.mem_insert.2 (Or.inl (Subtype.ext h1))
            · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Subtype.ext (Set.mem_singleton_iff.1 h2))))
          have h1 : ∑ j ∈ ({u', z'} : Finset s0), (if j ∈ t then c j • (j.1 : A) else 0) =
              ∑ j ∈ t, c j • (j.1 : A) := by
            rw [← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨htsub h, h⟩⟩
          rw [← h1, Finset.sum_pair (fun h => hne_uz (congrArg Subtype.val h))]
          split_ifs <;> simp [u', z']
        have hcz0 : (if z' ∈ t then c z' else 0) = 0 := by
          by_contra hnz
          refine hdep (-((if z' ∈ t then c z' else 0)⁻¹ * (if u' ∈ t then c u' else 0))) ?_
          have h1 := congrArg ((if z' ∈ t then c z' else 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hcu_cz)
          rw [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_neg, smul_smul, ← neg_smul] at h1
          exact h1
        have hcu0 : (if u' ∈ t then c u' else 0) = 0 := by
          rw [hcz0, zero_smul, add_zero] at hcu_cz; exact (smul_eq_zero.1 hcu_cz).resolve_right hu
        rcases i.2 with h1 | h2
        · have hieq : i = u' := Subtype.ext h1; subst hieq; simpa [hi] using hcu0
        · have hieq : i = z' := Subtype.ext (Set.mem_singleton_iff.1 h2); subst hieq; simpa [hi] using hcz0
      let bWExt := Module.Basis.extend hli0
      haveI : Fintype (LinearIndepOn.extend hli0 (Set.subset_univ s0)) := Fintype.ofFinite _
      have hcardW : Fintype.card (LinearIndepOn.extend hli0 (Set.subset_univ s0)) = a₀ - 1 := by
        have h1 := Module.finrank_eq_card_basis bWExt; rw [hW_dim] at h1; exact h1.symm
      let uEl : LinearIndepOn.extend hli0 (Set.subset_univ s0) := ⟨⟨u, huW⟩, LinearIndepOn.subset_extend hli0 (Set.subset_univ s0) (Set.mem_insert _ _)⟩
      let zEl : LinearIndepOn.extend hli0 (Set.subset_univ s0) := ⟨⟨z, hzW⟩, LinearIndepOn.subset_extend hli0 (Set.subset_univ s0) (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
      have huz_ne : uEl ≠ zEl := fun h => hdep 1 (by simpa [uEl, zEl] using (congrArg (fun x => (x.1 : A)) h).symm)
      let e0 : Fin (a₀ - 1) ≃ LinearIndepOn.extend hli0 (Set.subset_univ s0) := (Fintype.equivFinOfCardEq hcardW).symm
      let σ1 : Perm (Fin (a₀ - 1)) := Equiv.swap ⟨0, by omega⟩ (e0.symm uEl)
      let idxZ := σ1.symm (e0.symm zEl)
      have hidxZ_ne0 : idxZ ≠ ⟨0, by omega⟩ := fun h => huz_ne (by
        have h1 := congrArg σ1 h; simp only [idxZ, Equiv.apply_symm_apply, σ1, Equiv.swap_apply_left] at h1
        exact e0.symm.injective h1.symm)
      let σ2 : Perm (Fin (a₀ - 1)) := Equiv.swap ⟨1, by omega⟩ idxZ
      let eW : Fin (a₀ - 1) ≃ LinearIndepOn.extend hli0 (Set.subset_univ s0) := (σ2.trans σ1).trans e0
      let bW : Module.Basis (Fin (a₀ - 1)) K W := bWExt.reindex eW.symm
      have hbW0 : (bW ⟨0, by omega⟩ : A) = u := by
        have hne1 : (⟨0, by omega⟩ : Fin (a₀ - 1)) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : σ2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hne1 (Ne.symm hidxZ_ne0)
        simp only [bW, Module.Basis.reindex_apply, Equiv.symm_symm, eW, Equiv.trans_apply, h2,
          σ1, Equiv.swap_apply_left, Equiv.apply_symm_apply]
        exact congrArg Subtype.val (Module.Basis.extend_apply_self hli0 uEl)
      have hbW1 : (bW ⟨1, by omega⟩ : A) = z := by
        simp only [bW, Module.Basis.reindex_apply, Equiv.symm_symm, eW, Equiv.trans_apply,
          σ2, Equiv.swap_apply_left, idxZ, Equiv.apply_symm_apply]
        exact congrArg Subtype.val (Module.Basis.extend_apply_self hli0 zEl)
      let vecs : Fin a₀ → A := fun i => if h : i.1 < a₀ - 1 then (bW ⟨i.1, h⟩ : A) else v
      have hli_vecs : LinearIndependent K vecs := by
        rw [Fintype.linearIndependent_iff]; intro c hsum
        have hlast : c ⟨a₀ - 1, by omega⟩ = 0 := by
          have hf_s := congrArg f hsum
          rw [map_sum, map_zero] at hf_s
          have hterms : ∑ i : Fin a₀, f (c i • vecs i) = c ⟨a₀ - 1, by omega⟩ := by
            rw [Finset.sum_eq_single ⟨a₀ - 1, by omega⟩]
            · simp [vecs, hfv]
            · intro i _ hne
              have hilt : i.1 < a₀ - 1 := by have := i.2; have : i.1 ≠ a₀ - 1 := fun h => hne (Fin.ext h); omega
              simp [vecs, hilt, (bW ⟨i.1, hilt⟩).2]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hterms] at hf_s; exact hf_s
        have hsumW : ∑ j : Fin (a₀ - 1), c ⟨j.1, by omega⟩ • bW j = 0 := Subtype.ext (by
          rw [Submodule.coe_sum, Submodule.coe_zero]
          simp only [Submodule.coe_smul]
          have h1 : ∑ j : Fin (a₀ - 1), c ⟨j.1, by omega⟩ • (bW j : A) = ∑ i : Fin a₀, c i • vecs i := by
            symm
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a₀ - 1, by omega⟩ : Fin a₀)), hlast, zero_smul, zero_add]
            refine Finset.sum_bij (fun i hi => ⟨i.1, by
                have hne : i ≠ ⟨a₀ - 1, by omega⟩ := (Finset.mem_erase.1 hi).1
                have := i.2; have : i.1 ≠ a₀ - 1 := fun h => hne (Fin.ext h); omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin (a₀ - 1) => x.1) h))
              (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, Fin.ext rfl⟩)
              (fun i hi => by
                have hilt : i.1 < a₀ - 1 := by
                  have hne : i ≠ ⟨a₀ - 1, by omega⟩ := (Finset.mem_erase.1 hi).1
                  have := i.2; have : i.1 ≠ a₀ - 1 := fun h => hne (Fin.ext h); omega
                simp [vecs, hilt])
          rw [h1, hsum])
        intro i
        by_cases hilt : i.1 < a₀ - 1
        · exact (Fintype.linearIndependent_iff.1 bW.linearIndependent _ hsumW) ⟨i.1, hilt⟩
        · have hieq : i = ⟨a₀ - 1, by omega⟩ := Fin.ext (by dsimp; have hi : i.1 < a₀ := i.2; omega)
          rw [hieq]; exact hlast
      let bas : Module.Basis (Fin a₀) K A := Module.Basis.mk hli_vecs (by
        have htop : Submodule.span K (Set.range vecs) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli_vecs, Fintype.card_fin, Module.finrank_fin_fun])
        exact htop.ge)
      have hbas_eq : ∀ i : Fin a₀, bas i = vecs i := fun i => Module.Basis.mk_apply hli_vecs _ i
      have hbas0 : bas ⟨0, by omega⟩ = u := by rw [hbas_eq]; simp [vecs, show 0 < a₀ - 1 by omega, hbW0]
      have hbas1 : bas ⟨1, by omega⟩ = z := by rw [hbas_eq]; simp [vecs, show 1 < a₀ - 1 by omega, hbW1]
      let M := LinearMap.toMatrix bas bas E
      have hM : ∀ i j : Fin a₀, M i j =
          (if i = j then 1 else 0) + (if i = ⟨1, by omega⟩ then f (bas j) else 0) +
            (if i = ⟨0, by omega⟩ then g (bas j) else 0) := fun i j => by
        dsimp only [M]; rw [LinearMap.toMatrix_apply]
        change bas.repr (bas j + f (bas j) • z + g (bas j) • u) i = _
        have hu_r : bas.repr u = Finsupp.single ⟨0, by omega⟩ 1 := (congrArg bas.repr hbas0.symm).trans (bas.repr_self _)
        have hz_r : bas.repr z = Finsupp.single ⟨1, by omega⟩ 1 := (congrArg bas.repr hbas1.symm).trans (bas.repr_self _)
        rw [map_add, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          bas.repr_self, hz_r, hu_r, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
        simp only [eq_comm (a := j), eq_comm (a := (⟨0, by omega⟩ : Fin a₀)), eq_comm (a := (⟨1, by omega⟩ : Fin a₀))]
        split_ifs <;> ring
      have hut : M.BlockTriangular id := fun i j hlt => by
        have hne : i ≠ j := Fin.ne_of_val_ne (ne_of_gt hlt)
        have hi0 : i ≠ ⟨0, by omega⟩ := fun h0 => by have hlt' : j.1 < i.1 := hlt; rw [h0] at hlt'; simp at hlt'
        rw [hM i j, if_neg hne, if_neg hi0, zero_add, add_zero]
        by_cases hi1 : i = ⟨1, by omega⟩
        · rw [if_pos hi1]
          have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; have hlt' : j.1 < i.1 := hlt; rw [hi1] at hlt'; have h1 : j.1 < 1 := hlt'; omega)
          rw [hj0, hbas0, hfu]
        · rw [if_neg hi1]
      rw [← LinearMap.det_toMatrix bas, Matrix.det_of_upperTriangular hut]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [hM j j, if_pos rfl]
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0; rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), if_pos rfl, hbas0, hgu]; simp
      · by_cases hj1 : j = ⟨1, by omega⟩
        · subst hj1; rw [if_pos rfl, if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), hbas1, hfz]; simp
        · rw [if_neg hj1, if_neg hj0]; simp

/-! ### Section 2: Projective primitivity for `SL`, `Sp`, `SU`, and `Ω` -/

/-- `SL(A)` acts preprimitively on `ℙ K_Q A` (`3 ≤ a₀`). -/
lemma c2_prim_sl {K : Type*} [Field K] {a₀ : ℕ} (ha0 : 3 ≤ a₀) :
    IsPreprimitive (PSL K (Fin a₀ → K)) (ℙ K (Fin a₀ → K)) := by
  classical
  let A := Fin a₀ → K
  haveI : Nonempty (Fin a₀) := ⟨⟨0, by omega⟩⟩
  have h2tr : ∀ x₁ x₂ y₁ y₂ : ℙ K A, x₁ ≠ x₂ → y₁ ≠ y₂ →
      ∃ g : PSL K A, g • x₁ = y₁ ∧ g • x₂ = y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy
    have hnot : ∀ u v : ℙ K A, u ≠ v → ∀ c : K, v.rep ≠ c • u.rep := fun u v huv c hc => huv (by
      rw [← Projectivization.mk_rep u, ← Projectivization.mk_rep v]; symm
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hc.symm⟩)
    -- Move `x₁ ↦ y₁` via a basis map in `SLV`, then fix `y₁` and move image of `x₂` to `y₂` via `c2_slv_stab_trans_compl`!
    obtain ⟨g₁, hg₁_SL, hg₁_x1⟩ : ∃ g₁ ∈ SLV K A, g₁ x₁.rep = y₁.rep := by
      have h1 : ∃ w : A, ∀ c : K, w ≠ c • x₁.rep := ⟨x₂.rep, hnot x₁ x₂ hx⟩
      obtain ⟨w, hw⟩ := h1
      -- Build `g₁ ∈ SLV` with `g₁ x₁.rep = y₁.rep`: if `y₁.rep` is independent of `x₁.rep`, pick a basis with both;
      -- simpler: if `x₁ = y₁`, take `1`; else apply `c2_slv_stab_trans_compl` fixing a 3rd independent vector!
      by_cases hxy1 : x₁.rep = y₁.rep
      · exact ⟨1, (SLV K A).one_mem, hxy1⟩
      · by_cases hdep : ∃ c : K, y₁.rep = c • x₁.rep
        · rcases hdep with ⟨c, hc⟩
          have hc_nz : c ≠ 0 := fun h0 => y₁.rep_nonzero (by rw [hc, h0, zero_smul])
          have hw_nz : w ≠ 0 := fun h0 => hw 0 (by simp [h0])
          obtain ⟨g, hg, _, hgw⟩ := c2_slv_stab_trans_compl ha0 (u := w) (v₁ := x₁.rep) (v₂ := y₁.rep)
            hw_nz (fun r hr => by
              have hr0 : r ≠ 0 := fun h0 => x₁.rep_nonzero (by rw [hr, h0, zero_smul])
              exact hw r⁻¹ (by rw [hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]))
            (fun r hr => by
              have hr0 : r ≠ 0 := fun h0 => y₁.rep_nonzero (by rw [hr, h0, zero_smul])
              exact hw (r⁻¹ * c) (by rw [← smul_smul, ← hc, hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]))
          exact ⟨g, hg, hgw⟩
        · push Not at hdep
          -- Pick `u0` independent of `span{x₁.rep, y₁.rep}` (`a₀ ≥ 3`)
          have hex_u0 : ∃ u0 : A, u0 ∉ Submodule.span K ({x₁.rep, y₁.rep} : Set A) := by
            by_contra h; push Not at h
            have htop : Submodule.span K ({x₁.rep, y₁.rep} : Set A) = ⊤ := eq_top_iff.2 fun v _ => h v
            have hle : Module.finrank K (Submodule.span K ({x₁.rep, y₁.rep} : Set A)) ≤ 2 := by
              have h1 := finrank_span_le_card (R := K) ({x₁.rep, y₁.rep} : Set A)
              have h2 : ({x₁.rep, y₁.rep} : Set A).toFinset.card ≤ 2 := by
                rw [Set.toFinset_insert, Set.toFinset_singleton]; exact Finset.card_insert_le _ _ |>.trans (by simp)
              simpa using h1.trans h2
            rw [htop, finrank_top, Module.finrank_fin_fun] at hle; omega
          obtain ⟨u0, hu0⟩ := hex_u0
          have hu0_nz : u0 ≠ 0 := fun h0 => hu0 (h0 ▸ Submodule.zero_mem _)
          have hnot_u0 : ∀ v : A, v ∈ ({x₁.rep, y₁.rep} : Set A) → v ≠ 0 → ∀ c : K, v ≠ c • u0 := fun v hv hvnz c hc => by
            have hc0 : c ≠ 0 := fun h0 => hvnz (by rw [hc, h0, zero_smul])
            exact hu0 (by rw [show u0 = c⁻¹ • v by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]]; exact Submodule.smul_mem _ _ (Submodule.subset_span hv))
          obtain ⟨g, hg, _, hgx⟩ := c2_slv_stab_trans_compl ha0 hu0_nz
            (hnot_u0 x₁.rep (Set.mem_insert _ _) x₁.rep_nonzero)
            (hnot_u0 y₁.rep (Set.mem_insert_of_mem _ (Set.mem_singleton _)) y₁.rep_nonzero)
          exact ⟨g, hg, hgx⟩
    have hg1_x2_not : ∀ c : K, g₁ x₂.rep ≠ c • y₁.rep := fun c hc => by
      obtain ⟨L₁, _, hL₁⟩ := hg₁_SL
      have h1 : g₁ (x₂.rep - c • x₁.rep) = 0 := by
        rw [← hL₁]
        change L₁ (x₂.rep - c • x₁.rep) = 0
        rw [map_sub, map_smul]
        change (linearToPerm K A L₁) x₂.rep - c • (linearToPerm K A L₁) x₁.rep = 0
        rw [hL₁, hg₁_x1, hc, sub_self]
      have h0 : g₁ 0 = 0 := by rw [← hL₁]; exact L₁.map_zero
      exact hnot x₁ x₂ hx c (sub_eq_zero.1 (g₁.injective (h1.trans h0.symm)))
    obtain ⟨g₂, hg₂_SL, hg₂_y1, hg₂_x2⟩ := c2_slv_stab_trans_compl ha0 y₁.rep_nonzero hg1_x2_not (hnot y₁ y₂ hy)
    have hg12_SL : g₂ * g₁ ∈ SLV K A := (SLV K A).mul_mem hg₂_SL hg₁_SL
    have hg12_gam : g₂ * g₁ ∈ GammaL K A := GLV_le_GammaL K A (SLV_le_GLV K A hg12_SL)
    let π : PSL K A := ⟨projHom K A ⟨g₂ * g₁, hg12_gam⟩, by
      rw [PSL, projImage_eq_map _ (fun _ h => GLV_le_GammaL K A (SLV_le_GLV K A h))]
      exact ⟨⟨g₂ * g₁, hg12_gam⟩, hg12_SL, rfl⟩⟩
    refine ⟨π, ?_, ?_⟩
    · change projPerm ⟨g₂ * g₁, hg12_gam⟩ x₁ = y₁
      rw [← Projectivization.mk_rep x₁, ← Projectivization.mk_rep y₁]
      have hne : (g₂ * g₁) x₁.rep ≠ 0 := by change g₂ (g₁ x₁.rep) ≠ 0; rw [hg₁_x1, hg₂_y1]; exact y₁.rep_nonzero
      rw [projPerm_mk _ _ _ hne]
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by change 1 • y₁.rep = g₂ (g₁ x₁.rep); rw [hg₁_x1, hg₂_y1, one_smul]⟩
    · change projPerm ⟨g₂ * g₁, hg12_gam⟩ x₂ = y₂
      rw [← Projectivization.mk_rep x₂, ← Projectivization.mk_rep y₂]
      have hne : (g₂ * g₁) x₂.rep ≠ 0 := by change g₂ (g₁ x₂.rep) ≠ 0; rw [hg₂_x2]; exact y₂.rep_nonzero
      rw [projPerm_mk _ _ _ hne]
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by change 1 • y₂.rep = g₂ (g₁ x₂.rep); rw [hg₂_x2, one_smul]⟩
  haveI : MulAction.IsPretransitive (PSL K A) (ℙ K A) := ⟨fun x y => by
    by_cases hxy : x = y
    · subst hxy; exact ⟨1, one_smul _ _⟩
    · obtain ⟨g, hg, _⟩ := h2tr x y y x hxy (Ne.symm hxy); exact ⟨g, hg⟩⟩
  refine ⟨fun {S} hS => ?_⟩
  by_cases hsub : (S : Set (ℙ K A)).Subsingleton
  · exact Or.inl hsub
  · refine Or.inr (Set.eq_univ_iff_forall.2 fun w => ?_)
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Set.not_subsingleton_iff.1 hsub
    by_cases hwx : w = x₁
    · exact hwx ▸ hx₁
    · obtain ⟨g, hg1, hg2⟩ := h2tr x₁ x₂ x₁ w hne (Ne.symm hwx)
      have hsm : g • S = S := (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS g).resolve_right (Set.not_disjoint_iff.2 ⟨x₁, ⟨x₁, hx₁, hg1⟩, hx₁⟩)
      rw [← hsm]; exact ⟨x₂, hx₂, hg2⟩

/-- `Sp(A, B)` acts preprimitively on `ℙ K A` (`4 ≤ a₀`). -/
lemma c2_prim_sp {K : Type*} [Field K] [Fintype K] {a₀ : ℕ} (ha0 : 4 ≤ a₀)
    (B : LinearMap.BilinForm K (Fin a₀ → K)) (hAlt : B.IsAlt) (hNd : B.Nondegenerate) :
    IsPreprimitive (PSp K (Fin a₀ → K) B) (ℙ K (Fin a₀ → K)) := by
  classical
  let A := Fin a₀ → K
  haveI : Nonempty (Fin a₀) := ⟨⟨0, by omega⟩⟩
  have hskew : ∀ a b : A, B a b = -B b a := fun a b =>
    eq_neg_of_add_eq_zero_right (by have := hAlt (a + b); simp [map_add, hAlt a, hAlt b] at this; exact this)
  let mkP (g : Perm A) (hg : g ∈ Sp K A B) : PSp K A B :=
    ⟨projHom K A ⟨g, GLV_le_GammaL K A (Sp_le_GLV K A B hg)⟩, by
      rw [PSp, projImage_eq_map _ (fun _ h => GLV_le_GammaL K A (Sp_le_GLV K A B h))]
      exact ⟨⟨g, GLV_le_GammaL K A (Sp_le_GLV K A B hg)⟩, hg, rfl⟩⟩
  have hmkP_smul : ∀ (g : Perm A) (hg : g ∈ Sp K A B) (x : ℙ K A) (y : A) (hy : y ≠ 0) (c : K),
      c ≠ 0 → g x.rep = c • y → mkP g hg • x = Projectivization.mk K y hy := fun g hg x y hy c hc hge => by
    change projPerm ⟨g, GLV_le_GammaL K A (Sp_le_GLV K A B hg)⟩ x = _
    rw [← Projectivization.mk_rep x, projPerm_mk _ _ _ (by rw [hge]; exact smul_ne_zero hc hy)]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hge.symm⟩
  -- Transvection `T_{w, c}(x) = x + (c * B x w) • w ∈ Sp`
  let transv (w : A) (c : K) : A ≃ₗ[K] A :=
    LinearEquiv.ofLinear
      { toFun := fun x => x + (c * B x w) • w
        map_add' := fun x y => by simp [map_add, mul_add, add_smul]; abel
        map_smul' := fun r x => by simp [smul_add, smul_smul]; ring_nf }
      { toFun := fun x => x + (-c * B x w) • w
        map_add' := fun x y => by simp [map_add, mul_add, add_smul]; abel
        map_smul' := fun r x => by simp [smul_add, smul_smul]; ring_nf }
      (LinearMap.ext fun x => by
        change (x + (-c * B x w) • w) + (c * B (x + (-c * B x w) • w) w) • w = x
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero, neg_mul, neg_smul]; abel)
      (LinearMap.ext fun x => by
        change (x + (c * B x w) • w) + (-c * B (x + (c * B x w) • w) w) • w = x
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero, neg_mul, neg_smul]; abel)
  have hT_Sp : ∀ w c, (transv w c).toEquiv ∈ Sp K A B := fun w c =>
    ⟨transv w c, fun x y => by
      change B (x + (c * B x w) • w) (y + (c * B y w) • w) = B x y
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero]
      rw [hskew w y]; ring, rfl⟩
  -- `Sp` is transitive on `A \ {0}` (via transvections):
  have hSp_trans : ∀ u v : A, u ≠ 0 → v ≠ 0 → ∃ g ∈ Sp K A B, g u = v := fun u v hu hv => by
    by_cases huv : B u v ≠ 0
    · refine ⟨(transv (v - u) (B u v)⁻¹).toEquiv, hT_Sp _ _, ?_⟩
      change u + ((B u v)⁻¹ * B u (v - u)) • (v - u) = v
      rw [map_sub, hAlt u, sub_zero, inv_mul_cancel₀ huv, one_smul, add_sub_cancel]
    · push Not at huv
      obtain ⟨f1, hf1⟩ : ∃ f1, B u f1 ≠ 0 := by by_contra h; push Not at h; exact hu (hNd.1 u h)
      obtain ⟨f2, hf2⟩ : ∃ f2, B v f2 ≠ 0 := by by_contra h; push Not at h; exact hv (hNd.1 v h)
      obtain ⟨w, huw, hvw⟩ : ∃ w, B u w ≠ 0 ∧ B v w ≠ 0 := by
        by_cases h1 : B v f1 ≠ 0
        · exact ⟨f1, hf1, h1⟩
        · by_cases h2 : B u f2 ≠ 0
          · exact ⟨f2, h2, hf2⟩
          · push Not at h1 h2; exact ⟨f1 + f2, by simp [map_add, h2, hf1], by simp [map_add, h1, hf2]⟩
      have h1 : (transv (w - u) (B u w)⁻¹).toEquiv u = w := by
        change u + ((B u w)⁻¹ * B u (w - u)) • (w - u) = w
        rw [map_sub, hAlt u, sub_zero, inv_mul_cancel₀ huw, one_smul, add_sub_cancel]
      have h2 : (transv (v - w) (B w v)⁻¹).toEquiv w = v := by
        change w + ((B w v)⁻¹ * B w (v - w)) • (v - w) = v
        rw [map_sub, hAlt w, sub_zero, inv_mul_cancel₀ (by rw [hskew]; exact neg_ne_zero.2 hvw), one_smul, add_sub_cancel]
      exact ⟨(transv (v - w) (B w v)⁻¹).toEquiv * (transv (w - u) (B u w)⁻¹).toEquiv,
        (Sp K A B).mul_mem (hT_Sp _ _) (hT_Sp _ _), by rw [Perm.mul_apply, h1, h2]⟩
  haveI : MulAction.IsPretransitive (PSp K A B) (ℙ K A) := ⟨fun x y => by
    obtain ⟨g, hg, hge⟩ := hSp_trans x.rep y.rep x.rep_nonzero y.rep_nonzero
    exact ⟨mkP g hg, (hmkP_smul g hg x y.rep y.rep_nonzero 1 one_ne_zero (by simpa using hge)).trans (Projectivization.mk_rep y)⟩⟩
  refine ⟨fun {S} hS => ?_⟩
  by_cases hsub : (S : Set (ℙ K A)).Subsingleton
  · exact Or.inl hsub
  · refine Or.inr ?_
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Set.not_subsingleton_iff.1 hsub
    have hcase_ne : ∀ a b : ℙ K A, a ∈ S → b ∈ S → B a.rep b.rep ≠ 0 → S = Set.univ := fun a b ha hb hab => by
      have hall_nonperp : ∀ y : ℙ K A, B a.rep y.rep ≠ 0 → y ∈ S := fun y hay => by
        let y' : A := (B a.rep b.rep * (B a.rep y.rep)⁻¹) • y.rep
        have hBeq : B a.rep y' = B a.rep b.rep := by simp only [y', map_smul, smul_eq_mul]; field_simp [hay]
        obtain ⟨g, hg, hga, hgb⟩ := c2_sp_stab_trans_nonperp ha0 B hAlt hNd hab hBeq
        have hgaP : mkP g hg • a = a :=
          (hmkP_smul g hg a a.rep a.rep_nonzero 1 one_ne_zero (by simpa using hga)).trans (Projectivization.mk_rep a)
        have hgbP : mkP g hg • b = y :=
          (hmkP_smul g hg b y.rep y.rep_nonzero _ (mul_ne_zero hab (inv_ne_zero hay)) hgb).trans (Projectivization.mk_rep y)
        have hsm : mkP g hg • S = S := (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS (mkP g hg)).resolve_right (Set.not_disjoint_iff.2 ⟨a, ⟨a, ha, hgaP⟩, ha⟩)
        rw [← hsm]; exact ⟨b, hb, hgbP⟩
      refine Set.eq_univ_iff_forall.2 fun y => ?_
      by_cases hya : y = a; · exact hya ▸ ha
      by_cases hay : B a.rep y.rep ≠ 0; · exact hall_nonperp y hay
      push Not at hay
      obtain ⟨f1, hf1⟩ : ∃ f1, B a.rep f1 ≠ 0 := by by_contra h; push Not at h; exact a.rep_nonzero (hNd.1 _ h)
      obtain ⟨f2, hf2⟩ : ∃ f2, B y.rep f2 ≠ 0 := by by_contra h; push Not at h; exact y.rep_nonzero (hNd.1 _ h)
      obtain ⟨f, haf, hyf⟩ : ∃ f, B a.rep f ≠ 0 ∧ B y.rep f ≠ 0 := by
        by_cases h1 : B y.rep f1 ≠ 0; · exact ⟨f1, hf1, h1⟩
        by_cases h2 : B a.rep f2 ≠ 0; · exact ⟨f2, h2, hf2⟩
        push Not at h1 h2; exact ⟨f1 + f2, by simp [map_add, h2, hf1], by simp [map_add, h1, hf2]⟩
      have hf_nz : f ≠ 0 := fun h0 => haf (by rw [h0, map_zero])
      let pf := Projectivization.mk K f hf_nz
      have hpf_S : pf ∈ S := hall_nonperp pf (by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep pf)
        rw [← hc, Units.smul_def, map_smul, smul_eq_mul]; exact mul_ne_zero c.ne_zero haf)
      -- Now `pf ∈ S` and `a ∈ S` with `B pf.rep a.rep ≠ 0` and `B pf.rep y.rep ≠ 0`: move `a ↦ y` fixing `pf`!
      obtain ⟨cf, hcf⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep pf)
      have hpfa : B pf.rep a.rep ≠ 0 := by
        rw [← hcf, Units.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul, hskew]; exact mul_ne_zero cf.ne_zero (neg_ne_zero.2 haf)
      have hpfy : B pf.rep y.rep ≠ 0 := by
        rw [← hcf, Units.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul, hskew]; exact mul_ne_zero cf.ne_zero (neg_ne_zero.2 hyf)
      let y' : A := (B pf.rep a.rep * (B pf.rep y.rep)⁻¹) • y.rep
      obtain ⟨g, hg, hgpf, hga⟩ := c2_sp_stab_trans_nonperp ha0 B hAlt hNd hpfa (by
        change B pf.rep ((B pf.rep a.rep * (B pf.rep y.rep)⁻¹) • y.rep) = B pf.rep a.rep
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hpfy, mul_one])
      have hgpfP : mkP g hg • pf = pf :=
        (hmkP_smul g hg pf pf.rep pf.rep_nonzero 1 one_ne_zero (by simpa using hgpf)).trans (Projectivization.mk_rep pf)
      have hgaP : mkP g hg • a = y :=
        (hmkP_smul g hg a y.rep y.rep_nonzero _ (mul_ne_zero hpfa (inv_ne_zero hpfy)) hga).trans (Projectivization.mk_rep y)
      have hsm : mkP g hg • S = S := (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS (mkP g hg)).resolve_right (Set.not_disjoint_iff.2 ⟨pf, ⟨pf, hpf_S, hgpfP⟩, hpf_S⟩)
      rw [← hsm]; exact ⟨a, ha, hgaP⟩
    by_cases h12 : B x₁.rep x₂.rep ≠ 0
    · exact hcase_ne x₁ x₂ hx₁ hx₂ h12
    · push Not at h12
      -- Pick `y` with `B x₁.rep y = 0` and `B x₂.rep y ≠ 0` (`x₁ ≠ x₂` ⇒ `B x₁.rep` and `B x₂.rep` not proportional!)
      obtain ⟨y, hy1, hy2⟩ : ∃ y : A, B x₁.rep y = 0 ∧ B x₂.rep y ≠ 0 := by
        by_contra hall; push Not at hall
        obtain ⟨f0, hf0⟩ : ∃ f0, B x₁.rep f0 ≠ 0 := by by_contra h; push Not at h; exact x₁.rep_nonzero (hNd.1 _ h)
        let c := B x₂.rep f0 * (B x₁.rep f0)⁻¹
        have hEq : x₂.rep = c • x₁.rep := sub_eq_zero.1 (hNd.1 (x₂.rep - c • x₁.rep) fun w => by
          rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
          have h0 := hall (w - (B x₁.rep w * (B x₁.rep f0)⁻¹) • f0) (by rw [map_sub, map_smul, smul_eq_mul]; field_simp [hf0]; ring)
          rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0; rw [h0]; ring)
        exact hne (by rw [← Projectivization.mk_rep x₁, ← Projectivization.mk_rep x₂]; symm; exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hEq.symm⟩)
      let g := (transv y 1).toEquiv
      have hg : g ∈ Sp K A B := hT_Sp y 1
      have hgx1 : g x₁.rep = x₁.rep := by change x₁.rep + (1 * B x₁.rep y) • y = x₁.rep; simp [hy1]
      have hgx1P : mkP g hg • x₁ = x₁ :=
        (hmkP_smul g hg x₁ x₁.rep x₁.rep_nonzero 1 one_ne_zero (by simpa using hgx1)).trans (Projectivization.mk_rep x₁)
      have hsm : mkP g hg • S = S := (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS (mkP g hg)).resolve_right (Set.not_disjoint_iff.2 ⟨x₁, ⟨x₁, hx₁, hgx1P⟩, hx₁⟩)
      have hgx2_S : mkP g hg • x₂ ∈ S := by rw [← hsm]; exact ⟨x₂, hx₂, rfl⟩
      have hgx2_nz : g x₂.rep ≠ 0 := fun h0 => x₂.rep_nonzero ((transv y 1).injective (h0.trans (map_zero _).symm))
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1
        ((Projectivization.mk_rep (mkP g hg • x₂)).trans (hmkP_smul g hg x₂ (g x₂.rep) hgx2_nz 1 one_ne_zero (by simp)))
      have hB_nz : B x₂.rep (mkP g hg • x₂).rep ≠ 0 := by
        rw [← hc, Units.smul_def, map_smul, smul_eq_mul]
        change c.1 * B x₂.rep (x₂.rep + (1 * B x₂.rep y) • y) ≠ 0
        rw [map_add, hAlt x₂.rep, zero_add, map_smul, smul_eq_mul, one_mul]
        exact mul_ne_zero c.ne_zero (mul_ne_zero hy2 hy2)
      exact hcase_ne x₂ (mkP g hg • x₂) hx₂ hgx2_S hB_nz

/-- `SU(A, H)` acts preprimitively on `S_iso := {P : ℙ K_Q A // H P.rep P.rep = 0}` (`26 ≤ a₀`). -/
lemma c2_prim_su {p f_u dQ a₀ : ℕ} [hp : Fact p.Prime] (hdQ : dQ = 2 * f_u) (hf : 1 ≤ f_u)
    (ha0 : 26 ≤ a₀) (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ)
    (hσ_inv : σ₀.symm = σ₀) (hσ_ne : σ₀ ≠ RingEquiv.refl _)
    (H : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hH : IsHermitianForm σ₀ H) :
    let K := GaloisField p dQ; let A := Fin a₀ → K
    let S_pts := {P : ℙ K A // H P.rep P.rep = 0}
    ∃ H_S : Subgroup (Perm S_pts),
      (∀ π ∈ PSU K A H, ∃ πs ∈ H_S, ∀ P : S_pts, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ PSU K A H, ∀ P : S_pts, (πs P).1 = π P.1) ∧
      IsPreprimitive H_S S_pts := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K
  haveI : Nonempty (Fin a₀) := ⟨⟨0, by omega⟩⟩
  let S_pts := {P : ℙ K A // H P.rep P.rep = 0}
  have hσ_sq : ∀ x : K, σ₀ (σ₀ x) = x := fun x => by
    have := σ₀.apply_symm_apply x; rwa [hσ_inv] at this
  have hH_rep_iff : ∀ (u : A) (hu : u ≠ 0), H (Projectivization.mk K u hu).rep (Projectivization.mk K u hu).rep = 0 ↔ H u u = 0 := fun u hu => by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K u hu))
    rw [← hc, Units.smul_def, hH.smul_left, hH.smul_right]
    exact ⟨fun h => (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ((map_ne_zero σ₀).2 c.ne_zero))).resolve_left c.ne_zero,
      fun h => by rw [h, mul_zero, mul_zero]⟩
  -- Unitary Eichler map `E_{u, z, α}(x) = x + (H u x) • z + (α * H u x - H z x) • u` (`H u u = 0, H u z = 0, α + σ₀ α + H z z = 0`)
  have hEich_SU : ∀ (u z : A) (α : K), u ≠ 0 → H u u = 0 → H u z = 0 → α + σ₀ α + H z z = 0 →
      ∃ g ∈ SUV K A H, ∀ x : A, g x = x + (H u x) • z + (α * H u x - H z x) • u := fun u z α hu huu huz hα => by
    have hzu : H z u = 0 := by rw [hH.herm_symm, huz, map_zero]
    let fL : A →ₗ[K] K := { toFun := H u, map_add' := hH.add_right u, map_smul' := hH.smul_right u }
    let gL : A →ₗ[K] K :=
      { toFun := fun x => α * H u x - H z x
        map_add' := fun x y => by rw [hH.add_right, hH.add_right]; ring
        map_smul' := fun r x => by rw [hH.smul_right, hH.smul_right]; change _ = r * _; ring }
    let E : A →ₗ[K] A :=
      { toFun := fun x => x + fL x • z + gL x • u
        map_add' := fun x y => by simp [map_add, add_smul]; abel
        map_smul' := fun r x => by simp [map_smul, smul_add, smul_smul] }
    have hdet : LinearMap.det E = 1 := c2_det_eichler_eq_one (by omega) u z hu fL gL huu huz (by simp [gL, huu, hzu])
    have hpres : ∀ x y : A, H (E x) (E y) = H x y := fun x y => by
      change H (x + H u x • z + (α * H u x - H z x) • u) (y + H u y • z + (α * H u y - H z y) • u) = H x y
      simp only [hH.add_left, hH.add_right, hH.smul_left, hH.smul_right, huu, huz, hzu, mul_zero, add_zero, zero_add]
      simp only [map_sub, map_mul, hH.conj_symm]
      have h1 : H x u * H u y * (α + σ₀ α + H z z) = 0 := by rw [hα, mul_zero]
      linear_combination h1
    have hE_inj : Function.Injective E := fun x₁ x₂ h => sub_eq_zero.1 (hH.nondeg (x₁ - x₂) fun y => by
      have h0 : E (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
      have h1 := hpres (x₁ - x₂) y; rw [h0, hH.zero_left] at h1; exact h1.symm)
    let Le : A ≃ₗ[K] A := LinearEquiv.ofBijective E ((Finite.injective_iff_bijective (f := E)).1 hE_inj)
    have hLe_det : LinearEquiv.det Le = 1 := Units.ext (by change (LinearEquiv.det Le : K) = 1; rw [LinearEquiv.coe_det]; exact hdet)
    refine ⟨Le.toEquiv, ⟨⟨Le, rfl, hpres⟩, ⟨Le, hLe_det, rfl⟩⟩, fun _ => rfl⟩
  -- Build `H_S : Subgroup (Perm S_pts)` as restriction of `PSU K A H` to `S_pts`:
  have hPSU_pres : ∀ π ∈ PSU K A H, ∀ P : S_pts, H (π P.1).rep (π P.1).rep = 0 := fun π hπ P => by
    rw [PSU, projImage_eq_map (SUV K A H) (fun _ h => GLV_le_GammaL K A (SLV_le_GLV K A h.2))] at hπ
    rcases hπ with ⟨⟨g, hgg⟩, hgSU, rfl⟩
    obtain ⟨Lg, rfl, hLg⟩ := hgSU.1
    have hg_ne : Lg.toEquiv P.1.rep ≠ 0 := fun h0 => P.1.rep_nonzero (Lg.injective (h0.trans (map_zero Lg).symm))
    change H (projPerm ⟨Lg.toEquiv, hgg⟩ P.1).rep (projPerm ⟨Lg.toEquiv, hgg⟩ P.1).rep = 0
    rw [← Projectivization.mk_rep P.1, projPerm_mk _ _ _ hg_ne, hH_rep_iff _ hg_ne]
    change H (Lg P.1.rep) (Lg P.1.rep) = 0; rw [hLg, P.2]
  let restrictP (π : Perm (ℙ K A)) (hpres : ∀ P : S_pts, H (π P.1).rep (π P.1).rep = 0)
      (hpres_inv : ∀ P : S_pts, H (π.symm P.1).rep (π.symm P.1).rep = 0) : Perm S_pts :=
    { toFun := fun P => ⟨π P.1, hpres P⟩
      invFun := fun P => ⟨π.symm P.1, hpres_inv P⟩
      left_inv := fun P => Subtype.ext (π.symm_apply_apply P.1)
      right_inv := fun P => Subtype.ext (π.apply_symm_apply P.1) }
  let rHom : PSU K A H →* Perm S_pts :=
    { toFun := fun π => restrictP π.1 (hPSU_pres π.1 π.2) (hPSU_pres π.1⁻¹ ((PSU K A H).inv_mem π.2))
      map_one' := Equiv.ext fun P => Subtype.ext rfl
      map_mul' := fun π₁ π₂ => Equiv.ext fun P => Subtype.ext rfl }
  let H_S := rHom.range
  let mkS (g : Perm A) (hg : g ∈ SUV K A H) : H_S :=
    ⟨rHom ⟨projHom K A ⟨g, GLV_le_GammaL K A (SLV_le_GLV K A hg.2)⟩, by
      rw [PSU, projImage_eq_map (SUV K A H) (fun _ h => GLV_le_GammaL K A (SLV_le_GLV K A h.2))]
      exact ⟨⟨g, GLV_le_GammaL K A (SLV_le_GLV K A hg.2)⟩, hg, rfl⟩⟩, ⟨_, rfl⟩⟩
  have hmkS_val : ∀ (g : Perm A) (hg : g ∈ SUV K A H) (P : S_pts) (y : A) (hy : y ≠ 0) (c : K),
      c ≠ 0 → g P.1.rep = c • y → ((mkS g hg • P : S_pts) : ℙ K A) = Projectivization.mk K y hy := fun g hg P y hy c hc hge => by
    change projPerm ⟨g, GLV_le_GammaL K A (SLV_le_GLV K A hg.2)⟩ P.1 = _
    rw [← Projectivization.mk_rep P.1, projPerm_mk _ _ _ (by rw [hge]; exact smul_ne_zero hc hy)]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hge.symm⟩
  -- `Stab_{SU}(u)` acts transitively on `{v ∈ S_iso | H u v ≠ 0}` (up to scalar) via unitary Eichler maps!
  have hstab_ne : ∀ (a b y : S_pts), H a.1.rep b.1.rep ≠ 0 → H a.1.rep y.1.rep ≠ 0 →
      ∃ g ∈ SUV K A H, g a.1.rep = a.1.rep ∧ ∃ c : K, c ≠ 0 ∧ g b.1.rep = c • y.1.rep := by
    intro a b y hab hay
    let u := a.1.rep
    have hab' : H u b.1.rep ≠ 0 := hab
    have hay' : H u y.1.rep ≠ 0 := hay
    have huu : H u u = 0 := a.2
    let v' : A := (H u b.1.rep)⁻¹ • b.1.rep
    let w' : A := (H u y.1.rep)⁻¹ • y.1.rep
    have huv' : H u v' = 1 := by simp [v', hH.smul_right, inv_mul_cancel₀ hab']
    have huw' : H u w' = 1 := by simp [w', hH.smul_right, inv_mul_cancel₀ hay']
    have hv'u : H v' u = 1 := by rw [hH.herm_symm, huv', map_one]
    have hv'v' : H v' v' = 0 := by simp [v', hH.smul_left, hH.smul_right, b.2]
    have hw'w' : H w' w' = 0 := by simp [w', hH.smul_left, hH.smul_right, y.2]
    let α : K := H v' w'
    let z : A := w' - v' - α • u
    have huz : H u z = 0 := by simp only [z, sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right, huw', huv', huu]; ring
    have hv'z : H v' z = 0 := by simp only [z, α, sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right, hv'v', hv'u]; ring
    have hzv' : H z v' = 0 := by rw [hH.herm_symm, hv'z, map_zero]
    have hzu : H z u = 0 := by rw [hH.herm_symm, huz, map_zero]
    have hα_eq : α + σ₀ α + H z z = 0 := by
      have hw_dec : w' = v' + z + α • u := by dsimp only [z]; abel
      have h0 := hw'w'; conv_lhs at h0 => rw [hw_dec]
      simp only [hH.add_left, hH.add_right, hH.smul_left, hH.smul_right, hv'v', hv'z, hzv', huz, hzu, huu, hv'u, huv',
        mul_zero, zero_mul, add_zero, zero_add, mul_one] at h0
      linear_combination h0
    obtain ⟨g, hgSU, hge⟩ := hEich_SU u z α a.1.rep_nonzero a.2 huz hα_eq
    refine ⟨g, hgSU, ?_, H u b.1.rep * (H u y.1.rep)⁻¹, mul_ne_zero hab (inv_ne_zero hay), ?_⟩
    · rw [hge, huu, hzu]; simp
    · have hgv' : g v' = w' := by
        rw [hge, huv', hzv', one_smul, mul_one, sub_zero]; dsimp only [z]; abel
      obtain ⟨L, _, hL⟩ := hgSU.2
      have h1 : g b.1.rep = H u b.1.rep • g v' := by
        have hb_eq : b.1.rep = H u b.1.rep • v' := by dsimp only [v']; rw [smul_smul, mul_inv_cancel₀ hab', one_smul]
        have hLg : ∀ x, L x = g x := fun x => congrArg (fun p : Perm A => p x) hL
        conv_lhs => rw [← hLg b.1.rep, hb_eq, L.map_smul, hLg]
      rw [h1, hgv']; dsimp only [w']; rw [← smul_smul]
  -- Transitivity of `H_S` on `S_pts`:
  have htrans_S : ∀ x y : S_pts, ∃ h : H_S, h • x = y := by
    intro x y
    by_cases hxy : x = y; · exact ⟨1, by rw [hxy, one_smul]⟩
    -- Use `c2_goodSetA_su`? Even shorter: directly via `hstab_ne`!
    -- Wait: we only need ANY `a ∈ S_pts` with `H a x ≠ 0` and `H a y ≠ 0`!
    obtain ⟨f1, hf1⟩ : ∃ f1, H x.1.rep f1 ≠ 0 := by by_contra h; push Not at h; exact x.1.rep_nonzero (hH.nondeg _ h)
    obtain ⟨f2, hf2⟩ : ∃ f2, H y.1.rep f2 ≠ 0 := by by_contra h; push Not at h; exact y.1.rep_nonzero (hH.nondeg _ h)
    obtain ⟨w0, hwx, hwy⟩ : ∃ w0, H x.1.rep w0 ≠ 0 ∧ H y.1.rep w0 ≠ 0 := by
      by_cases h1 : H y.1.rep f1 ≠ 0; · exact ⟨f1, hf1, h1⟩
      by_cases h2 : H x.1.rep f2 ≠ 0; · exact ⟨f2, h2, hf2⟩
      push Not at h1 h2; exact ⟨f1 + f2, by rw [hH.add_right, h2, add_zero]; exact hf1, by rw [hH.add_right, h1, zero_add]; exact hf2⟩
    obtain ⟨e, f, he, hf', hee, hff, hef⟩ := c2_herm_hyp_in_perp hdQ hf σ₀ hσ_inv hσ_ne H hH {x.1.rep, y.1.rep, w0} (by
      have hcard : ({x.1.rep, y.1.rep, w0} : Finset A).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      omega)
    obtain ⟨t, ht⟩ := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 (-H w0 w0) (by rw [map_neg, ← hH.herm_symm])
    let a0 : A := w0 + e + t • f
    have hxa0 : H x.1.rep a0 ≠ 0 := by
      simp only [a0, hH.add_right, hH.smul_right, he x.1.rep (by simp), hf' x.1.rep (by simp), mul_zero, add_zero]; exact hwx
    have hya0 : H y.1.rep a0 ≠ 0 := by
      simp only [a0, hH.add_right, hH.smul_right, he y.1.rep (by simp), hf' y.1.rep (by simp), mul_zero, add_zero]; exact hwy
    have ha0_nz : a0 ≠ 0 := fun h0 => hxa0 (by rw [h0, hH.zero_right])
    have ha0_iso : H a0 a0 = 0 := by
      simp only [a0, hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
        he w0 (by simp), hf' w0 (by simp), hH.herm_symm e w0, hH.herm_symm f w0,
        hee, hff, hef, hH.herm_symm f e, map_one, map_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one]
      linear_combination ht
    let pa : S_pts := ⟨Projectivization.mk K a0 ha0_nz, (hH_rep_iff a0 ha0_nz).2 ha0_iso⟩
    obtain ⟨ca, hca⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep pa.1)
    have hax : H pa.1.rep x.1.rep ≠ 0 := by
      rw [← hca, Units.smul_def, hH.smul_left, hH.herm_symm]; exact mul_ne_zero ((map_ne_zero σ₀).2 ca.ne_zero) ((map_ne_zero σ₀).2 hxa0)
    have hay : H pa.1.rep y.1.rep ≠ 0 := by
      rw [← hca, Units.smul_def, hH.smul_left, hH.herm_symm]; exact mul_ne_zero ((map_ne_zero σ₀).2 ca.ne_zero) ((map_ne_zero σ₀).2 hya0)
    obtain ⟨g, hg, _, c, hc, hgx⟩ := hstab_ne pa x y hax hay
    exact ⟨mkS g hg, Subtype.ext ((hmkS_val g hg x y.1.rep y.1.rep_nonzero c hc hgx).trans (Projectivization.mk_rep y.1))⟩
  haveI : MulAction.IsPretransitive H_S S_pts := ⟨htrans_S⟩
  refine ⟨H_S, fun π hπ => ⟨rHom ⟨π, hπ⟩, ⟨⟨π, hπ⟩, rfl⟩, fun _ => rfl⟩,
    by rintro _ ⟨⟨π, hπ⟩, rfl⟩; exact ⟨π, hπ, fun _ => rfl⟩, ⟨fun {S} hS => ?_⟩⟩
  by_cases hsub : (S : Set S_pts).Subsingleton
  · exact Or.inl hsub
  · refine Or.inr ?_
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Set.not_subsingleton_iff.1 hsub
    have hcase_ne : ∀ a b : S_pts, a ∈ S → b ∈ S → H a.1.rep b.1.rep ≠ 0 → S = Set.univ := fun a b ha hb hab => by
      have hall_np : ∀ y : S_pts, H a.1.rep y.1.rep ≠ 0 → y ∈ S := fun y hay => by
        obtain ⟨g, hg, hga, c, hc, hgb⟩ := hstab_ne a b y hab hay
        have hgaP : mkS g hg • a = a := Subtype.ext ((hmkS_val g hg a a.1.rep a.1.rep_nonzero 1 one_ne_zero (by simpa using hga)).trans (Projectivization.mk_rep a.1))
        have hgbP : mkS g hg • b = y := Subtype.ext ((hmkS_val g hg b y.1.rep y.1.rep_nonzero c hc hgb).trans (Projectivization.mk_rep y.1))
        have hsm : mkS g hg • S = S := (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS (mkS g hg)).resolve_right (Set.not_disjoint_iff.2 ⟨a, ⟨a, ha, hgaP⟩, ha⟩)
        rw [← hsm]; exact ⟨b, hb, hgbP⟩
      refine Set.eq_univ_iff_forall.2 fun y => ?_
      by_cases hya : y = a; · exact hya ▸ ha
      by_cases hay : H a.1.rep y.1.rep ≠ 0; · exact hall_np y hay
      -- Pick isotropic `pf` with `H a pf ≠ 0` and `H y pf ≠ 0` (same 5-line construction!)
      obtain ⟨f1, hf1⟩ : ∃ f1, H a.1.rep f1 ≠ 0 := by by_contra h; push Not at h; exact a.1.rep_nonzero (hH.nondeg _ h)
      obtain ⟨f2, hf2⟩ : ∃ f2, H y.1.rep f2 ≠ 0 := by by_contra h; push Not at h; exact y.1.rep_nonzero (hH.nondeg _ h)
      obtain ⟨w0, hwa, hwy⟩ : ∃ w0, H a.1.rep w0 ≠ 0 ∧ H y.1.rep w0 ≠ 0 := by
        by_cases h1 : H y.1.rep f1 ≠ 0; · exact ⟨f1, hf1, h1⟩
        by_cases h2 : H a.1.rep f2 ≠ 0; · exact ⟨f2, h2, hf2⟩
        push Not at h1 h2; exact ⟨f1 + f2, by rw [hH.add_right, h2, add_zero]; exact hf1, by rw [hH.add_right, h1, zero_add]; exact hf2⟩
      obtain ⟨e, f, he, hf', hee, hff, hef⟩ := c2_herm_hyp_in_perp hdQ hf σ₀ hσ_inv hσ_ne H hH {a.1.rep, y.1.rep, w0} (by
        have hcard : ({a.1.rep, y.1.rep, w0} : Finset A).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
        omega)
      obtain ⟨t, ht⟩ := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 (-H w0 w0) (by rw [map_neg, ← hH.herm_symm])
      let f0 : A := w0 + e + t • f
      have haf0 : H a.1.rep f0 ≠ 0 := by simp only [f0, hH.add_right, hH.smul_right, he a.1.rep (by simp), hf' a.1.rep (by simp), mul_zero, add_zero]; exact hwa
      have hyf0 : H y.1.rep f0 ≠ 0 := by simp only [f0, hH.add_right, hH.smul_right, he y.1.rep (by simp), hf' y.1.rep (by simp), mul_zero, add_zero]; exact hwy
      have hf0_nz : f0 ≠ 0 := fun h0 => haf0 (by rw [h0, hH.zero_right])
      have hf0_iso : H f0 f0 = 0 := by
        simp only [f0, hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
          he w0 (by simp), hf' w0 (by simp), hH.herm_symm e w0, hH.herm_symm f w0,
          hee, hff, hef, hH.herm_symm f e, map_one, map_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one]
        linear_combination ht
      let pf : S_pts := ⟨Projectivization.mk K f0 hf0_nz, (hH_rep_iff f0 hf0_nz).2 hf0_iso⟩
      obtain ⟨cf, hcf⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep pf.1)
      have hapf : H a.1.rep pf.1.rep ≠ 0 := by rw [← hcf, Units.smul_def, hH.smul_right]; exact mul_ne_zero cf.ne_zero haf0
      have hpf_S : pf ∈ S := hall_np pf hapf
      have hpfa : H pf.1.rep a.1.rep ≠ 0 := by rw [hH.herm_symm]; exact (map_ne_zero σ₀).2 hapf
      have hpfy : H pf.1.rep y.1.rep ≠ 0 := by
        rw [← hcf, Units.smul_def, hH.smul_left, hH.herm_symm]; exact mul_ne_zero ((map_ne_zero σ₀).2 cf.ne_zero) ((map_ne_zero σ₀).2 hyf0)
      obtain ⟨g, hg, hgpf, c, hc, hga⟩ := hstab_ne pf a y hpfa hpfy
      have hgpfP : mkS g hg • pf = pf := Subtype.ext ((hmkS_val g hg pf pf.1.rep pf.1.rep_nonzero 1 one_ne_zero (by simpa using hgpf)).trans (Projectivization.mk_rep pf.1))
      have hgaP : mkS g hg • a = y := Subtype.ext ((hmkS_val g hg a y.1.rep y.1.rep_nonzero c hc hga).trans (Projectivization.mk_rep y.1))
      have hsm : mkS g hg • S = S := (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS (mkS g hg)).resolve_right (Set.not_disjoint_iff.2 ⟨pf, ⟨pf, hpf_S, hgpfP⟩, hpf_S⟩)
      rw [← hsm]; exact ⟨a, ha, hgaP⟩
    by_cases h12 : H x₁.1.rep x₂.1.rep ≠ 0
    · exact hcase_ne x₁ x₂ hx₁ hx₂ h12
    · push Not at h12
      -- Pick isotropic `z` with `H x₁ z = 0` and `H x₂ z ≠ 0`, and `γ ≠ 0` with `γ + σ₀ γ = 0`; unitary transvection `E_{z, 0, γ}` fixes `x₁` and sends `x₂` to `x₂ + (γ H z x₂) • z`!
      obtain ⟨y0, hy1, hy2⟩ : ∃ y0 : A, H x₁.1.rep y0 = 0 ∧ H x₂.1.rep y0 ≠ 0 := by
        by_contra hall; push Not at hall
        obtain ⟨f0, hf0⟩ : ∃ f0, H x₁.1.rep f0 ≠ 0 := by by_contra h; push Not at h; exact x₁.1.rep_nonzero (hH.nondeg _ h)
        let c := σ₀ (H x₂.1.rep f0 * (H x₁.1.rep f0)⁻¹)
        have hEq : x₂.1.rep = c • x₁.1.rep := sub_eq_zero.1 (hH.nondeg (x₂.1.rep - c • x₁.1.rep) fun w => by
          rw [sub_eq_add_neg, hH.add_left, hH.neg_left, hH.smul_left, hσ_sq, ← sub_eq_add_neg, sub_eq_zero]
          have h0 := hall (w - (H x₁.1.rep w * (H x₁.1.rep f0)⁻¹) • f0) (by
            rw [sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right]; field_simp [hf0]; ring)
          rw [sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right, ← sub_eq_add_neg, sub_eq_zero] at h0; rw [h0]; ring)
        exact hne (Subtype.ext (by rw [← Projectivization.mk_rep x₁.1, ← Projectivization.mk_rep x₂.1]; symm; exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hEq.symm⟩))
      obtain ⟨e, f, he, hf', hee, hff, hef⟩ := c2_herm_hyp_in_perp hdQ hf σ₀ hσ_inv hσ_ne H hH {x₁.1.rep, x₂.1.rep, y0} (by
        have hcard : ({x₁.1.rep, x₂.1.rep, y0} : Finset A).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
        omega)
      obtain ⟨t, ht⟩ := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 (-H y0 y0) (by rw [map_neg, ← hH.herm_symm])
      let z : A := y0 + e + t • f
      have hz1 : H x₁.1.rep z = 0 := by simp only [z, hH.add_right, hH.smul_right, hy1, he x₁.1.rep (by simp), hf' x₁.1.rep (by simp), mul_zero, add_zero]
      have hz2 : H x₂.1.rep z ≠ 0 := by simp only [z, hH.add_right, hH.smul_right, he x₂.1.rep (by simp), hf' x₂.1.rep (by simp), mul_zero, add_zero]; exact hy2
      have hz_nz : z ≠ 0 := fun h0 => hz2 (by rw [h0, hH.zero_right])
      have hz_iso : H z z = 0 := by
        simp only [z, hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
          he y0 (by simp), hf' y0 (by simp), hH.herm_symm e y0, hH.herm_symm f y0,
          hee, hff, hef, hH.herm_symm f e, map_one, map_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one]
        linear_combination ht
      obtain ⟨γ, hγ_nz, hγ_tr⟩ : ∃ γ : K, γ ≠ 0 ∧ γ + σ₀ γ = 0 := by
        by_cases hp2 : (2 : K) = 0
        · refine ⟨1, one_ne_zero, ?_⟩; rw [map_one, one_add_one_eq_two]; exact hp2
        · obtain ⟨a, ha⟩ : ∃ a : K, σ₀ a ≠ a := by by_contra h; push Not at h; exact hσ_ne (RingEquiv.ext h)
          refine ⟨a - σ₀ a, sub_ne_zero.2 (Ne.symm ha), ?_⟩; rw [map_sub, hσ_sq]; ring
      obtain ⟨g, hgSU, hge⟩ := hEich_SU z 0 γ hz_nz hz_iso (hH.zero_right z) (by rw [hH.zero_right, add_zero]; exact hγ_tr)
      have hgx1 : g x₁.1.rep = x₁.1.rep := by
        rw [hge, hH.herm_symm z x₁.1.rep, hz1, map_zero, hH.zero_left]; simp
      have hgx1P : mkS g hgSU • x₁ = x₁ := Subtype.ext ((hmkS_val g hgSU x₁ x₁.1.rep x₁.1.rep_nonzero 1 one_ne_zero (by simpa using hgx1)).trans (Projectivization.mk_rep x₁.1))
      have hsm : mkS g hgSU • S = S := (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS (mkS g hgSU)).resolve_right (Set.not_disjoint_iff.2 ⟨x₁, ⟨x₁, hx₁, hgx1P⟩, hx₁⟩)
      have hgx2_S : mkS g hgSU • x₂ ∈ S := by rw [← hsm]; exact ⟨x₂, hx₂, rfl⟩
      have hgx2_nz : g x₂.1.rep ≠ 0 := by
        obtain ⟨L, _, hL⟩ := hgSU.2
        have hLg : L x₂.1.rep = g x₂.1.rep := congrArg (fun p : Perm A => p x₂.1.rep) hL
        exact fun h0 => x₂.1.rep_nonzero (L.injective (hLg.trans (h0.trans (map_zero L).symm)))
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1
        ((Projectivization.mk_rep (mkS g hgSU • x₂).1).trans (hmkS_val g hgSU x₂ (g x₂.1.rep) hgx2_nz 1 one_ne_zero (by simp)))
      have hH_nz : H x₂.1.rep (mkS g hgSU • x₂).1.rep ≠ 0 := by
        rw [← hc, Units.smul_def, hH.smul_right, hge, hH.zero_left, smul_zero, add_zero, sub_zero, hH.add_right, x₂.2, zero_add, hH.smul_right]
        exact mul_ne_zero c.ne_zero (mul_ne_zero (mul_ne_zero hγ_nz (by rw [hH.herm_symm]; exact (map_ne_zero σ₀).2 hz2)) hz2)
      exact hcase_ne x₂ (mkS g hgSU • x₂) hx₂ hgx2_S hH_nz

/-- `Ω(A, Q)` acts preprimitively on `S_sing := {P : ℙ K_Q A // Q P.rep = 0}` (`26 ≤ a₀`, ALL
primes including `p = 2`). -/
lemma c2_prim_orth {p dQ a₀ : ℕ} [hp : Fact p.Prime] (ha0 : 26 ≤ a₀)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    let K := GaloisField p dQ; let A := Fin a₀ → K
    let S_pts := {P : ℙ K A // Q P.rep = 0}
    ∃ H_S : Subgroup (Perm S_pts),
      (∀ π ∈ POmega K A Q, ∃ πs ∈ H_S, ∀ P : S_pts, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ POmega K A Q, ∀ P : S_pts, (πs P).1 = π P.1) ∧
      IsPreprimitive H_S S_pts := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K; let B := QuadraticMap.polarBilin Q
  haveI : Nonempty (Fin a₀) := ⟨⟨0, by omega⟩⟩
  let S_pts := {P : ℙ K A // Q P.rep = 0}
  have hBsym : ∀ x y : A, B x y = B y x := fun x y => by
    simp [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  have hQ_add : ∀ x y : A, Q (x + y) = Q x + Q y + B x y := fun x y => by
    change Q (x + y) = Q x + Q y + QuadraticMap.polar Q x y; unfold QuadraticMap.polar; ring
  have hB_self : ∀ x : A, B x x = 2 * Q x := fun x => by
    change QuadraticMap.polar Q x x = 2 * Q x
    rw [QuadraticMap.polar, show x + x = (2 : K) • x by module, QuadraticMap.map_smul, smul_eq_mul]; ring
  have hQ_rep_iff : ∀ (u : A) (hu : u ≠ 0), Q (Projectivization.mk K u hu).rep = 0 ↔ Q u = 0 := fun u hu => by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K u hu))
    rw [← hc, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul]
    exact mul_eq_zero.trans ⟨fun h => h.resolve_left (mul_ne_zero c.ne_zero c.ne_zero), Or.inr⟩
  -- Orthogonal Eichler map `E_{u, z}(x) = x + B(u, x) • z - (B(z, x) + Q(z) * B(u, x)) • u`
  let eichFun (u z : A) : A →ₗ[K] A :=
    { toFun := fun x => x + B u x • z + (-(B z x) - Q z * B u x) • u
      map_add' := fun x y => funext fun i => by simp only [A, Pi.add_apply, Pi.smul_apply, map_add, smul_eq_mul]; ring
      map_smul' := fun r x => funext fun i => by simp only [A, Pi.add_apply, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  have heich_SO : ∀ (u z : A), u ≠ 0 → Q u = 0 → B u z = 0 →
      ∃ g ∈ SOV K A Q, ∀ x : A, g x = eichFun u z x := fun u z hu huQ huz => by
    have hBuu : B u u = 0 := by rw [hB_self, huQ, mul_zero]
    have hBzu : B z u = 0 := by rw [hBsym, huz]
    have hdet : LinearMap.det (eichFun u z) = 1 :=
      c2_det_eichler_eq_one (by omega) u z hu (B u)
        { toFun := fun x => -(B z x) - Q z * B u x
          map_add' := fun x y => by simp only [map_add]; ring
          map_smul' := fun r x => by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
        hBuu huz (by change -(B z u) - Q z * B u u = 0; simp [hBuu, hBzu])
    have hQpres : ∀ x : A, Q (eichFun u z x) = Q x := fun x => by
      change Q (x + B u x • z + (-(B z x) - Q z * B u x) • u) = Q x
      rw [hQ_add, hQ_add, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, huQ, mul_zero, add_zero]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hBzu, huz, hBuu]
      rw [hBsym x z, hBsym x u]; ring
    have hinj : Function.Injective (eichFun u z) := fun x₁ x₂ h => sub_eq_zero.1 (hQnd.1 (x₁ - x₂) fun y => by
      have h0 : eichFun u z (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
      have hBpres : B (eichFun u z (x₁ - x₂)) (eichFun u z y) = B (x₁ - x₂) y := by
        change QuadraticMap.polar Q _ _ = QuadraticMap.polar Q _ _
        simp only [QuadraticMap.polar, ← map_add, hQpres]
      rw [h0, map_zero, LinearMap.zero_apply] at hBpres; exact hBpres.symm)
    let Le : A ≃ₗ[K] A := LinearEquiv.ofBijective (eichFun u z) ((Finite.injective_iff_bijective (f := eichFun u z)).1 hinj)
    have hLe_det : LinearEquiv.det Le = 1 := Units.ext (by change (LinearEquiv.det Le : K) = 1; rw [LinearEquiv.coe_det]; exact hdet)
    refine ⟨Le.toEquiv, ⟨⟨Le, rfl, hQpres⟩, ⟨Le, hLe_det, rfl⟩⟩, fun _ => rfl⟩
  have heich_comp : ∀ (u z₁ z₂ : A), Q u = 0 → B u z₁ = 0 → B u z₂ = 0 →
      ∀ x : A, eichFun u z₁ (eichFun u z₂ x) = eichFun u (z₁ + z₂) x := fun u z₁ z₂ huQ hu1 hu2 x => by
    have hBuu : B u u = 0 := by rw [hB_self, huQ, mul_zero]
    have hB1u : B z₁ u = 0 := by rw [hBsym, hu1]
    have hB2u : B z₂ u = 0 := by rw [hBsym, hu2]
    change (x + B u x • z₂ + (-(B z₂ x) - Q z₂ * B u x) • u) +
      B u (x + B u x • z₂ + (-(B z₂ x) - Q z₂ * B u x) • u) • z₁ +
      (-(B z₁ (x + B u x • z₂ + (-(B z₂ x) - Q z₂ * B u x) • u)) -
        Q z₁ * B u (x + B u x • z₂ + (-(B z₂ x) - Q z₂ * B u x) • u)) • u =
      x + B u x • (z₁ + z₂) + (-(B (z₁ + z₂) x) - Q (z₁ + z₂) * B u x) • u
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hBuu, hu1, hu2, hB1u, hB2u,
      hQ_add z₁ z₂, mul_zero, add_zero]
    ext i; simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- Key commutator identity: for singular `z ∈ {u}⊥`, `eichFun u z ∈ Ω(A, Q)`!
  have heich_sing_Om : ∀ (u z : A), u ≠ 0 → Q u = 0 → B u z = 0 → Q z = 0 →
      ∃ g ∈ OmegaV K A Q, ∀ x : A, g x = eichFun u z x := fun u z hu huQ huz hzQ => by
    obtain ⟨e, f, he, hf, heQ, hfQ, hef⟩ := c2_quad_hyp_in_perp Q hQnd {u, z} (by
      have hcard : ({u, z} : Finset A).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      omega)
    have he_nz : e ≠ 0 := fun h0 => one_ne_zero (hef.symm.trans (by rw [h0, map_zero, LinearMap.zero_apply]))
    have hue : B u e = 0 := he u (by simp); have huf : B u f = 0 := hf u (by simp)
    have hze : B z e = 0 := he z (by simp); have hzf : B z f = 0 := hf z (by simp)
    have hez : B e z = 0 := by rw [hBsym, hze]
    have hfz : B f z = 0 := by rw [hBsym, hzf]
    have hfe : B f e = 1 := by rw [hBsym, hef]
    have heu : B e u = 0 := by rw [hBsym, hue]
    have hfu : B f u = 0 := by rw [hBsym, huf]
    have hBuu : B u u = 0 := by rw [hB_self, huQ, mul_zero]
    have hBee : B e e = 0 := by rw [hB_self, heQ, mul_zero]
    have hBff : B f f = 0 := by rw [hB_self, hfQ, mul_zero]
    have hBzz : B z z = 0 := by rw [hB_self, hzQ, mul_zero]
    obtain ⟨g1, hg1, hg1e⟩ := heich_SO e z he_nz heQ hez
    obtain ⟨g2, hg2, hg2e⟩ := heich_SO u f hu huQ huf
    have hg1_inv : ∀ x, g1⁻¹ x = eichFun e (-z) x := fun x => g1.injective (by
      rw [Perm.inv_def, g1.apply_symm_apply, hg1e, heich_comp e z (-z) heQ hez (by rw [map_neg, hez, neg_zero]), add_neg_cancel]
      symm; change x + B e x • 0 + (-(B 0 x) - Q 0 * B e x) • e = x; simp)
    have hg2_inv : ∀ x, g2⁻¹ x = eichFun u (-f) x := fun x => g2.injective (by
      rw [Perm.inv_def, g2.apply_symm_apply, hg2e, heich_comp u f (-f) huQ huf (by rw [map_neg, huf, neg_zero]), add_neg_cancel]
      symm; change x + B u x • 0 + (-(B 0 x) - Q 0 * B u x) • u = x; simp)
    refine ⟨⁅g1, g2⁆, Subgroup.commutator_mem_commutator hg1 hg2, fun x => ?_⟩
    change g1 (g2 (g1⁻¹ (g2⁻¹ x))) = eichFun u z x
    rw [hg1e, hg2e, hg1_inv, hg2_inv]
    have hy1 : eichFun u (-f) x = x - B u x • f + B f x • u := by
      change x + B u x • (-f) + (-(B (-f) x) - Q (-f) * B u x) • u = _
      rw [map_neg, LinearMap.neg_apply, neg_neg, Q.map_neg, hfQ, zero_mul, sub_zero]
      ext i; simp only [A, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hy2 : eichFun e (-z) (eichFun u (-f) x) = x - B u x • f + B f x • u - (B e x - B u x) • z + B z x • e := by
      rw [hy1]
      have hef' : B e f = 1 := hef
      have hBe : B e (x - B u x • f + B f x • u) = B e x - B u x := by
        simp only [map_add, map_sub, map_smul, smul_eq_mul, hef', heu]; ring
      have hBz : B z (x - B u x • f + B f x • u) = B z x := by
        simp only [map_add, map_sub, map_smul, smul_eq_mul, hzf, hBsym z u, huz]; ring
      change (x - B u x • f + B f x • u) + B e _ • (-z) + (-(B (-z) _) - Q (-z) * B e _) • e = _
      rw [hBe, map_neg, LinearMap.neg_apply, neg_neg, hBz, Q.map_neg, hzQ, zero_mul, sub_zero]
      ext i; simp only [A, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hy3 : eichFun u f (eichFun e (-z) (eichFun u (-f) x)) = x + (B u x - B e x) • z + B z x • e - B z x • u := by
      rw [hy2]
      have hBu : B u (x - B u x • f + B f x • u - (B e x - B u x) • z + B z x • e) = B u x := by
        simp only [map_add, map_sub, map_smul, smul_eq_mul, huf, hBuu, huz, hue]; ring
      have hBf : B f (x - B u x • f + B f x • u - (B e x - B u x) • z + B z x • e) = B f x + B z x := by
        simp only [map_add, map_sub, map_smul, smul_eq_mul, hBff, hfu, hfz, hfe]; ring
      change _ + B u _ • f + (-(B f _) - Q f * B u _) • u = _
      rw [hBu, hBf, hfQ, zero_mul, sub_zero]
      ext i; simp only [A, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hy3]
    have hBe3 : B e (x + (B u x - B e x) • z + B z x • e - B z x • u) = B e x := by
      simp only [map_add, map_sub, map_smul, smul_eq_mul, hez, hBee, heu]; ring
    have hBz3 : B z (x + (B u x - B e x) • z + B z x • e - B z x • u) = B z x := by
      simp only [map_add, map_sub, map_smul, smul_eq_mul, hBzz, hze, hBsym z u, huz]; ring
    change _ + B e _ • z + (-(B z _) - Q z * B e _) • e = x + B u x • z + (-(B z x) - Q z * B u x) • u
    rw [hBe3, hBz3, hzQ, zero_mul, sub_zero]
    ext i; simp only [A, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- Every `eichFun u w` (`w ∈ {u}⊥`, arbitrary `Q w`) lies in `OmegaV` by splitting `w` into 3 singular vectors!
  have heich_Om : ∀ (u w : A), u ≠ 0 → Q u = 0 → B u w = 0 →
      ∃ g ∈ OmegaV K A Q, ∀ x : A, g x = eichFun u w x := fun u w hu huQ huw => by
    obtain ⟨e, f, he, hf, heQ, hfQ, hef⟩ := c2_quad_hyp_in_perp Q hQnd {u, w} (by
      have hcard : ({u, w} : Finset A).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      omega)
    let z₁ : A := w + e - Q w • f
    let z₂ : A := -e
    let z₃ : A := Q w • f
    have hz1_u : B u z₁ = 0 := by simp [B, z₁, map_sub, map_add, map_smul, smul_eq_mul, huw, he u (by simp), hf u (by simp)]
    have hz2_u : B u z₂ = 0 := by simp [B, z₂, map_neg, he u (by simp)]
    have hz3_u : B u z₃ = 0 := by simp [B, z₃, map_smul, smul_eq_mul, hf u (by simp)]
    have hz1Q : Q z₁ = 0 := by
      rw [show z₁ = w + (e + (-(Q w)) • f) from funext fun i => by simp only [z₁, A, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
        hQ_add, hQ_add, QuadraticMap.map_smul, smul_eq_mul, heQ, hfQ, mul_zero, zero_add, zero_add]
      have hwe : B w e = 0 := he w (by simp)
      have hwf : B w f = 0 := hf w (by simp)
      have hef' : B e f = 1 := hef
      simp only [map_add, map_smul, smul_eq_mul, hwe, hwf, hef']; ring
    have hz2Q : Q z₂ = 0 := by simp [z₂, heQ]
    have hz3Q : Q z₃ = 0 := by simp [z₃, QuadraticMap.map_smul, hfQ]
    obtain ⟨g1, hg1, hg1e⟩ := heich_sing_Om u z₁ hu huQ hz1_u hz1Q
    obtain ⟨g2, hg2, hg2e⟩ := heich_sing_Om u z₂ hu huQ hz2_u hz2Q
    obtain ⟨g3, hg3, hg3e⟩ := heich_sing_Om u z₃ hu huQ hz3_u hz3Q
    refine ⟨g1 * g2 * g3, (OmegaV K A Q).mul_mem ((OmegaV K A Q).mul_mem hg1 hg2) hg3, fun x => ?_⟩
    change g1 (g2 (g3 x)) = eichFun u w x
    rw [hg1e, hg2e, hg3e, heich_comp u z₂ z₃ huQ hz2_u hz3_u, heich_comp u z₁ (z₂ + z₃) huQ hz1_u (by rw [map_add, hz2_u, hz3_u, add_zero])]
    rw [show z₁ + (z₂ + z₃) = w from funext fun i => by simp only [z₁, z₂, z₃, A, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring]
  -- Build `H_S : Subgroup (Perm S_pts)` as restriction of `POmega K A Q` to `S_pts`:
  have hOm_le_SO : OmegaV K A Q ≤ SOV K A Q := by
    rw [OmegaV, Subgroup.commutator_le]; intro a ha b hb
    exact (SOV K A Q).mul_mem ((SOV K A Q).mul_mem ((SOV K A Q).mul_mem ha hb) ((SOV K A Q).inv_mem ha)) ((SOV K A Q).inv_mem hb)
  have hPOm_pres : ∀ π ∈ POmega K A Q, ∀ P : S_pts, Q (π P.1).rep = 0 := fun π hπ P => by
    rw [POmega, projImage_eq_map (OmegaV K A Q) (fun _ h => GLV_le_GammaL K A (SLV_le_GLV K A (hOm_le_SO h).2))] at hπ
    rcases hπ with ⟨⟨g, hgg⟩, hgOm, rfl⟩
    obtain ⟨Lg, rfl, hLg⟩ := (hOm_le_SO hgOm).1
    have hg_ne : Lg.toEquiv P.1.rep ≠ 0 := fun h0 => P.1.rep_nonzero (Lg.injective (h0.trans (map_zero Lg).symm))
    change Q (projPerm ⟨Lg.toEquiv, hgg⟩ P.1).rep = 0
    rw [← Projectivization.mk_rep P.1, projPerm_mk _ _ _ hg_ne, hQ_rep_iff _ hg_ne]
    change Q (Lg P.1.rep) = 0; rw [hLg, P.2]
  let restrictP (π : Perm (ℙ K A)) (hpres : ∀ P : S_pts, Q (π P.1).rep = 0)
      (hpres_inv : ∀ P : S_pts, Q (π.symm P.1).rep = 0) : Perm S_pts :=
    { toFun := fun P => ⟨π P.1, hpres P⟩
      invFun := fun P => ⟨π.symm P.1, hpres_inv P⟩
      left_inv := fun P => Subtype.ext (π.symm_apply_apply P.1)
      right_inv := fun P => Subtype.ext (π.apply_symm_apply P.1) }
  let rHom : POmega K A Q →* Perm S_pts :=
    { toFun := fun π => restrictP π.1 (hPOm_pres π.1 π.2) (hPOm_pres π.1⁻¹ ((POmega K A Q).inv_mem π.2))
      map_one' := Equiv.ext fun P => Subtype.ext rfl
      map_mul' := fun π₁ π₂ => Equiv.ext fun P => Subtype.ext rfl }
  let H_S := rHom.range
  let mkS (g : Perm A) (hg : g ∈ OmegaV K A Q) : H_S :=
    ⟨rHom ⟨projHom K A ⟨g, GLV_le_GammaL K A (SLV_le_GLV K A (hOm_le_SO hg).2)⟩, by
      rw [POmega, projImage_eq_map _ (fun _ h => GLV_le_GammaL K A (SLV_le_GLV K A (hOm_le_SO h).2))]
      exact ⟨⟨g, GLV_le_GammaL K A (SLV_le_GLV K A (hOm_le_SO hg).2)⟩, hg, rfl⟩⟩, ⟨_, rfl⟩⟩
  have hmkS_val : ∀ (g : Perm A) (hg : g ∈ OmegaV K A Q) (P : S_pts) (y : A) (hy : y ≠ 0) (c : K),
      c ≠ 0 → g P.1.rep = c • y → ((mkS g hg • P : S_pts) : ℙ K A) = Projectivization.mk K y hy := fun g hg P y hy c hc hge => by
    change projPerm ⟨g, GLV_le_GammaL K A (SLV_le_GLV K A (hOm_le_SO hg).2)⟩ P.1 = _
    rw [← Projectivization.mk_rep P.1, projPerm_mk _ _ _ (by rw [hge]; exact smul_ne_zero hc hy)]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hge.symm⟩
  -- `Stab_Ω(a)` acts transitively on `{y ∈ S_sing | B a y ≠ 0}` via `eichFun u z ∈ Ω`!
  have hstab_ne : ∀ (a b y : S_pts), B a.1.rep b.1.rep ≠ 0 → B a.1.rep y.1.rep ≠ 0 →
      ∃ g ∈ OmegaV K A Q, g a.1.rep = a.1.rep ∧ ∃ c : K, c ≠ 0 ∧ g b.1.rep = c • y.1.rep := by
    intro a b y hab hay
    let u := a.1.rep
    have hab' : B u b.1.rep ≠ 0 := hab
    have hay' : B u y.1.rep ≠ 0 := hay
    let v' : A := (B u b.1.rep)⁻¹ • b.1.rep
    let w' : A := (B u y.1.rep)⁻¹ • y.1.rep
    have huv' : B u v' = 1 := by simp [v', map_smul, smul_eq_mul, inv_mul_cancel₀ hab']
    have huw' : B u w' = 1 := by simp [w', map_smul, smul_eq_mul, inv_mul_cancel₀ hay']
    have hv'Q : Q v' = 0 := by simp [v', QuadraticMap.map_smul, b.2]
    have hw'Q : Q w' = 0 := by simp [w', QuadraticMap.map_smul, y.2]
    have hBuu : B u u = 0 := by rw [hB_self, a.2, mul_zero]
    let z : A := w' - v' - B v' w' • u
    have huz : B u z = 0 := by simp [z, map_sub, map_smul, huw', huv', hBuu]
    have hv'z : B v' z = 0 := by
      simp [z, map_sub, map_smul, hB_self, hv'Q, hBsym v' u, huv']
    have hQz : Q z = -B v' w' := by
      have hw_eq : w' = v' + (z + B v' w' • u) := by dsimp only [z]; module
      have h0 := hw'Q; conv_lhs at h0 => rw [hw_eq]
      rw [hQ_add, hQ_add, hv'Q, QuadraticMap.map_smul, smul_eq_mul, a.2, mul_zero, zero_add, add_zero] at h0
      simp only [map_add, map_smul, smul_eq_mul, hv'z, hBsym v' u, huv',
        hBsym z u, huz, mul_zero, mul_one, zero_add, add_zero] at h0
      linear_combination h0
    obtain ⟨g, hgOm, hge⟩ := heich_Om u z a.1.rep_nonzero a.2 huz
    refine ⟨g, hgOm, ?_, B u b.1.rep * (B u y.1.rep)⁻¹, mul_ne_zero hab (inv_ne_zero hay), ?_⟩
    · rw [hge]; change u + B u u • z + (-(B z u) - Q z * B u u) • u = u
      rw [hBuu, hBsym z u, huz]; simp
    · have hgv' : g v' = w' := by
        rw [hge]; change v' + B u v' • z + (-(B z v') - Q z * B u v') • u = w'
        rw [huv', hBsym z v', hv'z, hQz]; dsimp only [z]; module
      obtain ⟨L, _, hL⟩ := (hOm_le_SO hgOm).2
      have h1 : g b.1.rep = B u b.1.rep • g v' := by
        have hb_eq : b.1.rep = B u b.1.rep • v' := by dsimp only [v']; rw [smul_smul, mul_inv_cancel₀ hab', one_smul]
        have hLg : ∀ x, L x = g x := fun x => congrArg (fun p : Perm A => p x) hL
        conv_lhs => rw [← hLg b.1.rep, hb_eq, L.map_smul, hLg]
      rw [h1, hgv']; dsimp only [w']; rw [← smul_smul]
  -- Helper: given `x, y ∈ S_pts`, construct `pa ∈ S_pts` with `B x pa ≠ 0 ∧ B y pa ≠ 0`
  have hex_common : ∀ x y : S_pts, ∃ pa : S_pts, B x.1.rep pa.1.rep ≠ 0 ∧ B y.1.rep pa.1.rep ≠ 0 := fun x y => by
    obtain ⟨f1, hf1⟩ : ∃ f1, B x.1.rep f1 ≠ 0 := by by_contra h; push Not at h; exact x.1.rep_nonzero (hQnd.1 _ h)
    obtain ⟨f2, hf2⟩ : ∃ f2, B y.1.rep f2 ≠ 0 := by by_contra h; push Not at h; exact y.1.rep_nonzero (hQnd.1 _ h)
    obtain ⟨w0, hwx, hwy⟩ : ∃ w0, B x.1.rep w0 ≠ 0 ∧ B y.1.rep w0 ≠ 0 := by
      by_cases h1 : B y.1.rep f1 ≠ 0; · exact ⟨f1, hf1, h1⟩
      by_cases h2 : B x.1.rep f2 ≠ 0; · exact ⟨f2, h2, hf2⟩
      push Not at h1 h2; exact ⟨f1 + f2, by simp [map_add, h2, hf1], by simp [map_add, h1, hf2]⟩
    obtain ⟨e, f, he, hf, heQ, hfQ, hef⟩ := c2_quad_hyp_in_perp Q hQnd {x.1.rep, y.1.rep, w0} (by
      have hcard : ({x.1.rep, y.1.rep, w0} : Finset A).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      omega)
    let a0 : A := w0 + e + (-(Q w0)) • f
    have hxa0 : B x.1.rep a0 ≠ 0 := by
      have hxe : B x.1.rep e = 0 := he x.1.rep (by simp); have hxf : B x.1.rep f = 0 := hf x.1.rep (by simp)
      simp [a0, map_add, map_smul, smul_eq_mul, hxe, hxf, hwx]
    have hya0 : B y.1.rep a0 ≠ 0 := by
      have hye : B y.1.rep e = 0 := he y.1.rep (by simp); have hyf : B y.1.rep f = 0 := hf y.1.rep (by simp)
      simp [a0, map_add, map_smul, smul_eq_mul, hye, hyf, hwy]
    have ha0_nz : a0 ≠ 0 := fun h0 => hxa0 (by rw [h0, map_zero])
    have ha0_Q : Q a0 = 0 := by
      rw [show a0 = w0 + (e + (-(Q w0)) • f) from funext fun i => by simp only [a0, A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
        hQ_add, hQ_add, QuadraticMap.map_smul, smul_eq_mul, heQ, hfQ, mul_zero, zero_add, zero_add]
      have hwe : B w0 e = 0 := he w0 (by simp); have hwf : B w0 f = 0 := hf w0 (by simp)
      have hef' : B e f = 1 := hef
      simp only [map_add, map_smul, smul_eq_mul, hwe, hwf, hef']; ring
    let pa : S_pts := ⟨Projectivization.mk K a0 ha0_nz, (hQ_rep_iff a0 ha0_nz).2 ha0_Q⟩
    obtain ⟨ca, hca⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep pa.1)
    exact ⟨pa, by rw [← hca, Units.smul_def, map_smul, smul_eq_mul]; exact mul_ne_zero ca.ne_zero hxa0,
      by rw [← hca, Units.smul_def, map_smul, smul_eq_mul]; exact mul_ne_zero ca.ne_zero hya0⟩
  haveI : MulAction.IsPretransitive H_S S_pts := ⟨fun x y => by
    obtain ⟨pa, hxa, hya⟩ := hex_common x y
    obtain ⟨g, hg, _, c, hc, hgx⟩ := hstab_ne pa x y (by rw [hBsym]; exact hxa) (by rw [hBsym]; exact hya)
    exact ⟨mkS g hg, Subtype.ext ((hmkS_val g hg x y.1.rep y.1.rep_nonzero c hc hgx).trans (Projectivization.mk_rep y.1))⟩⟩
  refine ⟨H_S, fun π hπ => ⟨rHom ⟨π, hπ⟩, ⟨⟨π, hπ⟩, rfl⟩, fun _ => rfl⟩,
    by rintro _ ⟨⟨π, hπ⟩, rfl⟩; exact ⟨π, hπ, fun _ => rfl⟩, ⟨fun {S} hS => ?_⟩⟩
  by_cases hsub : (S : Set S_pts).Subsingleton
  · exact Or.inl hsub
  · refine Or.inr ?_
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Set.not_subsingleton_iff.1 hsub
    have hcase_ne : ∀ a b : S_pts, a ∈ S → b ∈ S → B a.1.rep b.1.rep ≠ 0 → S = Set.univ := fun a b ha hb hab => by
      have hall_np : ∀ y : S_pts, B a.1.rep y.1.rep ≠ 0 → y ∈ S := fun y hay => by
        obtain ⟨g, hg, hga, c, hc, hgb⟩ := hstab_ne a b y hab hay
        have hgaP : mkS g hg • a = a := Subtype.ext ((hmkS_val g hg a a.1.rep a.1.rep_nonzero 1 one_ne_zero (by simpa using hga)).trans (Projectivization.mk_rep a.1))
        have hgbP : mkS g hg • b = y := Subtype.ext ((hmkS_val g hg b y.1.rep y.1.rep_nonzero c hc hgb).trans (Projectivization.mk_rep y.1))
        have hsm : mkS g hg • S = S := (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS (mkS g hg)).resolve_right (Set.not_disjoint_iff.2 ⟨a, ⟨a, ha, hgaP⟩, ha⟩)
        rw [← hsm]; exact ⟨b, hb, hgbP⟩
      refine Set.eq_univ_iff_forall.2 fun y => ?_
      by_cases hya : y = a; · exact hya ▸ ha
      by_cases hay : B a.1.rep y.1.rep ≠ 0; · exact hall_np y hay
      obtain ⟨pf, hapf, hypf⟩ := hex_common a y
      have hpf_S : pf ∈ S := hall_np pf hapf
      obtain ⟨g, hg, hgpf, c, hc, hga⟩ := hstab_ne pf a y (by rw [hBsym]; exact hapf) (by rw [hBsym]; exact hypf)
      have hgpfP : mkS g hg • pf = pf := Subtype.ext ((hmkS_val g hg pf pf.1.rep pf.1.rep_nonzero 1 one_ne_zero (by simpa using hgpf)).trans (Projectivization.mk_rep pf.1))
      have hgaP : mkS g hg • a = y := Subtype.ext ((hmkS_val g hg a y.1.rep y.1.rep_nonzero c hc hga).trans (Projectivization.mk_rep y.1))
      have hsm : mkS g hg • S = S := (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS (mkS g hg)).resolve_right (Set.not_disjoint_iff.2 ⟨pf, ⟨pf, hpf_S, hgpfP⟩, hpf_S⟩)
      rw [← hsm]; exact ⟨a, ha, hgaP⟩
    by_cases h12 : B x₁.1.rep x₂.1.rep ≠ 0
    · exact hcase_ne x₁ x₂ hx₁ hx₂ h12
    · push Not at h12
      -- Pick singular `z` with `B x₁ z = 0, B x₂ z ≠ 0`, and `w ∈ {x₁, x₂, z}⊥` with `Q w = 1`:
      -- `E_{z, w} ∈ Ω` fixes `x₁` and satisfies `B x₂ (E_{z, w} x₂) = -(B z x₂)^2 ≠ 0`!
      obtain ⟨y0, hy1, hy2⟩ : ∃ y0 : A, B x₁.1.rep y0 = 0 ∧ B x₂.1.rep y0 ≠ 0 := by
        by_contra hall; push Not at hall
        obtain ⟨f0, hf0⟩ : ∃ f0, B x₁.1.rep f0 ≠ 0 := by by_contra h; push Not at h; exact x₁.1.rep_nonzero (hQnd.1 _ h)
        let c := B x₂.1.rep f0 * (B x₁.1.rep f0)⁻¹
        have hEq : x₂.1.rep = c • x₁.1.rep := sub_eq_zero.1 (hQnd.1 (x₂.1.rep - c • x₁.1.rep) fun w => by
          rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
          have h0 := hall (w - (B x₁.1.rep w * (B x₁.1.rep f0)⁻¹) • f0) (by rw [map_sub, map_smul, smul_eq_mul]; field_simp [hf0]; ring)
          rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0; rw [h0]; ring)
        exact hne (Subtype.ext (by rw [← Projectivization.mk_rep x₁.1, ← Projectivization.mk_rep x₂.1]; symm; exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hEq.symm⟩))
      obtain ⟨e, f, he, hf, heQ, hfQ, hef⟩ := c2_quad_hyp_in_perp Q hQnd {x₁.1.rep, x₂.1.rep, y0} (by
        have hcard : ({x₁.1.rep, x₂.1.rep, y0} : Finset A).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
        omega)
      let z : A := y0 + e + (-(Q y0)) • f
      have hz1 : B x₁.1.rep z = 0 := by
        have h1e : B x₁.1.rep e = 0 := he x₁.1.rep (by simp); have h1f : B x₁.1.rep f = 0 := hf x₁.1.rep (by simp)
        simp [z, map_add, map_smul, smul_eq_mul, hy1, h1e, h1f]
      have hz2 : B x₂.1.rep z ≠ 0 := by
        have h2e : B x₂.1.rep e = 0 := he x₂.1.rep (by simp); have h2f : B x₂.1.rep f = 0 := hf x₂.1.rep (by simp)
        simp [z, map_add, map_smul, smul_eq_mul, h2e, h2f, hy2]
      have hz_nz : z ≠ 0 := fun h0 => hz2 (by rw [h0, map_zero])
      have hzQ : Q z = 0 := by
        rw [show z = y0 + (e + (-(Q y0)) • f) from funext fun i => by simp only [z, A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
          hQ_add, hQ_add, QuadraticMap.map_smul, smul_eq_mul, heQ, hfQ, mul_zero, zero_add, zero_add]
        have hye : B y0 e = 0 := he y0 (by simp); have hyf : B y0 f = 0 := hf y0 (by simp)
        have hef' : B e f = 1 := hef
        simp only [map_add, map_smul, smul_eq_mul, hye, hyf, hef']; ring
      obtain ⟨e', f', he', hf', he'Q, hf'Q, he'f'⟩ := c2_quad_hyp_in_perp Q hQnd {x₁.1.rep, x₂.1.rep, z} (by
        have hcard : ({x₁.1.rep, x₂.1.rep, z} : Finset A).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
        omega)
      let w : A := e' + f'
      have hzw : B z w = 0 := by
        have hze' : B z e' = 0 := he' z (by simp); have hzf' : B z f' = 0 := hf' z (by simp)
        simp [w, map_add, hze', hzf']
      have hw1 : B w x₁.1.rep = 0 := by
        have h1e' : B x₁.1.rep e' = 0 := he' x₁.1.rep (by simp); have h1f' : B x₁.1.rep f' = 0 := hf' x₁.1.rep (by simp)
        rw [hBsym]; simp [w, map_add, h1e', h1f']
      have hw2 : B w x₂.1.rep = 0 := by
        have h2e' : B x₂.1.rep e' = 0 := he' x₂.1.rep (by simp); have h2f' : B x₂.1.rep f' = 0 := hf' x₂.1.rep (by simp)
        rw [hBsym]; simp [w, map_add, h2e', h2f']
      have hQw : Q w = 1 := by rw [hQ_add, he'Q, hf'Q, he'f']; simp
      obtain ⟨g, hgOm, hge⟩ := heich_Om z w hz_nz hzQ hzw
      have hgx1 : g x₁.1.rep = x₁.1.rep := by
        rw [hge]; change x₁.1.rep + B z x₁.1.rep • w + (-(B w x₁.1.rep) - Q w * B z x₁.1.rep) • z = x₁.1.rep
        rw [hBsym z x₁.1.rep, hz1, hw1]; simp
      have hgx1P : mkS g hgOm • x₁ = x₁ := Subtype.ext ((hmkS_val g hgOm x₁ x₁.1.rep x₁.1.rep_nonzero 1 one_ne_zero (by simpa using hgx1)).trans (Projectivization.mk_rep x₁.1))
      have hsm : mkS g hgOm • S = S := (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS (mkS g hgOm)).resolve_right (Set.not_disjoint_iff.2 ⟨x₁, ⟨x₁, hx₁, hgx1P⟩, hx₁⟩)
      have hgx2_S : mkS g hgOm • x₂ ∈ S := by rw [← hsm]; exact ⟨x₂, hx₂, rfl⟩
      have hgx2_nz : g x₂.1.rep ≠ 0 := by
        obtain ⟨L, _, hL⟩ := (hOm_le_SO hgOm).2
        have hLg : L x₂.1.rep = g x₂.1.rep := congrArg (fun p : Perm A => p x₂.1.rep) hL
        exact fun h0 => x₂.1.rep_nonzero (L.injective (hLg.trans (h0.trans (map_zero L).symm)))
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1
        ((Projectivization.mk_rep (mkS g hgOm • x₂).1).trans (hmkS_val g hgOm x₂ (g x₂.1.rep) hgx2_nz 1 one_ne_zero (by simp)))
      have hB_nz : B x₂.1.rep (mkS g hgOm • x₂).1.rep ≠ 0 := by
        rw [← hc, Units.smul_def, map_smul, smul_eq_mul, hge]
        change c.1 * B x₂.1.rep (x₂.1.rep + B z x₂.1.rep • w + (-(B w x₂.1.rep) - Q w * B z x₂.1.rep) • z) ≠ 0
        rw [map_add, map_add, hB_self, x₂.2, mul_zero, zero_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hBsym x₂.1.rep w, hw2, mul_zero, zero_add, hQw, one_mul, neg_zero, zero_sub,
          hBsym z x₂.1.rep]
        exact mul_ne_zero c.ne_zero (mul_ne_zero (neg_ne_zero.2 hz2) hz2)
      exact hcase_ne x₂ (mkS g hgOm • x₂) hx₂ hgx2_S hB_nz

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

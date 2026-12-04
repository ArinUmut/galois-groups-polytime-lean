import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassGeom

/-!
# Family `F2.L`: Grassmann Graph Cliques and `PSL`-Transitivity

Proves on `J_q(d, k)` (`2 ≤ k`, `2 * k < d`):
1. `ptFinset`, `card_ptFinset_eq_qBinom`, `grassAdj`, `grassAdj_iff_card_inter`, and
   `psl_trans_grassAdj` (`PSL` acts transitively on adjacent pairs of `k`-subspaces).
2. Edge-neighborhood decomposition `grassCommonNbr_iff`, `not_grassAdj_star_top`,
   `card_star_eq` (`[d - k + 1]_q`), `card_top_eq` (`[k + 1]_q`), and `card_between_eq` (`q + 1`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization Classical

noncomputable section F2LGrassCliques

private theorem finrank_map_inj {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f) (U : Submodule K V) :
    Module.finrank K (U.map f) = Module.finrank K U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

/-! ## 1. Projective point sets and `PSL`-transitivity on Grassmann edges -/

/-- Projective points lying in a `K`-subspace `W ≤ (Fin d → K)`. -/
def ptFinset {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (W : Submodule K (Fin d → K)) : Finset (ℙ K (Fin d → K)) := by
  classical
  letI : Fintype (ℙ K (Fin d → K)) := Fintype.ofFinite _
  exact Finset.univ.filter fun p => p.rep ∈ W

theorem mem_ptFinset {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (W : Submodule K (Fin d → K)) (p : ℙ K (Fin d → K)) :
    p ∈ ptFinset W ↔ p.rep ∈ W := by
  classical simp [ptFinset]

theorem mk_mem_ptFinset {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (W : Submodule K (Fin d → K)) {v : Fin d → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ ptFinset W ↔ v ∈ W := by
  rw [mem_ptFinset]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ hv).1
    (Projectivization.mk_rep (Projectivization.mk K v hv))
  constructor
  · intro h
    rw [← inv_smul_smul c v, hc]
    exact W.smul_mem (c⁻¹ : Kˣ) h
  · intro h
    rw [← hc]
    exact W.smul_mem (c : K) h

theorem ptFinset_inter {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (U W : Submodule K (Fin d → K)) :
    ptFinset (U ⊓ W) = ptFinset U ∩ ptFinset W := by
  ext p; simp [mem_ptFinset]

theorem ptFinset_le_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    {U W : Submodule K (Fin d → K)} :
    ptFinset U ⊆ ptFinset W ↔ U ≤ W := by
  constructor
  · intro hsub v hv
    by_cases hv0 : v = 0
    · rw [hv0]; exact Submodule.zero_mem _
    · exact (mk_mem_ptFinset W hv0).1 (hsub ((mk_mem_ptFinset U hv0).2 hv))
  · intro hle p hp
    rw [mem_ptFinset] at hp ⊢
    exact hle hp

theorem ptFinset_injective {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} :
    Function.Injective (ptFinset (K := K) (d := d)) := fun _ _ h =>
  le_antisymm (ptFinset_le_iff.1 h.subset) (ptFinset_le_iff.1 h.symm.subset)

/-- Cardinality of `ptFinset W` is `qBinom |K| (finrank W) 1`. -/
theorem card_ptFinset_eq_qBinom {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (W : Submodule K (Fin d → K)) :
    (ptFinset W).card = qBinom (Fintype.card K) (Module.finrank K W) 1 := by
  classical
  let r := Module.finrank K W
  let eW : W ≃ₗ[K] (Fin r → K) := LinearEquiv.ofFinrankEq W (Fin r → K) (by simp [r])
  let eP : { p : ℙ K (Fin d → K) // p ∈ ptFinset W } ≃ ℙ K (Fin r → K) :=
    { toFun := fun p =>
        Projectivization.mk K (eW ⟨p.1.rep, (mem_ptFinset W p.1).1 p.2⟩) (by
          intro h0
          have h1 : (⟨p.1.rep, (mem_ptFinset W p.1).1 p.2⟩ : W) = 0 := eW.injective (by simpa using h0)
          exact p.1.rep_ne_zero (congrArg Subtype.val h1))
      invFun := fun q =>
        ⟨Projectivization.mk K (eW.symm q.rep).1 (by
          intro h0
          have h1 : eW.symm q.rep = 0 := Subtype.ext h0
          exact q.rep_ne_zero (eW.symm.injective (by simpa using h1))),
         (mk_mem_ptFinset W _).2 (eW.symm q.rep).2⟩
      left_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        dsimp only
        have hv1 : eW ⟨p.rep, (mem_ptFinset W p).1 hp⟩ ≠ 0 := by
          intro h0
          have h1 : (⟨p.rep, (mem_ptFinset W p).1 hp⟩ : W) = 0 := eW.injective (by simpa using h0)
          exact p.rep_ne_zero (congrArg Subtype.val h1)
        let q := Projectivization.mk K (eW ⟨p.rep, (mem_ptFinset W p).1 hp⟩) hv1
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K q.rep _ q.rep_ne_zero hv1).1 (Projectivization.mk_rep q)
        have hsym : eW.symm q.rep = (c : K) • ⟨p.rep, (mem_ptFinset W p).1 hp⟩ := by
          rw [← hc, Units.smul_def, map_smul, LinearEquiv.symm_apply_apply]
        have hval : (eW.symm q.rep).1 = (c : K) • p.rep := congrArg Subtype.val hsym
        conv_rhs => rw [← Projectivization.mk_rep p]
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨c, by simpa [Units.smul_def] using hval.symm⟩
      right_inv := fun q => by
        dsimp only
        have hv2 : (eW.symm q.rep).1 ≠ 0 := by
          intro h0
          have h1 : eW.symm q.rep = (0 : W) := Subtype.ext h0
          exact q.rep_ne_zero (eW.symm.injective (by simpa using h1))
        let p := Projectivization.mk K (eW.symm q.rep).1 hv2
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K p.rep _ p.rep_ne_zero hv2).1 (Projectivization.mk_rep p)
        have hsub : (⟨p.rep, (mem_ptFinset W p).1 ((mk_mem_ptFinset W hv2).2 (eW.symm q.rep).2)⟩ : W) =
            (c : K) • eW.symm q.rep := by
          apply Subtype.ext
          change p.rep = (c : K) • (eW.symm q.rep).1
          exact hc.symm
        have heq : eW ⟨p.rep, (mem_ptFinset W p).1 ((mk_mem_ptFinset W hv2).2 (eW.symm q.rep).2)⟩ =
            (c : K) • q.rep := by
          rw [hsub, map_smul, LinearEquiv.apply_symm_apply]
        conv_rhs => rw [← Projectivization.mk_rep q]
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨c, by simpa [Units.smul_def] using heq.symm⟩ }
  rw [← Fintype.card_coe (ptFinset W), Fintype.card_eq_nat_card, Nat.card_congr eP,
    card_PG_eq_qBinom_one, Nat.card_eq_fintype_card]

/-- Grassmann adjacency on `KSubspace K d k`: `dim(U ∩ W) = k - 1`. -/
def grassAdj {K : Type*} [Field K] {d k : ℕ} (U W : KSubspace K d k) : Prop :=
  U ≠ W ∧ Module.finrank K (U.1 ⊓ W.1 : Submodule K (Fin d → K)) = k - 1

theorem grassAdj_symm {K : Type*} [Field K] {d k : ℕ} {U W : KSubspace K d k}
    (h : grassAdj U W) : grassAdj W U :=
  ⟨h.1.symm, by rw [inf_comm]; exact h.2⟩

theorem grassAdj_iff_sup {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (U W : KSubspace K d k) :
    grassAdj U W ↔ U ≠ W ∧ Module.finrank K (U.1 ⊔ W.1 : Submodule K (Fin d → K)) = k + 1 := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U.1 W.1
  rw [U.2, W.2] at hmod
  constructor <;> rintro ⟨hne, h⟩ <;> exact ⟨hne, by omega⟩

theorem qBinom_one_strictMono {q : ℕ} (hq : 2 ≤ q) : StrictMono (fun r => qBinom q r 1) := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  rw [qBinom_one_eq, qBinom_one_eq, Finset.sum_range_succ]
  have hpos : 0 < q ^ r := Nat.pow_pos (by omega)
  omega

theorem grassAdj_iff_card_inter {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d k : ℕ}
    (U W : KSubspace K d k) :
    grassAdj U W ↔ U ≠ W ∧ (ptFinset U.1 ∩ ptFinset W.1).card = qBinom (Fintype.card K) (k - 1) 1 := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [← ptFinset_inter, card_ptFinset_eq_qBinom, (qBinom_one_strictMono hq2).injective.eq_iff]
  rfl

/-- Construct a basis of `Fin d → K` adapted to an adjacent pair `(U, W)` of `k`-spaces. -/
private lemma mkBasis_grassAdj {K : Type*} [Field K] [Finite K] {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    (U W : KSubspace K d k) (hUW : grassAdj U W) :
    ∃ B : Module.Basis (Fin d) K (Fin d → K),
      (∀ i : Fin d, i.1 < k - 1 → B i ∈ U.1 ⊓ W.1) ∧
      (∀ i : Fin d, i.1 < k → B i ∈ U.1) ∧
      (∀ i : Fin d, i.1 < k - 1 ∨ i.1 = k → B i ∈ W.1) := by
  classical
  suffices True → ∃ B : Module.Basis (Fin d) K (Fin d → K),
      (∀ i : Fin d, i.1 < k - 1 → B i ∈ U.1 ⊓ W.1) ∧
      (∀ i : Fin d, i.1 < k → B i ∈ U.1) ∧
      (∀ i : Fin d, i.1 < k - 1 ∨ i.1 = k → B i ∈ W.1) from this trivial
  intro _
  · let I := U.1 ⊓ W.1
    have hIdim : Module.finrank K I = k - 1 := hUW.2
    have hIU : I < U.1 := lt_of_le_of_ne inf_le_left fun heq => by
      have := congrArg (fun S : Submodule K (Fin d → K) => Module.finrank K S) heq
      rw [hIdim, U.2] at this; omega
    have hIW : I < W.1 := lt_of_le_of_ne inf_le_right fun heq => by
      have := congrArg (fun S : Submodule K (Fin d → K) => Module.finrank K S) heq
      rw [hIdim, W.2] at this; omega
    obtain ⟨u, huU, huI⟩ := IsConcreteLE.exists_of_lt hIU
    obtain ⟨w, hwW, hwI⟩ := IsConcreteLE.exists_of_lt hIW
    have hwU : w ∉ U.1 := fun h => hwI ⟨h, hwW⟩
    let bI : Module.Basis (Fin (k - 1)) K I := Module.finBasisOfFinrankEq K I hIdim
    let f : Fin (k + 1) → (Fin d → K) := fun i =>
      if h : i.1 < k - 1 then (bI ⟨i.1, h⟩).1
      else if i.1 = k - 1 then u
      else w
    have hlin : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hU_span : ∀ i : Fin (k + 1), i.1 < k → f i ∈ U.1 := fun i hi => by
        dsimp only [f]
        split_ifs with h1 h2
        · exact (bI ⟨i.1, h1⟩).2.1
        · exact huU
        · omega
      have hck : c ⟨k, by omega⟩ = 0 := by
        by_contra hne
        have hsum_in : ∑ i ∈ Finset.univ.erase ⟨k, by omega⟩, c i • f i ∈ U.1 :=
          Submodule.sum_mem U.1 fun i hi => U.1.smul_mem _ (hU_span i (by
            have hne' : i ≠ ⟨k, by omega⟩ := (Finset.mem_erase.1 hi).1
            have hi2 := i.2
            have : i.1 ≠ k := fun h => hne' (Fin.ext h)
            omega))
        have heq0 : c ⟨k, by omega⟩ • w + ∑ i ∈ Finset.univ.erase ⟨k, by omega⟩, c i • f i = 0 := by
          have hfk : f ⟨k, by omega⟩ = w := by
            dsimp only [f]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]
          have hsum := Finset.add_sum_erase Finset.univ (fun i => c i • f i) (Finset.mem_univ ⟨k, by omega⟩)
          rw [hfk] at hsum
          exact hsum.trans hc
        have hw_in : w ∈ U.1 := by
          have : w = (c ⟨k, by omega⟩)⁻¹ • (-(∑ i ∈ Finset.univ.erase ⟨k, by omega⟩, c i • f i)) := by
            have hneg := eq_neg_of_add_eq_zero_left heq0
            rw [← hneg, inv_smul_smul₀ hne]
          rw [this]; exact U.1.smul_mem _ (U.1.neg_mem hsum_in)
        exact hwU hw_in
      have hck1 : c ⟨k - 1, by omega⟩ = 0 := by
        by_contra hne
        have hsum_in : ∑ i ∈ (Finset.univ.erase ⟨k, by omega⟩).erase ⟨k - 1, by omega⟩, c i • f i ∈ I :=
          Submodule.sum_mem I fun i hi => by
            have h1 := (Finset.mem_erase.1 hi).1
            have h2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
            have hlt : i.1 < k - 1 := by
              have hi2 := i.2
              have : i.1 ≠ k := fun h => h2 (Fin.ext h)
              have : i.1 ≠ k - 1 := fun h => h1 (Fin.ext h)
              omega
            have hfi : f i = (bI ⟨i.1, hlt⟩).1 := by dsimp only [f]; rw [dite_eq_left hlt]
            rw [hfi]; exact I.smul_mem _ (bI ⟨i.1, hlt⟩).2
        have hfu : f ⟨k - 1, by omega⟩ = u := by
          dsimp only [f]; rw [dite_eq_right (by omega), ite_eq_left rfl]
        have heq0 : c ⟨k - 1, by omega⟩ • u +
            ∑ i ∈ (Finset.univ.erase ⟨k, by omega⟩).erase ⟨k - 1, by omega⟩, c i • f i = 0 := by
          have h1 : ∑ i ∈ Finset.univ.erase ⟨k, by omega⟩, c i • f i = 0 := by
            have h2 := Finset.add_sum_erase Finset.univ (fun i => c i • f i) (Finset.mem_univ ⟨k, by omega⟩)
            rw [hck, zero_smul, zero_add] at h2
            exact h2.trans hc
          have hmem_e : (⟨k - 1, by omega⟩ : Fin (k + 1)) ∈ Finset.univ.erase ⟨k, by omega⟩ :=
            Finset.mem_erase.2 ⟨fun h => by have := congrArg (fun x : Fin (k + 1) => x.1) h; dsimp at this; omega,
              Finset.mem_univ _⟩
          have h3 := Finset.add_sum_erase (Finset.univ.erase ⟨k, by omega⟩) (fun i => c i • f i) hmem_e
          rw [hfu] at h3
          exact h3.trans h1
        have hu_in : u ∈ I := by
          have : u = (c ⟨k - 1, by omega⟩)⁻¹ •
              (-(∑ i ∈ (Finset.univ.erase ⟨k, by omega⟩).erase ⟨k - 1, by omega⟩, c i • f i)) := by
            have hneg := eq_neg_of_add_eq_zero_left heq0
            rw [← hneg, inv_smul_smul₀ hne]
          rw [this]; exact I.smul_mem _ (I.neg_mem hsum_in)
        exact huI hu_in
      intro i
      by_cases hi : i.1 < k - 1
      · have hbi_sum : ∑ j : Fin (k - 1), c ⟨j.1, by omega⟩ • bI j = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          simp_rw [SetLike.val_smul]
          have hcon : ∑ j : Fin (k - 1), c ⟨j.1, by omega⟩ • (bI j).1 =
              ∑ j : Fin (k - 1), c ⟨j.1, by omega⟩ • f ⟨j.1, by omega⟩ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have : f ⟨j.1, by omega⟩ = (bI j).1 := by dsimp only [f]; rw [dite_eq_left j.2]
            rw [this]
          have hsum_eq : ∑ j : Fin (k - 1), c ⟨j.1, by omega⟩ • f ⟨j.1, by omega⟩ =
              ∑ j : Fin (k + 1), c j • f j := by
            let emb : Fin (k - 1) ↪ Fin (k + 1) :=
              ⟨fun j => ⟨j.1, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun x : Fin (k + 1) => x.1) h)⟩
            have hmap : ∑ j : Fin (k - 1), c ⟨j.1, by omega⟩ • f ⟨j.1, by omega⟩ =
                ∑ j ∈ Finset.univ.map emb, c j • f j := by
              rw [Finset.sum_map]; rfl
            rw [hmap]
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            have hge : k - 1 ≤ j.1 := by
              by_contra hlt
              apply hj; rw [Finset.mem_map]
              exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
            have hj_eq : j = ⟨k - 1, by omega⟩ ∨ j = ⟨k, by omega⟩ := by
              have hj2 := j.2
              by_cases h : j.1 = k - 1
              · left; exact Fin.ext h
              · right; exact Fin.ext (show j.1 = k by omega)
            rcases hj_eq with h | h <;> rw [h]
            · simp [hck1]
            · simp [hck]
          rw [hcon, hsum_eq, hc]
        have hzero := Fintype.linearIndependent_iff.1 bI.linearIndependent _ hbi_sum ⟨i.1, hi⟩
        simpa [Fin.eta] using hzero
      · have hj_eq : i = ⟨k - 1, by omega⟩ ∨ i = ⟨k, by omega⟩ := by
          have hi2 := i.2
          by_cases h : i.1 = k - 1
          · left; exact Fin.ext h
          · right; exact Fin.ext (show i.1 = k by omega)
        rcases hj_eq with h | h <;> rw [h]
        · exact hck1
        · exact hck
    -- Extend `f` to a basis of `Fin d → K` using a direct-sum complement of `span (range f)`.
    let Sf := Submodule.span K (Set.range f)
    obtain ⟨Sc, hcompl⟩ := Submodule.exists_isCompl Sf
    have hdimSf : Module.finrank K Sf = k + 1 := by rw [finrank_span_eq_card hlin, Fintype.card_fin]
    have hdimSc : Module.finrank K Sc = d - (k + 1) := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
      rw [Module.finrank_fin_fun, hdimSf] at h1; omega
    let bSc : Module.Basis (Fin (d - (k + 1))) K Sc := Module.finBasisOfFinrankEq K Sc hdimSc
    let v : Fin d → (Fin d → K) := fun i =>
      if h : i.1 < k + 1 then f ⟨i.1, h⟩ else (bSc ⟨i.1 - (k + 1), by omega⟩).1
    have hv_li : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsplit : (∑ i : Fin (k + 1), c ⟨i.1, by omega⟩ • f i) +
          (∑ j : Fin (d - (k + 1)), c ⟨j.1 + (k + 1), by omega⟩ • (bSc j).1) = 0 := by
        rw [← hc]
        have hpart : (Finset.univ : Finset (Fin d)) =
            (Finset.univ.filter fun i : Fin d => i.1 < k + 1) ∪
            (Finset.univ.filter fun i : Fin d => ¬ (i.1 < k + 1)) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_of_true trivial (Classical.em _)
        rw [hpart, Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
        congr 1
        · refine (Finset.sum_bij (fun (i : Fin d) (hi : i ∈ Finset.univ.filter fun i : Fin d => i.1 < k + 1) =>
            (⟨i.1, (Finset.mem_filter.1 hi).2⟩ : Fin (k + 1))) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin (k + 1) => x.1) h))
            (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
            (fun i hi => by
              have hlt : i.1 < k + 1 := (Finset.mem_filter.1 hi).2
              dsimp only [v]; rw [dite_eq_left hlt])).symm
        · refine (Finset.sum_bij (fun (i : Fin d) (hi : i ∈ Finset.univ.filter fun i : Fin d => ¬ (i.1 < k + 1)) =>
            (⟨i.1 - (k + 1), by have := (Finset.mem_filter.1 hi).2; have := i.2; omega⟩ : Fin (d - (k + 1))))
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ h1 i₂ h2 h => by
              have hi1 := (Finset.mem_filter.1 h1).2
              have hi2 := (Finset.mem_filter.1 h2).2
              have hv : i₁.1 - (k + 1) = i₂.1 - (k + 1) := congrArg (fun x : Fin (d - (k + 1)) => x.1) h
              exact Fin.ext (by omega))
            (fun j _ => ⟨⟨j.1 + (k + 1), by have := j.2; omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (by dsimp only; omega)⟩)
            (fun i hi => by
              have hge : ¬ (i.1 < k + 1) := (Finset.mem_filter.1 hi).2
              have heq : (⟨i.1 - (k + 1) + (k + 1), by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
              dsimp only [v]; rw [dite_eq_right hge, heq])).symm
      have hu : (∑ i : Fin (k + 1), c ⟨i.1, by omega⟩ • f i) ∈ Sf :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hw : (∑ j : Fin (d - (k + 1)), c ⟨j.1 + (k + 1), by omega⟩ • (bSc j).1) ∈ Sc :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bSc j).2
      have hneg : (∑ i : Fin (k + 1), c ⟨i.1, by omega⟩ • f i) =
          -(∑ j : Fin (d - (k + 1)), c ⟨j.1 + (k + 1), by omega⟩ • (bSc j).1) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hbot1 : (∑ i : Fin (k + 1), c ⟨i.1, by omega⟩ • f i) = 0 := by
        have hmem : (∑ i : Fin (k + 1), c ⟨i.1, by omega⟩ • f i) ∈ Sf ⊓ Sc := ⟨hu, hneg ▸ Sc.neg_mem hw⟩
        rw [hcompl.inf_eq_bot] at hmem; exact (Submodule.mem_bot K).1 hmem
      have hbot2 : (∑ j : Fin (d - (k + 1)), c ⟨j.1 + (k + 1), by omega⟩ • (bSc j).1) = 0 := by
        rw [hbot1, zero_add] at hsplit; exact hsplit
      have hc1 := Fintype.linearIndependent_iff.1 hlin _ hbot1
      have hc2 : ∀ j : Fin (d - (k + 1)), c ⟨j.1 + (k + 1), by omega⟩ = 0 := by
        have hsumSc : (∑ j : Fin (d - (k + 1)), c ⟨j.1 + (k + 1), by omega⟩ • bSc j : Sc) = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          simpa only [SetLike.val_smul] using hbot2
        exact Fintype.linearIndependent_iff.1 bSc.linearIndependent _ hsumSc
      intro i
      by_cases hi : i.1 < k + 1
      · simpa using hc1 ⟨i.1, hi⟩
      · have heq : (⟨i.1 - (k + 1) + (k + 1), by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
        simpa [heq] using hc2 ⟨i.1 - (k + 1), by omega⟩
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    let B : Module.Basis (Fin d) K (Fin d → K) :=
      basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    have hB_apply : ∀ i : Fin d, B i = v i := fun i =>
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv_li _) i
    refine ⟨B, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hB_apply]; dsimp only [v]; rw [dite_eq_left (by omega : i.1 < k + 1)]
      dsimp only [f]; rw [dite_eq_left hi]
      exact (bI ⟨i.1, hi⟩).2
    · rw [hB_apply]; dsimp only [v]; rw [dite_eq_left (by omega : i.1 < k + 1)]
      dsimp only [f]
      by_cases h1 : i.1 < k - 1
      · rw [dite_eq_left h1]; exact (bI ⟨i.1, h1⟩).2.1
      · rw [dite_eq_right h1, ite_eq_left (by omega : i.1 = k - 1)]; exact huU
    · rw [hB_apply]; dsimp only [v]; rw [dite_eq_left (by omega : i.1 < k + 1)]
      dsimp only [f]
      rcases hi with h1 | h2
      · rw [dite_eq_left h1]; exact (bI ⟨i.1, h1⟩).2.2
      · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; exact hwW

/-- `SL_d(K)` (hence `PSLKSubspace K d k`) acts transitively on ordered adjacent pairs of `k`-spaces. -/
theorem psl_trans_grassAdj {K : Type*} [Field K] [Finite K] {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {U₁ W₁ U₂ W₂ : KSubspace K d k} (h1 : grassAdj U₁ W₁) (h2 : grassAdj U₂ W₂) :
    ∃ g ∈ PSLKSubspace K d k, g U₁ = U₂ ∧ g W₁ = W₂ := by
  classical
  let _ : Nontrivial (Fin d → K) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  obtain ⟨B₁, _, hB₁U, hB₁W⟩ := mkBasis_grassAdj hk hkd U₁ W₁ h1
  obtain ⟨B₂, _, hB₂U, hB₂W⟩ := mkBasis_grassAdj hk hkd U₂ W₂ h2
  let L₀ : (Fin d → K) ≃ₗ[K] (Fin d → K) := B₁.equiv B₂ (Equiv.refl (Fin d))
  let c : Kˣ := (LinearEquiv.det L₀)⁻¹
  let B₂' : Module.Basis (Fin d) K (Fin d → K) :=
    B₂.unitsSMul (fun i => if i.1 = 0 then c else 1)
  let L : (Fin d → K) ≃ₗ[K] (Fin d → K) := B₁.equiv B₂' (Equiv.refl (Fin d))
  have hL_det : LinearEquiv.det L = 1 := by
    let D : (Fin d → K) ≃ₗ[K] (Fin d → K) := B₂.equiv B₂' (Equiv.refl (Fin d))
    have hcomp : L = L₀.trans D := by
      apply LinearEquiv.toLinearMap_injective
      apply B₁.ext; intro i
      simp [L, L₀, D]
    have hD_det : LinearEquiv.det D = c := by
      have hmat : LinearMap.toMatrix B₂ B₂ D.toLinearMap =
          Matrix.diagonal (fun i : Fin d => ((if i.1 = 0 then c else 1 : Kˣ) : K)) := by
        ext i j
        rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
        have hDj : D (B₂ j) = ((if j.1 = 0 then c else 1 : Kˣ) : K) • B₂ j := by
          by_cases hj : j.1 = 0 <;>
            simp [D, B₂', Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply, Units.smul_def, hj]
        change (B₂.repr (D (B₂ j))) i = _
        rw [hDj, map_smul, Finsupp.smul_apply, smul_eq_mul, B₂.repr_self, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      apply Units.ext
      rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix B₂, hmat, Matrix.det_diagonal]
      rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin d)]
      · simp
      · intro i _ hi
        have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcomp, LinearEquiv.det_trans, hD_det]
    simp [c]
  have hL_SL : linearToPerm K (Fin d → K) L ∈ SLV K (Fin d → K) := ⟨L, hL_det, rfl⟩
  let gG : GammaL K (Fin d → K) := ⟨linearToPerm K (Fin d → K) L, GLV_le_GammaL K _ (SLV_le_GLV K _ hL_SL)⟩
  let π : PGammaL K (Fin d → K) := ⟨projHom K (Fin d → K) gG, by rw [PGammaL_eq_range]; exact ⟨gG, rfl⟩⟩
  have hπ_PSL : π.1 ∈ PSL K (Fin d → K) := by
    rw [PSL_eq_map]; exact ⟨⟨gG.1, gG.2⟩, hL_SL, rfl⟩
  refine ⟨kSubActHom K d k π, ⟨π, hπ_PSL, rfl⟩, ?_, ?_⟩
  · rw [kSubActHom_projHom (by omega)]
    apply Subtype.ext
    have hle : (kSubMapGammaL gG U₁).1 ≤ U₂.1 := by
      have hspan : U₁.1 = Submodule.span K (Set.range fun i : Fin k => B₁ ⟨i.1, by omega⟩) := by
        have hsub : Submodule.span K (Set.range fun i : Fin k => B₁ ⟨i.1, by omega⟩) ≤ U₁.1 :=
          Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hB₁U ⟨i.1, by omega⟩ i.2)
        have hli : LinearIndependent K (fun i : Fin k => B₁ ⟨i.1, by omega⟩) :=
          B₁.linearIndependent.comp (fun i : Fin k => (⟨i.1, by omega⟩ : Fin d))
            (fun _ _ h => Fin.ext (congrArg (fun x : Fin d => x.1) h))
        exact (Submodule.eq_of_le_of_finrank_eq hsub (by rw [finrank_span_eq_card hli, Fintype.card_fin, U₁.2])).symm
      intro v hv
      rw [mem_kSubMapGammaL_iff] at hv
      have hlv : gG.1 (gG.1.symm v) = v := gG.1.apply_symm_apply v
      rw [← hlv]
      have hw : gG.1.symm v ∈ Submodule.span K (Set.range fun i : Fin k => B₁ ⟨i.1, by omega⟩) := by
        rwa [← hspan]
      generalize gG.1.symm v = w at hw ⊢
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        change L (B₁ ⟨i.1, by omega⟩) ∈ U₂.1
        have hLi : L (B₁ ⟨i.1, by omega⟩) = B₂' ⟨i.1, by omega⟩ := by simp [L]
        rw [hLi, Module.Basis.unitsSMul_apply, Units.smul_def]
        exact U₂.1.smul_mem _ (hB₂U ⟨i.1, by omega⟩ i.2)
      | zero => change L 0 ∈ U₂.1; rw [map_zero]; exact U₂.1.zero_mem
      | add x y _ _ hx hy => change L (x + y) ∈ U₂.1; rw [map_add]; exact U₂.1.add_mem hx hy
      | smul r x _ hx => change L (r • x) ∈ U₂.1; rw [map_smul]; exact U₂.1.smul_mem r hx
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [(kSubMapGammaL gG U₁).2, U₂.2])
  · rw [kSubActHom_projHom (by omega)]
    apply Subtype.ext
    have hle : (kSubMapGammaL gG W₁).1 ≤ W₂.1 := by
      let idxW : Fin k → Fin d := fun i => if i.1 < k - 1 then ⟨i.1, by omega⟩ else ⟨k, by omega⟩
      have hidxW_inj : Function.Injective idxW := fun a b h => by
        dsimp only [idxW] at h
        split_ifs at h with ha hb hb
        · exact Fin.ext (congrArg (fun x : Fin d => x.1) h)
        · have : a.1 = k := congrArg (fun x : Fin d => x.1) h; omega
        · have : k = b.1 := congrArg (fun x : Fin d => x.1) h; omega
        · have := a.2; have := b.2; exact Fin.ext (by omega)
      have hidxW_ok : ∀ i : Fin k, (idxW i).1 < k - 1 ∨ (idxW i).1 = k := fun i => by
        dsimp only [idxW]; split_ifs with hi
        · exact Or.inl hi
        · exact Or.inr rfl
      have hspan : W₁.1 = Submodule.span K (Set.range fun i : Fin k => B₁ (idxW i)) := by
        have hsub : Submodule.span K (Set.range fun i : Fin k => B₁ (idxW i)) ≤ W₁.1 :=
          Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hB₁W (idxW i) (hidxW_ok i))
        have hli : LinearIndependent K (fun i : Fin k => B₁ (idxW i)) :=
          B₁.linearIndependent.comp idxW hidxW_inj
        exact (Submodule.eq_of_le_of_finrank_eq hsub (by rw [finrank_span_eq_card hli, Fintype.card_fin, W₁.2])).symm
      intro v hv
      rw [mem_kSubMapGammaL_iff] at hv
      have hlv : gG.1 (gG.1.symm v) = v := gG.1.apply_symm_apply v
      rw [← hlv]
      have hw : gG.1.symm v ∈ Submodule.span K (Set.range fun i : Fin k => B₁ (idxW i)) := by
        rwa [← hspan]
      generalize gG.1.symm v = w at hw ⊢
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        change L (B₁ (idxW i)) ∈ W₂.1
        have hLi : L (B₁ (idxW i)) = B₂' (idxW i) := by simp [L]
        rw [hLi, Module.Basis.unitsSMul_apply, Units.smul_def]
        exact W₂.1.smul_mem _ (hB₂W (idxW i) (hidxW_ok i))
      | zero => change L 0 ∈ W₂.1; rw [map_zero]; exact W₂.1.zero_mem
      | add x y _ _ hx hy => change L (x + y) ∈ W₂.1; rw [map_add]; exact W₂.1.add_mem hx hy
      | smul r x _ hx => change L (r • x) ∈ W₂.1; rw [map_smul]; exact W₂.1.smul_mem r hx
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [(kSubMapGammaL gG W₁).2, W₂.2])

/-! ## 2. Maximal-clique geometry of `J_q(d, k)` (`2 ≤ k`, `2 * k < d`) -/

/-- Common neighbors of an edge `(U, W)` in `J_q(d, k)` are precisely the `k`-subspaces `X ∉ {U, W}`
either containing `W₀ = U ∩ W` (star) or contained in `U₀ = U ⊔ W` (top). -/
theorem grassCommonNbr_iff {K : Type*} [Field K] {d k : ℕ} (hk : 2 ≤ k)
    {U W X : KSubspace K d k} (hUW : grassAdj U W) :
    (grassAdj U X ∧ grassAdj W X) ↔
      X ≠ U ∧ X ≠ W ∧ ((U.1 ⊓ W.1 ≤ X.1) ∨ (X.1 ≤ U.1 ⊔ W.1)) := by
  set W₀ := U.1 ⊓ W.1
  set U₀ := U.1 ⊔ W.1
  have hW₀ : Module.finrank K W₀ = k - 1 := hUW.2
  have hU₀ : Module.finrank K U₀ = k + 1 := ((grassAdj_iff_sup (by omega) U W).1 hUW).2
  constructor
  · rintro ⟨hUX, hWX⟩
    refine ⟨hUX.1.symm, hWX.1.symm, ?_⟩
    by_cases hstar : W₀ ≤ X.1
    · exact Or.inl hstar
    · right
      have hXU_dim : Module.finrank K (X.1 ⊓ U.1 : Submodule K (Fin d → K)) = k - 1 := by
        rw [inf_comm]; exact hUX.2
      have hXW_dim : Module.finrank K (X.1 ⊓ W.1 : Submodule K (Fin d → K)) = k - 1 := by
        rw [inf_comm]; exact hWX.2
      have hne_inter : X.1 ⊓ U.1 ≠ X.1 ⊓ W.1 := fun heq => by
        have hsub : X.1 ⊓ U.1 ≤ W₀ := le_inf inf_le_right (heq ▸ inf_le_right)
        have hEqW₀ : X.1 ⊓ U.1 = W₀ := Submodule.eq_of_le_of_finrank_eq hsub (by rw [hXU_dim, hW₀])
        exact hstar (hEqW₀ ▸ inf_le_left)
      have hnot_le : ¬ (X.1 ⊓ W.1 ≤ X.1 ⊓ U.1) := fun hle =>
        hne_inter (Submodule.eq_of_le_of_finrank_eq hle (by rw [hXW_dim, hXU_dim])).symm
      obtain ⟨w, hwXW, hw_not_XU⟩ := IsConcreteLE.not_le_iff_exists.1 hnot_le
      have hwX : w ∈ X.1 := hwXW.1
      have hwW : w ∈ W.1 := hwXW.2
      have hwU : w ∉ U.1 := fun h => hw_not_XU ⟨hwX, h⟩
      have hinf_bot : (X.1 ⊓ U.1) ⊓ Submodule.span K {w} = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hx, hxw⟩
        have hxw' : x ∈ Submodule.span K {w} := hxw
        rw [Submodule.mem_span_singleton] at hxw'
        obtain ⟨c, rfl⟩ := hxw'
        by_cases hc : c = 0
        · simp [hc]
        · exfalso
          have : w = c⁻¹ • (c • w) := by rw [inv_smul_smul₀ hc]
          rw [this] at hw_not_XU
          exact hw_not_XU ((X.1 ⊓ U.1).smul_mem _ hx)
      have hw0 : w ≠ 0 := fun h0 => hwU (h0 ▸ Submodule.zero_mem _)
      have hsup_le_X : (X.1 ⊓ U.1) ⊔ Submodule.span K {w} ≤ X.1 :=
        sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hwX)
      have hsup_dim : Module.finrank K ((X.1 ⊓ U.1) ⊔ Submodule.span K {w} : Submodule K (Fin d → K)) = k := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (X.1 ⊓ U.1) (Submodule.span K {w})
        rw [hinf_bot, finrank_bot, add_zero, hXU_dim, finrank_span_singleton hw0] at hmod
        omega
      have hX_eq : (X.1 ⊓ U.1) ⊔ Submodule.span K {w} = X.1 :=
        Submodule.eq_of_le_of_finrank_eq hsup_le_X (by rw [hsup_dim, X.2])
      rw [← hX_eq]
      exact sup_le (inf_le_right.trans le_sup_left)
        ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_right hwW))
  · rintro ⟨hXU, hXW, hstar | htop⟩
    · refine ⟨⟨hXU.symm, ?_⟩, ⟨hXW.symm, ?_⟩⟩
      · have h1 : W₀ ≤ U.1 ⊓ X.1 := le_inf inf_le_left hstar
        have h2 : U.1 ⊓ X.1 < U.1 := lt_of_le_of_ne inf_le_left fun heq => by
          have : U.1 ≤ X.1 := heq ▸ inf_le_right
          exact hXU.symm (Subtype.ext (Submodule.eq_of_le_of_finrank_eq this (by rw [U.2, X.2])))
        have hlo := Submodule.finrank_mono h1
        have hhi := Submodule.finrank_lt_finrank_of_lt h2
        rw [hW₀] at hlo; rw [U.2] at hhi; omega
      · have h1 : W₀ ≤ W.1 ⊓ X.1 := le_inf inf_le_right hstar
        have h2 : W.1 ⊓ X.1 < W.1 := lt_of_le_of_ne inf_le_left fun heq => by
          have : W.1 ≤ X.1 := heq ▸ inf_le_right
          exact hXW.symm (Subtype.ext (Submodule.eq_of_le_of_finrank_eq this (by rw [W.2, X.2])))
        have hlo := Submodule.finrank_mono h1
        have hhi := Submodule.finrank_lt_finrank_of_lt h2
        rw [hW₀] at hlo; rw [W.2] at hhi; omega
    · rw [grassAdj_iff_sup (by omega), grassAdj_iff_sup (by omega)]
      refine ⟨⟨hXU.symm, ?_⟩, ⟨hXW.symm, ?_⟩⟩
      · have h1 : U.1 < U.1 ⊔ X.1 := lt_of_le_of_ne le_sup_left fun heq => by
          have : X.1 ≤ U.1 := heq ▸ le_sup_right
          exact hXU (Subtype.ext (Submodule.eq_of_le_of_finrank_eq this (by rw [X.2, U.2])))
        have h2 : U.1 ⊔ X.1 ≤ U₀ := sup_le le_sup_left htop
        have hlo := Submodule.finrank_lt_finrank_of_lt h1
        have hhi := Submodule.finrank_mono h2
        rw [U.2] at hlo; rw [hU₀] at hhi; omega
      · have h1 : W.1 < W.1 ⊔ X.1 := lt_of_le_of_ne le_sup_left fun heq => by
          have : X.1 ≤ W.1 := heq ▸ le_sup_right
          exact hXW (Subtype.ext (Submodule.eq_of_le_of_finrank_eq this (by rw [X.2, W.2])))
        have h2 : W.1 ⊔ X.1 ≤ U₀ := sup_le le_sup_right htop
        have hlo := Submodule.finrank_lt_finrank_of_lt h1
        have hhi := Submodule.finrank_mono h2
        rw [W.2] at hlo; rw [hU₀] at hhi; omega

/-- No edge joins a star-only vertex `X` (`W₀ ≤ X, ¬(X ≤ U₀)`) to a top-only vertex `Y`
(`Y ≤ U₀, ¬(W₀ ≤ Y)`). -/
theorem not_grassAdj_star_top {K : Type*} [Field K] {d k : ℕ}
    {U W X Y : KSubspace K d k} (hUW : grassAdj U W)
    (hX1 : U.1 ⊓ W.1 ≤ X.1) (hX2 : ¬ (X.1 ≤ U.1 ⊔ W.1))
    (hY1 : Y.1 ≤ U.1 ⊔ W.1) (hY2 : ¬ (U.1 ⊓ W.1 ≤ Y.1)) :
    ¬ grassAdj X Y := by
  intro hXY
  have hW₀ : Module.finrank K (U.1 ⊓ W.1 : Submodule K (Fin d → K)) = k - 1 := hUW.2
  have hXU₀_lt : X.1 ⊓ (U.1 ⊔ W.1) < X.1 := lt_of_le_of_ne inf_le_left fun heq =>
    hX2 (heq ▸ inf_le_right)
  have hW₀_le : U.1 ⊓ W.1 ≤ X.1 ⊓ (U.1 ⊔ W.1) := le_inf hX1 (inf_le_left.trans le_sup_left)
  have hdim_mid : Module.finrank K (X.1 ⊓ (U.1 ⊔ W.1) : Submodule K (Fin d → K)) = k - 1 := by
    have hlo := Submodule.finrank_mono hW₀_le
    have hhi := Submodule.finrank_lt_finrank_of_lt hXU₀_lt
    rw [hW₀] at hlo; rw [X.2] at hhi; omega
  have hEq : U.1 ⊓ W.1 = X.1 ⊓ (U.1 ⊔ W.1) :=
    Submodule.eq_of_le_of_finrank_eq hW₀_le (by rw [hW₀, hdim_mid])
  have hXY_le : X.1 ⊓ Y.1 ≤ U.1 ⊓ W.1 := by
    rw [hEq]; exact inf_le_inf_left X.1 hY1
  have hXY_lt : X.1 ⊓ Y.1 < U.1 ⊓ W.1 := lt_of_le_of_ne hXY_le fun heq =>
    hY2 (heq ▸ inf_le_right)
  have hlt := Submodule.finrank_lt_finrank_of_lt hXY_lt
  rw [hXY.2, hW₀] at hlt
  omega

/-- Number of `k`-subspaces containing a fixed `(k - 1)`-subspace `W₀` is `[d - k + 1]_q`. -/
theorem card_star_eq {K : Type*} [Field K] [Finite K] {d k : ℕ}
    (hk : 1 ≤ k) (hkd : k ≤ d) (W₀ : KSubspace K d (k - 1)) :
    Nat.card { X : KSubspace K d k // W₀.1 ≤ X.1 } = qBinom (Nat.card K) (d - k + 1) 1 := by
  classical
  let Q := (Fin d → K) ⧸ W₀.1
  have hQdim : Module.finrank K Q = d - k + 1 := by
    have hfr := Submodule.finrank_quotient_add_finrank W₀.1
    rw [Module.finrank_fin_fun, W₀.2] at hfr
    change Module.finrank K Q + (k - 1) = d at hfr
    omega
  let eQ : Q ≃ₗ[K] (Fin (d - k + 1) → K) := LinearEquiv.ofFinrankEq Q _ (by simp [hQdim])
  let e : { X : KSubspace K d k // W₀.1 ≤ X.1 } ≃ KSubspace K (d - k + 1) 1 :=
    { toFun := fun X =>
        let S : Submodule K Q := X.1.1.map (Submodule.mkQ W₀.1)
        have hSdim : Module.finrank K S = 1 := by
          have hker : LinearMap.ker ((Submodule.mkQ W₀.1).comp X.1.1.subtype) =
              W₀.1.comap X.1.1.subtype := by
            ext ⟨v, hv⟩; simp [Submodule.Quotient.mk_eq_zero]
          have hrn := LinearMap.finrank_range_add_finrank_ker ((Submodule.mkQ W₀.1).comp X.1.1.subtype)
          have hrange : LinearMap.range ((Submodule.mkQ W₀.1).comp X.1.1.subtype) = S := by
            ext q; simp [S]
          have hker_dim : Module.finrank K (W₀.1.comap X.1.1.subtype) = k - 1 := by
            have hmap := finrank_map_inj (Submodule.injective_subtype X.1.1) (W₀.1.comap X.1.1.subtype)
            have heq : (W₀.1.comap X.1.1.subtype).map X.1.1.subtype = W₀.1 := by
              ext v; constructor
              · rintro ⟨⟨x, hx⟩, hxv, rfl⟩; exact hxv
              · intro hv; exact ⟨⟨v, X.2 hv⟩, hv, rfl⟩
            rw [heq, W₀.2] at hmap; exact hmap.symm
          rw [hrange, hker, hker_dim, X.1.2] at hrn
          change Module.finrank K S + (k - 1) = k at hrn
          omega
        ⟨S.map eQ.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hSdim]⟩
      invFun := fun L =>
        let S : Submodule K Q := L.1.map eQ.symm.toLinearMap
        let X : Submodule K (Fin d → K) := S.comap (Submodule.mkQ W₀.1)
        have hWle : W₀.1 ≤ X := fun v hv => by
          change Submodule.mkQ W₀.1 v ∈ S
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W₀.1).2 hv]
          exact Submodule.zero_mem S
        have hXdim : Module.finrank K X = k := by
          have hSdim : Module.finrank K S = 1 := by rw [LinearEquiv.finrank_map_eq, L.2]
          have hrange : LinearMap.range ((Submodule.mkQ W₀.1).comp X.subtype) = S := by
            ext q; constructor
            · rintro ⟨⟨v, hv⟩, rfl⟩; exact hv
            · intro hq; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W₀.1 q; exact ⟨⟨v, hq⟩, rfl⟩
          have hker : LinearMap.ker ((Submodule.mkQ W₀.1).comp X.subtype) = W₀.1.comap X.subtype := by
            ext ⟨v, hv⟩; simp [Submodule.Quotient.mk_eq_zero]
          have hker_dim : Module.finrank K (W₀.1.comap X.subtype) = k - 1 := by
            have hmap := finrank_map_inj (Submodule.injective_subtype X) (W₀.1.comap X.subtype)
            have heq : (W₀.1.comap X.subtype).map X.subtype = W₀.1 := by
              ext v; constructor
              · rintro ⟨⟨x, hx⟩, hxv, rfl⟩; exact hxv
              · intro hv; exact ⟨⟨v, hWle hv⟩, hv, rfl⟩
            rw [heq, W₀.2] at hmap; exact hmap.symm
          have hrn := LinearMap.finrank_range_add_finrank_ker ((Submodule.mkQ W₀.1).comp X.subtype)
          rw [hrange, hSdim, hker, hker_dim] at hrn; omega
        ⟨⟨X, hXdim⟩, hWle⟩
      left_inv := fun X => by
        apply Subtype.ext; apply Subtype.ext; ext v
        change Submodule.mkQ W₀.1 v ∈ ((X.1.1.map (Submodule.mkQ W₀.1)).map eQ.toLinearMap).map eQ.symm.toLinearMap ↔ v ∈ X.1.1
        rw [← Submodule.map_comp]
        have hid : eQ.symm.toLinearMap.comp eQ.toLinearMap = LinearMap.id := by ext x; simp
        rw [hid, Submodule.map_id, Submodule.mem_map]
        constructor
        · rintro ⟨w, hw, hqw⟩
          have hdiff : v - w ∈ W₀.1 := (Submodule.Quotient.eq W₀.1).1 hqw.symm
          have hv : v = (v - w) + w := by abel
          rw [hv]; exact X.1.1.add_mem (X.2 hdiff) hw
        · intro hv; exact ⟨v, hv, rfl⟩
      right_inv := fun L => by
        apply Subtype.ext; ext y
        change y ∈ (((L.1.map eQ.symm.toLinearMap).comap (Submodule.mkQ W₀.1)).map (Submodule.mkQ W₀.1)).map eQ.toLinearMap ↔ y ∈ L.1
        rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective W₀.1), ← Submodule.map_comp]
        have hid : eQ.toLinearMap.comp eQ.symm.toLinearMap = LinearMap.id := by ext x; simp
        rw [hid, Submodule.map_id] }
  rw [Nat.card_congr e, card_kSubspace_eq_qBinom]

/-- Number of `k`-subspaces contained in a fixed `(k + 1)`-subspace `U₀` is `[k + 1]_q`. -/
theorem card_top_eq {K : Type*} [Field K] [Finite K] {d k : ℕ}
    (U₀ : KSubspace K d (k + 1)) :
    Nat.card { X : KSubspace K d k // X.1 ≤ U₀.1 } = qBinom (Nat.card K) (k + 1) 1 := by
  classical
  let eU : U₀.1 ≃ₗ[K] (Fin (k + 1) → K) := LinearEquiv.ofFinrankEq U₀.1 _ (by simp [U₀.2])
  let e1 : { X : KSubspace K d k // X.1 ≤ U₀.1 } ≃ KSubspace K (k + 1) k :=
    { toFun := fun X =>
        ⟨(X.1.1.comap U₀.1.subtype).map eU.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq]
          have hmap := finrank_map_inj (Submodule.injective_subtype U₀.1) (X.1.1.comap U₀.1.subtype)
          have heq : (X.1.1.comap U₀.1.subtype).map U₀.1.subtype = X.1.1 := by
            ext v; constructor
            · rintro ⟨⟨x, hx⟩, hxv, rfl⟩; exact hxv
            · intro hv; exact ⟨⟨v, X.2 hv⟩, hv, rfl⟩
          rw [heq, X.1.2] at hmap; exact hmap.symm⟩
      invFun := fun Y =>
        ⟨⟨(Y.1.map eU.symm.toLinearMap).map U₀.1.subtype, by
          rw [finrank_map_inj (Submodule.injective_subtype U₀.1),
            LinearEquiv.finrank_map_eq, Y.2]⟩,
         by rintro _ ⟨u, -, rfl⟩; exact u.2⟩
      left_inv := fun X => by
        apply Subtype.ext; apply Subtype.ext; ext v
        dsimp only
        rw [← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_assoc]
        have hid : eU.symm.toLinearMap.comp eU.toLinearMap = LinearMap.id := by ext x; simp
        rw [hid, LinearMap.comp_id]
        constructor
        · rintro ⟨⟨x, hx⟩, hxv, rfl⟩; exact hxv
        · intro hv; exact ⟨⟨v, X.2 hv⟩, hv, rfl⟩
      right_inv := fun Y => by
        apply Subtype.ext; ext v
        dsimp only
        have hcomap : ((Y.1.map eU.symm.toLinearMap).map U₀.1.subtype).comap U₀.1.subtype =
            Y.1.map eU.symm.toLinearMap :=
          Submodule.comap_map_eq_of_injective (Submodule.injective_subtype U₀.1) _
        rw [hcomap, ← Submodule.map_comp]
        have hid : eU.toLinearMap.comp eU.symm.toLinearMap = LinearMap.id := by ext x; simp
        rw [hid, Submodule.map_id] }
  let eDual : KSubspace K (k + 1) k ≃ KSubspace K (k + 1) 1 :=
    { toFun := fun Y => ⟨stdDotOrth Y.1, by have := finrank_stdDotOrth Y.1; have := Y.2; omega⟩
      invFun := fun L => ⟨stdDotOrth L.1, by have := finrank_stdDotOrth L.1; have := L.2; omega⟩
      left_inv := fun Y => Subtype.ext (stdDotOrth_stdDotOrth Y.1)
      right_inv := fun L => Subtype.ext (stdDotOrth_stdDotOrth L.1) }
  rw [Nat.card_congr (e1.trans eDual), card_kSubspace_eq_qBinom]

/-- Number of `k`-subspaces lying between `W₀` (`dim k - 1`) and `U₀` (`dim k + 1`) is `q + 1`. -/
theorem card_between_eq {K : Type*} [Field K] [Finite K] {d k : ℕ}
    (hk : 1 ≤ k) (W₀ : KSubspace K d (k - 1)) (U₀ : KSubspace K d (k + 1)) (hle : W₀.1 ≤ U₀.1) :
    Nat.card { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 } = Nat.card K + 1 := by
  classical
  let Q := U₀.1 ⧸ (W₀.1.comap U₀.1.subtype)
  have hW_sub_dim : Module.finrank K (W₀.1.comap U₀.1.subtype) = k - 1 := by
    have hmap := finrank_map_inj (Submodule.injective_subtype U₀.1) (W₀.1.comap U₀.1.subtype)
    have heq : (W₀.1.comap U₀.1.subtype).map U₀.1.subtype = W₀.1 := by
      ext v; constructor
      · rintro ⟨⟨x, hx⟩, hxv, rfl⟩; exact hxv
      · intro hv; exact ⟨⟨v, hle hv⟩, hv, rfl⟩
    rw [heq, W₀.2] at hmap; exact hmap.symm
  have hQdim : Module.finrank K Q = 2 := by
    have hfr := Submodule.finrank_quotient_add_finrank (W₀.1.comap U₀.1.subtype)
    rw [U₀.2, hW_sub_dim] at hfr
    change Module.finrank K Q + (k - 1) = k + 1 at hfr
    omega
  let eQ : Q ≃ₗ[K] (Fin 2 → K) := LinearEquiv.ofFinrankEq Q _ (by simp [hQdim])
  let π := Submodule.mkQ (W₀.1.comap U₀.1.subtype)
  let e : { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 } ≃ KSubspace K 2 1 :=
    { toFun := fun X =>
        let S := (X.1.1.comap U₀.1.subtype).map π
        have hSdim : Module.finrank K (S.map eQ.toLinearMap) = 1 := by
          let f : X.1.1 →ₗ[K] Q := π.comp (Submodule.inclusion X.2.2)
          have hrg : LinearMap.range f = S := by
            ext q; simp only [LinearMap.mem_range, Submodule.mem_map, f, S, LinearMap.comp_apply,
              Submodule.inclusion_apply]
            constructor
            · rintro ⟨⟨v, hv⟩, rfl⟩; exact ⟨⟨v, X.2.2 hv⟩, hv, rfl⟩
            · rintro ⟨⟨v, _⟩, hvX, rfl⟩; exact ⟨⟨v, hvX⟩, rfl⟩
          have hker_dim : Module.finrank K (LinearMap.ker f) = k - 1 := by
            let eK : LinearMap.ker f ≃ₗ[K] W₀.1 :=
              { toFun := fun ⟨⟨v, _⟩, hker⟩ => ⟨v, by
                  rw [LinearMap.mem_ker] at hker
                  exact (Submodule.Quotient.mk_eq_zero (W₀.1.comap U₀.1.subtype)).1 hker⟩
                invFun := fun ⟨v, hv⟩ => ⟨⟨v, X.2.1 hv⟩, by
                  rw [LinearMap.mem_ker]
                  exact (Submodule.Quotient.mk_eq_zero (W₀.1.comap U₀.1.subtype)).2 hv⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            rw [eK.finrank_eq, W₀.2]
          have hqadd := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
          rw [(LinearMap.quotKerEquivRange f).finrank_eq, hrg, hker_dim, X.1.2] at hqadd
          rw [finrank_map_inj eQ.injective]; omega
        ⟨S.map eQ.toLinearMap, hSdim⟩
      invFun := fun L =>
        let S := L.1.map eQ.symm.toLinearMap
        let Xsub := S.comap π
        let X := Xsub.map U₀.1.subtype
        have hXU : X ≤ U₀.1 := by rintro _ ⟨u, _, rfl⟩; exact u.2
        have hWsub : W₀.1.comap U₀.1.subtype ≤ Xsub := fun u hu => by
          change π u ∈ S
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hu]
          exact Submodule.zero_mem S
        have hWX : W₀.1 ≤ X := fun v hv => ⟨⟨v, hle hv⟩, hWsub hv, rfl⟩
        have hXdim : Module.finrank K X = k := by
          let f : X →ₗ[K] (Fin 2 → K) := eQ.toLinearMap.comp (π.comp (Submodule.inclusion hXU))
          have hrg : LinearMap.range f = L.1 := by
            ext q; constructor
            · rintro ⟨⟨v, ⟨⟨v', hv'U⟩, hv'S, hv'eq⟩⟩, rfl⟩
              have hv_eq : v' = v := hv'eq
              subst hv_eq
              obtain ⟨y, hyL, hyq⟩ := hv'S
              change eQ (π ⟨v', hv'U⟩) ∈ L.1
              rwa [← hyq, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
            · intro hq
              obtain ⟨u, hu⟩ := Submodule.mkQ_surjective _ (eQ.symm q)
              have huX : u ∈ Xsub := by
                change π u ∈ S; rw [hu]; exact ⟨q, hq, rfl⟩
              exact ⟨⟨u.1, ⟨u, huX, rfl⟩⟩, by
                change eQ (π u) = q
                rw [hu, LinearEquiv.apply_symm_apply]⟩
          have hker_dim : Module.finrank K (LinearMap.ker f) = k - 1 := by
            let eK : LinearMap.ker f ≃ₗ[K] W₀.1 :=
              { toFun := fun ⟨⟨v, hvX⟩, hker⟩ => ⟨v, by
                  rw [LinearMap.mem_ker] at hker
                  have h0 : π ⟨v, hXU hvX⟩ = 0 := eQ.injective (by simpa [f, Submodule.inclusion_apply] using hker)
                  exact (Submodule.Quotient.mk_eq_zero (W₀.1.comap U₀.1.subtype)).1 h0⟩
                invFun := fun ⟨v, hv⟩ => ⟨⟨v, hWX hv⟩, by
                  rw [LinearMap.mem_ker]
                  change eQ (π ⟨v, hle hv⟩) = 0
                  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (W₀.1.comap U₀.1.subtype)).2 hv, map_zero]⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            rw [eK.finrank_eq, W₀.2]
          have hqadd := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
          rw [(LinearMap.quotKerEquivRange f).finrank_eq, hrg, L.2, hker_dim] at hqadd
          omega
        ⟨⟨X, hXdim⟩, fun v hv => ⟨⟨v, hle hv⟩, hWsub hv, rfl⟩, by rintro _ ⟨u, -, rfl⟩; exact u.2⟩
      left_inv := fun X => by
        apply Subtype.ext; apply Subtype.ext; ext v
        dsimp only
        rw [← Submodule.map_comp]
        have hid : eQ.symm.toLinearMap.comp eQ.toLinearMap = LinearMap.id := by ext x; simp
        rw [hid, Submodule.map_id]
        constructor
        · rintro ⟨⟨u, huU⟩, hu, rfl⟩
          obtain ⟨⟨w, hwU⟩, hwX, hqw⟩ := hu
          have hdiff : (⟨u, huU⟩ : U₀.1) - ⟨w, hwU⟩ ∈ W₀.1.comap U₀.1.subtype :=
            (Submodule.Quotient.eq _).1 hqw.symm
          have hvu : u = (u - w) + w := by abel
          change u ∈ X.1.1
          rw [hvu]; exact X.1.1.add_mem (X.2.1 hdiff) hwX
        · intro hv; exact ⟨⟨v, X.2.2 hv⟩, ⟨⟨v, X.2.2 hv⟩, hv, rfl⟩, rfl⟩
      right_inv := fun L => by
        apply Subtype.ext; ext y
        dsimp only
        rw [Submodule.comap_map_eq_of_injective (Submodule.injective_subtype U₀.1),
          Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _), ← Submodule.map_comp]
        have hid : eQ.toLinearMap.comp eQ.symm.toLinearMap = LinearMap.id := by ext x; simp
        rw [hid, Submodule.map_id] }
  rw [Nat.card_congr e, card_kSubspace_eq_qBinom, qBinom_one_eq]
  simp [Finset.sum_range_succ, add_comm]

end F2LGrassCliques

end GaloisGroups.E2E.Primitive

import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompRescale
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarBase
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarOrth
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompGeom

/-!
# Stage 3 Completeness Part 3: Unitary (`SU`) Polar Form Recovery
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

private lemma c2RecoverPolarForm_su_eq {n p e dQ a₀ : ℕ} (F : C2FQFieldData p dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (r0 a0 : List (Fin n)) (saBig : List (List (Fin n)))
    (coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p) (orb3 : List (List (Fin 3 ↪ Fin n)))
    (src0 : Fin n)
    (hr0 : r0.length ≠ a0.length - 1)
    (hmod2 : dQ % 2 = 0)
    (hq_nil : c2FQNullspace F (a₀ * (a₀ + 1) / 2)
      ((saBig.filterMap List.head?).map fun v varCol =>
        match ((List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·))[varCol.1]? with
        | none => fun _ => 0
        | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)) = [])
    {d0 : ℕ} (hd0 : dQ / 2 = d0)
    {solH : Fin (a₀ * a₀ * dQ) → ZMod p} {rest : List (Fin (a₀ * a₀ * dQ) → ZMod p)}
    (hns : c2NullspaceZMod p (a₀ * a₀ * dQ)
      (((List.finRange a₀).flatMap fun i =>
          ((List.finRange a₀).filter (i.1 ≤ ·.1)).flatMap fun j => (List.finRange dQ).map fun m col =>
            let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
            (if i' == j.1 && j' == i.1 && k' == m.1 then (1 : ZMod p) else 0) -
              (if i' == i.1 && j' == j.1 then c2FQFrob F (fun t => if t.1 == k' then 1 else 0) d0 m else 0)) ++
        ((saBig.filterMap List.head?).flatMap fun v => (List.finRange dQ).map fun m col =>
          let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
          if hi : i' < a₀ then if hj : j' < a₀ then
            (c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v ⟨i', hi⟩) d0) (fun t => if t.1 == k' then 1 else 0))
              (coordsA v ⟨j', hj⟩)) m
          else 0 else 0)) = solH :: rest)
    (hlen : (solH :: rest).length = d0)
    {Hmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p}
    (hHmat : Hmat = fun i j k =>
      let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < a₀ * a₀ * dQ then solH ⟨idx, h⟩ else 0)
    (hdet : c2IsZeroQ (c2FQDet F a₀ Hmat) = false)
    (hok : (a0.all fun v => v == src0 ||
      (c2IsZeroQ (∑ i : Fin a₀, ∑ j : Fin a₀,
        c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v i) d0) (Hmat i j)) (coordsA v j)) ==
        r0.any (· == v))) = true) :
    c2RecoverPolarForm F vecIdx idxVec r0 a0 saBig coordsA orb3 src0 =
      some { xType := .su, spB := none, suH := some Hmat, omegaQ := none } := by
  subst hd0; subst hHmat
  unfold c2RecoverPolarForm; dsimp only
  rw [if_neg (by simp [hr0])]
  erw [hq_nil]; dsimp only
  rw [if_neg (by simp [hmod2])]
  erw [hns]
  rw [if_neg (by simp [hlen])]; simp only [List.head?_cons, Option.bind_some]
  rw [if_neg (by dsimp only at hdet hok; erw [hdet, hok]; decide)]

/-! ### Section 3: Completeness of `c2RecoverPolarForm` for `SU` (`.su`) -/

set_option maxHeartbeats 800000 in
/-- Completeness of `c2RecoverPolarForm` for unitary groups (`SU`, `26 ≤ a₀`, `dQ = 2 * d0`,
ALL primes including `p = 2`). -/
lemma c2RecoverPolarForm_complete_su {n p e f₀ dQ d0 a₀ b : ℕ} [hp : Fact p.Prime]
    (hdQ : dQ = 2 * d0) (hd0 : 1 ≤ d0) (ha0 : 26 ≤ a₀) (hb : 2 ≤ b)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heSmul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    {src0 : Fin n} (hsrc0_zero : vecIdx src0 = 0)
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    {r0 a0 : List (Fin n)} {saBig : List (List (Fin n))}
    {coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p}
    {orb3 : List (List (Fin 3 ↪ Fin n))}
    (ha0_nd : a0.Nodup) (hr0_nd : r0.Nodup)
    (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ)
    (hσ_inv : σ₀.symm = σ₀) (hσ_ne : σ₀ ≠ RingEquiv.refl _)
    (hσ_frob : ∀ x : GaloisField p dQ, σ₀ x = x ^ (p ^ d0))
    (H₀ : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hH₀ : IsHermitianForm σ₀ H₀)
    (ha0_iff : letI := alg; ∀ x : Fin n, x ∈ a0 ↔
      ∃ u : Fin a₀ → GaloisField p dQ, ι (vecIdx x) = u ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀))
    (hr0_iff : ∀ x : Fin n, x ∈ r0 ↔ x ∈ a0 ∧ x ≠ src0 ∧ H₀ (fun i => eF (coordsA x i)) (fun i => eF (coordsA x i)) = 0)
    (hcoordsA : letI := alg; ∀ x ∈ a0,
      ι (vecIdx x) = (fun i => eF (coordsA x i)) ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀))
    (hsaBig_ne_sub : ∀ C ∈ saBig, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0)
    (hsaBig_cov : ∀ v ∈ r0, ∃ C ∈ saBig, v ∈ C ∧ ∀ h ∈ C.head?, ∃ c : GaloisField p dQ, c ≠ 0 ∧
      ∀ i : Fin a₀, eF (coordsA v i) = c * eF (coordsA h i)) :
    let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
    ∃ (Hmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p) (lam : K_Q),
      lam ≠ 0 ∧ σ₀ lam = lam ∧
      c2RecoverPolarForm F vecIdx idxVec r0 a0 saBig coordsA orb3 src0 =
        some { xType := .su, spB := none, suH := some Hmat, omegaQ := none } ∧
      (∀ i j : Fin a₀, eF (Hmat i j) = lam * H₀ (Pi.single i 1) (Pi.single j 1)) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hQcard : Fintype.card K_Q = p ^ dQ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hσ_sq : ∀ x : K_Q, σ₀ (σ₀ x) = x := fun x => by have := σ₀.apply_symm_apply x; rwa [hσ_inv] at this
  have heFrob : ∀ x : Fin dQ → ZMod p, eF (c2FQFrob F x d0) = σ₀ (eF x) := fun x => by
    rw [(c2FQ_pow_frob_of_equiv he1 heMul).2 x d0, ← hσ_frob]
  let w₀ : B := Pi.single ⟨0, by omega⟩ 1
  have hw₀ : w₀ ≠ 0 := fun h => one_ne_zero (by
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [w₀, Pi.single_eq_same] at h0; exact h0)
  have hadd_A : ∀ (u v : A) (i : Fin a₀), (u + v) i = u i + v i := fun _ _ _ => rfl
  have hsmul_A : ∀ (c : K_Q) (u : A) (i : Fin a₀), (c • u) i = c * u i := fun _ _ _ => rfl
  let ptA (u : A) : Fin n := idxVec (ι.symm (u ⊗ₜ[K_q] w₀))
  have hptA_ι : ∀ u : A, ι (vecIdx (ptA u)) = u ⊗ₜ[K_q] w₀ := fun u => by simp [ptA, hiv]
  have hptA_in : ∀ u : A, ptA u ∈ a0 := fun u => (ha0_iff _).2 ⟨u, hptA_ι u⟩
  have hvecA_ptA : ∀ u : A, (fun i => eF (coordsA (ptA u) i)) = u := fun u => by
    have h1 := (hcoordsA (ptA u) (hptA_in u)).symm.trans (hptA_ι u)
    exact sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, h1, sub_self]))
  have hptA_0 : ptA 0 = src0 := by
    apply (Equiv.mk vecIdx idxVec hvi hiv).injective; change vecIdx (ptA 0) = vecIdx src0
    rw [hsrc0_zero]; apply ι.injective; rw [hptA_ι, TensorProduct.zero_tmul, map_zero]
  have hptA_inj : Function.Injective ptA := fun u₁ u₂ h => by
    have h1 := (hptA_ι u₁).symm.trans ((congrArg (fun z => ι (vecIdx z)) h).trans (hptA_ι u₂))
    exact sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, h1, sub_self]))
  -- Pick `t_ne : K_Q` with `σ₀ t_ne ≠ t_ne`, giving `α_tr := t_ne - σ₀ t_ne ≠ 0` with `α_tr + σ₀ α_tr = 0`!
  obtain ⟨t_ne, ht_ne⟩ : ∃ t : K_Q, σ₀ t ≠ t := by
    by_contra hall; push Not at hall; exact hσ_ne (RingEquiv.ext hall)
  let α_tr : K_Q := t_ne - σ₀ t_ne
  have hα_nz : α_tr ≠ 0 := sub_ne_zero.2 (Ne.symm ht_ne)
  have hα_sum : α_tr + σ₀ α_tr = 0 := by simp [α_tr, map_sub, hσ_sq]
  -- Pick hyperbolic pair `(e0, f0)` of `H₀`, plus a non-isotropic vector `e0 + β • f0` (ALL primes including `p = 2`!)
  obtain ⟨e0, f0, _, _, he0_i, hf0_i, hef0_1⟩ := c2_herm_hyp_in_perp hdQ hd0 σ₀ hσ_inv hσ_ne H₀ hH₀ ∅ (by simp; omega)
  have hfe0_1 : H₀ f0 e0 = 1 := by rw [hH₀.herm_symm, hef0_1, map_one]
  obtain ⟨β_ni, hβ_ni⟩ := (c2_herm_trace_surj hdQ hd0 σ₀ hσ_inv hσ_ne).1 1 (map_one σ₀)
  have hni_val : H₀ (e0 + β_ni • f0) (e0 + β_ni • f0) = 1 := by
    rw [hH₀.add_left, hH₀.add_right, hH₀.add_right, hH₀.smul_left, hH₀.smul_right, hH₀.smul_left, hH₀.smul_right,
      he0_i, hf0_i, hef0_1, hfe0_1]; linear_combination hβ_ni
  have hni_nz : e0 + β_ni • f0 ≠ 0 := fun h0 => one_ne_zero (by rw [← hni_val, h0, hH₀.zero_left])
  have hr0_lt : r0.length ≠ a0.length - 1 := by
    have hsub : r0.toFinset ⊂ a0.toFinset.erase src0 := Finset.ssubset_iff_subset_ne.2
      ⟨fun x hx => Finset.mem_erase.2 ⟨(hr0_iff x).1 (List.mem_toFinset.1 hx) |>.2.1,
         List.mem_toFinset.2 ((hr0_iff x).1 (List.mem_toFinset.1 hx)).1⟩, fun heq => by
        have hmem : ptA (e0 + β_ni • f0) ∈ a0.toFinset.erase src0 := Finset.mem_erase.2
          ⟨fun h => hni_nz (hptA_inj (h.trans hptA_0.symm)), List.mem_toFinset.2 (hptA_in _)⟩
        rw [← heq, List.mem_toFinset, hr0_iff, hvecA_ptA] at hmem
        exact one_ne_zero (hni_val.symm.trans hmem.2.2)⟩
    have hlt := Finset.card_lt_card hsub
    rw [List.toFinset_card_of_nodup hr0_nd, Finset.card_erase_of_mem (List.mem_toFinset.2 (hptA_0 ▸ hptA_in 0)),
      List.toFinset_card_of_nodup ha0_nd] at hlt
    omega
  set reps := saBig.filterMap List.head?
  set nQVars := a₀ * (a₀ + 1) / 2
  set qVarIdx : ℕ → ℕ → ℕ := fun j k => j * (2 * a₀ - j + 1) / 2 + (k - j)
  set qPairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)
  obtain ⟨hqP_len, hqP_get, hqP_nd⟩ := c2_qPairs_spec a₀
  set qRows : List (Fin nQVars → Fin dQ → ZMod p) := reps.map fun v varCol =>
    match qPairs[varCol.1]? with | none => fun _ => 0 | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)
  -- Step 1: Prove `c2FQNullspace F nQVars qRows = []` (NO nonzero quadratic form vanishes on all `H₀`-isotropic vectors!)
  have hq_nil : c2FQNullspace F nQVars qRows = [] := by
    refine List.eq_nil_of_length_eq_zero ?_
    rw [c2FQNullspace_length_eq_finrank_ker F eF he0 heAdd heMul heInv qRows]
    refine Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun x hx => ?_)
    let mkQ (y : Fin nQVars → K_Q) : QuadraticForm K_Q A :=
      { toFun := fun u => ∑ j : Fin a₀, ∑ k : Fin a₀,
          if h : j.1 ≤ k.1 then y ⟨qVarIdx j.1 k.1, (hqP_get j k h).1⟩ * u j * u k else 0
        toFun_smul := fun c u => by
          simp only [hsmul_A, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        exists_companion' := ⟨LinearMap.mk₂ K_Q
          (fun u v => ∑ j : Fin a₀, ∑ k : Fin a₀,
            if h : j.1 ≤ k.1 then y ⟨qVarIdx j.1 k.1, (hqP_get j k h).1⟩ * (u j * v k + u k * v j) else 0)
          (fun u₁ u₂ v => by
            simp only [hadd_A]; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
          (fun c u v => by
            simp only [hsmul_A, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
          (fun u v₁ v₂ => by
            simp only [hadd_A]; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
          (fun c u v => by
            simp only [hsmul_A, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by split_ifs <;> ring), fun u v => by
          simp only [hadd_A, LinearMap.mk₂_apply]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring⟩ }
    have hqRow_eval : ∀ v : Fin n,
        ∑ col : Fin nQVars, eF (match qPairs[col.1]? with | none => fun _ => 0 | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)) * x col =
        mkQ x (fun i => eF (coordsA v i)) := fun v => by
      let pairT := {pr : Fin a₀ × Fin a₀ // pr.1.1 ≤ pr.2.1}
      let fIdx : pairT → Fin nQVars := fun p => ⟨qVarIdx p.1.1.1 p.1.2.1, (hqP_get p.1.1 p.1.2 p.2).1⟩
      have hfIdx_bij : Function.Bijective fIdx := ⟨fun p₁ p₂ h => by
        have h1 := (hqP_get p₁.1.1 p₁.1.2 p₁.2).2; have h2 := (hqP_get p₂.1.1 p₂.1.2 p₂.2).2
        have hv : qVarIdx p₁.1.1.1 p₁.1.2.1 = qVarIdx p₂.1.1.1 p₂.1.2.1 := congrArg Fin.val h
        dsimp only [qVarIdx] at hv h1 h2; rw [hv] at h1
        exact Subtype.ext (Option.some.inj (h1.symm.trans h2)), fun col => by
        have hlt : col.1 < qPairs.length := hqP_len.symm ▸ col.2; let pr := qPairs[col.1]'hlt
        have hpr_le : pr.1.1 ≤ pr.2.1 := by
          have hm : pr ∈ qPairs := List.getElem_mem hlt
          simp [qPairs] at hm; rcases hm with ⟨a, b, hab, hpr⟩
          rw [← congrArg Prod.fst hpr, ← congrArg Prod.snd hpr]; exact hab
        have heq_idx : qVarIdx pr.1.1 pr.2.1 = col.1 := by
          have hget1 : qPairs[qVarIdx pr.1.1 pr.2.1]'(hqP_len.symm ▸ (hqP_get pr.1 pr.2 hpr_le).1) = pr :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (hqP_get pr.1 pr.2 hpr_le).2)
          exact (List.Nodup.getElem_inj_iff hqP_nd).1 hget1
        exact ⟨⟨pr, hpr_le⟩, Fin.ext heq_idx⟩⟩
      rw [← Equiv.sum_comp (Equiv.ofBijective fIdx hfIdx_bij)]
      change ∑ q : pairT, eF (match qPairs[qVarIdx q.1.1.1 q.1.2.1]? with
          | none => fun _ => 0
          | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)) * x (fIdx q) =
        ∑ j : Fin a₀, ∑ k : Fin a₀, if h : j.1 ≤ k.1 then x ⟨qVarIdx j.1 k.1, (hqP_get j k h).1⟩ * eF (coordsA v j) * eF (coordsA v k) else 0
      have hrhs : (∑ j : Fin a₀, ∑ k : Fin a₀, if h : j.1 ≤ k.1 then x ⟨qVarIdx j.1 k.1, (hqP_get j k h).1⟩ * eF (coordsA v j) * eF (coordsA v k) else 0) =
          ∑ q : pairT, x (fIdx q) * eF (coordsA v q.1.1) * eF (coordsA v q.1.2) := by
        rw [← Fintype.sum_prod_type']
        rw [← Finset.sum_subset (Finset.filter_subset (fun pr : Fin a₀ × Fin a₀ => pr.1.1 ≤ pr.2.1) Finset.univ)
          (fun pr _ hnot => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot; exact dif_neg hnot)]
        symm
        refine Finset.sum_bij (fun q _ => q.1) (fun q _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun pr hpr => ⟨⟨pr, (Finset.mem_filter.1 hpr).2⟩, Finset.mem_univ _, rfl⟩)
          (fun q _ => by rw [dif_pos q.2])
      rw [hrhs]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [qVarIdx, qPairs]; rw [(hqP_get q.1.1 q.1.2 q.2).2]; dsimp only; rw [heMul]; ring
    have hvan : ∀ u : A, H₀ u u = 0 → mkQ x u = 0 := fun u hu => by
      by_cases hu0 : u = 0; · subst hu0; simp
      have hr : ptA u ∈ r0 := (hr0_iff _).2 ⟨hptA_in u, fun h => hu0 (hptA_inj (h.trans hptA_0.symm)), by rwa [hvecA_ptA]⟩
      obtain ⟨C, hC, _, hhd⟩ := hsaBig_cov (ptA u) hr
      cases hCe : C with
      | nil => exact absurd hCe (hsaBig_ne_sub C hC).1
      | cons h _ =>
        obtain ⟨c, _, hceq⟩ := hhd h (by simp [hCe])
        have h1 := hx _ (List.mem_map.2 ⟨h, List.mem_filterMap.2 ⟨C, hC, by simp [hCe]⟩, rfl⟩)
        rw [hqRow_eval h] at h1
        have hueq : u = c • (fun i => eF (coordsA h i)) := funext fun i => by
          have := hceq i; rwa [congrFun (hvecA_ptA u) i] at this
        rw [hueq, QuadraticMap.map_smul, h1, smul_zero]
    let Q' := mkQ x; let B' := QuadraticMap.polarBilin Q'
    have haddQ : ∀ u v : A, Q' (u + v) = Q' u + Q' v + B' u v := fun u v => by
      have := QuadraticMap.polarBilin_apply_apply Q' u v
      simp only [QuadraticMap.polar] at this; linear_combination -this
    have hQ'e : Q' e0 = 0 := hvan e0 he0_i
    have hQ'f : Q' f0 = 0 := hvan f0 hf0_i
    have hB'ef : B' e0 f0 = 0 := by
      have hα_iso : H₀ (e0 + α_tr • f0) (e0 + α_tr • f0) = 0 := by
        rw [hH₀.add_left, hH₀.add_right, hH₀.add_right, hH₀.smul_left, hH₀.smul_right, hH₀.smul_left, hH₀.smul_right,
          he0_i, hf0_i, hef0_1, hfe0_1]; linear_combination hα_sum
      have h0 := hvan _ hα_iso
      rw [haddQ, QuadraticMap.map_smul, hQ'e, hQ'f, smul_zero, zero_add, zero_add, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left hα_nz
    have hB'_iso : ∀ w : A, H₀ e0 w = 0 → H₀ f0 w = 0 → H₀ w w = 0 → B' e0 w = 0 ∧ B' f0 w = 0 := fun w hwe hwf hw0 => by
      have hwe' : H₀ w e0 = 0 := by rw [hH₀.herm_symm, hwe, map_zero]
      have hwf' : H₀ w f0 = 0 := by rw [hH₀.herm_symm, hwf, map_zero]
      have h1 : Q' (e0 + w) = 0 := hvan _ (by rw [hH₀.add_left, hH₀.add_right, hH₀.add_right, he0_i, hw0, hwe, hwe']; simp)
      have h2 : Q' (f0 + w) = 0 := hvan _ (by rw [hH₀.add_left, hH₀.add_right, hH₀.add_right, hf0_i, hw0, hwf, hwf']; simp)
      rw [haddQ, hQ'e, hvan w hw0, zero_add, zero_add] at h1
      rw [haddQ, hQ'f, hvan w hw0, zero_add, zero_add] at h2
      exact ⟨h1, h2⟩
    have hB'_perp : ∀ w : A, H₀ e0 w = 0 → H₀ f0 w = 0 → B' e0 w = 0 ∧ B' f0 w = 0 := fun w hwe hwf => by
      obtain ⟨e', f', he'S, hf'S, he'_i, hf'_i, hef'_1⟩ :=
        c2_herm_hyp_in_perp hdQ hd0 σ₀ hσ_inv hσ_ne H₀ hH₀ ({e0, f0, w} : Finset A) (by
          have hc : ({e0, f0, w} : Finset A).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
          omega)
      have hfe'_1 : H₀ f' e' = 1 := by rw [hH₀.herm_symm, hef'_1, map_one]
      have hww_fix : σ₀ (-H₀ w w) = -H₀ w w := by rw [map_neg, ← hH₀.herm_symm]
      obtain ⟨γ, hγ⟩ := (c2_herm_trace_surj hdQ hd0 σ₀ hσ_inv hσ_ne).1 (-H₀ w w) hww_fix
      let s1 : A := w + e' + γ • f'
      have he'w : H₀ w e' = 0 := he'S w (by simp); have hf'w : H₀ w f' = 0 := hf'S w (by simp)
      have hwe' : H₀ e' w = 0 := by rw [hH₀.herm_symm, he'w, map_zero]
      have hwf' : H₀ f' w = 0 := by rw [hH₀.herm_symm, hf'w, map_zero]
      have hs1_iso : H₀ s1 s1 = 0 := by
        simp only [s1, hH₀.add_left, hH₀.add_right, hH₀.smul_left, hH₀.smul_right,
          he'w, hf'w, hwe', hwf', he'_i, hf'_i, hef'_1, hfe'_1, mul_zero, mul_one, add_zero, zero_add]
        linear_combination hγ
      have hs1 := hB'_iso s1 (by simp [s1, hH₀.add_right, hH₀.smul_right, hwe, he'S e0 (by simp), hf'S e0 (by simp)])
        (by simp [s1, hH₀.add_right, hH₀.smul_right, hwf, he'S f0 (by simp), hf'S f0 (by simp)]) hs1_iso
      have hs2 := hB'_iso (-e') (by simp [hH₀.neg_right, he'S e0 (by simp)]) (by simp [hH₀.neg_right, he'S f0 (by simp)])
        (by simp [hH₀.neg_left, hH₀.neg_right, he'_i])
      have hs3 := hB'_iso (-(γ • f')) (by simp [hH₀.neg_right, hH₀.smul_right, hf'S e0 (by simp)])
        (by simp [hH₀.neg_right, hH₀.smul_right, hf'S f0 (by simp)]) (by simp [hH₀.neg_left, hH₀.neg_right, hH₀.smul_left, hH₀.smul_right, hf'_i])
      have hw_sum : w = s1 + (-e') + (-(γ • f')) := by simp [s1]; abel
      exact ⟨by rw [hw_sum, map_add, map_add, hs1.1, hs2.1, hs3.1, add_zero, add_zero],
             by rw [hw_sum, map_add, map_add, hs1.2, hs2.2, hs3.2, add_zero, add_zero]⟩
    have hQ'_perp : ∀ w : A, H₀ e0 w = 0 → H₀ f0 w = 0 → Q' w = 0 := fun w hwe hwf => by
      have hwe' : H₀ w e0 = 0 := by rw [hH₀.herm_symm, hwe, map_zero]
      have hwf' : H₀ w f0 = 0 := by rw [hH₀.herm_symm, hwf, map_zero]
      obtain ⟨γ, hγ⟩ := (c2_herm_trace_surj hdQ hd0 σ₀ hσ_inv hσ_ne).1 (-H₀ w w) (by rw [map_neg, ← hH₀.herm_symm])
      have hu_iso : H₀ (e0 + γ • f0 + w) (e0 + γ • f0 + w) = 0 := by
        simp only [hH₀.add_left, hH₀.add_right, hH₀.smul_left, hH₀.smul_right,
          he0_i, hf0_i, hef0_1, hfe0_1, hwe, hwf, hwe', hwf', mul_zero, mul_one, add_zero, zero_add]
        linear_combination hγ
      have h0 := hvan _ hu_iso
      rw [haddQ, haddQ, QuadraticMap.map_smul, hQ'e, hQ'f, map_smul, smul_eq_mul, hB'ef,
        map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        (hB'_perp w hwe hwf).1, (hB'_perp w hwe hwf).2] at h0
      simpa using h0
    have hQ'_zero : ∀ u : A, Q' u = 0 := fun u => by
      let w : A := u - H₀ f0 u • e0 - H₀ e0 u • f0
      have hwe : H₀ e0 w = 0 := by simp [w, sub_eq_add_neg, hH₀.add_right, hH₀.neg_right, hH₀.smul_right, he0_i, hef0_1]
      have hwf : H₀ f0 w = 0 := by simp [w, sub_eq_add_neg, hH₀.add_right, hH₀.neg_right, hH₀.smul_right, hf0_i, hfe0_1]
      rw [show u = (H₀ f0 u • e0 + H₀ e0 u • f0) + w by dsimp only [w]; abel, haddQ, haddQ,
        QuadraticMap.map_smul, QuadraticMap.map_smul, hQ'e, hQ'f, hQ'_perp w hwe hwf,
        map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hB'ef,
        map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        (hB'_perp w hwe hwf).1, (hB'_perp w hwe hwf).2]; simp
    -- Deduce `x = 0` from `Q' = 0`!
    rw [Submodule.mem_bot]; funext col
    have hlt : col.1 < qPairs.length := hqP_len.symm ▸ col.2; let pr := qPairs[col.1]'hlt
    have hpr_le : pr.1.1 ≤ pr.2.1 := by
      have hm : pr ∈ qPairs := List.getElem_mem hlt
      simp [qPairs] at hm; rcases hm with ⟨a, b, hab, hpr⟩
      rw [← congrArg Prod.fst hpr, ← congrArg Prod.snd hpr]; exact hab
    have hcol_eq : qVarIdx pr.1.1 pr.2.1 = col.1 :=
      (List.Nodup.getElem_inj_iff hqP_nd).1
        (Option.some.inj ((List.getElem?_eq_getElem
          (hqP_len.symm ▸ (hqP_get pr.1 pr.2 hpr_le).1)).symm.trans (hqP_get pr.1 pr.2 hpr_le).2))
    let e_i (j : Fin a₀) : A := Pi.single j 1
    have hmk_e : ∀ j : Fin a₀, Q' (e_i j) = x ⟨qVarIdx j.1 j.1, (hqP_get j j le_rfl).1⟩ := fun j => by
      change ∑ a : Fin a₀, ∑ b : Fin a₀, _ = _
      rw [Finset.sum_eq_single j (fun a _ ha => Finset.sum_eq_zero fun b _ => by split_ifs <;> simp [e_i, Pi.single_eq_of_ne ha])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single j (fun b _ hb => by split_ifs <;> simp [e_i, Pi.single_eq_of_ne hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [e_i]
    by_cases hjeq : pr.1 = pr.2
    · have h1 := hQ'_zero (e_i pr.1); rw [hmk_e pr.1] at h1
      rwa [show (⟨qVarIdx pr.1.1 pr.1.1, (hqP_get pr.1 pr.1 le_rfl).1⟩ : Fin nQVars) = col from Fin.ext (by rw [← hcol_eq, hjeq])] at h1
    · have hlt_pr : pr.1.1 < pr.2.1 := lt_of_le_of_ne hpr_le (Fin.val_ne_of_ne hjeq)
      have h1 : Q' (e_i pr.1 + e_i pr.2) - Q' (e_i pr.1) - Q' (e_i pr.2) = 0 := by rw [hQ'_zero, hQ'_zero, hQ'_zero]; ring
      rw [hmk_e pr.1, hmk_e pr.2] at h1
      have hsum_e : Q' (e_i pr.1 + e_i pr.2) =
          x ⟨qVarIdx pr.1.1 pr.1.1, (hqP_get pr.1 pr.1 le_rfl).1⟩ +
          x ⟨qVarIdx pr.2.1 pr.2.1, (hqP_get pr.2 pr.2 le_rfl).1⟩ + x col := by
        change ∑ a : Fin a₀, ∑ b : Fin a₀, _ = _
        rw [Finset.sum_eq_add pr.1 pr.2 hjeq (fun a _ h1 => Finset.sum_eq_zero fun b _ => by
            split_ifs <;> simp [e_i, hadd_A, Pi.single_eq_of_ne h1.1, Pi.single_eq_of_ne h1.2])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
        have hs1 : (∑ b : Fin a₀, if h : pr.1.1 ≤ b.1 then x ⟨qVarIdx pr.1.1 b.1, (hqP_get pr.1 b h).1⟩ * (e_i pr.1 + e_i pr.2) pr.1 * (e_i pr.1 + e_i pr.2) b else 0) =
            x ⟨qVarIdx pr.1.1 pr.1.1, (hqP_get pr.1 pr.1 le_rfl).1⟩ + x col := by
          rw [Finset.sum_eq_add pr.1 pr.2 hjeq (fun b _ hb1 => by split_ifs <;> simp [e_i, hadd_A, Pi.single_eq_of_ne hb1.1, Pi.single_eq_of_ne hb1.2])
            (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
          rw [dif_pos le_rfl, dif_pos hpr_le]
          simp [e_i, hadd_A, Pi.single_eq_of_ne hjeq, Pi.single_eq_of_ne (Ne.symm hjeq),
            show (⟨qVarIdx pr.1.1 pr.2.1, (hqP_get pr.1 pr.2 hpr_le).1⟩ : Fin nQVars) = col from Fin.ext hcol_eq]
        have hs2 : (∑ b : Fin a₀, if h : pr.2.1 ≤ b.1 then x ⟨qVarIdx pr.2.1 b.1, (hqP_get pr.2 b h).1⟩ * (e_i pr.1 + e_i pr.2) pr.2 * (e_i pr.1 + e_i pr.2) b else 0) =
            x ⟨qVarIdx pr.2.1 pr.2.1, (hqP_get pr.2 pr.2 le_rfl).1⟩ := by
          rw [Finset.sum_eq_single pr.2 (fun b _ hb2 => by
            by_cases hb1 : b = pr.1; · subst hb1; rw [dif_neg (not_le.2 hlt_pr)]
            · split_ifs <;> simp [e_i, hadd_A, Pi.single_eq_of_ne hb1, Pi.single_eq_of_ne hb2])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [e_i, hadd_A, Pi.single_eq_of_ne (Ne.symm hjeq)]
        rw [hs1, hs2]; ring
      rw [hsum_e] at h1
      ring_nf at h1
      simpa using h1
  -- Step 2: Enter the `SU` branch (`dQ % 2 = 0`, `dQ / 2 = d0`)
  have hmod2 : dQ % 2 = 0 := by omega
  have hdiv2 : dQ / 2 = d0 := by omega
  set sigma0 : (Fin dQ → ZMod p) → (Fin dQ → ZMod p) := fun x => c2FQFrob F x d0
  set nHVars := a₀ * a₀ * dQ
  set symRows : List (Fin nHVars → ZMod p) := (List.finRange a₀).flatMap fun i =>
    ((List.finRange a₀).filter (i.1 ≤ ·.1)).flatMap fun j => (List.finRange dQ).map fun m col =>
      let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
      (if i' == j.1 && j' == i.1 && k' == m.1 then (1 : ZMod p) else 0) -
        (if i' == i.1 && j' == j.1 then sigma0 (fun t => if t.1 == k' then 1 else 0) m else 0)
  set evalRows : List (Fin nHVars → ZMod p) := reps.flatMap fun v => (List.finRange dQ).map fun m col =>
    let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
    if hi : i' < a₀ then if hj : j' < a₀ then
      (c2FQMul F (c2FQMul F (sigma0 (coordsA v ⟨i', hi⟩)) (fun t => if t.1 == k' then 1 else 0))
        (coordsA v ⟨j', hj⟩)) m
    else 0 else 0
  -- Bijection `(Fin a₀ × Fin a₀ × Fin dQ) ≃ Fin nHVars`
  have hcol_lt : ∀ (i j : Fin a₀) (k : Fin dQ), (i.1 * a₀ + j.1) * dQ + k.1 < nHVars := fun i j k => by
    dsimp only [nHVars]; have : i.1 * a₀ + j.1 + 1 ≤ a₀ * a₀ := by nlinarith [i.2, j.2]
    nlinarith [k.2]
  let eCol : (Fin a₀ × Fin a₀ × Fin dQ) ≃ Fin nHVars :=
    { toFun := fun ⟨i, j, k⟩ => ⟨(i.1 * a₀ + j.1) * dQ + k.1, hcol_lt i j k⟩
      invFun := fun col =>
        let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
        (⟨i', by have := col.2; dsimp only [nHVars] at this; exact Nat.div_lt_of_lt_mul (by linarith)⟩,
         ⟨j', by have h1 : rem < a₀ * dQ := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)); exact Nat.div_lt_of_lt_mul (by linarith)⟩,
         ⟨k', Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨i, j, k⟩ => by
        have hdQ_pos : 0 < dQ := by omega
        have ha0dQ_pos : 0 < a₀ * dQ := Nat.mul_pos (by omega) (by omega)
        have hrem_lt : j.1 * dQ + k.1 < a₀ * dQ := by nlinarith [j.2, k.2]
        have hdiv1 : ((i.1 * a₀ + j.1) * dQ + k.1) / (a₀ * dQ) = i.1 := by
          rw [show (i.1 * a₀ + j.1) * dQ + k.1 = (a₀ * dQ) * i.1 + (j.1 * dQ + k.1) by ring,
            Nat.mul_add_div ha0dQ_pos, Nat.div_eq_of_lt hrem_lt, add_zero]
        have hmod1 : ((i.1 * a₀ + j.1) * dQ + k.1) % (a₀ * dQ) = j.1 * dQ + k.1 := by
          rw [show (i.1 * a₀ + j.1) * dQ + k.1 = (a₀ * dQ) * i.1 + (j.1 * dQ + k.1) by ring,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        have hdiv2 : (j.1 * dQ + k.1) / dQ = j.1 := by
          rw [show j.1 * dQ + k.1 = dQ * j.1 + k.1 by ring, Nat.mul_add_div hdQ_pos, Nat.div_eq_of_lt k.2, add_zero]
        have hmod2 : (j.1 * dQ + k.1) % dQ = k.1 := by
          rw [show j.1 * dQ + k.1 = dQ * j.1 + k.1 by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
        exact Prod.ext (Fin.ext hdiv1) (Prod.ext (Fin.ext (by simp [hmod1, hdiv2])) (Fin.ext (by simp [hmod1, hmod2])))
      right_inv := fun col => Fin.ext (by
        dsimp only
        have h1 := Nat.div_add_mod col.1 (a₀ * dQ)
        have h2 := Nat.div_add_mod (col.1 % (a₀ * dQ)) dQ
        have h3 : (col.1 / (a₀ * dQ) * a₀ + col.1 % (a₀ * dQ) / dQ) * dQ + col.1 % (a₀ * dQ) % dQ =
            a₀ * dQ * (col.1 / (a₀ * dQ)) + (dQ * (col.1 % (a₀ * dQ) / dQ) + col.1 % (a₀ * dQ) % dQ) := by ring
        rw [h3, h2, h1]) }
  -- Helper: `ZMod p`-linearity of `sigma0` and `c2FQMul`
  let heLin : (Fin dQ → ZMod p) ≃ₗ[ZMod p] K_Q :=
    { toFun := eF, invFun := eF.symm, left_inv := eF.left_inv, right_inv := eF.right_inv,
      map_add' := heAdd, map_smul' := fun c x => by change eF (fun k => c * x k) = c • eF x; rw [heSmul, Algebra.smul_def] }
  have hsigma0_lin : ∀ (v : Fin dQ → ZMod p) (m : Fin dQ),
      ∑ k : Fin dQ, sigma0 (fun t => if t.1 == k.1 then 1 else 0) m * v k = sigma0 v m := fun v m => by
    have hv_exp : v = ∑ k : Fin dQ, v k • (fun t : Fin dQ => if t.1 == k.1 then (1 : ZMod p) else 0) := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, beq_iff_eq, ← Fin.ext_iff,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hσ_z : ∀ (c : ZMod p) (x : K_Q), σ₀ (algebraMap (ZMod p) K_Q c * x) = algebraMap (ZMod p) K_Q c * σ₀ x := fun c x => by
      rw [map_mul, hσ_frob (algebraMap (ZMod p) K_Q c), ← map_pow, ZMod.pow_card_pow]
    have hsig_eq : sigma0 v = ∑ k : Fin dQ, v k • sigma0 (fun t => if t.1 == k.1 then 1 else 0) := heLin.injective (by
      change eF (sigma0 v) = heLin (∑ k : Fin dQ, v k • sigma0 (fun t => if t.1 == k.1 then 1 else 0))
      rw [heFrob, map_sum]
      conv_lhs => rw [show eF v = heLin v from rfl, hv_exp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [heLin.map_smul, heLin.map_smul, Algebra.smul_def, Algebra.smul_def, hσ_z]; congr 1
      exact (heFrob _).symm)
    rw [hsig_eq, Finset.sum_apply]; exact Finset.sum_congr rfl fun k _ => by simp [Pi.smul_apply, mul_comm]
  have hmul_mid_lin : ∀ (u w v : Fin dQ → ZMod p) (m : Fin dQ),
      ∑ k : Fin dQ, c2FQMul F (c2FQMul F u (fun t => if t.1 == k.1 then 1 else 0)) w m * v k =
        c2FQMul F (c2FQMul F u v) w m := fun u w v m => by
    have hv_exp : v = ∑ k : Fin dQ, v k • (fun t : Fin dQ => if t.1 == k.1 then (1 : ZMod p) else 0) := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, beq_iff_eq, ← Fin.ext_iff,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have heq : c2FQMul F (c2FQMul F u v) w = ∑ k : Fin dQ, v k • c2FQMul F (c2FQMul F u (fun t => if t.1 == k.1 then 1 else 0)) w :=
      heLin.injective (by
        change eF (c2FQMul F (c2FQMul F u v) w) = heLin _
        rw [heMul, heMul, map_sum]
        conv_lhs => rw [show eF v = heLin v from rfl, hv_exp, map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [heLin.map_smul, heLin.map_smul, Algebra.smul_def, Algebra.smul_def]
        change eF u * (algebraMap (ZMod p) K_Q (v k) * eF _) * eF w = algebraMap (ZMod p) K_Q (v k) * eF (c2FQMul F _ _)
        rw [heMul, heMul]; ring)
    rw [heq, Finset.sum_apply]; exact Finset.sum_congr rfl fun k _ => by simp [Pi.smul_apply, mul_comm]
  -- Extract Hermitian form `H_x` from `x : Fin nHVars → ZMod p`
  let matOf (x : Fin nHVars → ZMod p) (i j : Fin a₀) : Fin dQ → ZMod p := fun k => x (eCol (i, j, k))
  let HOf (x : Fin nHVars → ZMod p) (u v : A) : K_Q :=
    ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * eF (matOf x i j) * v j
  have hsym_iff : ∀ x : Fin nHVars → ZMod p,
      (∀ row ∈ symRows, ∑ col : Fin nHVars, row col * x col = 0) ↔
      (∀ i j : Fin a₀, eF (matOf x j i) = σ₀ (eF (matOf x i j))) := fun x => by
    have hrow : ∀ (i j : Fin a₀) (m : Fin dQ),
        (∑ col : Fin nHVars,
          let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
          ((if i' == j.1 && j' == i.1 && k' == m.1 then (1 : ZMod p) else 0) -
            (if i' == i.1 && j' == j.1 then sigma0 (fun t => if t.1 == k' then 1 else 0) m else 0)) * x col) =
        matOf x j i m - sigma0 (matOf x i j) m := fun i j m => by
      rw [← Equiv.sum_comp eCol]
      have hdec : ∀ (a b : Fin a₀) (c : Fin dQ),
          (eCol (a, b, c)).1 / (a₀ * dQ) = a.1 ∧
          ((eCol (a, b, c)).1 % (a₀ * dQ)) / dQ = b.1 ∧
          ((eCol (a, b, c)).1 % (a₀ * dQ)) % dQ = c.1 := fun a b c => by
        have hinv := eCol.left_inv (a, b, c)
        exact ⟨congrArg (fun p : Fin a₀ × Fin a₀ × Fin dQ => p.1.1) hinv,
               congrArg (fun p : Fin a₀ × Fin a₀ × Fin dQ => p.2.1.1) hinv,
               congrArg (fun p : Fin a₀ × Fin a₀ × Fin dQ => p.2.2.1) hinv⟩
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single (j, i, m) (fun ⟨a, b, c⟩ _ hne => by
          obtain ⟨h1, h2, h3⟩ := hdec a b c; rw [h1, h2, h3]
          have hbf : (a.1 == j.1 && b.1 == i.1 && c.1 == m.1) = false := Bool.eq_false_iff.2 fun ht => by
            simp only [Bool.and_eq_true, beq_iff_eq] at ht
            exact hne (Prod.ext (Fin.ext ht.1.1) (Prod.ext (Fin.ext ht.1.2) (Fin.ext ht.2)))
          simp [hbf]) (fun h => absurd (Finset.mem_univ _) h)]
        obtain ⟨h1, h2, h3⟩ := hdec j i m; rw [h1, h2, h3]; simp [matOf]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun ⟨b, c⟩ _ => by
          obtain ⟨h1, h2, h3⟩ := hdec a b c; rw [h1, h2, h3]
          simp [beq_eq_false_iff_ne.2 (Fin.val_ne_of_ne ha)]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j (fun b _ hb => Finset.sum_eq_zero fun c _ => by
          obtain ⟨h1, h2, h3⟩ := hdec i b c; rw [h1, h2, h3]
          simp [beq_eq_false_iff_ne.2 (Fin.val_ne_of_ne hb)]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [← hsigma0_lin (matOf x i j) m]
        refine Finset.sum_congr rfl fun c _ => ?_
        obtain ⟨h1, h2, h3⟩ := hdec i j c; rw [h1, h2, h3]; simp [matOf]
    constructor
    · intro horth i j
      have hle_case : ∀ a b : Fin a₀, a.1 ≤ b.1 → eF (matOf x b a) = σ₀ (eF (matOf x a b)) := fun a b hab => by
        rw [← heFrob]; apply congrArg eF; funext m
        have h1 := horth _ (List.mem_flatMap.2 ⟨a, List.mem_finRange a, List.mem_flatMap.2
          ⟨b, List.mem_filter.2 ⟨List.mem_finRange b, decide_eq_true hab⟩, List.mem_map.2 ⟨m, List.mem_finRange m, rfl⟩⟩⟩)
        rw [hrow a b m] at h1; exact sub_eq_zero.1 h1
      rcases le_total i.1 j.1 with hle | hge
      · exact hle_case i j hle
      · rw [← hσ_sq (eF (matOf x j i)), ← hle_case j i hge]
    · intro hsym row hrow_m
      rcases List.mem_flatMap.1 hrow_m with ⟨i, -, h1⟩
      rcases List.mem_flatMap.1 h1 with ⟨j, -, h2⟩
      rcases List.mem_map.1 h2 with ⟨m, -, rfl⟩
      rw [hrow i j m]
      have heq : matOf x j i = sigma0 (matOf x i j) := eF.injective (by rw [heFrob]; exact hsym i j)
      rw [heq, sub_self]
  have heval_iff : ∀ x : Fin nHVars → ZMod p,
      (∀ row ∈ evalRows, ∑ col : Fin nHVars, row col * x col = 0) ↔
      (∀ v ∈ reps, HOf x (fun i => eF (coordsA v i)) (fun i => eF (coordsA v i)) = 0) := fun x => by
    have hrow : ∀ (v : Fin n) (m : Fin dQ),
        (∑ col : Fin nHVars,
          (let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
           if hi : i' < a₀ then if hj : j' < a₀ then
             (c2FQMul F (c2FQMul F (sigma0 (coordsA v ⟨i', hi⟩)) (fun t => if t.1 == k' then 1 else 0)) (coordsA v ⟨j', hj⟩)) m
           else 0 else 0) * x col) =
        (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (sigma0 (coordsA v i)) (matOf x i j)) (coordsA v j)) m := fun v m => by
      rw [← Equiv.sum_comp eCol, Fintype.sum_prod_type, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hmul_mid_lin (sigma0 (coordsA v i)) (coordsA v j) (matOf x i j) m]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinv := eCol.left_inv (i, j, k)
      have h1 : (eCol (i, j, k)).1 / (a₀ * dQ) = i.1 := congrArg (fun p : Fin a₀ × Fin a₀ × Fin dQ => p.1.1) hinv
      have h2 : ((eCol (i, j, k)).1 % (a₀ * dQ)) / dQ = j.1 := congrArg (fun p : Fin a₀ × Fin a₀ × Fin dQ => p.2.1.1) hinv
      have h3 : ((eCol (i, j, k)).1 % (a₀ * dQ)) % dQ = k.1 := congrArg (fun p : Fin a₀ × Fin a₀ × Fin dQ => p.2.2.1) hinv
      dsimp only; rw [h1, h2, h3, dif_pos i.2, dif_pos j.2]
    have heF_sum : ∀ v : Fin n,
        eF (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (sigma0 (coordsA v i)) (matOf x i j)) (coordsA v j)) =
          HOf x (fun i => eF (coordsA v i)) (fun i => eF (coordsA v i)) := fun v => by
      change heLin _ = _; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      change eF (c2FQMul F (c2FQMul F (sigma0 (coordsA v i)) (matOf x i j)) (coordsA v j)) = _
      rw [heMul, heMul, heFrob]
    constructor
    · intro horth v hv
      rw [← heF_sum v, ← he0]; apply congrArg eF; funext m
      have h1 := horth _ (List.mem_flatMap.2 ⟨v, hv, List.mem_map.2 ⟨m, List.mem_finRange m, rfl⟩⟩)
      rwa [hrow v m] at h1
    · intro hv0 row hrow_m
      rcases List.mem_flatMap.1 hrow_m with ⟨v, hv, hm⟩
      rcases List.mem_map.1 hm with ⟨m, -, rfl⟩
      rw [hrow v m]
      have h0 : (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (sigma0 (coordsA v i)) (matOf x i j)) (coordsA v j)) = 0 :=
        eF.injective (by rw [heF_sum v, hv0 v hv]; exact he0.symm)
      exact congrFun h0 m
  -- Exact uniqueness of `σ₀`-Hermitian forms vanishing on all `H₀`-isotropic vectors (ALL primes incl. `p = 2`!)
  let e_i (j : Fin a₀) : A := Pi.single j 1
  have hH₀_exp : ∀ u v : A, H₀ u v = ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * H₀ (e_i i) (e_i j) * v j := fun u v => by
    have hu : u = ∑ i : Fin a₀, u i • e_i i := funext fun k => by rw [Finset.sum_apply]; simp [e_i, hsmul_A, Pi.single_apply]
    have hv : v = ∑ j : Fin a₀, v j • e_i j := funext fun k => by rw [Finset.sum_apply]; simp [e_i, hsmul_A, Pi.single_apply]
    have hsumL : ∀ (s : Finset (Fin a₀)) (g : Fin a₀ → A) (w : A), H₀ (∑ i ∈ s, g i) w = ∑ i ∈ s, H₀ (g i) w := fun s g w => by
      induction s using Finset.induction_on with | empty => simp [hH₀.zero_left] | insert a s ha ih => rw [Finset.sum_insert ha, hH₀.add_left, ih, Finset.sum_insert ha]
    have hsumR : ∀ (w : A) (s : Finset (Fin a₀)) (g : Fin a₀ → A), H₀ w (∑ j ∈ s, g j) = ∑ j ∈ s, H₀ w (g j) := fun w s g => by
      induction s using Finset.induction_on with | empty => simp [hH₀.zero_right] | insert a s ha ih => rw [Finset.sum_insert ha, hH₀.add_right, ih, Finset.sum_insert ha]
    conv_lhs => rw [hu, hv, hsumL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsumR]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hH₀.smul_left, hH₀.smul_right]; ring
  have hker_su_iff : ∀ x : Fin nHVars → ZMod p,
      (∀ row ∈ symRows ++ evalRows, ∑ col : Fin nHVars, row col * x col = 0) ↔
      ∃ lam : K_Q, σ₀ lam = lam ∧ ∀ i j : Fin a₀, eF (matOf x i j) = lam * H₀ (e_i i) (e_i j) := by
    intro x; constructor
    · intro horth
      have hsym := (hsym_iff x).1 fun r hr => horth r (List.mem_append_left _ hr)
      have hev := (heval_iff x).1 fun r hr => horth r (List.mem_append_right _ hr)
      have hH_addL : ∀ u₁ u₂ v, HOf x (u₁ + u₂) v = HOf x u₁ v + HOf x u₂ v := fun u₁ u₂ v => by
        simp only [HOf, hadd_A, map_add, add_mul, Finset.sum_add_distrib]
      have hH_addR : ∀ u v₁ v₂, HOf x u (v₁ + v₂) = HOf x u v₁ + HOf x u v₂ := fun u v₁ v₂ => by
        simp only [HOf, hadd_A, mul_add, Finset.sum_add_distrib]
      have hH_smulL : ∀ c u v, HOf x (c • u) v = σ₀ c * HOf x u v := fun c u v => by
        simp only [HOf, hsmul_A, smul_eq_mul, map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hH_smulR : ∀ c u v, HOf x u (c • v) = c * HOf x u v := fun c u v => by
        simp only [HOf, hsmul_A, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hH_herm : ∀ u v, HOf x u v = σ₀ (HOf x v u) := fun u v => by
        simp only [HOf, map_sum, map_mul, hσ_sq]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym i j]; ring
      have hvan : ∀ u : A, H₀ u u = 0 → HOf x u u = 0 := fun u hu => by
        by_cases hu0 : u = 0
        · subst hu0; have h0A : ∀ i : Fin a₀, (0 : A) i = 0 := fun _ => rfl; simp [HOf, h0A]
        have hr : ptA u ∈ r0 := (hr0_iff _).2 ⟨hptA_in u, fun h => hu0 (hptA_inj (h.trans hptA_0.symm)), by rwa [hvecA_ptA]⟩
        obtain ⟨C, hC, _, hhd⟩ := hsaBig_cov (ptA u) hr
        cases hCe : C with
        | nil => exact absurd hCe (hsaBig_ne_sub C hC).1
        | cons h _ =>
          obtain ⟨c, _, hceq⟩ := hhd h (by simp [hCe])
          have hh_rep : h ∈ reps := List.mem_filterMap.2 ⟨C, hC, by simp [hCe]⟩
          have hueq : u = c • (fun i => eF (coordsA h i)) := funext fun i => by
            have := hceq i; rwa [congrFun (hvecA_ptA u) i] at this
          rw [hueq, hH_smulL, hH_smulR, hev h hh_rep, mul_zero, mul_zero]
      let lam : K_Q := HOf x e0 f0
      have hlam_fix : σ₀ lam = lam := by
        have hα_iso : H₀ (e0 + α_tr • f0) (e0 + α_tr • f0) = 0 := by
          rw [hH₀.add_left, hH₀.add_right, hH₀.add_right, hH₀.smul_left, hH₀.smul_right, hH₀.smul_left, hH₀.smul_right,
            he0_i, hf0_i, hef0_1, hfe0_1]; linear_combination hα_sum
        have h0 := hvan _ hα_iso
        rw [hH_addL, hH_addR, hH_addR, hH_smulL, hH_smulR, hH_smulL, hH_smulR,
          hvan e0 he0_i, hvan f0 hf0_i, hH_herm f0 e0] at h0
        have hσ_α : σ₀ α_tr = -α_tr := eq_neg_of_add_eq_zero_right hα_sum
        rw [hσ_α] at h0
        have h1 : α_tr * (lam - σ₀ lam) = 0 := by linear_combination h0
        exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hα_nz)).symm
      let H'' (u v : A) : K_Q := HOf x u v - lam * H₀ u v
      have hH''_addL : ∀ u₁ u₂ v, H'' (u₁ + u₂) v = H'' u₁ v + H'' u₂ v := fun u₁ u₂ v => by
        simp only [H'', hH_addL, hH₀.add_left]; ring
      have hH''_addR : ∀ u v₁ v₂, H'' u (v₁ + v₂) = H'' u v₁ + H'' u v₂ := fun u v₁ v₂ => by
        simp only [H'', hH_addR, hH₀.add_right]; ring
      have hH''_smulL : ∀ c u v, H'' (c • u) v = σ₀ c * H'' u v := fun c u v => by
        simp only [H'', hH_smulL, hH₀.smul_left]; ring
      have hH''_smulR : ∀ c u v, H'' u (c • v) = c * H'' u v := fun c u v => by
        simp only [H'', hH_smulR, hH₀.smul_right]; ring
      have hH''_herm : ∀ u v, H'' u v = σ₀ (H'' v u) := fun u v => by
        simp only [H'', map_sub, map_mul, hlam_fix, ← hH_herm u v, ← hH₀.herm_symm u v]
      have hH''_van : ∀ u, H₀ u u = 0 → H'' u u = 0 := fun u hu => by simp [H'', hvan u hu, hu]
      have hH''ef : H'' e0 f0 = 0 := by simp [H'', lam, hef0_1]
      have hH''fe : H'' f0 e0 = 0 := by rw [hH''_herm, hH''ef, map_zero]
      have hkill2 : ∀ u v : A, H'' u u = 0 → H'' v v = 0 → (∀ c : K_Q, H'' (c • u + v) (c • u + v) = 0) → H'' u v = 0 := fun u v hu hv hall => by
        have hrel : ∀ c : K_Q, σ₀ c * H'' u v + c * σ₀ (H'' u v) = 0 := fun c => by
          have h0 := hall c
          rw [hH''_addL, hH''_addR, hH''_addR, hH''_smulL, hH''_smulR, hH''_smulL, hH''_smulR, hu, hv, hH''_herm v u] at h0
          simpa using h0
        have h1 := hrel 1; rw [map_one, one_mul, one_mul] at h1
        have hneg : σ₀ (H'' u v) = -H'' u v := eq_neg_of_add_eq_zero_right h1
        have ht := hrel t_ne; rw [hneg] at ht
        have h2 : (σ₀ t_ne - t_ne) * H'' u v = 0 := by linear_combination ht
        exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 ht_ne)
      have hH''_iso : ∀ w : A, H₀ e0 w = 0 → H₀ f0 w = 0 → H₀ w w = 0 → H'' e0 w = 0 ∧ H'' f0 w = 0 := fun w hwe hwf hw0 => by
        have hwe' : H₀ w e0 = 0 := by rw [hH₀.herm_symm, hwe, map_zero]
        have hwf' : H₀ w f0 = 0 := by rw [hH₀.herm_symm, hwf, map_zero]
        refine ⟨hkill2 e0 w (hH''_van e0 he0_i) (hH''_van w hw0) fun c => hH''_van _ (by
            rw [hH₀.add_left, hH₀.add_right, hH₀.add_right, hH₀.smul_left, hH₀.smul_right, hH₀.smul_left, hH₀.smul_right,
              he0_i, hw0, hwe, hwe']; simp),
          hkill2 f0 w (hH''_van f0 hf0_i) (hH''_van w hw0) fun c => hH''_van _ (by
            rw [hH₀.add_left, hH₀.add_right, hH₀.add_right, hH₀.smul_left, hH₀.smul_right, hH₀.smul_left, hH₀.smul_right,
              hf0_i, hw0, hwf, hwf']; simp)⟩
      have hH''_perp : ∀ w : A, H₀ e0 w = 0 → H₀ f0 w = 0 → H'' e0 w = 0 ∧ H'' f0 w = 0 := fun w hwe hwf => by
        obtain ⟨e', f', he'S, hf'S, he'_i, hf'_i, hef'_1⟩ :=
          c2_herm_hyp_in_perp hdQ hd0 σ₀ hσ_inv hσ_ne H₀ hH₀ ({e0, f0, w} : Finset A) (by
            have hc : ({e0, f0, w} : Finset A).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
            omega)
        have hfe'_1 : H₀ f' e' = 1 := by rw [hH₀.herm_symm, hef'_1, map_one]
        obtain ⟨γ, hγ⟩ := (c2_herm_trace_surj hdQ hd0 σ₀ hσ_inv hσ_ne).1 (-H₀ w w) (by rw [map_neg, ← hH₀.herm_symm])
        let s1 : A := w + e' + γ • f'
        have he'w : H₀ w e' = 0 := he'S w (by simp); have hf'w : H₀ w f' = 0 := hf'S w (by simp)
        have hwe' : H₀ e' w = 0 := by rw [hH₀.herm_symm, he'w, map_zero]
        have hwf' : H₀ f' w = 0 := by rw [hH₀.herm_symm, hf'w, map_zero]
        have hs1_iso : H₀ s1 s1 = 0 := by
          simp only [s1, hH₀.add_left, hH₀.add_right, hH₀.smul_left, hH₀.smul_right,
            he'w, hf'w, hwe', hwf', he'_i, hf'_i, hef'_1, hfe'_1, mul_zero, mul_one, add_zero, zero_add]
          linear_combination hγ
        have hs1 := hH''_iso s1 (by simp [s1, hH₀.add_right, hH₀.smul_right, hwe, he'S e0 (by simp), hf'S e0 (by simp)])
          (by simp [s1, hH₀.add_right, hH₀.smul_right, hwf, he'S f0 (by simp), hf'S f0 (by simp)]) hs1_iso
        have hs2 := hH''_iso (-e') (by simp [hH₀.neg_right, he'S e0 (by simp)]) (by simp [hH₀.neg_right, he'S f0 (by simp)])
          (by simp [hH₀.neg_left, hH₀.neg_right, he'_i])
        have hs3 := hH''_iso (-(γ • f')) (by simp [hH₀.neg_right, hH₀.smul_right, hf'S e0 (by simp)])
          (by simp [hH₀.neg_right, hH₀.smul_right, hf'S f0 (by simp)]) (by simp [hH₀.neg_left, hH₀.neg_right, hH₀.smul_left, hH₀.smul_right, hf'_i])
        have hw_sum : w = s1 + (-e') + (-(γ • f')) := by simp [s1]; abel
        exact ⟨by rw [hw_sum, hH''_addR, hH''_addR, hs1.1, hs2.1, hs3.1, add_zero, add_zero],
               by rw [hw_sum, hH''_addR, hH''_addR, hs1.2, hs2.2, hs3.2, add_zero, add_zero]⟩
      have hH''_diag : ∀ u : A, H'' u u = 0 := fun u => by
        let w : A := u - H₀ f0 u • e0 - H₀ e0 u • f0
        have hwe : H₀ e0 w = 0 := by simp [w, sub_eq_add_neg, hH₀.add_right, hH₀.neg_right, hH₀.smul_right, he0_i, hef0_1]
        have hwf : H₀ f0 w = 0 := by simp [w, sub_eq_add_neg, hH₀.add_right, hH₀.neg_right, hH₀.smul_right, hf0_i, hfe0_1]
        have hwe' : H₀ w e0 = 0 := by rw [hH₀.herm_symm, hwe, map_zero]
        have hwf' : H₀ w f0 = 0 := by rw [hH₀.herm_symm, hwf, map_zero]
        have hH''we : H'' w e0 = 0 := by rw [hH''_herm, (hH''_perp w hwe hwf).1, map_zero]
        have hH''wf : H'' w f0 = 0 := by rw [hH''_herm, (hH''_perp w hwe hwf).2, map_zero]
        have hH''ww : H'' w w = 0 := by
          obtain ⟨γ, hγ⟩ := (c2_herm_trace_surj hdQ hd0 σ₀ hσ_inv hσ_ne).1 (-H₀ w w) (by rw [map_neg, ← hH₀.herm_symm])
          have h0 := hH''_van (e0 + γ • f0 + w) (by
            simp only [hH₀.add_left, hH₀.add_right, hH₀.smul_left, hH₀.smul_right,
              he0_i, hf0_i, hef0_1, hfe0_1, hwe, hwf, hwe', hwf', mul_zero, mul_one, add_zero, zero_add]
            linear_combination hγ)
          simp only [hH''_addL, hH''_addR, hH''_smulL, hH''_smulR, hH''_van e0 he0_i, hH''_van f0 hf0_i,
            hH''ef, hH''fe, (hH''_perp w hwe hwf).1, (hH''_perp w hwe hwf).2, hH''we, hH''wf] at h0
          simpa using h0
        rw [show u = H₀ f0 u • e0 + H₀ e0 u • f0 + w by dsimp only [w]; abel]
        simp only [hH''_addL, hH''_addR, hH''_smulL, hH''_smulR, hH''_van e0 he0_i, hH''_van f0 hf0_i,
          hH''ef, hH''fe, (hH''_perp w hwe hwf).1, (hH''_perp w hwe hwf).2, hH''we, hH''wf, hH''ww]; simp
      have hH''_all : ∀ u v : A, H'' u v = 0 := fun u v => hkill2 u v (hH''_diag u) (hH''_diag v) (fun c => hH''_diag _)
      refine ⟨lam, hlam_fix, fun i j => ?_⟩
      have h1 := sub_eq_zero.1 (hH''_all (e_i i) (e_i j))
      have heval : HOf x (e_i i) (e_i j) = eF (matOf x i j) := by
        dsimp only [HOf]
        rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [e_i, Pi.single_eq_of_ne ha])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [e_i, Pi.single_eq_of_ne hb]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [e_i]
      rwa [heval] at h1
    · rintro ⟨lam, hlam, hmat⟩ row hrow
      rcases List.mem_append.1 hrow with hr | hr
      · refine (hsym_iff x).2 (fun i j => ?_) row hr
        rw [hmat j i, hmat i j, map_mul, hlam, ← hH₀.herm_symm (e_i j) (e_i i)]
      · refine (heval_iff x).2 (fun v hv => ?_) row hr
        rcases List.mem_filterMap.1 hv with ⟨C, hC, hhd⟩
        have hv_r0 : v ∈ r0 := (hsaBig_ne_sub C hC).2 v (List.mem_of_head? hhd)
        have h1 : HOf x (fun i => eF (coordsA v i)) (fun i => eF (coordsA v i)) =
            lam * H₀ (fun i => eF (coordsA v i)) (fun i => eF (coordsA v i)) := by
          dsimp only [HOf]; rw [hH₀_exp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hmat i j]; ring
        rw [h1, ((hr0_iff v).1 hv_r0).2.2, mul_zero]
  -- Step 3: `finrank (ZMod p) Ker = d0` (isomorphic to the fixed field `{lam : K_Q | σ₀ lam = lam}` of size `p ^ d0`)!
  let FixS : Submodule (ZMod p) K_Q :=
    { carrier := {lam : K_Q | σ₀ lam = lam}
      zero_mem' := map_zero σ₀
      add_mem' := fun ha hb => by change σ₀ (_ + _) = _; rw [map_add, ha, hb]
      smul_mem' := fun c _ ha => by
        change σ₀ (c • _) = _
        rw [Algebra.smul_def, map_mul, ha, hσ_frob (algebraMap (ZMod p) K_Q c), ← map_pow, ZMod.pow_card_pow] }
  have hFix_dim : Module.finrank (ZMod p) FixS = d0 := by
    haveI : Fintype FixS := Fintype.ofFinite FixS
    have hcard_le : Fintype.card FixS ≤ p ^ d0 := by
      let P : Polynomial K_Q := Polynomial.X ^ (p ^ d0) - Polynomial.X
      have hp_lt : 1 < p ^ d0 := Nat.one_lt_pow (by omega) hp.out.one_lt
      have hP_ne : P ≠ 0 := fun h0 => by
        have hc := congrArg (fun q : Polynomial K_Q => q.coeff 1) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
        simp [show (1 : ℕ) ≠ p ^ d0 by omega] at hc
      let emb : FixS → P.roots.toFinset := fun x => ⟨x.1, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP_ne).2 (by
        have : x.1 ^ (p ^ d0) = x.1 := (hσ_frob x.1).symm.trans x.2; simpa [P] using sub_eq_zero.2 this))⟩
      calc Fintype.card FixS ≤ P.roots.toFinset.card :=
            (Fintype.card_le_of_injective emb fun a b h => Subtype.ext (by simpa [emb] using congrArg Subtype.val h)).trans (le_of_eq (Fintype.card_coe _))
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ p ^ d0 := (Polynomial.natDegree_sub_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans (by omega)))
    have hcard_ge : p ^ d0 ≤ Fintype.card FixS := by
      -- Norm `N(x) = x * σ₀ x` maps `K_Qˣ → FixSˣ` with kernel size `≤ p^d0 + 1` (roots of `X^(p^d0 + 1) - 1`),
      -- so `|FixS| ≥ (p^(2 d0) - 1) / (p^d0 + 1) + 1 = p^d0`!
      let nm : K_Qˣ →* K_Qˣ := { toFun := fun u => u * Units.map σ₀.toMonoidHom u, map_one' := by simp, map_mul' := fun a b => by ext; simp; ring }
      have hker_le : Fintype.card nm.ker ≤ p ^ d0 + 1 := by
        let P : Polynomial K_Q := Polynomial.X ^ (p ^ d0 + 1) - 1
        have hP_ne : P ≠ 0 := fun h0 => by
          have := congrArg (fun q : Polynomial K_Q => q.coeff (p ^ d0 + 1)) h0
          simp [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, show p ^ d0 + 1 ≠ 0 by omega] at this
        let emb : nm.ker → P.roots.toFinset := fun u => ⟨u.1.1, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP_ne).2 (by
          have h1 : u.1.1 * σ₀ u.1.1 = 1 := congrArg Units.val u.2
          rw [hσ_frob] at h1; simpa [P, pow_succ, mul_comm] using sub_eq_zero.2 h1))⟩
        calc Fintype.card nm.ker ≤ P.roots.toFinset.card :=
              (Fintype.card_le_of_injective emb fun a b h => Subtype.ext (Units.ext (by simpa [emb] using congrArg Subtype.val h))).trans (le_of_eq (Fintype.card_coe _))
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ p ^ d0 + 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp))
      have hrg_le : Fintype.card nm.range + 1 ≤ Fintype.card FixS := by
        let emb : Option nm.range → FixS := fun o => match o with
          | none => ⟨0, map_zero σ₀⟩
          | some ⟨u, hu⟩ => ⟨u.1, by obtain ⟨w, hw⟩ := hu; rw [← hw]; change σ₀ (w.1 * σ₀ w.1) = w.1 * σ₀ w.1; rw [map_mul, hσ_sq, mul_comm]⟩
        have hinj : Function.Injective emb := fun a b h => by
          have hv := congrArg Subtype.val h
          cases a with
          | none => cases b with
            | none => rfl
            | some v => exfalso; exact v.1.ne_zero (by simpa [emb] using hv.symm)
          | some v => cases b with
            | none => exfalso; exact v.1.ne_zero (by simpa [emb] using hv)
            | some w => exact congrArg some (Subtype.ext (Units.ext (by simpa [emb] using hv)))
        simpa using Fintype.card_le_of_injective emb hinj
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup nm.ker
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_congr (QuotientGroup.quotientKerEquivRange nm).toEquiv, Fintype.card_units, hQcard] at hmul
      have hfac : (p ^ d0 - 1) * (p ^ d0 + 1) = p ^ dQ - 1 := by
        have h1 : p ^ dQ = p ^ d0 * p ^ d0 := by rw [hdQ, two_mul, pow_add]
        have hpos : 1 ≤ p ^ d0 := Nat.one_le_pow _ _ hp.out.pos
        have hle : p ^ d0 ≤ p ^ d0 * p ^ d0 := Nat.le_mul_of_pos_left _ (by omega)
        have h2 : (p ^ d0 - 1) * (p ^ d0 + 1) + 1 = p ^ d0 * p ^ d0 := by
          rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one]; omega
        rw [h1]; omega
      have hpos : 0 < p ^ d0 + 1 := by omega
      have hge_rg : p ^ d0 - 1 ≤ Fintype.card nm.range := by
        by_contra hlt; push Not at hlt
        have h1 : Fintype.card nm.range * Fintype.card nm.ker < (p ^ d0 - 1) * (p ^ d0 + 1) := by nlinarith
        omega
      omega
    have hcard_eq : Fintype.card FixS = p ^ d0 := le_antisymm hcard_le hcard_ge
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := FixS)
    rw [hcard_eq, ZMod.card] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  -- Build `ZMod p`-linear equiv `FixS ≃ₗ[ZMod p] KerH`, giving `nsH.length = d0`!
  let KerH : Submodule (ZMod p) (Fin nHVars → ZMod p) :=
    { carrier := {v | ∀ row ∈ symRows ++ evalRows, ∑ j : Fin nHVars, row j * v j = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun ha hb r hr => by simp [mul_add, Finset.sum_add_distrib, ha r hr, hb r hr]
      smul_mem' := fun c v ha r hr => by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin nHVars, r j * (c * v j) = c * ∑ j : Fin nHVars, r j * v j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [ha r hr, mul_zero] }
  let φH : FixS →ₗ[ZMod p] KerH :=
    { toFun := fun lam => ⟨fun col => let (i, j, k) := eCol.symm col; eF.symm (lam.1 * H₀ (e_i i) (e_i j)) k,
        (hker_su_iff _).2 ⟨lam.1, lam.2, fun i j => by
          have : matOf (fun col => let (i', j', k') := eCol.symm col; eF.symm (lam.1 * H₀ (e_i i') (e_i j')) k') i j =
              eF.symm (lam.1 * H₀ (e_i i) (e_i j)) := funext fun k => by simp [matOf]
          rw [this, eF.apply_symm_apply]⟩⟩
      map_add' := fun a b => Subtype.ext (funext fun col => by
        rcases h : eCol.symm col with ⟨i, j, k⟩
        simp only [Submodule.coe_add, Pi.add_apply, h]
        rw [add_mul]; exact congrFun (heLin.symm.map_add _ _) k)
      map_smul' := fun c a => Subtype.ext (funext fun col => by
        rcases h : eCol.symm col with ⟨i, j, k⟩
        simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, h]
        rw [smul_mul_assoc]; exact congrFun (heLin.symm.map_smul c _) k) }
  have hφH_bij : Function.Bijective φH := by
    refine ⟨fun a b h => Subtype.ext ?_, fun ⟨x, hx⟩ => ?_⟩
    · have hmat_eq : ∀ i j : Fin a₀, a.1 * H₀ (e_i i) (e_i j) = b.1 * H₀ (e_i i) (e_i j) := fun i j => by
        apply eF.symm.injective; funext k
        have hk := congrFun (congrArg Subtype.val h) (eCol (i, j, k))
        simpa [φH] using hk
      have hH_nz : ∃ i j : Fin a₀, H₀ (e_i i) (e_i j) ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : H₀ e0 f0 = 0 := by rw [hH₀_exp]; exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hall i j]
        exact one_ne_zero (hef0_1.symm.trans h0)
      obtain ⟨i, j, hij⟩ := hH_nz; exact mul_right_cancel₀ hij (hmat_eq i j)
    · obtain ⟨lam, hlam, hmat⟩ := (hker_su_iff x).1 hx
      refine ⟨⟨lam, hlam⟩, Subtype.ext (funext fun col => ?_)⟩
      rcases h : eCol.symm col with ⟨i, j, k⟩
      have hcol_e : col = eCol (i, j, k) := eCol.symm_apply_eq.1 h
      change (let (i', j', k') := eCol.symm col; eF.symm (lam * H₀ (e_i i') (e_i j')) k') = x col
      rw [h]; dsimp only
      rw [← hmat i j, eF.symm_apply_apply]; simp [matOf, hcol_e]
  have hnsH_len : (c2NullspaceZMod p nHVars (symRows ++ evalRows)).length = d0 := by
    rw [c2NullspaceZMod_length_eq_finrank_ker]
    exact (LinearEquiv.ofBijective φH hφH_bij).finrank_eq.symm.trans hFix_dim
  cases hns : c2NullspaceZMod p nHVars (symRows ++ evalRows) with
  | nil => rw [hns] at hnsH_len; simp at hnsH_len; omega
  | cons solH rest =>
    rw [hns] at hnsH_len
    have hsol_mem : solH ∈ c2NullspaceZMod p nHVars (symRows ++ evalRows) := by rw [hns]; simp
    have hsol_nz : solH ≠ 0 := fun h0 => by
      have hv := hsol_mem
      simp only [c2NullspaceZMod, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hv
      rcases hv with ⟨fc, -, hfc⟩
      have h1 := congrFun (hfc.trans h0) fc
      simp at h1
    have hsol_orth : ∀ row ∈ symRows ++ evalRows, ∑ j : Fin nHVars, row j * solH j = 0 :=
      c2NullspaceZMod_mem_orth (symRows ++ evalRows) hsol_mem
    obtain ⟨lam, hlam, hmat_sol⟩ := (hker_su_iff solH).1 hsol_orth
    have hlam_nz : lam ≠ 0 := fun h0 => hsol_nz (funext fun col => by
      rcases h : eCol.symm col with ⟨i, j, k⟩
      have hcol_e : col = eCol (i, j, k) := eCol.symm_apply_eq.1 h
      have h1 := hmat_sol i j; rw [h0, zero_mul] at h1
      have h2 : matOf solH i j = 0 := eF.injective (h1.trans he0.symm)
      simpa [matOf, hcol_e] using congrFun h2 k)
    let Hmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p := fun i j k =>
      let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < nHVars then solH ⟨idx, h⟩ else 0
    have hHmat_eq : ∀ i j : Fin a₀, Hmat i j = matOf solH i j := fun i j => funext fun k => by
      dsimp only [Hmat, matOf, eCol]; rw [dif_pos (hcol_lt i j k)]; rfl
    have hHmat_eF : ∀ i j : Fin a₀, eF (Hmat i j) = lam * H₀ (e_i i) (e_i j) := fun i j => by
      rw [hHmat_eq i j]; exact hmat_sol i j
    have hdet_nz : c2IsZeroQ (c2FQDet F a₀ Hmat) = false :=
      c2FQDet_ne_zero_of_no_orth F eF he0 he1 heAdd heMul heInv Hmat fun v hv => by
        by_contra hall; push Not at hall
        exact hv (hH₀.nondeg v fun u => by
          rw [hH₀.herm_symm, hH₀_exp]; rw [map_eq_zero]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi := hall i; simp_rw [hHmat_eF] at hi
          have hsum0 : ∑ j : Fin a₀, H₀ (e_i i) (e_i j) * v j = 0 :=
            mul_left_cancel₀ hlam_nz (by rw [Finset.mul_sum, mul_zero]; simpa [mul_assoc] using hi)
          calc ∑ j : Fin a₀, σ₀ (u i) * H₀ (e_i i) (e_i j) * v j = σ₀ (u i) * ∑ j : Fin a₀, H₀ (e_i i) (e_i j) * v j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by rw [hsum0, mul_zero])
    have hevalH_eF : ∀ v : Fin a₀ → Fin dQ → ZMod p,
        eF (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (sigma0 (v i)) (Hmat i j)) (v j)) =
          lam * H₀ (fun i => eF (v i)) (fun i => eF (v i)) := fun v => by
      change heLin _ = _; rw [map_sum, hH₀_exp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      change eF (c2FQMul F (c2FQMul F (sigma0 (v i)) (Hmat i j)) (v j)) = _
      rw [heMul, heMul, heFrob, hHmat_eF]; ring
    have hokAllIso : (a0.all fun v => v == src0 ||
        (c2IsZeroQ (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (sigma0 (coordsA v i)) (Hmat i j)) (coordsA v j)) ==
          r0.any (· == v))) = true := by
      refine List.all_eq_true.2 fun v hv => ?_
      by_cases hvs : v = src0; · simp [hvs]
      · simp only [beq_eq_false_iff_ne.2 hvs, Bool.false_or, beq_iff_eq]
        rw [Bool.eq_iff_iff, c2IsZeroQ_iff he0, hevalH_eF, mul_eq_zero, or_iff_right hlam_nz, List.any_eq_true]
        exact ⟨fun h0 => ⟨v, (hr0_iff v).2 ⟨hv, hvs, h0⟩, beq_self_eq_true v⟩,
          fun ⟨u, hu, heq⟩ => ((hr0_iff v).1 (beq_iff_eq.1 heq ▸ hu)).2.2⟩
    exact ⟨Hmat, lam, hlam_nz, hlam,
      c2RecoverPolarForm_su_eq F vecIdx idxVec r0 a0 saBig coordsA orb3 src0
        hr0_lt hmod2 hq_nil hdiv2 hns hnsH_len rfl hdet_nz hokAllIso,
      hHmat_eF⟩


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

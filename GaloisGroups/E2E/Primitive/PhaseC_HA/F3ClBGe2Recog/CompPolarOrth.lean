import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetAOrth
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompRescale
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarBase

/-!
# Stage 3 Completeness Part 2: `Ω` & `SU` Polar Form Recovery and `c2CheckPolarInN1`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Upper-triangular pair indexing (`qPairs` / `qVarIdx`) -/

lemma c2_qPairs_spec (a₀ : ℕ) :
    let nQVars := a₀ * (a₀ + 1) / 2
    let qVarIdx : ℕ → ℕ → ℕ := fun j k => j * (2 * a₀ - j + 1) / 2 + (k - j)
    let qPairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)
    qPairs.length = nQVars ∧
    (∀ j k : Fin a₀, j.1 ≤ k.1 → qVarIdx j.1 k.1 < nQVars ∧ qPairs[qVarIdx j.1 k.1]? = some (j, k)) ∧
    qPairs.Nodup := by
  classical
  set nQVars := a₀ * (a₀ + 1) / 2
  set qVarIdx : ℕ → ℕ → ℕ := fun j k => j * (2 * a₀ - j + 1) / 2 + (k - j)
  set qPairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)
  have hrow_len : ∀ (r : ℕ) (hr : r < a₀),
      (((List.finRange a₀).filter (r ≤ ·.1)).map fun k => ((⟨r, hr⟩ : Fin a₀), k)).length = a₀ - r := fun r hr => by
    rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange a₀).filter _)]
    have heq : ((List.finRange a₀).filter (r ≤ ·.1)).toFinset = Finset.univ.filter (fun x : Fin a₀ => r ≤ x.1) := by ext x; simp
    rw [heq]
    have hbij : (Finset.univ.filter (fun x : Fin a₀ => r ≤ x.1)).card = (Finset.range (a₀ - r)).card :=
      Finset.card_bij (fun x _ => x.1 - r) (fun x hx => by simp at hx ⊢; omega)
        (fun x₁ h₁ x₂ h₂ h => by simp at h₁ h₂; exact Fin.ext (by omega))
        (fun m hm => by simp at hm; exact ⟨⟨r + m, by omega⟩, by simp, Nat.add_sub_cancel_left r m⟩)
    rw [hbij, Finset.card_range]
  have hprefix : ∀ m : ℕ, m ≤ a₀ →
      (((List.finRange a₀).take m).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)).length =
        m * (2 * a₀ - m + 1) / 2 := fun m => by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have htake : (List.finRange a₀).take (m + 1) = (List.finRange a₀).take m ++ [⟨m, hm⟩] := by
        rw [List.take_succ, List.getElem?_eq_getElem (by simp; omega)]; simp [List.getElem_finRange]
      rw [htake, List.flatMap_append, List.length_append, ih (by omega), List.flatMap_singleton, hrow_len m hm]
      have he1 : 2 ∣ m * (2 * a₀ - m + 1) := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (2 * a₀ - (t + t) + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (a₀ - t), by zify [show 2 * t + 1 ≤ 2 * a₀ by omega, show t ≤ a₀ by omega]; ring⟩
      have he2 : 2 ∣ (m + 1) * (2 * a₀ - (m + 1) + 1) := by
        rcases Nat.even_or_odd (m + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (2 * a₀ - (m + 1) + 1), by rw [ht]; ring⟩
        · exact ⟨(m + 1) * (a₀ - t), by
            have hle : 2 * t + 1 ≤ a₀ := by omega
            have h2 : 2 * a₀ - (m + 1) + 1 = 2 * (a₀ - t) := by omega
            rw [h2]; ring⟩
      obtain ⟨k1, hk1⟩ := he1; obtain ⟨k2, hk2⟩ := he2
      have h2eq : 2 * k1 + 2 * (a₀ - m) = 2 * k2 := by
        rw [← hk1, ← hk2]
        zify [show m ≤ a₀ by omega, show m ≤ 2 * a₀ by omega, show m + 1 ≤ 2 * a₀ by omega]; ring
      rw [hk1, hk2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]; omega
  have hlen : qPairs.length = nQVars := by
    have h1 := hprefix a₀ le_rfl; rw [List.take_of_length_le (by simp)] at h1
    simpa [qPairs, nQVars, show 2 * a₀ - a₀ + 1 = a₀ + 1 by omega] using h1
  have hget : ∀ j k : Fin a₀, j.1 ≤ k.1 → qVarIdx j.1 k.1 < nQVars ∧ qPairs[qVarIdx j.1 k.1]? = some (j, k) := fun j k hjk => by
    have hsplit : List.finRange a₀ =
        (List.finRange a₀).take j.1 ++ [j] ++ (List.finRange a₀).drop (j.1 + 1) := by
      have h1 := List.take_append_drop j.1 (List.finRange a₀)
      have h2 : (List.finRange a₀).drop j.1 = j :: (List.finRange a₀).drop (j.1 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [j.2])]; simp
      rw [List.append_assoc, List.singleton_append, ← h2, h1]
    have hlen_pre := hprefix j.1 j.2.le
    have hrow_get : (((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·))[k.1 - j.1]? = some (j, k) := by
      have hfilt_eq : (List.finRange a₀).filter (j.1 ≤ ·.1) = (List.finRange a₀).drop j.1 := by
        have htd := (List.take_append_drop j.1 (List.finRange a₀)).symm
        conv_lhs => rw [htd]
        rw [List.filter_append]
        have htk : ((List.finRange a₀).take j.1).filter (j.1 ≤ ·.1) = [] :=
          List.filter_eq_nil_iff.2 fun x hx => by
            obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hx
            simp [List.getElem_finRange]; omega
        have hdr : ((List.finRange a₀).drop j.1).filter (j.1 ≤ ·.1) = (List.finRange a₀).drop j.1 :=
          List.filter_eq_self.2 fun x hx => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
            simp [List.getElem_drop, List.getElem_finRange]
        rw [htk, hdr, List.nil_append]
      rw [hfilt_eq, List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega)]
      simp [Nat.add_sub_of_le hjk]
    have hqp_eq : qPairs = ((List.finRange a₀).take j.1).flatMap (fun r => ((List.finRange a₀).filter (r.1 ≤ ·.1)).map (r, ·)) ++
        (((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)) ++
        ((List.finRange a₀).drop (j.1 + 1)).flatMap (fun r => ((List.finRange a₀).filter (r.1 ≤ ·.1)).map (r, ·)) := by
      have h1 := congrArg (List.flatMap fun r => ((List.finRange a₀).filter (r.1 ≤ ·.1)).map (r, ·)) hsplit
      simpa only [List.flatMap_append, List.flatMap_singleton] using h1
    have hidx_lt : qVarIdx j.1 k.1 < qPairs.length := by
      have hrow_j : (((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)).length = a₀ - j.1 := hrow_len j.1 j.2
      rw [hqp_eq, List.length_append, List.length_append, hlen_pre, hrow_j]
      simp only [qVarIdx]; omega
    refine ⟨hlen ▸ hidx_lt, ?_⟩
    conv_lhs => rw [hqp_eq]
    rw [List.append_assoc, List.getElem?_append_right (by rw [hlen_pre]; exact Nat.le_add_right _ _),
      hlen_pre, show qVarIdx j.1 k.1 - j.1 * (2 * a₀ - j.1 + 1) / 2 = k.1 - j.1 from by simp [qVarIdx],
      List.getElem?_append_left (by rw [hrow_len j.1 j.2]; omega), hrow_get]
  have hnd : qPairs.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun r _ => ((List.nodup_finRange a₀).filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
    exact (List.nodup_finRange a₀).pairwise_of_forall_ne fun r₁ _ r₂ _ hne =>
      List.disjoint_iff_ne.2 fun _ h1 _ h2 => by
        rcases List.mem_map.1 h1 with ⟨_, _, rfl⟩; rcases List.mem_map.1 h2 with ⟨_, _, rfl⟩
        exact fun heq => hne (Prod.mk.inj heq).1
  exact ⟨hlen, hget, hnd⟩

/-! ### Section 2: Completeness of `c2RecoverPolarForm` for `Ω` (`.orth`) -/

/-- Quadratic form expansion in coordinates: every quadratic form `Q` over `Fin a₀ → K` is uniquely
represented by its upper-triangular coefficients `(Q e_j, polarBilin Q e_j e_k)`. Works for ALL
characteristics including `p = 2`! -/
lemma c2_quad_expand {K : Type*} [Field K] {a₀ : ℕ}
    (Q : QuadraticForm K (Fin a₀ → K)) (u : Fin a₀ → K) :
    Q u = ∑ j : Fin a₀, ∑ k : Fin a₀,
      if j.1 = k.1 then Q (Pi.single j 1) * u j * u j
      else if j.1 < k.1 then QuadraticMap.polarBilin Q (Pi.single j 1) (Pi.single k 1) * u j * u k else 0 := by
  classical
  let e_i (j : Fin a₀) : Fin a₀ → K := Pi.single j 1
  have hu : u = ∑ j : Fin a₀, u j • e_i j := by ext k; simp [e_i, Finset.sum_apply, Pi.single_apply]
  have hQsum : ∀ s : Finset (Fin a₀),
      Q (∑ j ∈ s, u j • e_i j) = ∑ j ∈ s, Q (e_i j) * u j * u j +
        ∑ j ∈ s, ∑ k ∈ s, if j.1 < k.1 then QuadraticMap.polarBilin Q (e_i j) (e_i k) * u j * u k else 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hadd : Q (u a • e_i a + ∑ j ∈ s, u j • e_i j) =
          Q (u a • e_i a) + Q (∑ j ∈ s, u j • e_i j) + QuadraticMap.polarBilin Q (u a • e_i a) (∑ j ∈ s, u j • e_i j) := by
        have := QuadraticMap.polarBilin_apply_apply Q (u a • e_i a) (∑ j ∈ s, u j • e_i j)
        unfold QuadraticMap.polar at this; linear_combination -this
      rw [hadd, ih, QuadraticMap.map_smul, smul_eq_mul, map_sum, map_smul]
      simp_rw [LinearMap.smul_apply, map_smul, smul_eq_mul]
      rw [← Finset.mul_sum]
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hsplit : ∑ j ∈ s, ∑ k ∈ insert a s, (if j.1 < k.1 then QuadraticMap.polarBilin Q (e_i j) (e_i k) * u j * u k else 0) =
          (∑ j ∈ s, if j.1 < a.1 then QuadraticMap.polarBilin Q (e_i j) (e_i a) * u j * u a else 0) +
          ∑ j ∈ s, ∑ k ∈ s, if j.1 < k.1 then QuadraticMap.polarBilin Q (e_i j) (e_i k) * u j * u k else 0 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => Finset.sum_insert ha
      rw [hsplit, Finset.sum_insert ha, if_neg (lt_irrefl a.1), zero_add]
      have hpair : u a * ∑ j ∈ s, u j * QuadraticMap.polarBilin Q (e_i a) (e_i j) =
          (∑ k ∈ s, if a.1 < k.1 then QuadraticMap.polarBilin Q (e_i a) (e_i k) * u a * u k else 0) +
          (∑ j ∈ s, if j.1 < a.1 then QuadraticMap.polarBilin Q (e_i j) (e_i a) * u j * u a else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ a := fun h => ha (h ▸ hj)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · rw [if_neg (not_lt.2 hlt.le), if_pos hlt, zero_add,
            show QuadraticMap.polarBilin Q (e_i a) (e_i j) = QuadraticMap.polarBilin Q (e_i j) (e_i a) by
              simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]]; ring
        · rw [if_pos hgt, if_neg (not_lt.2 hgt.le), add_zero]; ring
      rw [hpair]; ring
  conv_lhs => rw [hu, hQsum Finset.univ]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  have hdiag : Q (e_i j) * u j * u j = ∑ k : Fin a₀, if j.1 = k.1 then Q (e_i j) * u j * u j else 0 := by
    rw [Finset.sum_eq_single j (fun k _ hk => if_neg (Fin.val_ne_of_ne hk.symm)) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  conv_lhs => rw [hdiag]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
  · simp only [ne_of_lt hlt, hlt, ↓reduceIte, zero_add]; rfl
  · simp only [heq, lt_irrefl, ↓reduceIte, add_zero]; rfl
  · simp only [ne_of_gt hgt, not_lt.2 (le_of_lt hgt), ↓reduceIte, add_zero]

private lemma c2RecoverPolarForm_orth_eq {n p e dQ a₀ : ℕ} (F : C2FQFieldData p dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (r0 a0 : List (Fin n)) (saBig : List (List (Fin n)))
    (coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p)
    (orb3 : List (List (Fin 3 ↪ Fin n))) (src0 : Fin n)
    (hr0_ne : r0.length ≠ a0.length - 1)
    (solQ : Fin (a₀ * (a₀ + 1) / 2) → Fin dQ → ZMod p)
    (hns : c2FQNullspace F (a₀ * (a₀ + 1) / 2)
      ((saBig.filterMap List.head?).map fun v varCol =>
        match ((List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·))[varCol.1]? with
        | none => fun _ => 0
        | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)) = [solQ])
    (Qmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p)
    (hQmat : Qmat = fun j k =>
      if j.1 ≤ k.1 then
        let idx := j.1 * (2 * a₀ - j.1 + 1) / 2 + (k.1 - j.1)
        if h : idx < a₀ * (a₀ + 1) / 2 then solQ ⟨idx, h⟩ else fun _ => 0
      else fun _ => 0)
    (polarB : Fin a₀ → Fin a₀ → Fin dQ → ZMod p)
    (hpolarB : polarB = fun j k =>
      if j == k then fun m => (2 : ZMod p) * Qmat j j m
      else if j.1 < k.1 then Qmat j k else Qmat k j)
    (hdet : c2IsZeroQ (c2FQDet F a₀ polarB) = false)
    (hok : (a0.all fun v => v == src0 ||
      (c2IsZeroQ (((List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)).foldl
        (fun acc ⟨j, k⟩ => let term := c2FQMul F (Qmat j k) (c2FQMul F (coordsA v j) (coordsA v k)); fun m => acc m + term m)
        (fun _ => 0)) == r0.any (· == v))) = true) :
    c2RecoverPolarForm F vecIdx idxVec r0 a0 saBig coordsA orb3 src0 =
      some { xType := .orth, spB := none, suH := none, omegaQ := some Qmat } := by
  subst hpolarB; subst hQmat
  unfold c2RecoverPolarForm; dsimp only
  rw [if_neg (by simp [hr0_ne])]
  erw [hns]; dsimp only
  rw [if_neg (by dsimp only at hdet hok; erw [hdet, hok]; decide)]

/-- Completeness of `c2RecoverPolarForm` for orthogonal groups (`Ω`, `26 ≤ a₀`, ALL primes including `p = 2`). -/
lemma c2RecoverPolarForm_complete_orth {n p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hdQ1 : 1 ≤ dQ) (ha0 : 26 ≤ a₀) (hb : 2 ≤ b)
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
    (Q₀ : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hQnd : (QuadraticMap.polarBilin Q₀).Nondegenerate)
    (ha0_iff : letI := alg; ∀ x : Fin n, x ∈ a0 ↔
      ∃ u : Fin a₀ → GaloisField p dQ, ι (vecIdx x) = u ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀))
    (hr0_iff : ∀ x : Fin n, x ∈ r0 ↔ x ∈ a0 ∧ x ≠ src0 ∧ Q₀ (fun i => eF (coordsA x i)) = 0)
    (hcoordsA : letI := alg; ∀ x ∈ a0,
      ι (vecIdx x) = (fun i => eF (coordsA x i)) ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀))
    (hsaBig_ne_sub : ∀ C ∈ saBig, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0)
    (hsaBig_cov : ∀ v ∈ r0, ∃ C ∈ saBig, v ∈ C ∧ ∀ h ∈ C.head?, ∃ c : GaloisField p dQ, c ≠ 0 ∧
      ∀ i : Fin a₀, eF (coordsA v i) = c * eF (coordsA h i)) :
    let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
    ∃ (Qmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p) (c : K_Q),
      c ≠ 0 ∧
      c2RecoverPolarForm F vecIdx idxVec r0 a0 saBig coordsA orb3 src0 =
        some { xType := .orth, spB := none, suH := none, omegaQ := some Qmat } ∧
      (∀ u : A, (∑ j : Fin a₀, ∑ k : Fin a₀, if j.1 ≤ k.1 then eF (Qmat j k) * u j * u k else 0) = c * Q₀ u) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  let B₀ := QuadraticMap.polarBilin Q₀
  let w₀ : B := Pi.single ⟨0, by omega⟩ 1
  have hw₀ : w₀ ≠ 0 := fun h => (one_ne_zero (α := K_q)) (by simpa [B, w₀] using congrFun h ⟨0, by omega⟩)
  have htmul_w0_inj : ∀ u₁ u₂ : A, u₁ ⊗ₜ[K_q] w₀ = u₂ ⊗ₜ[K_q] w₀ → u₁ = u₂ := fun u₁ u₂ h => funext fun i => by
    have h1 := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) i) ⟨0, by omega⟩
    rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at h1
    simpa [w₀] using h1
  let ptA (u : A) : Fin n := idxVec (ι.symm (u ⊗ₜ[K_q] w₀))
  have hptA_ι : ∀ u : A, ι (vecIdx (ptA u)) = u ⊗ₜ[K_q] w₀ := fun u => by simp [ptA, hiv]
  have hptA_in : ∀ u : A, ptA u ∈ a0 := fun u => (ha0_iff _).2 ⟨u, hptA_ι u⟩
  have hvecA_ptA : ∀ u : A, (fun i => eF (coordsA (ptA u) i)) = u := fun u =>
    htmul_w0_inj _ _ ((hcoordsA (ptA u) (hptA_in u)).symm.trans (hptA_ι u))
  have hptA_0 : ptA 0 = src0 := by
    apply (Equiv.mk vecIdx idxVec hvi hiv).injective; change vecIdx (ptA 0) = vecIdx src0
    rw [hsrc0_zero]; apply ι.injective; rw [hptA_ι, TensorProduct.zero_tmul, map_zero]
  have hptA_inj : Function.Injective ptA := fun u₁ u₂ h =>
    htmul_w0_inj u₁ u₂ ((hptA_ι u₁).symm.trans ((congrArg (fun z => ι (vecIdx z)) h).trans (hptA_ι u₂)))
  -- `r0.length < a0.length - 1` since `e + f` is nonsingular (`Q₀ (e + f) = 1 ≠ 0`)!
  obtain ⟨e0, f0, _, _, he0_s, hf0_s, hef0_1⟩ := c2_quad_hyp_in_perp Q₀ hQnd ∅ (by simp; omega)
  have hns_val : Q₀ (e0 + f0) = 1 := by
    have h1 := QuadraticMap.polarBilin_apply_apply Q₀ e0 f0; unfold QuadraticMap.polar at h1
    linear_combination -h1 + he0_s + hf0_s + hef0_1
  have hns_nz : e0 + f0 ≠ 0 := fun h0 => one_ne_zero (by rw [← hns_val, h0, map_zero])
  have hr0_lt : r0.length ≠ a0.length - 1 := by
    have hsub : r0.toFinset ⊂ a0.toFinset.erase src0 := Finset.ssubset_iff_subset_ne.2
      ⟨fun x hx => Finset.mem_erase.2 ⟨(hr0_iff x).1 (List.mem_toFinset.1 hx) |>.2.1,
         List.mem_toFinset.2 ((hr0_iff x).1 (List.mem_toFinset.1 hx)).1⟩, fun heq => by
        have hmem : ptA (e0 + f0) ∈ a0.toFinset.erase src0 := Finset.mem_erase.2
          ⟨fun h => hns_nz (hptA_inj (h.trans hptA_0.symm)), List.mem_toFinset.2 (hptA_in _)⟩
        rw [← heq, List.mem_toFinset, hr0_iff, hvecA_ptA] at hmem
        exact one_ne_zero (hns_val.symm.trans hmem.2.2)⟩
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
  -- Build quadratic form `mkQ x` from `x : Fin nQVars → K_Q`
  let mkQ (x : Fin nQVars → K_Q) : QuadraticForm K_Q A :=
    { toFun := fun u => ∑ j : Fin a₀, ∑ k : Fin a₀,
        if h : j.1 ≤ k.1 then x ⟨qVarIdx j.1 k.1, (hqP_get j k h).1⟩ * u j * u k else 0
      toFun_smul := fun c u => by
        simp only [A, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      exists_companion' := ⟨LinearMap.mk₂ K_Q
        (fun u v => ∑ j : Fin a₀, ∑ k : Fin a₀,
          if h : j.1 ≤ k.1 then x ⟨qVarIdx j.1 k.1, (hqP_get j k h).1⟩ * (u j * v k + u k * v j) else 0)
        (fun u₁ u₂ v => by
          simp only [A, Pi.add_apply]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
        (fun c u v => by
          simp only [A, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
        (fun u v₁ v₂ => by
          simp only [A, Pi.add_apply]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
        (fun c u v => by
          simp only [A, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring),
      fun u v => by
        simp only [A, Pi.add_apply, LinearMap.mk₂_apply]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring⟩ }
  -- `∑ col, eF (qRow v col) * x col = mkQ x (vecA v)`!
  have hqRow_eval : ∀ (v : Fin n) (x : Fin nQVars → K_Q),
      ∑ col : Fin nQVars, eF (match qPairs[col.1]? with
        | none => fun _ => 0
        | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)) * x col =
      mkQ x (fun i => eF (coordsA v i)) := fun v x => by
    let pairT := {pr : Fin a₀ × Fin a₀ // pr.1.1 ≤ pr.2.1}
    let fIdx : pairT → Fin nQVars := fun p => ⟨qVarIdx p.1.1.1 p.1.2.1, (hqP_get p.1.1 p.1.2 p.2).1⟩
    have hfIdx_bij : Function.Bijective fIdx := by
      refine ⟨fun p₁ p₂ h => ?_, fun col => ?_⟩
      · have h1 := (hqP_get p₁.1.1 p₁.1.2 p₁.2).2; have h2 := (hqP_get p₂.1.1 p₂.1.2 p₂.2).2
        have hval : qVarIdx p₁.1.1.1 p₁.1.2.1 = qVarIdx p₂.1.1.1 p₂.1.2.1 := congrArg Fin.val h
        dsimp only [qVarIdx] at hval h1; rw [hval] at h1
        exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
      · have hlt : col.1 < qPairs.length := hqP_len.symm ▸ col.2
        let pr := qPairs[col.1]'hlt
        have hpr_le : pr.1.1 ≤ pr.2.1 := by
          have hm : pr ∈ qPairs := List.getElem_mem hlt
          simp [qPairs] at hm; rcases hm with ⟨a, b, hab, heq⟩; rw [← heq]; exact hab
        have h1 := (hqP_get pr.1 pr.2 hpr_le).2
        have h2 : qPairs[col.1]? = some pr := List.getElem?_eq_getElem hlt
        have heq_idx : qVarIdx pr.1.1 pr.2.1 = col.1 := by
          have hget1 : qPairs[qVarIdx pr.1.1 pr.2.1]'(hqP_len.symm ▸ (hqP_get pr.1 pr.2 hpr_le).1) = pr :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h1)
          exact (List.Nodup.getElem_inj_iff hqP_nd).1 hget1
        exact ⟨⟨pr, hpr_le⟩, Fin.ext heq_idx⟩
    let eQ : pairT ≃ Fin nQVars := Equiv.ofBijective fIdx hfIdx_bij
    rw [← Equiv.sum_comp eQ]
    change ∑ p : pairT, eF (match qPairs[qVarIdx p.1.1.1 p.1.2.1]? with
        | none => fun _ => 0
        | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)) * x (fIdx p) =
      ∑ j : Fin a₀, ∑ k : Fin a₀, if h : j.1 ≤ k.1 then x ⟨qVarIdx j.1 k.1, (hqP_get j k h).1⟩ * eF (coordsA v j) * eF (coordsA v k) else 0
    have hrhs : (∑ j : Fin a₀, ∑ k : Fin a₀, if h : j.1 ≤ k.1 then x ⟨qVarIdx j.1 k.1, (hqP_get j k h).1⟩ * eF (coordsA v j) * eF (coordsA v k) else 0) =
        ∑ p : pairT, x (fIdx p) * eF (coordsA v p.1.1) * eF (coordsA v p.1.2) := by
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_subset (Finset.filter_subset (fun pr : Fin a₀ × Fin a₀ => pr.1.1 ≤ pr.2.1) Finset.univ)
        (fun pr _ hnot => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot; exact dif_neg hnot)]
      symm
      refine Finset.sum_bij (fun p _ => p.1) (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun pr hpr => ⟨⟨pr, (Finset.mem_filter.1 hpr).2⟩, Finset.mem_univ _, rfl⟩)
        (fun p _ => by rw [dif_pos p.2])
    rw [hrhs]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [qVarIdx, qPairs]; rw [(hqP_get p.1.1 p.1.2 p.2).2]; dsimp only; rw [heMul]; ring
  -- True solution `x₀` representing `Q₀`
  let e_i (j : Fin a₀) : A := Pi.single j 1
  let x₀ : Fin nQVars → K_Q := fun col =>
    match qPairs[col.1]? with
    | none => 0
    | some (j, k) => if j = k then Q₀ (e_i j) else B₀ (e_i j) (e_i k)
  have hmkQ_x₀ : ∀ u : A, mkQ x₀ u = Q₀ u := fun u => by
    rw [c2_quad_expand Q₀ u]; change ∑ j : Fin a₀, ∑ k : Fin a₀, _ = _
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
    · rw [dif_pos hlt.le, if_neg (ne_of_lt hlt), if_pos hlt]
      dsimp only [x₀, qVarIdx, qPairs]; rw [(hqP_get j k hlt.le).2]; dsimp only
      rw [if_neg (Fin.ne_of_val_ne (ne_of_lt hlt))]
    · have hjk : j = k := Fin.ext heq; subst hjk
      rw [dif_pos le_rfl, if_pos rfl]
      dsimp only [x₀, qVarIdx, qPairs]; rw [(hqP_get j j le_rfl).2]; dsimp only; rw [if_pos rfl]
    · rw [dif_neg (not_le.2 hgt), if_neg (ne_of_gt hgt), if_neg (not_lt.2 hgt.le)]
  have hx₀_nz : x₀ ≠ 0 := fun h0 => one_ne_zero (by
    rw [← hns_val, ← hmkQ_x₀]; change ∑ j : Fin a₀, ∑ k : Fin a₀, _ = 0
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by split_ifs <;> simp [h0])
  -- Uniqueness of quadratic form vanishing on all `Q₀`-singular vectors (ALL primes including `p = 2`!)
  have hquad_uniq : ∀ Q' : QuadraticForm K_Q A, (∀ u : A, Q₀ u = 0 → Q' u = 0) → ∃ c : K_Q, Q' = c • Q₀ := by
    intro Q' hQ'0
    let B' := QuadraticMap.polarBilin Q'
    let c : K_Q := B' e0 f0
    let Q'' : QuadraticForm K_Q A := Q' - c • Q₀
    let B'' := QuadraticMap.polarBilin Q''
    have hQ''0 : ∀ u : A, Q₀ u = 0 → Q'' u = 0 := fun u hu => by
      change Q' u - c * Q₀ u = 0; rw [hu, hQ'0 u hu, mul_zero, sub_zero]
    have hB''_eq : ∀ u v : A, B'' u v = B' u v - c * B₀ u v := fun u v => by
      change Q'' (u + v) - Q'' u - Q'' v = (Q' (u + v) - Q' u - Q' v) - c * (Q₀ (u + v) - Q₀ u - Q₀ v)
      change (Q' (u + v) - c * Q₀ (u + v)) - (Q' u - c * Q₀ u) - (Q' v - c * Q₀ v) = _; ring
    have hQ''e : Q'' e0 = 0 := hQ''0 e0 he0_s
    have hQ''f : Q'' f0 = 0 := hQ''0 f0 hf0_s
    have hB''ef : B'' e0 f0 = 0 := by rw [hB''_eq, hef0_1]; simp [c]
    have hB''_sing : ∀ w : A, B₀ e0 w = 0 → B₀ f0 w = 0 → Q₀ w = 0 → B'' e0 w = 0 ∧ B'' f0 w = 0 := fun w hwe hwf hw0 => by
      have h1 : Q₀ (e0 + w) = 0 := by have := QuadraticMap.polarBilin_apply_apply Q₀ e0 w; unfold QuadraticMap.polar at this; linear_combination -this + he0_s + hw0 + hwe
      have h2 : Q₀ (f0 + w) = 0 := by have := QuadraticMap.polarBilin_apply_apply Q₀ f0 w; unfold QuadraticMap.polar at this; linear_combination -this + hf0_s + hw0 + hwf
      have h3 := QuadraticMap.polarBilin_apply_apply Q'' e0 w; unfold QuadraticMap.polar at h3
      have h4 := QuadraticMap.polarBilin_apply_apply Q'' f0 w; unfold QuadraticMap.polar at h4
      exact ⟨by linear_combination h3 + hQ''0 _ h1 - hQ''e - hQ''0 w hw0,
             by linear_combination h4 + hQ''0 _ h2 - hQ''f - hQ''0 w hw0⟩
    have hB''_perp : ∀ w : A, B₀ e0 w = 0 → B₀ f0 w = 0 → B'' e0 w = 0 ∧ B'' f0 w = 0 := fun w hwe hwf => by
      -- Write `w = (w + e' - Q₀ w • f') + (-e') + (Q₀ w • f')` (3 `Q₀`-singular vectors in `{e0, f0}^⊥`)!
      obtain ⟨e', f', he'S, hf'S, he'_s, hf'_s, hef'_1⟩ :=
        c2_quad_hyp_in_perp Q₀ hQnd ({e0, f0, w} : Finset A) (by
          have hcard : ({e0, f0, w} : Finset A).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
          omega)
      have he'e : B₀ e0 e' = 0 := he'S e0 (by simp)
      have he'f : B₀ f0 e' = 0 := he'S f0 (by simp)
      have he'w : B₀ w e' = 0 := he'S w (by simp)
      have hf'e : B₀ e0 f' = 0 := hf'S e0 (by simp)
      have hf'f : B₀ f0 f' = 0 := hf'S f0 (by simp)
      have hf'w : B₀ w f' = 0 := hf'S w (by simp)
      let s1 : A := w + e' - Q₀ w • f'
      have hs1_0 : Q₀ s1 = 0 := by
        have hadd : ∀ x y : A, Q₀ (x + y) = Q₀ x + Q₀ y + B₀ x y := fun x y => by
          have := QuadraticMap.polarBilin_apply_apply Q₀ x y; unfold QuadraticMap.polar at this; linear_combination -this
        rw [show s1 = (w + e') + (-Q₀ w) • f' by simp [s1, sub_eq_add_neg], hadd, hadd,
          QuadraticMap.map_smul, map_add, LinearMap.add_apply, map_smul, smul_eq_mul, map_smul, smul_eq_mul,
          he'_s, hf'_s, he'w, hf'w, hef'_1]; simp
      have hs1 := hB''_sing s1 (by simp [s1, hwe, he'e, hf'e]) (by simp [s1, hwf, he'f, hf'f]) hs1_0
      have hs2 := hB''_sing (-e') (by simp [he'e]) (by simp [he'f]) (by simp [he'_s])
      have hs3 := hB''_sing (Q₀ w • f') (by simp [hf'e]) (by simp [hf'f]) (by simp [QuadraticMap.map_smul, hf'_s])
      have hw_sum : w = s1 + (-e') + Q₀ w • f' := by simp [s1]; abel
      exact ⟨by rw [hw_sum, map_add, map_add, hs1.1, hs2.1, hs3.1, add_zero, add_zero],
             by rw [hw_sum, map_add, map_add, hs1.2, hs2.2, hs3.2, add_zero, add_zero]⟩
    have hQ''_perp : ∀ w : A, B₀ e0 w = 0 → B₀ f0 w = 0 → Q'' w = 0 := fun w hwe hwf => by
      have haddQ : ∀ (Q : QuadraticForm K_Q A) (x y : A), Q (x + y) = Q x + Q y + QuadraticMap.polarBilin Q x y := fun Q x y => by
        have := QuadraticMap.polarBilin_apply_apply Q x y; unfold QuadraticMap.polar at this; linear_combination -this
      have hsymQ : ∀ (Q : QuadraticForm K_Q A) (x y : A), QuadraticMap.polarBilin Q x y = QuadraticMap.polarBilin Q y x := fun Q x y => by
        simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
      let u : A := e0 + w + (-Q₀ w) • f0
      have hu_s : Q₀ u = 0 := by
        rw [haddQ Q₀, haddQ Q₀, QuadraticMap.map_smul, map_add, LinearMap.add_apply, map_smul, smul_eq_mul, map_smul, smul_eq_mul,
          he0_s, hf0_s, hwe, hef0_1, hsymQ Q₀ w f0, hwf]; simp
      have hu'' : Q'' u = 0 := hQ''0 u hu_s
      rw [haddQ Q'', haddQ Q'', QuadraticMap.map_smul, map_add, LinearMap.add_apply, map_smul, smul_eq_mul, map_smul, smul_eq_mul,
        hQ''e, hQ''f, (hB''_perp w hwe hwf).1, hB''ef, hsymQ Q'' w f0, (hB''_perp w hwe hwf).2] at hu''
      simpa using hu''
    refine ⟨c, QuadraticMap.ext fun x => sub_eq_zero.1 ?_⟩
    change Q'' x = 0
    have hee0 : B₀ e0 e0 = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← two_smul K_Q e0, QuadraticMap.map_smul, he0_s]; simp
    have hff0 : B₀ f0 f0 = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← two_smul K_Q f0, QuadraticMap.map_smul, hf0_s]; simp
    have hfe0 : B₀ f0 e0 = 1 := by
      rw [show B₀ f0 e0 = B₀ e0 f0 by simp [B₀, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm], hef0_1]
    let w : A := x - B₀ f0 x • e0 - B₀ e0 x • f0
    have hef0 : B₀ e0 f0 = 1 := hef0_1
    have hwe : B₀ e0 w = 0 := by simp [w, map_sub, map_smul, smul_eq_mul, hee0, hef0]
    have hwf : B₀ f0 w = 0 := by simp [w, map_sub, map_smul, smul_eq_mul, hfe0, hff0]
    have hx_eq : x = (B₀ f0 x • e0 + B₀ e0 x • f0) + w := by dsimp only [w]; abel
    have haddQ : ∀ x y : A, Q'' (x + y) = Q'' x + Q'' y + B'' x y := fun x y => by
      have := QuadraticMap.polarBilin_apply_apply Q'' x y; unfold QuadraticMap.polar at this; linear_combination -this
    rw [hx_eq, haddQ, haddQ, QuadraticMap.map_smul, QuadraticMap.map_smul, hQ''e, hQ''f, hQ''_perp w hwe hwf,
      map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hB''ef,
      map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      (hB''_perp w hwe hwf).1, (hB''_perp w hwe hwf).2]
    simp
  -- Kernel of `qRows` is exact 1D line `K_Q • x₀`!
  have hker_iff : ∀ x : Fin nQVars → K_Q, (∀ row ∈ qRows, ∑ j : Fin nQVars, eF (row j) * x j = 0) ↔ ∃ c : K_Q, x = c • x₀ := by
    intro x; constructor
    · intro horth
      have hvan : ∀ u : A, Q₀ u = 0 → mkQ x u = 0 := fun u hu => by
        by_cases hu0 : u = 0; · subst hu0; simp
        have hr : ptA u ∈ r0 := (hr0_iff _).2 ⟨hptA_in u, fun h => hu0 (hptA_inj (h.trans hptA_0.symm)), by rwa [hvecA_ptA]⟩
        obtain ⟨C, hC, hmem, hhd⟩ := hsaBig_cov (ptA u) hr
        cases hCe : C with
        | nil => exact absurd hCe (hsaBig_ne_sub C hC).1
        | cons h tl =>
          have hh_rep : h ∈ reps := List.mem_filterMap.2 ⟨C, hC, by simp [hCe]⟩
          obtain ⟨c, hc_nz, hceq⟩ := hhd h (by simp [hCe])
          have h1 := horth _ (List.mem_map.2 ⟨h, hh_rep, rfl⟩)
          rw [hqRow_eval h x] at h1
          have hueq : u = c • (fun i => eF (coordsA h i)) := funext fun i => by
            have := hceq i; rwa [congrFun (hvecA_ptA u) i] at this
          rw [hueq, QuadraticMap.map_smul, h1, smul_zero]
      obtain ⟨c, hc⟩ := hquad_uniq (mkQ x) hvan
      refine ⟨c, funext fun col => ?_⟩
      have hlt : col.1 < qPairs.length := hqP_len.symm ▸ col.2
      let pr := qPairs[col.1]'hlt
      have hpr_le : pr.1.1 ≤ pr.2.1 := by have hm : pr ∈ qPairs := List.getElem_mem hlt; simp [qPairs] at hm; rcases hm with ⟨a, b, hab, heq⟩; rw [← heq]; exact hab
      have hcol_eq : qVarIdx pr.1.1 pr.2.1 = col.1 := by
        have hget1 : qPairs[qVarIdx pr.1.1 pr.2.1]'(hqP_len.symm ▸ (hqP_get pr.1 pr.2 hpr_le).1) = pr :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (hqP_get pr.1 pr.2 hpr_le).2)
        exact (List.Nodup.getElem_inj_iff hqP_nd).1 hget1
      have hmk_e : ∀ j : Fin a₀, mkQ x (e_i j) = x ⟨qVarIdx j.1 j.1, (hqP_get j j le_rfl).1⟩ := fun j => by
        change ∑ a : Fin a₀, ∑ b : Fin a₀, _ = _
        rw [Finset.sum_eq_single j (fun a _ ha => Finset.sum_eq_zero fun b _ => by split_ifs <;> simp [e_i, Pi.single_eq_of_ne ha])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single j (fun b _ hb => by split_ifs <;> simp [e_i, Pi.single_eq_of_ne hb])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [e_i]
      by_cases hjeq : pr.1 = pr.2
      · have h1 := congrArg (fun Q : QuadraticForm K_Q A => Q (e_i pr.1)) hc
        rw [hmk_e pr.1] at h1
        have hidx : (⟨qVarIdx pr.1.1 pr.1.1, (hqP_get pr.1 pr.1 le_rfl).1⟩ : Fin nQVars) = col := Fin.ext (by rw [← hcol_eq, hjeq])
        rw [hidx] at h1
        simpa [x₀, List.getElem?_eq_getElem hlt, pr, hjeq, Pi.smul_apply, smul_eq_mul] using h1
      · have hlt_pr : pr.1.1 < pr.2.1 := lt_of_le_of_ne hpr_le (Fin.val_ne_of_ne hjeq)
        have h1 : QuadraticMap.polarBilin (mkQ x) (e_i pr.1) (e_i pr.2) = c * B₀ (e_i pr.1) (e_i pr.2) := by
          change mkQ x (e_i pr.1 + e_i pr.2) - mkQ x (e_i pr.1) - mkQ x (e_i pr.2) =
            c * (Q₀ (e_i pr.1 + e_i pr.2) - Q₀ (e_i pr.1) - Q₀ (e_i pr.2))
          rw [hc]; simp only [QuadraticMap.smul_apply, smul_eq_mul]; ring
        have hmk_b : QuadraticMap.polarBilin (mkQ x) (e_i pr.1) (e_i pr.2) = x col := by
          change mkQ x (e_i pr.1 + e_i pr.2) - mkQ x (e_i pr.1) - mkQ x (e_i pr.2) = x col
          rw [hmk_e pr.1, hmk_e pr.2]
          have hsum_e : mkQ x (e_i pr.1 + e_i pr.2) =
              x ⟨qVarIdx pr.1.1 pr.1.1, (hqP_get pr.1 pr.1 le_rfl).1⟩ +
              x ⟨qVarIdx pr.2.1 pr.2.1, (hqP_get pr.2 pr.2 le_rfl).1⟩ + x col := by
            change ∑ a : Fin a₀, ∑ b : Fin a₀, _ = _
            have hadd_A : ∀ (u v : A) (k : Fin a₀), (u + v) k = u k + v k := fun _ _ _ => rfl
            have h0 : ∀ a : Fin a₀, a ≠ pr.1 → a ≠ pr.2 →
                (∑ b : Fin a₀, if h : a.1 ≤ b.1 then x ⟨qVarIdx a.1 b.1, (hqP_get a b h).1⟩ * (e_i pr.1 + e_i pr.2) a * (e_i pr.1 + e_i pr.2) b else 0) = 0 :=
              fun a ha1 ha2 => Finset.sum_eq_zero fun b _ => by split_ifs <;> simp [hadd_A, e_i, Pi.single_eq_of_ne ha1, Pi.single_eq_of_ne ha2]
            rw [Finset.sum_eq_add pr.1 pr.2 hjeq (fun a _ h1 => h0 a h1.1 h1.2) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
            have hs1 : (∑ b : Fin a₀, if h : pr.1.1 ≤ b.1 then x ⟨qVarIdx pr.1.1 b.1, (hqP_get pr.1 b h).1⟩ * (e_i pr.1 + e_i pr.2) pr.1 * (e_i pr.1 + e_i pr.2) b else 0) =
                x ⟨qVarIdx pr.1.1 pr.1.1, (hqP_get pr.1 pr.1 le_rfl).1⟩ + x col := by
              rw [Finset.sum_eq_add pr.1 pr.2 hjeq (fun b _ hb => by split_ifs <;> simp [hadd_A, e_i, Pi.single_eq_of_ne hb.1, Pi.single_eq_of_ne hb.2])
                (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
              simp [hadd_A, e_i, Pi.single_eq_of_ne hjeq, Pi.single_eq_of_ne (Ne.symm hjeq), not_lt.2 (Fin.le_def.2 hpr_le),
                show (⟨qVarIdx pr.1.1 pr.2.1, (hqP_get pr.1 pr.2 hpr_le).1⟩ : Fin nQVars) = col from Fin.ext hcol_eq]
            have hs2 : (∑ b : Fin a₀, if h : pr.2.1 ≤ b.1 then x ⟨qVarIdx pr.2.1 b.1, (hqP_get pr.2 b h).1⟩ * (e_i pr.1 + e_i pr.2) pr.2 * (e_i pr.1 + e_i pr.2) b else 0) =
                x ⟨qVarIdx pr.2.1 pr.2.1, (hqP_get pr.2 pr.2 le_rfl).1⟩ := by
              rw [Finset.sum_eq_single pr.2 (fun b _ hb2 => by
                by_cases hb1 : b = pr.1
                · subst hb1; rw [dif_neg (not_le.2 hlt_pr)]
                · split_ifs <;> simp [hadd_A, e_i, Pi.single_eq_of_ne hb1, Pi.single_eq_of_ne hb2])
                (fun h => absurd (Finset.mem_univ _) h)]
              simp [hadd_A, e_i, Pi.single_eq_of_ne (Ne.symm hjeq)]
            rw [hs1, hs2]; ring
          rw [hsum_e]; ring
        rw [hmk_b] at h1
        simpa [x₀, List.getElem?_eq_getElem hlt, pr, hjeq, Pi.smul_apply, smul_eq_mul] using h1
    · rintro ⟨c, rfl⟩ row hrow
      rcases List.mem_map.1 hrow with ⟨v, hv, rfl⟩
      rw [hqRow_eval v (c • x₀)]
      have hsm : mkQ (c • x₀) (fun i => eF (coordsA v i)) = c * mkQ x₀ (fun i => eF (coordsA v i)) := by
        change ∑ j : Fin a₀, ∑ k : Fin a₀, _ = c * ∑ j : Fin a₀, ∑ k : Fin a₀, _
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring
      rw [hsm, hmkQ_x₀]
      rcases List.mem_filterMap.1 hv with ⟨C, hC, hhd⟩
      have hv_r0 : v ∈ r0 := (hsaBig_ne_sub C hC).2 v (List.mem_of_head? hhd)
      rw [((hr0_iff v).1 hv_r0).2.2, mul_zero]
  have hns_len : (c2FQNullspace F nQVars qRows).length = 1 := by
    rw [c2FQNullspace_length_eq_finrank_ker F eF he0 heAdd heMul heInv qRows]
    let Ker : Submodule K_Q (Fin nQVars → K_Q) :=
      { carrier := {v | ∀ row ∈ qRows, ∑ j : Fin nQVars, eF (row j) * v j = 0}
        zero_mem' := fun _ _ => by simp
        add_mem' := fun ha hb r hr => by simp [mul_add, Finset.sum_add_distrib, ha r hr, hb r hr]
        smul_mem' := fun c v ha r hr => by
          simp only [Pi.smul_apply, smul_eq_mul]
          calc ∑ j : Fin nQVars, eF (r j) * (c * v j) = c * ∑ j : Fin nQVars, eF (r j) * v j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by rw [ha r hr, mul_zero] }
    have hsp : Ker = Submodule.span K_Q {x₀} := by
      ext v; change (∀ row ∈ qRows, ∑ j : Fin nQVars, eF (row j) * v j = 0) ↔ v ∈ Submodule.span K_Q {x₀}
      rw [hker_iff v, Submodule.mem_span_singleton]; exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
    exact (congrArg (fun S : Submodule K_Q (Fin nQVars → K_Q) => Module.finrank K_Q S) hsp).trans
      (finrank_span_singleton (K := K_Q) hx₀_nz)
  obtain ⟨solQ, hsol_eq⟩ := List.length_eq_one_iff.1 hns_len
  obtain ⟨hsol_orth, ⟨j0, hj0⟩, _⟩ := c2FQNullspace_singleton_spec he0 he1 heAdd heMul heInv qRows hsol_eq
  obtain ⟨c, hc_sol⟩ := (hker_iff fun j => eF (solQ j)).1 hsol_orth
  have hc_nz : c ≠ 0 := fun h0 => hj0 (by have := congrFun hc_sol j0; simp [h0] at this; exact this)
  let Qmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p := fun j k =>
    if j.1 ≤ k.1 then let idx := qVarIdx j.1 k.1; if h : idx < nQVars then solQ ⟨idx, h⟩ else fun _ => 0 else fun _ => 0
  let polarB : Fin a₀ → Fin a₀ → Fin dQ → ZMod p := fun j k =>
    if j == k then fun m => (2 : ZMod p) * Qmat j j m else if j.1 < k.1 then Qmat j k else Qmat k j
  have hQmat_eF : ∀ j k : Fin a₀, j.1 ≤ k.1 → eF (Qmat j k) = c * (if j = k then Q₀ (e_i j) else B₀ (e_i j) (e_i k)) := fun j k hjk => by
    dsimp only [Qmat]
    rw [if_pos hjk, dif_pos (hqP_get j k hjk).1]
    have h1 := congrFun hc_sol ⟨qVarIdx j.1 k.1, (hqP_get j k hjk).1⟩
    have hx0 : x₀ ⟨qVarIdx j.1 k.1, (hqP_get j k hjk).1⟩ = if j = k then Q₀ (e_i j) else B₀ (e_i j) (e_i k) := by
      dsimp only [x₀]
      cases hq : qPairs[qVarIdx j.1 k.1]? with
      | none => rw [(hqP_get j k hjk).2] at hq; cases hq
      | some pr => rw [(hqP_get j k hjk).2] at hq; cases hq; rfl
    exact h1.trans (show (c • x₀) ⟨qVarIdx j.1 k.1, (hqP_get j k hjk).1⟩ = _ from by
      change c * x₀ ⟨qVarIdx j.1 k.1, (hqP_get j k hjk).1⟩ = _; rw [hx0])
  have hQmat_sum : ∀ u : A, (∑ j : Fin a₀, ∑ k : Fin a₀, if j.1 ≤ k.1 then eF (Qmat j k) * u j * u k else 0) = c * Q₀ u := fun u => by
    rw [c2_quad_expand Q₀ u, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
    · rw [if_pos hlt.le, if_neg (ne_of_lt hlt), if_pos hlt, hQmat_eF j k hlt.le, if_neg (Fin.ne_of_val_ne (ne_of_lt hlt))]; ring
    · have hjk : j = k := Fin.ext heq; subst hjk
      rw [if_pos le_rfl, if_pos rfl, hQmat_eF j j le_rfl, if_pos rfl]; ring
    · rw [if_neg (not_le.2 hgt), if_neg (ne_of_gt hgt), if_neg (not_lt.2 hgt.le), mul_zero]
  have hpolarB_eF : ∀ j k : Fin a₀, eF (polarB j k) = c * B₀ (e_i j) (e_i k) := fun j k => by
    dsimp only [polarB]
    rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
    · simp only [beq_eq_false_iff_ne.2 (Fin.ne_of_val_ne (ne_of_lt hlt)), Bool.false_eq_true, ↓reduceIte, hlt]
      rw [hQmat_eF j k hlt.le, if_neg (Fin.ne_of_val_ne (ne_of_lt hlt))]
    · have hjk : j = k := Fin.ext heq; subst hjk
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [heSmul, hQmat_eF j j le_rfl, if_pos rfl]
      have hBjj : B₀ (e_i j) (e_i j) = (2 : K_Q) * Q₀ (e_i j) := by
        change Q₀ (e_i j + e_i j) - Q₀ (e_i j) - Q₀ (e_i j) = _
        rw [← two_smul K_Q (e_i j), QuadraticMap.map_smul, smul_eq_mul]; ring
      rw [hBjj, map_ofNat]; ring
    · simp only [beq_eq_false_iff_ne.2 (Fin.ne_of_val_ne (ne_of_gt hgt)), Bool.false_eq_true, ↓reduceIte, not_lt.2 hgt.le]
      rw [hQmat_eF k j hgt.le, if_neg (Fin.ne_of_val_ne (ne_of_lt hgt))]
      congr 1; change Q₀ (e_i k + e_i j) - Q₀ (e_i k) - Q₀ (e_i j) = Q₀ (e_i j + e_i k) - Q₀ (e_i j) - Q₀ (e_i k)
      rw [add_comm (e_i k), sub_right_comm]
  have hdet_nz : c2IsZeroQ (c2FQDet F a₀ polarB) = false :=
    c2FQDet_ne_zero_of_no_orth F eF he0 he1 heAdd heMul heInv polarB fun v hv => by
      by_contra hall; push Not at hall
      exact hv (hQnd.2 v fun u => by
        have hsmul_A : ∀ (r : K_Q) (w : A) (k : Fin a₀), (r • w) k = r * w k := fun _ _ _ => rfl
        have hu_e : u = ∑ i : Fin a₀, u i • e_i i := funext fun k => by
          change u k = (∑ i : Fin a₀, (u i • e_i i : Fin a₀ → K_Q)) k
          rw [Finset.sum_apply]; simp [hsmul_A, e_i, Pi.single_apply]
        have hv_e : v = ∑ j : Fin a₀, v j • e_i j := funext fun k => by
          change v k = (∑ j : Fin a₀, (v j • e_i j : Fin a₀ → K_Q)) k
          rw [Finset.sum_apply]; simp [hsmul_A, e_i, Pi.single_apply]
        rw [hu_e, hv_e]; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        calc ∑ i : Fin a₀, v i * ∑ x : Fin a₀, u x * B₀ (e_i x) (e_i i)
            = ∑ i : Fin a₀, ∑ x : Fin a₀, u x * (B₀ (e_i x) (e_i i) * v i) := by
                refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ x : Fin a₀, ∑ i : Fin a₀, u x * (B₀ (e_i x) (e_i i) * v i) := Finset.sum_comm
          _ = ∑ x : Fin a₀, u x * ∑ i : Fin a₀, B₀ (e_i x) (e_i i) * v i := by
                refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          _ = 0 := Finset.sum_eq_zero fun x _ => by
                have hx := hall x; simp_rw [hpolarB_eF] at hx
                have hsum0 : ∑ i : Fin a₀, B₀ (e_i x) (e_i i) * v i = 0 :=
                  mul_left_cancel₀ hc_nz (by rw [Finset.mul_sum, mul_zero]; simpa [mul_assoc] using hx)
                rw [hsum0, mul_zero])
  have hevalQ_eF : ∀ v : Fin a₀ → Fin dQ → ZMod p,
      eF (qPairs.foldl (fun acc ⟨j, k⟩ => let term := c2FQMul F (Qmat j k) (c2FQMul F (v j) (v k)); fun m => acc m + term m) (fun _ => 0)) =
        c * Q₀ (fun i => eF (v i)) := fun v => by
    have hfold : ∀ (l : List (Fin a₀ × Fin a₀)) (acc : Fin dQ → ZMod p),
        eF (l.foldl (fun a ⟨j, k⟩ => let term := c2FQMul F (Qmat j k) (c2FQMul F (v j) (v k)); fun m => a m + term m) acc) =
          eF acc + (l.map fun ⟨j, k⟩ => eF (Qmat j k) * eF (v j) * eF (v k)).sum := fun l => by
      induction l with
      | nil => intro acc; simp
      | cons pr rest ih =>
        intro acc; rw [List.foldl_cons, ih, heAdd, heMul, heMul, List.map_cons, List.sum_cons]; ring
    have hsum_toF : ∀ (l : List (Fin a₀ × Fin a₀)), l.Nodup →
        (l.map fun pr => eF (Qmat pr.1 pr.2) * eF (v pr.1) * eF (v pr.2)).sum =
          ∑ pr ∈ l.toFinset, eF (Qmat pr.1 pr.2) * eF (v pr.1) * eF (v pr.2) := fun l => by
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hnd; rcases List.nodup_cons.1 hnd with ⟨hnt, hnd'⟩
        rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hnt), ih hnd']
    rw [hfold, he0, zero_add, hsum_toF qPairs hqP_nd, ← hQmat_sum (fun i => eF (v i)), ← Fintype.sum_prod_type',
      ← Finset.sum_filter (p := fun pr : Fin a₀ × Fin a₀ => pr.1.1 ≤ pr.2.1)]
    have hto : qPairs.toFinset = Finset.univ.filter (fun pr : Fin a₀ × Fin a₀ => pr.1.1 ≤ pr.2.1) := by
      ext pr; simp only [qPairs, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
      exact ⟨fun ⟨a, b, hab, h⟩ => by cases h; exact hab, fun h => ⟨pr.1, pr.2, h, rfl⟩⟩
    rw [hto]
  have hokAllSing : (a0.all fun v => v == src0 ||
      (c2IsZeroQ (qPairs.foldl (fun acc ⟨j, k⟩ => let term := c2FQMul F (Qmat j k) (c2FQMul F (coordsA v j) (coordsA v k));
        fun m => acc m + term m) (fun _ => 0)) == r0.any (· == v))) = true := by
    refine List.all_eq_true.2 fun v hv => ?_
    by_cases hvs : v = src0
    · simp [hvs]
    · simp only [beq_eq_false_iff_ne.2 hvs, Bool.false_or, beq_iff_eq]
      rw [Bool.eq_iff_iff, c2IsZeroQ_iff he0, hevalQ_eF, mul_eq_zero, or_iff_right hc_nz, List.any_eq_true]
      exact ⟨fun h0 => ⟨v, (hr0_iff v).2 ⟨hv, hvs, h0⟩, beq_self_eq_true v⟩,
        fun ⟨u, hu, heq⟩ => ((hr0_iff v).1 (beq_iff_eq.1 heq ▸ hu)).2.2⟩
  refine ⟨Qmat, c, hc_nz, c2RecoverPolarForm_orth_eq F vecIdx idxVec r0 a0 saBig coordsA orb3 src0
    hr0_lt solQ ?_ Qmat ?_ polarB ?_ hdet_nz ?_, hQmat_sum⟩
  · have hqP_eq : ((List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)) = qPairs := by
      refine List.flatMap_congr fun j _ => congrArg (List.map (j, ·)) (List.filter_congr fun k _ => ?_)
      by_cases h : j.1 ≤ k.1 <;> simp [h]
    exact hqP_eq.symm ▸ hsol_eq
  · first
    | rfl
    | (funext j k; dsimp only [Qmat, qVarIdx, nQVars];
       by_cases h1 : j.1 ≤ k.1
       · by_cases h2 : j.1 * (2 * a₀ - j.1 + 1) / 2 + (k.1 - j.1) < a₀ * (a₀ + 1) / 2 <;> simp [h1, h2]
       · simp [h1])
  · first
    | rfl
    | (funext j k; dsimp only [polarB];
       by_cases h1 : j = k
       · simp [h1]
       · by_cases h2 : j.1 < k.1 <;> simp [h1, h2, beq_eq_false_iff_ne.2 h1])
  · have hqP_eq : ((List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)) = qPairs := by
      refine List.flatMap_congr fun j _ => congrArg (List.map (j, ·)) (List.filter_congr fun k _ => ?_)
      by_cases h : j.1 ≤ k.1 <;> simp [h]
    refine List.all_eq_true.2 fun v hv => ?_
    have h1 := List.all_eq_true.1 hokAllSing v hv
    rw [hqP_eq]
    simpa only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] using h1


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

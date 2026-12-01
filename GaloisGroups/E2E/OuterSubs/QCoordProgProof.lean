import GaloisGroups.E2E.OuterSubs.QCoordProg

/-!
# Family (Q): correctness of the computable coordinatization

This module proves `coordFastQ_exists_good` for the program of `QCoordProg`.  The pieces:

* `findQDim_eq`: the dimension search recovers `d` from the model cardinality;
* `gsBasis_spec_pairSwap`: the basis search returns a family whose Gram matrix is the partner
  involution `pairSwap d` (the statement that the executed `gsBasis` returns `pairSwap`);
* the Gram computations: `BD` of the partner matrix is the pairing of the two coordinate systems,
  is nondegenerate, and the program's defect vector `u₀` is the pairing vector of the defect;
* the label search inverts the complex coordinate map, and the program's permutation is the one
  produced by `exists_coordPerm_mem`.

Uncharged local work: none (proof layer).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.NumberTheoryProg
open QBil QF2 QCoordMap QPol QCoord

namespace QCoordBasis

/-- **The basis search returns the partner involution `pairSwap d`.**  This is the statement about
the executed `gsBasis` (the existential partner of `gsBasis_spec` is fixed to `pairSwap d`). -/
theorem gsBasis_spec_pairSwap {n d : ℕ} {R : Fin n → GaloisGroups.E2E.V2 d} {c : ZMod 2}
    {cp : Fin n → Fin n → Fin n → Fin n → Bool} (o : Fin n)
    (hR : Function.Injective R)
    (hcp : ∀ a b e f : Fin n, cp a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ R f = R a + R b + R e))
    (himg : ∀ v : GaloisGroups.E2E.V2 d, (∃ y, R y = v) ↔ Q0 d v = c)
    (hd : 2 ≤ d) :
    ∃ b : Fin (2 * d) → Fin n × Fin n,
      gsBasis cp o d = some b ∧
        ∀ i j, pqB (bf cp o) (b i) (b j) = if j = pairSwap d i then 1 else 0 := by
  classical
  obtain ⟨bb, hgs, hfam⟩ := gsAux_spec (d := d) (R := R) (c := c) (cp := cp) (o := o)
    hR hcp himg hd d le_rfl
  refine ⟨(fun i => if (finPairEquiv d i).2 = 0 then bb.1 (finPairEquiv d i).1
      else bb.2 (finPairEquiv d i).1), ?_, ?_⟩
  · rw [gsBasis, hgs]; rfl
  · intro i j
    have hri : (finPairEquiv d i).1.1 < d := (finPairEquiv d i).1.2
    have hrj : (finPairEquiv d j).1.1 < d := (finPairEquiv d j).1.2
    have hfamij := hfam (finPairEquiv d i).1 (finPairEquiv d j).1 hri hrj
    simp only [Vp, BLin_apply] at hfamij
    have hvec : ∀ x : Fin (2 * d),
        Vp R (if (finPairEquiv d x).2 = 0 then bb.1 (finPairEquiv d x).1
          else bb.2 (finPairEquiv d x).1) =
        (if (finPairEquiv d x).2 = 0 then Vp R (bb.1 (finPairEquiv d x).1)
          else Vp R (bb.2 (finPairEquiv d x).1)) := by
      intro x; split_ifs <;> rfl
    rw [pqBf_spec hR hcp himg]
    dsimp only
    simp only [Vp] at hvec ⊢
    rw [hvec i, hvec j]
    have hsw := pairSwap_iff d i j
    rcases fin2_eq_zero_or_one (finPairEquiv d i).2 with hi0 | hi1 <;>
      rcases fin2_eq_zero_or_one (finPairEquiv d j).2 with hj0 | hj1
    · rw [if_pos hi0, if_pos hj0, hfamij.1]
      rw [if_neg (fun h => by
        have h2 := (hsw.1 h).2
        rw [hj0, hi0] at h2
        exact absurd h2 (by decide))]
    · have h1j : ¬ (finPairEquiv d j).2 = 0 := by rw [hj1]; decide
      rw [if_pos hi0, if_neg h1j, hfamij.2.1]
      by_cases hrr : (finPairEquiv d i).1 = (finPairEquiv d j).1
      · rw [if_pos hrr, if_pos (hsw.2 ⟨hrr.symm, by rw [hj1, hi0]; decide⟩)]
      · rw [if_neg hrr, if_neg (fun h => hrr (hsw.1 h).1.symm)]
    · have h1i : ¬ (finPairEquiv d i).2 = 0 := by rw [hi1]; decide
      rw [if_neg h1i, if_pos hj0, hfamij.2.2.1]
      by_cases hrr : (finPairEquiv d i).1 = (finPairEquiv d j).1
      · rw [if_pos hrr, if_pos (hsw.2 ⟨hrr.symm, by rw [hj0, hi1]; decide⟩)]
      · rw [if_neg hrr, if_neg (fun h => hrr (hsw.1 h).1.symm)]
    · have h1i : ¬ (finPairEquiv d i).2 = 0 := by rw [hi1]; decide
      have h1j : ¬ (finPairEquiv d j).2 = 0 := by rw [hj1]; decide
      rw [if_neg h1i, if_neg h1j, hfamij.2.2.2]
      rw [if_neg (fun h => by
        have h2 := (hsw.1 h).2
        rw [hj1, hi1] at h2
        exact absurd h2 (by decide))]

end QCoordBasis

namespace QProg

/-! ### The dimension search -/

theorem two_pow_add_self (n : ℕ) : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by
  rw [← two_mul, mul_comm, ← pow_succ]

theorem qplus_eq (k : ℕ) (hk : 1 ≤ k) :
    qplus k = 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  unfold qplus
  have he : k - 1 + k = 2 * k - 1 := by omega
  rw [Nat.mul_add, Nat.mul_one, ← pow_add, he]

theorem qminus_eq (k : ℕ) (hk : 1 ≤ k) :
    qminus k = 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  unfold qminus
  have he : k - 1 + k = 2 * k - 1 := by omega
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_add, he]

theorem qplus_mono {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    qplus k ≤ qplus l := by
  have hl : 1 ≤ l := le_trans hk hkl
  rw [qplus_eq k hk, qplus_eq l hl]
  refine Nat.add_le_add ?_ ?_
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem qminus_mono {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    qminus k ≤ qminus l := by
  unfold qminus
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hkl) 1)

theorem qminus_lt_qplus (k : ℕ) (hk : 1 ≤ k) : qminus k < qplus k := by
  rw [qminus_eq k hk, qplus_eq k hk]
  have h1 : 2 ^ (2 * k - 1) - 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.sub_le _ _
  have h2 : 0 < 2 ^ (k - 1) := by positivity
  omega

theorem qplus_lt_succ (k : ℕ) (hk : 1 ≤ k) : qplus k < qplus (k + 1) := by
  rw [qplus_eq k hk, qplus_eq (k + 1) (by omega)]
  have h1 : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1) = 2 ^ (2 * k) := by
    rw [two_pow_add_self, show 2 * k - 1 + 1 = 2 * k from by omega]
  have h5 : 2 ^ (2 * k) < 2 ^ (2 * (k + 1) - 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h6 : 0 ≤ 2 ^ (k + 1 - 1) := by positivity
  omega

theorem qminus_lt_succ (k : ℕ) (hk : 1 ≤ k) : qminus k < qminus (k + 1) := by
  rw [qminus_eq k hk, qminus_eq (k + 1) (by omega)]
  rw [Nat.lt_sub_iff_add_lt]
  have h1 : 2 ^ (2 * k - 1) - 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.sub_le _ _
  have h3 : 2 ^ (k + 1 - 1) ≤ 2 ^ (2 * k - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1) = 2 ^ (2 * k) := by
    rw [two_pow_add_self, show 2 * k - 1 + 1 = 2 * k from by omega]
  have h5 : 2 ^ (2 * k) < 2 ^ (2 * (k + 1) - 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem qplus_lt_qminus_succ (k : ℕ) (hk : 1 ≤ k) :
    qplus k < qminus (k + 1) := by
  rw [qplus_eq k hk, qminus_eq (k + 1) (by omega)]
  rw [Nat.lt_sub_iff_add_lt]
  rcases eq_or_lt_of_le hk with hk1 | hk2
  · subst hk1
    norm_num
  · have h3 : 2 ^ (k + 1) ≤ 2 ^ (2 * k - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1) = 2 ^ (2 * k) := by
      rw [two_pow_add_self, show 2 * k - 1 + 1 = 2 * k from by omega]
    have h5 : 2 ^ (2 * k) < 2 ^ (2 * (k + 1) - 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h6 : 2 ^ (k - 1) + 2 ^ (k + 1 - 1) ≤ 2 ^ (k + 1) := by
      have h7 : 2 ^ (k - 1) ≤ 2 ^ (k + 1 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h8 : 2 ^ (k + 1 - 1) + 2 ^ (k + 1 - 1) = 2 ^ (k + 1) := by
        rw [two_pow_add_self, show k + 1 - 1 + 1 = k + 1 from by omega]
      omega
    omega

/-- **The dimension is recovered from the model cardinality.** -/
theorem findQDim_eq {n d : ℕ} (hd : 4 ≤ d)
    (hn : qplus d = n ∨ qminus d = n) :
    findQDim n = d := by
  -- every solution in the range is `d`
  have hsol : ∀ k, 1 ≤ k → (qplus k = n ∨ qminus k = n) → k = d := by
    intro k hk hkn
    rcases lt_trichotomy k d with hlt | heq | hgt
    · exfalso
      have hd1 : 1 ≤ d - 1 := by omega
      have hqm : qminus d ≤ n := by
        rcases hn with h | h
        · rw [← h]; exact le_of_lt (qminus_lt_qplus d (by omega))
        · rw [← h]
      have h1 : qplus k < n := by
        have h2 : qplus k ≤ qplus (d - 1) := qplus_mono hk (by omega)
        have h3 : qplus (d - 1) < qminus d := by
          have h4 := qplus_lt_qminus_succ (d - 1) hd1
          rwa [show d - 1 + 1 = d from by omega] at h4
        omega
      have h4 : qminus k < n := by
        have h5 : qminus k ≤ qminus (d - 1) := qminus_mono hk (by omega)
        have h6 : qminus (d - 1) < qminus d := by
          have h7 := qminus_lt_succ (d - 1) hd1
          rwa [show d - 1 + 1 = d from by omega] at h7
        omega
      rcases hkn with h | h <;> omega
    · exact heq
    · exfalso
      have hkd : d + 1 ≤ k := by omega
      have hqm : n ≤ qplus d := by
        rcases hn with h | h
        · rw [← h]
        · rw [← h]; exact le_of_lt (qminus_lt_qplus d (by omega))
      have h1 : n < qplus k := by
        have h2 : qplus (d + 1) ≤ qplus k := qplus_mono (by omega) hkd
        have h3 : qminus (d + 1) ≤ qplus (d + 1) :=
          le_of_lt (qminus_lt_qplus (d + 1) (by omega))
        have h4 : qplus d < qminus (d + 1) := qplus_lt_qminus_succ d (by omega)
        omega
      have h5 : n < qminus k := by
        have h6 : qminus (d + 1) ≤ qminus k := qminus_mono (by omega) hkd
        have h4 : qplus d < qminus (d + 1) := qplus_lt_qminus_succ d (by omega)
        omega
      rcases hkn with h | h <;> omega
  -- `d` is in the search range
  have hmem : d ∈ List.range (Nat.log 2 n + 3) := by
    rw [List.mem_range]
    have hnlow : 2 ^ (2 * d - 2) ≤ n := by
      rcases hn with h | h
      · rw [← h, qplus_eq d (by omega)]
        have h1 : 2 ^ (2 * d - 2) ≤ 2 ^ (2 * d - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 0 ≤ 2 ^ (d - 1) := by positivity
        omega
      · rw [← h, qminus_eq d (by omega)]
        have h0 : 2 ^ (d - 1) ≤ 2 ^ (2 * d - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.le_sub_iff_add_le h0]
        have h1 : 2 ^ (2 * d - 2) + 2 ^ (d - 1) ≤ 2 ^ (2 * d - 1) := by
          have h2 : 2 ^ (2 * d - 2) + 2 ^ (2 * d - 2) = 2 ^ (2 * d - 1) := by
            rw [two_pow_add_self, show 2 * d - 2 + 1 = 2 * d - 1 from by omega]
          have h3 : 2 ^ (d - 1) ≤ 2 ^ (2 * d - 2) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact h1
    have hlog : 2 * d - 2 ≤ Nat.log 2 n := by
      apply Nat.le_log_of_pow_le (by norm_num) hnlow
    omega
  -- unfold the search
  unfold findQDim
  rcases hf : (List.range (Nat.log 2 n + 3)).find? (fun k =>
      decide (1 ≤ k) && (decide (qplus k = n) || decide (qminus k = n))) with _ | k
  · exfalso
    have h := List.find?_eq_none.1 hf d hmem
    have hp : (decide (1 ≤ d) && (decide (qplus d = n) || decide (qminus d = n))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by rcases hn with h | h <;> simp [h]⟩
    rw [hp] at h
    exact absurd h (by decide)
  · have hkpred := List.find?_some hf
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hkpred
    have hkd : k = d := hsol k hkpred.1 hkpred.2
    subst hkd
    rfl

/-! ### The model cardinality -/

theorem card_model {n d : ℕ} {ε : ℤ} (hd : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε) :
    qplus d = n ∨ qminus d = n := by
  have hcard : Nat.card (OmegaEps (stdSympF2 d) d ε) = n := by
    rw [← Nat.card_congr ι]
    simp
  rcases hε with rfl | rfl
  · left
    rw [← hcard]
    simpa [qplus] using (card_omegaPlus hd).symm
  · right
    rw [← hcard]
    simpa [qminus] using (card_omegaMinus hd).symm

/-! ### The partner matrix -/

/-- The partner matrix of `pairSwap d`. -/
def PairG (d : ℕ) : Fin (2 * d) → Fin (2 * d) → ZMod 2 :=
  fun i j => if j = QCoordBasis.pairSwap d i then 1 else 0

theorem pairSwap_eq_iff {d : ℕ} (i j : Fin (2 * d)) :
    (i = QCoordBasis.pairSwap d j) ↔ (j = QCoordBasis.pairSwap d i) := by
  constructor
  · intro h; rw [h, QCoordBasis.pairSwap_invol]
  · intro h; rw [h, QCoordBasis.pairSwap_invol]

theorem pairG_comm (d : ℕ) (i j : Fin (2 * d)) : PairG d i j = PairG d j i := by
  unfold PairG
  by_cases h : j = QCoordBasis.pairSwap d i
  · rw [if_pos h, if_pos ((pairSwap_eq_iff i j).2 h)]
  · rw [if_neg h, if_neg (fun e => h ((pairSwap_eq_iff i j).1 e))]

theorem BD_pairG_single_single {d : ℕ} (k j : Fin (2 * d)) :
    BD (PairG d) (Pi.single k 1) (Pi.single j 1) =
      if k = QCoordBasis.pairSwap d j then 1 else 0 := by
  rw [BD_basis]
  unfold PairG
  rcases lt_trichotomy k j with h | h | h
  · rw [if_pos h]
    by_cases hkj : k = QCoordBasis.pairSwap d j
    · rw [if_pos hkj, if_pos ((pairSwap_eq_iff j k).2 hkj)]
    · rw [if_neg hkj, if_neg (fun e => hkj ((pairSwap_eq_iff j k).1 e))]
  · rw [h]
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _),
      if_neg (fun e => QCoordBasis.pairSwap_ne d j e.symm)]
  · rw [if_neg (not_lt.2 h.le), if_pos h]

theorem BD_pairG_apply_single {d : ℕ} (u : Fin (2 * d) → ZMod 2) (j : Fin (2 * d)) :
    BD (PairG d) u (Pi.single j 1) = u (QCoordBasis.pairSwap d j) := by
  have hu : u = ∑ k, u k • Pi.single k 1 := (QCoord.sum_single_apply u).symm
  conv_lhs => rw [hu]
  rw [map_sum]
  rw [show (∑ k, (BD (PairG d)) (u k • Pi.single k 1)) (Pi.single j 1) =
      ∑ k, (BD (PairG d)) (u k • Pi.single k 1) (Pi.single j 1) from
    LinearMap.sum_apply Finset.univ _ _]
  trans ∑ k, u k * (if k = QCoordBasis.pairSwap d j then 1 else 0)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, BD_pairG_single_single]
  · rw [Finset.sum_eq_single (QCoordBasis.pairSwap d j)]
    · rw [if_pos rfl, mul_one]
    · intro k _ hk
      rw [if_neg hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem BD_pairG_nondegenerate (d : ℕ) : (BD (PairG d)).Nondegenerate := by
  refine BD_nondegenerate_of (Gm := PairG d) ?_
  intro u hu
  have hex : ∃ i, u i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hu
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  exact ⟨Pi.single (QCoordBasis.pairSwap d i) 1, by
    rw [BD_pairG_apply_single, QCoordBasis.pairSwap_invol]
    exact hi⟩

/-- **The Gram form of the partner matrix is the coordinate pairing.** -/
theorem BD_gram_eq_form {n d : ℕ}
    {cp : Fin n → Fin n → Fin n → Fin n → Bool} {o : Fin n}
    {R : Fin n → GaloisGroups.E2E.V2 d} {b : Fin (2 * d) → Fin n × Fin n}
    {M : GaloisGroups.E2E.V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2)}
    (hM : ∀ i, M (Vp R (b i)) = Pi.single i 1)
    (hpq : ∀ i j, pqB (bf cp o) (b i) (b j) =
      stdSympF2 d (Vp R (b i)) (Vp R (b j)))
    (hG : ∀ i j, pqB (bf cp o) (b i) (b j) =
      if j = QCoordBasis.pairSwap d i then 1 else 0) :
    BD (fun i j => pqB (bf cp o) (b i) (b j)) =
      (BLin d).comp
        (M.symm : (Fin (2 * d) → ZMod 2) →ₗ[ZMod 2] GaloisGroups.E2E.V2 d)
        (M.symm : (Fin (2 * d) → ZMod 2) →ₗ[ZMod 2] GaloisGroups.E2E.V2 d) := by
  have hGP : (fun i j => pqB (bf cp o) (b i) (b j)) = PairG d :=
    funext fun i => funext fun j => hG i j
  rw [hGP]
  refine LinearMap.BilinForm.ext_basis (b := Pi.basisFun (ZMod 2) (Fin (2 * d))) ?_
  intro i j
  rw [Pi.basisFun_apply, Pi.basisFun_apply, BD_pairG_single_single]
  rw [LinearMap.BilinForm.comp_apply, BLin_apply]
  have h1 : M.symm (Pi.single i 1) = Vp R (b i) := by
    rw [← hM i, LinearEquiv.symm_apply_apply]
  have h2 : M.symm (Pi.single j 1) = Vp R (b j) := by
    rw [← hM j, LinearEquiv.symm_apply_apply]
  change (if i = QCoordBasis.pairSwap d j then 1 else 0) =
    stdSympF2 d (M.symm (Pi.single i 1)) (M.symm (Pi.single j 1))
  rw [h1, h2, ← hpq i j, hG i j]
  by_cases h : i = QCoordBasis.pairSwap d j
  · rw [if_pos h, if_pos ((pairSwap_eq_iff i j).1 h)]
  · rw [if_neg h, if_neg (fun e => h ((pairSwap_eq_iff i j).2 e))]

/-- **The defect vector of the program.**  If `u₀ i` is the defect of the `i`-th partner basis
vector, then `BD G u₀` is the defect functional. -/
theorem BD_u0_eq {d : ℕ} (Gc : Fin (2 * d) → Fin (2 * d) → ZMod 2)
    (hG : ∀ i j, Gc i j = if j = QCoordBasis.pairSwap d i then 1 else 0)
    (D : (Fin (2 * d) → ZMod 2) → ZMod 2)
    (hDadd : ∀ x y, D (x + y) = D x + D y)
    (hD0 : D 0 = 0)
    (hDsmul : ∀ (a : ZMod 2) (x : Fin (2 * d) → ZMod 2), D (a • x) = a • D x)
    (u₀ : Fin (2 * d) → ZMod 2)
    (hu₀ : ∀ i, u₀ i = D (fun k => if k = QCoordBasis.pairSwap d i then 1 else 0)) :
    ∀ w, BD Gc u₀ w = D w := by
  have hGP : Gc = PairG d := funext fun i => funext fun j => hG i j
  have hu₀' : ∀ j, u₀ j = D (Pi.single (QCoordBasis.pairSwap d j) 1) := by
    intro j
    rw [hu₀ j]
    congr 1
    funext k
    simp [Pi.single_apply]
  have hbasis : ∀ j, BD Gc u₀ (Pi.single j 1) = D (Pi.single j 1) := by
    intro j
    rw [hGP, BD_pairG_apply_single, hu₀', QCoordBasis.pairSwap_invol]
  have hzero : ∀ w, BD Gc u₀ w + D w = 0 := by
    intro w
    refine QCoord.additive_eq_zero_of_single (fun z => BD Gc u₀ z + D z) ?_ ?_ ?_ w
    · intro a b
      simp only [LinearMap.map_add, hDadd]
      abel
    · simp [hD0]
    · intro i
      rw [hbasis i]
      exact QCoord.z2_self _
  intro w
  exact QCoord.z2_add_cancel _ _ (hzero w)

/-- **A nondegenerate coordinate pairing gives unique pairing vectors.** -/
theorem BC_ext {d : ℕ} {MC : GaloisGroups.E2E.V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2)}
    {u u' : Fin (2 * d) → ZMod 2}
    (h : ∀ v, QIso2.BC MC u v = QIso2.BC MC u' v) : u = u' := by
  have h1 : MC.symm u = MC.symm u' := by
    apply B_nondeg
    intro x
    have hx := h (MC x)
    simpa [QIso2.BC, LinearEquiv.symm_apply_apply] using hx
  exact MC.symm.injective h1

/-- **The label search inverts the coordinate map.** -/
theorem labelQ_spec {n : ℕ} [NeZero n] {m : ℕ} (cc : Fin n → (Fin m → ZMod 2))
    {v : Fin m → ZMod 2} (h : ∃ y, cc y = v) :
    cc (labelQ cc v) = v := by
  obtain ⟨y, hy⟩ := h
  have his : ((List.finRange n).find? (fun y => decide (cc y = v))).isSome := by
    rw [List.find?_isSome]
    exact ⟨y, List.mem_finRange y, by simp [hy]⟩
  unfold labelQ
  rcases hf : (List.finRange n).find? (fun y => decide (cc y = v)) with _ | y'
  · simp [hf] at his
  · have hpred := List.find?_some hf
    simp only [decide_eq_true_eq] at hpred
    simp [hf, hpred]

/-! ### The point-set indicator -/

/-- **The indicator of the coordinate point set is the translated quadratic form.** -/
theorem indicator_eq_translated {n d m : ℕ} {ε : ℤ}
    {R : Fin n → GaloisGroups.E2E.V2 d} {o : Fin n}
    {M : GaloisGroups.E2E.V2 d ≃ₗ[ZMod 2] (Fin m → ZMod 2)}
    {cc : Fin n → (Fin m → ZMod 2)}
    (hcc : ∀ x, cc x = M (R x + R o))
    (himg : ∀ v : GaloisGroups.E2E.V2 d, (∃ y, R y = v) ↔ Q0 d v = cEps ε) :
    ∀ v, (if ∃ x, cc x = v then (0 : ZMod 2) else 1) =
      Q0 d (M.symm v + R o) + Q0 d (R o) := by
  intro v
  have hQ : Q0 d (R o) = cEps ε := (himg (R o)).1 ⟨o, rfl⟩
  have hcc' : ∀ x, cc x = M (R x - R o) := by
    intro x
    rw [hcc x, sub_V2]
  have hlev : ∀ u, (∃ x, R x = u + R o) ↔ Q0 d (u + R o) = Q0 d (R o) := by
    intro u
    rw [himg (u + R o), hQ]
  have h := QForm.qPoint_levelSet (d := d) (c := Q0 d (R o)) hcc' hlev (M.symm v)
  simpa using h

end QProg

open QProg

/-! ### The correctness theorem -/

set_option maxHeartbeats 4000000 in
theorem coordFastQ_exists_good {f : ℤ[X]} [NeZero f.natDegree] {ℓ ℓ' : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))}
    {d : ℕ} {ε : ℤ} (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {ι : Fin f.natDegree ≃ OmegaEps (stdSympF2 d) d ε}
    (hGι : tr ι (GalLab f ℓ) = Sp2dOmega d ε)
    (hgenA : genGroup gA = GalLab f ℓ)
    (lit : Literature)
    {O3 R3 : List (List (Finset (Fin f.natDegree)))}
    {outT3 resT3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    {outT4 resT4 : List (List (Fin 4 ↪ Fin f.natDegree))}
    (hO3 : OrbitOK (GalLab f ℓ) O3) (hR3 : OrbitOK (GalLab f ℓ') R3)
    (houtT3 : TupOK 3 (GalLab f ℓ) outT3) (houtT4 : TupOK 4 (GalLab f ℓ) outT4)
    (hresT3 : TupOK 3 (GalLab f ℓ') resT3) (hresT4 : TupOK 4 (GalLab f ℓ') resT4) :
    ∃ ιp : Perm (Fin f.natDegree),
      coordFastQ O3 R3 outT3 resT3 outT4 resT4 = some ιp ∧
        ιp * relab ℓ ℓ' ∈ genGroup gA := by
  classical
  have hd1 : 1 ≤ d := by omega
  let n := f.natDegree
  let o : Fin n := dflt
  let cpC : Fin n → Fin n → Fin n → Fin n → Bool := complB outT3 outT4
  let cpR : Fin n → Fin n → Fin n → Fin n → Bool := complB resT3 resT4
  let Rc : Fin n → V2 d := fun x => Rv hd1 hε ι x
  let Rr : Fin n → V2 d := fun x => Rv hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) x
  have hdim : findQDim n = d := findQDim_eq hd (card_model hd1 hε ι)
  -- the two basis searches
  have hG' : tr ((relab ℓ ℓ')⁻¹.trans ι) (GalLab f ℓ') = Sp2dOmega d ε :=
    QInst.tr_relab (ℓ := ℓ) (ℓ' := ℓ') hGι
  obtain ⟨bC, hbC, hsympC⟩ :=
    QCoordBasis.gsBasis_spec_pairSwap (o := o) (R := Rc) (c := cEps ε) (cp := cpC)
      (fun x y h => Rv_inj hd1 hε ι h)
      (fun a b e f => complB_strong hd hε hGι houtT3 houtT4 a b e f)
      (himg_complex hd1 hε ι) (by omega)
  obtain ⟨bR, hbR, hsympR⟩ :=
    QCoordBasis.gsBasis_spec_pairSwap (o := o) (R := Rr) (c := cEps ε) (cp := cpR)
      (fun x y h => Rv_inj hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) h)
      (fun a b e f => complB_strong hd hε hG' hresT3 hresT4 a b e f)
      (himg_complex hd1 hε ((relab ℓ ℓ')⁻¹.trans ι)) (by omega)
  -- the Gram matrices
  let Gc : Fin (2 * d) → Fin (2 * d) → ZMod 2 := gramQ cpC o (2 * d) bC
  let Gr : Fin (2 * d) → Fin (2 * d) → ZMod 2 := gramQ cpR o (2 * d) bR
  have hGcP : Gc = PairG d := funext fun i => funext fun j => hsympC i j
  have hGrP : Gr = PairG d := funext fun i => funext fun j => hsympR i j
  have hGcn : (BD Gc).Nondegenerate := by rw [hGcP]; exact BD_pairG_nondegenerate d
  have hGrn : (BD Gr).Nondegenerate := by rw [hGrP]; exact BD_pairG_nondegenerate d
  obtain ⟨T, hTfind⟩ := Y2Coord.findIsom2_isSome (Gc := Gc) (Gr := Gr) hGcn hGrn
  obtain ⟨hTiso, hTbij, hTadd, hTsmul⟩ :=
    Y2Coord.findIsom2_spec (Gc := Gc) (Gr := Gr) hTfind hGcn hGrn
  -- the two coordinate packages
  obtain ⟨MC, hccC, hccCinj⟩ :=
    QInst2.exists_coordPackC (G := GalLab f ℓ) (outT3 := outT3) (outT4 := outT4)
      (ι := ι) hd hε hGι houtT3 houtT4 (b := bC) (τ := QCoordBasis.pairSwap d)
      (QCoordBasis.pairSwap_invol d) (QCoordBasis.pairSwap_ne d) o hsympC
  obtain ⟨MR, hccR, hccRinj⟩ :=
    QInst2.exists_coordPackR (f := f) (ℓ := ℓ) (ℓ' := ℓ') (d := d) (ε := ε) (ι := ι)
      hd hε hGι hresT3 hresT4 (b := bR) (τ := QCoordBasis.pairSwap d)
      (QCoordBasis.pairSwap_invol d) (QCoordBasis.pairSwap_ne d) o hsympR
  -- the program's coordinates
  let ccC : Fin n → (Fin (2 * d) → ZMod 2) := ccOf cpC o d bC
  let ccR : Fin n → (Fin (2 * d) → ZMod 2) := ccOf cpR o d bR
  have hccC' : ∀ x, ccC x = MC (Rc x + Rc o) := fun x => hccC x
  have hccR' : ∀ x, ccR x = MR (Rr x + Rr o) := fun x => hccR x
  let qc : (Fin (2 * d) → ZMod 2) → ZMod 2 :=
    fun v => if ∃ x : Fin n, ccC x = v then 0 else 1
  let qr : (Fin (2 * d) → ZMod 2) → ZMod 2 :=
    fun w => if ∃ x : Fin n, ccR x = w then 0 else 1
  have hqc_eq : ∀ v, qc v = QDef.qc MC (Rc o) v := by
    intro v
    exact indicator_eq_translated (n := n) (d := d) (m := 2 * d) (R := Rc) (o := o)
      (M := MC) (cc := ccC) hccC' (himg_complex hd1 hε ι) v
  have hqr_eq : ∀ w, qr w = QDef.qr MR (Rr o) w := by
    intro w
    exact indicator_eq_translated (n := n) (d := d) (m := 2 * d) (R := Rr) (o := o)
      (M := MR) (cc := ccR) hccR'
      (himg_complex hd1 hε ((relab ℓ ℓ')⁻¹.trans ι)) w
  -- the defect
  let D : (Fin (2 * d) → ZMod 2) → ZMod 2 := fun w => qc (T w) + qr w
  -- the isometry as a linear equivalence
  let Tlin : (Fin (2 * d) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * d) → ZMod 2) :=
    { toFun := T, map_add' := hTadd, map_smul' := hTsmul }
  let TE : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2) :=
    LinearEquiv.ofBijective Tlin hTbij
  have hTE_apply : ∀ w, TE w = T w := fun w => rfl
  have hD_eq : ∀ w, D w = QDef.D (MC := MC) (MR := MR) TE (Rc o) (Rr o) w := by
    intro w
    show qc (T w) + qr w = QDef.qc MC (Rc o) (TE w) + QDef.qr MR (Rr o) w
    rw [hqc_eq (T w), hqr_eq w, hTE_apply w]
  -- the Gram forms are the coordinate pairings
  have hMCsingle : ∀ i, MC (Vp Rc (bC i)) = Pi.single i 1 :=
    fun i => QIso2.MC_single (hRc := fun x y h => Rv_inj hd1 hε ι h)
      (hcpC := fun a b e f => complB_strong hd hε hGι houtT3 houtT4 a b e f)
      (himgC := himg_complex hd1 hε ι) (hτ := QCoordBasis.pairSwap_invol d)
      (hsympC := hsympC) (hccC := hccC) i
  have hBDc : BD Gc = (BLin d).comp
      (MC.symm : (Fin (2 * d) → ZMod 2) →ₗ[ZMod 2] V2 d)
      (MC.symm : (Fin (2 * d) → ZMod 2) →ₗ[ZMod 2] V2 d) :=
    BD_gram_eq_form (cp := cpC) (o := o) (R := Rc) (b := bC) (M := MC) hMCsingle
      (fun i j => pqBf_spec (R := Rc) (c := cEps ε) (fun x y h => Rv_inj hd1 hε ι h)
        (fun a b e f => complB_strong hd hε hGι houtT3 houtT4 a b e f)
        (himg_complex hd1 hε ι) o (bC i) (bC j)) hsympC
  have hMRsingle : ∀ i, MR (Vp Rr (bR i)) = Pi.single i 1 :=
    fun i => QIso2.MR_single (hRr := fun x y h => Rv_inj hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) h)
      (hcpR := fun a b e f => complB_strong hd hε hG' hresT3 hresT4 a b e f)
      (himgR := himg_complex hd1 hε ((relab ℓ ℓ')⁻¹.trans ι))
      (hτ := QCoordBasis.pairSwap_invol d) (hsympR := hsympR) (hccR := hccR) i
  have hBDd : BD Gr = (BLin d).comp
      (MR.symm : (Fin (2 * d) → ZMod 2) →ₗ[ZMod 2] V2 d)
      (MR.symm : (Fin (2 * d) → ZMod 2) →ₗ[ZMod 2] V2 d) :=
    BD_gram_eq_form (cp := cpR) (o := o) (R := Rr) (b := bR) (M := MR) hMRsingle
      (fun i j => pqBf_spec (R := Rr) (c := cEps ε)
        (fun x y h => Rv_inj hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) h)
        (fun a b e f => complB_strong hd hε hG' hresT3 hresT4 a b e f)
        (himg_complex hd1 hε ((relab ℓ ℓ')⁻¹.trans ι)) o (bR i) (bR j)) hsympR
  -- the symplectic property of `T` in the two coordinate systems
  have hTE : ∀ u v : V2 d,
      stdSympF2 d (MC.symm (TE (MR u))) (MC.symm (TE (MR v))) = stdSympF2 d u v := by
    intro u v
    have h1 : stdSympF2 d (MC.symm (T (MR u))) (MC.symm (T (MR v))) = stdSympF2 d u v := by
      have hraw := hTiso (MR u) (MR v)
      rw [hBDc, hBDd] at hraw
      simpa [LinearMap.BilinForm.comp_apply, BLin_apply, QIso2.BR,
        LinearEquiv.symm_apply_apply] using hraw
    simpa [hTE_apply] using h1
  -- the abstract defect vector
  obtain ⟨u₀star, hdefstar, hqrstar⟩ :=
    QDef.exists_defect (MC := MC) (MR := MR) (d := d) (ε := ε) (o := o)
      (Rc := Rc) (Rr := Rr) (bC := bC) (bR := bR) (τ := QCoordBasis.pairSwap d)
      (cpc := cpC) (cpr := cpR) TE hTE hd hε
      (fun x y h => Rv_inj hd1 hε ι h)
      (fun a b e f => complB_strong hd hε hGι houtT3 houtT4 a b e f)
      (himg_complex hd1 hε ι) hccC'
      (fun x y h => Rv_inj hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) h)
      (fun a b e f => complB_strong hd hε hG' hresT3 hresT4 a b e f)
      (himg_complex hd1 hε ((relab ℓ ℓ')⁻¹.trans ι))
      (QCoordBasis.pairSwap_invol d) hsympC hsympR hccR'
  -- the program's defect vector
  let u₀ : Fin (2 * d) → ZMod 2 :=
    fun i => D (fun k => if k = QCoordBasis.pairSwap d i then 1 else 0)
  have hDadd : ∀ x y, D (x + y) = D x + D y := by
    intro x y
    rw [hD_eq (x + y), hD_eq x, hD_eq y]
    exact QDef.D_add (MC := MC) (MR := MR) TE hTE (Rc o) (Rr o) x y
  have hD0 : D 0 = 0 := by
    rw [hD_eq 0]
    exact QDef.D_zero (MC := MC) (MR := MR) TE (Rc o) (Rr o)
  have hDsmul : ∀ (a : ZMod 2) (w : Fin (2 * d) → ZMod 2), D (a • w) = a • D w := by
    intro a w
    rcases zmod2_cases a with rfl | rfl
    · rw [zero_smul, zero_smul]
      exact hD0
    · rw [one_smul, one_smul]
  have hBDu₀ : ∀ w, BD Gc u₀ w = D w :=
    BD_u0_eq Gc hsympC D hDadd hD0 hDsmul u₀ (fun i => rfl)
  have hdef_prog : ∀ w, qc (T w) + qr w = BD Gc u₀ w :=
    fun w => (hBDu₀ w).symm
  -- the two defect vectors agree
  have hu₀eq : u₀ = u₀star := by
    refine BC_ext (MC := MC) (fun w => ?_)
    calc QIso2.BC MC u₀ w = BD Gc u₀ w := by rw [hBDc]; rfl
      _ = D w := hBDu₀ w
      _ = QIso2.BC MC u₀star w := by
        rw [hD_eq w]
        exact hdefstar w
  have hqr_prog : qr u₀ = 0 := by
    rw [hqr_eq u₀, hu₀eq]
    exact hqrstar
  -- the transvection correction
  have hBa : (BD Gc).IsAlt := by rw [hGcP]; exact BD_isAlt (PairG d)
  have hqcpol : ∀ u v, polarF qc u v = BD Gc u v := by
    intro u v
    have h1 : polarF qc u v = QIso2.BC MC u v := by
      have hfun : qc = QDef.qc MC (Rc o) := funext hqc_eq
      rw [hfun]
      exact QDef.polar_qc (MC := MC) (d := d) (Rc o) u v
    rw [h1, hBDc]
    rfl
  have hTsympBD : ∀ u v, BD Gc (T u) (T v) = BD Gc u v := by
    intro u v
    rw [hTiso u v, hBDd, hBDc]
    have hBCeq : QIso2.BC MC u v = QIso2.BR MR u v :=
      QIso2.BC_eq_BR (bC := bC) (bR := bR) (τ := QCoordBasis.pairSwap d) (o := o)
        (MC := MC) (MR := MR)
        (fun x y h => Rv_inj hd1 hε ι h)
        (fun a b e f => complB_strong hd hε hGι houtT3 houtT4 a b e f)
        (himg_complex hd1 hε ι) hccC
        (fun x y h => Rv_inj hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) h)
        (fun a b e f => complB_strong hd hε hG' hresT3 hresT4 a b e f)
        (himg_complex hd1 hε ((relab ℓ ℓ')⁻¹.trans ι))
        (QCoordBasis.pairSwap_invol d) hsympC hsympR hccR hd u v
    exact hBCeq.symm
  have hmain : ∀ x, qc (T (x + BD Gc x u₀ • u₀)) = qr x :=
    defect_fix (BD Gc) hBa hqcpol hTadd hTsmul hTsympBD
      (fun x => (hBDu₀ x).symm) hqr_prog
  let τE : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2) :=
    QFinal.transvEquiv (BD Gc) hBa u₀
  let T'E : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2) := τE.trans TE
  have hT'E_apply : ∀ w, T'E w = T (w + BD Gc w u₀ • u₀) := by
    intro w
    show TE (τE w) = T (w + BD Gc w u₀ • u₀)
    rw [QFinal.transvEquiv_apply]
    exact hTE_apply _
  have hQT : ∀ w, Q0 d (MC.symm (T'E w) + Rc o) = Q0 d (MR.symm w + Rr o) := by
    intro w
    have h1 : QDef.qc MC (Rc o) (T'E w) = QDef.qr MR (Rr o) w := by
      rw [← hqc_eq (T'E w), ← hqr_eq w, hT'E_apply]
      exact hmain w
    have h2 : Q0 d (MC.symm (T'E w) + Rc o) + Q0 d (Rc o) =
        Q0 d (MR.symm w + Rr o) + Q0 d (Rr o) := h1
    have hQ0c : Q0 d (Rc o) = cEps ε := (himg_complex hd1 hε ι (Rc o)).1 ⟨o, rfl⟩
    have hQ0r : Q0 d (Rr o) = cEps ε :=
      (himg_complex hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) (Rr o)).1 ⟨o, rfl⟩
    rw [show Q0 d (Rr o) = Q0 d (Rc o) from by rw [hQ0r, hQ0c]] at h2
    exact add_right_cancel h2
  have hg : ∀ u v : V2 d,
      stdSympF2 d (MC.symm (T'E (MR u))) (MC.symm (T'E (MR v))) = stdSympF2 d u v := by
    intro u v
    have hsympE : ∀ x y, BD Gc (τE x) (τE y) = BD Gc x y :=
      fun x y => QFinal.transv_symp (BD Gc) hBa u₀ x y
    calc stdSympF2 d (MC.symm (T'E (MR u))) (MC.symm (T'E (MR v)))
        = QIso2.BC MC (T'E (MR u)) (T'E (MR v)) := rfl
      _ = BD Gc (T'E (MR u)) (T'E (MR v)) := by rw [hBDc]; rfl
      _ = BD Gc (T (τE (MR u))) (T (τE (MR v))) := by
        rw [hT'E_apply (MR u), hT'E_apply (MR v)]
        rfl
      _ = BD Gc (τE (MR u)) (τE (MR v)) := hTsympBD _ _
      _ = BD Gc (MR u) (MR v) := hsympE _ _
      _ = QIso2.BC MC (MR u) (MR v) := by rw [hBDc]; rfl
      _ = stdSympF2 d u v :=
        QIso2.coord_symp (bC := bC) (bR := bR) (τ := QCoordBasis.pairSwap d) (o := o)
          (MC := MC) (MR := MR)
          (fun x y h => Rv_inj hd1 hε ι h)
          (fun a b e f => complB_strong hd hε hGι houtT3 houtT4 a b e f)
          (himg_complex hd1 hε ι) hccC
          (fun x y h => Rv_inj hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) h)
          (fun a b e f => complB_strong hd hε hG' hresT3 hresT4 a b e f)
          (himg_complex hd1 hε ((relab ℓ ℓ')⁻¹.trans ι))
          (QCoordBasis.pairSwap_invol d) hsympC hsympR hccR hd u v
  -- the last mile
  obtain ⟨ιp0, hιp0, hmem0⟩ :=
    QFinal.exists_coordPerm_mem (G := GalLab f ℓ) (d := d) (ε := ε) (oR := o)
      (ι := ι) hd1 hε hGι (ρ := relab ℓ ℓ') (Rc := Rc) (Rr := Rr)
      (fun x => rfl) (fun x => rfl) (himg_complex hd1 hε ι)
      (MC := MC) (MR := MR) (ccC := ccC) (ccR := ccR)
      hccC' hccR' T'E hQT hg
  -- the label search returns `ιp0`
  let fperm : Fin n → Fin n := fun x => labelQ ccC (T'E (ccR x))
  have hf_eq : ∀ x, fperm x = ιp0 x := by
    intro x
    have hex : ∃ y, ccC y = T'E (ccR x) := ⟨ιp0 x, hιp0 x⟩
    have h1 : ccC (labelQ ccC (T'E (ccR x))) = T'E (ccR x) := labelQ_spec ccC hex
    have h2 : ccC (ιp0 x) = T'E (ccR x) := hιp0 x
    exact hccCinj (h1.trans h2.symm)
  have hf_inj : Function.Injective fperm := by
    intro x y hxy
    rw [hf_eq x, hf_eq y] at hxy
    exact ιp0.injective hxy
  have hperm : permOfFun fperm = ιp0 := by
    apply Equiv.ext
    intro x
    rw [permOfFun_apply hf_inj]
    exact hf_eq x
  refine ⟨permOfFun fperm, ?_, ?_⟩
  · -- evaluate the program
    unfold coordFastQ
    rw [hdim]
    dsimp only
    rw [show QCoordBasis.gsBasis (complB outT3 outT4) (dflt : Fin n) d = some bC from hbC]
    rw [show QCoordBasis.gsBasis (complB resT3 resT4) (dflt : Fin n) d = some bR from hbR]
    dsimp only
    rw [show Y2Coord.findIsom2 (2 * d)
        (gramQ (complB outT3 outT4) (dflt : Fin n) (2 * d) bC)
        (gramQ (complB resT3 resT4) (dflt : Fin n) (2 * d) bR) = some T from hTfind]
    dsimp only
    congr 1
  · rw [hperm, hgenA]
    exact hmem0

end GaloisGroups.E2E.OuterSubs

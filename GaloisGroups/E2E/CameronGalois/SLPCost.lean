import Mathlib
import GaloisGroups.E2E.CameronGalois.CamSLP

/-!
# Size and degree of the straight-line programs of Algorithm 3.7

`SExpr.meas e = nodes + cbits + tdeg` bounds the measure `size + deg` of the compiled program
(`slpMeasure_toSLP_le`); it is subadditive at the nodes (`meas_add_le`, …) and linear along sums,
products and powers of lists (`meas_sumE_le`, `meas_prodE_le`, `meas_powE_le`).

For `B ≥ 1` with `n ≤ B` and parameters `c₀, c₁, |λ| ≤ B` (`m ≤ B`):

* `meas_thetaT_le`: `meas θ̂_{c,x} ≤ 54 B^4`;
* `meas_etaT_le`: `meas η̂_c ≤ 260 B^7`;
* `meas_sqrtDT_le`: `meas √D̂_c ≤ 122 B^6`;
* `meas_uT_le`: `meas û_{c,ε} ≤ 400 B^7`;

and the sums of the measures over the indices (`sum_slpMeasure_thetaSLP_le`, …). In particular the
degrees of these programs are polynomial in `n` and the parameters (WP-0b's estimate), since
`deg ≤ tdeg ≤ meas`.
-/

namespace GaloisGroups

open Polynomial Finset E2E

namespace E2E.SExpr

variable {n : ℕ}

/-- The measure of a tree: nodes, constant bits and degree bound. -/
def meas (e : SExpr n) : ℕ := e.nodes + e.cbits + e.tdeg

theorem slpMeasure_toSLP_le (e : SExpr n) : slpMeasure e.toSLP ≤ e.meas := by
  unfold slpMeasure meas
  rw [size_toSLP]
  have := deg_toSLP_le e
  omega

theorem meas_const (c : ℤ) : (const c : SExpr n).meas = bitLen c + 2 := by
  simp [meas, nodes, cbits, tdeg]; omega

theorem meas_var (i : Fin n) : (var i : SExpr n).meas = 2 := by
  simp [meas, nodes, cbits, tdeg]

theorem meas_add_le (a b : SExpr n) : (add a b).meas ≤ a.meas + b.meas + 2 := by
  simp only [meas, nodes, cbits, tdeg]; omega

theorem meas_sub_le (a b : SExpr n) : (sub a b).meas ≤ a.meas + b.meas + 2 := by
  simp only [meas, nodes, cbits, tdeg]; omega

theorem meas_mul_le (a b : SExpr n) : (mul a b).meas ≤ a.meas + b.meas + 1 := by
  simp only [meas, nodes, cbits, tdeg]; omega

theorem meas_sumE_le (l : List (SExpr n)) (M : ℕ) (h : ∀ e ∈ l, e.meas ≤ M) :
    (sumE l).meas ≤ l.length * (M + 2) + 4 := by
  induction l with
  | nil => simp [sumE, meas_const, bitLen_zero]
  | cons e l ih =>
    have h1 := h e List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem e hx)
    have := meas_add_le e (sumE l)
    simp only [sumE, List.length_cons]
    nlinarith

theorem meas_prodE_le (l : List (SExpr n)) (M : ℕ) (h : ∀ e ∈ l, e.meas ≤ M) :
    (prodE l).meas ≤ l.length * (M + 2) + 4 := by
  induction l with
  | nil => simp [prodE, meas_const, bitLen_one]
  | cons e l ih =>
    have h1 := h e List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem e hx)
    have := meas_mul_le e (prodE l)
    simp only [prodE, List.length_cons]
    nlinarith

theorem meas_powE_le (e : SExpr n) (j : ℕ) : (powE e j).meas ≤ j * (e.meas + 2) + 4 := by
  induction j with
  | zero => simp [powE, meas_const, bitLen_one]
  | succ j ih =>
    have := meas_mul_le e (powE e j)
    simp only [powE]
    nlinarith

end E2E.SExpr

open E2E.SExpr

/-! ### Arithmetic -/

theorem natSize_le_self (c : ℕ) : Nat.size c ≤ c :=
  Nat.size_le.2 (Nat.lt_two_pow_self)

theorem bitLen_natCast_pow_le (c e : ℕ) : bitLen ((c : ℤ) ^ e) ≤ e * c + 2 := by
  unfold bitLen
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  have h : Nat.size (c ^ e) ≤ e * Nat.size c + 1 := by
    rw [Nat.size_le]
    calc c ^ e ≤ (2 ^ Nat.size c) ^ e := Nat.pow_le_pow_left (Nat.lt_size_self c).le e
      _ = 2 ^ (e * Nat.size c) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ (e * Nat.size c + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have := Nat.mul_le_mul_left e (natSize_le_self c)
  omega

theorem bitLen_le_natAbs (z : ℤ) : bitLen z ≤ z.natAbs + 1 := by
  unfold bitLen
  have := natSize_le_self z.natAbs
  omega

/-- The step of a loop: `L ≤ c B` items of measure `≤ a B^d` in a sum or product. -/
theorem loop_le {L M B c a d : ℕ} (hB : 1 ≤ B) (hL : L ≤ c * B) (hM : M ≤ a * B ^ d) :
    L * (M + 2) + 4 ≤ (c * a + 2 * c + 4) * B ^ (d + 1) := by
  have h2 : L * (M + 2) ≤ (c * B) * (a * B ^ d + 2) := Nat.mul_le_mul hL (by omega)
  have h3 : B ≤ B ^ (d + 1) := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ (d + 1) := Nat.pow_le_pow_right hB (by omega)
  have h4 : 1 ≤ B ^ (d + 1) := Nat.one_le_pow _ _ hB
  have e1 : (c * B) * (a * B ^ d + 2) = c * a * B ^ (d + 1) + 2 * c * B := by ring
  have e2 : (c * a + 2 * c + 4) * B ^ (d + 1) =
      c * a * B ^ (d + 1) + 2 * c * B ^ (d + 1) + 4 * B ^ (d + 1) := by ring
  have h5 : 2 * c * B ≤ 2 * c * B ^ (d + 1) := Nat.mul_le_mul_left _ h3
  rw [e2]
  rw [e1] at h2
  omega

/-! ### The expressions of Algorithm 3.7 -/

variable {f : ℤ[X]} {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)

theorem length_wList_le (q : Fin S.r × Fin S.m) : (wList S q).length ≤ f.natDegree :=
  (List.length_filter_le _ _).trans (List.length_finRange).le

variable {B : ℕ} (hB : 1 ≤ B) (hn : f.natDegree ≤ B)
include hB hn

theorem meas_thetaT_le {c₀ : ℕ} (hc₀ : c₀ ≤ B) (q : Fin S.r × Fin S.m) :
    (thetaT S c₀ q).meas ≤ 54 * B ^ 4 := by
  have hterm : ∀ ω : Fin f.natDegree, ∀ j ∈ List.range (2 * f.natDegree),
      (SExpr.mul (.const ((c₀ : ℤ) ^ (j + 1))) (SExpr.powE (.var ω) (j + 1))).meas ≤
        20 * B ^ 2 := by
    intro ω j hj
    have hj' : j + 1 ≤ 2 * B := by have := List.mem_range.1 hj; omega
    have h1 := meas_mul_le (.const ((c₀ : ℤ) ^ (j + 1))) (SExpr.powE (.var ω) (j + 1))
    have h2 := bitLen_natCast_pow_le c₀ (j + 1)
    have h3 := meas_powE_le (.var ω : SExpr f.natDegree) (j + 1)
    rw [meas_var] at h3
    rw [meas_const] at h1
    have h4 : (j + 1) * c₀ ≤ 2 * B * B := Nat.mul_le_mul hj' hc₀
    have h5 : B * B = B ^ 2 := (sq B).symm
    nlinarith
  have hinner : ∀ ω : Fin f.natDegree,
      (SExpr.sumE ((List.range (2 * f.natDegree)).map fun j =>
        SExpr.mul (.const ((c₀ : ℤ) ^ (j + 1))) (SExpr.powE (.var ω) (j + 1)))).meas ≤
        48 * B ^ 3 := by
    intro ω
    refine (meas_sumE_le _ (20 * B ^ 2) ?_).trans ?_
    · intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      exact hterm ω j hj
    · refine le_trans (loop_le (c := 2) (a := 20) (d := 2) hB ?_ le_rfl) (by norm_num)
      rw [List.length_map, List.length_range]; omega
  refine (meas_sumE_le _ (48 * B ^ 3) ?_).trans ?_
  · intro e he
    obtain ⟨ω, -, rfl⟩ := List.mem_map.1 he
    exact hinner ω
  · refine le_trans (loop_le (c := 1) (a := 48) (d := 3) hB ?_ le_rfl) (by norm_num)
    rw [List.length_map]; have := length_wList_le S q; omega

theorem meas_etaT_le {c₀ c₁ : ℕ} (hc₀ : c₀ ≤ B) (hc₁ : c₁ ≤ B) (hm : S.m ≤ B) (c : Fin S.r) :
    (etaT S c₀ c₁ c).meas ≤ 260 * B ^ 7 := by
  have hterm : ∀ x : Fin S.m, ∀ j ∈ List.range (2 * S.m),
      (SExpr.mul (.const ((c₁ : ℤ) ^ (j + 1))) (SExpr.powE (thetaT S c₀ (c, x)) (j + 1))).meas ≤
        123 * B ^ 5 := by
    intro x j hj
    have hj' : j + 1 ≤ 2 * B := by have := List.mem_range.1 hj; omega
    have h1 := meas_mul_le (.const ((c₁ : ℤ) ^ (j + 1)) : SExpr f.natDegree)
      (SExpr.powE (thetaT S c₀ (c, x)) (j + 1))
    have h2 := bitLen_natCast_pow_le c₁ (j + 1)
    have h3 := (meas_powE_le (thetaT S c₀ (c, x)) (j + 1)).trans
      (loop_le (c := 2) (a := 54) (d := 4) hB hj' (meas_thetaT_le S hB hn hc₀ (c, x)))
    rw [meas_const] at h1
    have h4 : (j + 1) * c₁ ≤ 2 * (B * B) := by
      have := Nat.mul_le_mul hj' hc₁; rw [Nat.mul_assoc] at this; exact this
    have h5 : B * B ≤ B ^ 5 := by
      calc B * B = B ^ 2 := (sq B).symm
        _ ≤ B ^ 5 := Nat.pow_le_pow_right hB (by norm_num)
    have h6 : 1 ≤ B ^ 5 := Nat.one_le_pow _ _ hB
    norm_num at h3
    omega
  have hinner : ∀ x : Fin S.m,
      (SExpr.sumE ((List.range (2 * S.m)).map fun j =>
        SExpr.mul (.const ((c₁ : ℤ) ^ (j + 1))) (SExpr.powE (thetaT S c₀ (c, x)) (j + 1)))).meas ≤
        254 * B ^ 6 := by
    intro x
    refine (meas_sumE_le _ (123 * B ^ 5) ?_).trans ?_
    · intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      exact hterm x j hj
    · refine le_trans (loop_le (c := 2) (a := 123) (d := 5) hB ?_ le_rfl) (by norm_num)
      rw [List.length_map, List.length_range]; omega
  refine (meas_sumE_le _ (254 * B ^ 6) ?_).trans ?_
  · intro e he
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    exact hinner x
  · refine le_trans (loop_le (c := 1) (a := 254) (d := 6) hB ?_ le_rfl) (by norm_num)
    rw [List.length_map, List.length_finRange]; omega

theorem meas_sqrtDT_le {c₀ : ℕ} (hc₀ : c₀ ≤ B) (hm : S.m ≤ B) (c : Fin S.r) :
    (sqrtDT S c₀ c).meas ≤ 122 * B ^ 6 := by
  have hterm : ∀ i j : Fin S.m,
      (SExpr.sub (thetaT S c₀ (c, j)) (thetaT S c₀ (c, i))).meas ≤ 110 * B ^ 4 := by
    intro i j
    have h1 := meas_sub_le (thetaT S c₀ (c, j)) (thetaT S c₀ (c, i))
    have h2 := meas_thetaT_le S hB hn hc₀ (c, j)
    have h3 := meas_thetaT_le S hB hn hc₀ (c, i)
    have h6 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB
    omega
  have hinner : ∀ i : Fin S.m,
      (SExpr.prodE (((List.finRange S.m).filter fun j => decide (i < j)).map fun j =>
        SExpr.sub (thetaT S c₀ (c, j)) (thetaT S c₀ (c, i)))).meas ≤ 116 * B ^ 5 := by
    intro i
    refine (meas_prodE_le _ (110 * B ^ 4) ?_).trans ?_
    · intro e he
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
      exact hterm i j
    · refine le_trans (loop_le (c := 1) (a := 110) (d := 4) hB ?_ le_rfl) (by norm_num)
      rw [List.length_map]
      have := (List.length_filter_le (fun j => decide (i < j)) (List.finRange S.m)).trans
        (List.length_finRange).le
      omega
  refine (meas_prodE_le _ (116 * B ^ 5) ?_).trans ?_
  · intro e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact hinner i
  · refine le_trans (loop_le (c := 1) (a := 116) (d := 5) hB ?_ le_rfl) (by norm_num)
    rw [List.length_map, List.length_finRange]; omega

theorem meas_uT_le {c₀ c₁ : ℕ} {l : ℤ} (hc₀ : c₀ ≤ B) (hc₁ : c₁ ≤ B) (hl : l.natAbs ≤ B)
    (hm : S.m ≤ B) (p : Fin S.r × ℤˣ) : (uT S c₀ c₁ l p).meas ≤ 400 * B ^ 7 := by
  have h1 := meas_add_le (etaT S c₀ c₁ p.1)
    (.mul (.const ((p.2 : ℤ) * l)) (sqrtDT S c₀ p.1))
  have h2 := meas_mul_le (.const ((p.2 : ℤ) * l) : SExpr f.natDegree) (sqrtDT S c₀ p.1)
  rw [meas_const] at h2
  have h3 := bitLen_le_natAbs ((p.2 : ℤ) * l)
  rw [Int.natAbs_mul, Int.units_natAbs, one_mul] at h3
  have h4 := meas_etaT_le S hB hn hc₀ hc₁ hm p.1
  have h5 := meas_sqrtDT_le S hB hn hc₀ hm p.1
  have h6 : B ^ 6 ≤ B ^ 7 := Nat.pow_le_pow_right hB (by norm_num)
  have h7 : B ≤ B ^ 7 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 7 := Nat.pow_le_pow_right hB (by norm_num)
  have h8 : 1 ≤ B ^ 7 := Nat.one_le_pow _ _ hB
  unfold uT
  omega

/-! ### Sums of the measures over the indices -/

theorem sum_slpMeasure_thetaSLP_le {c₀ : ℕ} (hc₀ : c₀ ≤ B) :
    ∑ j, slpMeasure (thetaSLP S c₀ j) ≤ S.r * S.m * (54 * B ^ 4) := by
  have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (S.r * S.m)))
    (fun j => slpMeasure (thetaSLP S c₀ j)) (54 * B ^ 4) fun j _ =>
      (slpMeasure_toSLP_le _).trans (meas_thetaT_le S hB hn hc₀ _)
  simpa using this

theorem sum_slpMeasure_etaSLP_le {c₀ c₁ : ℕ} (hc₀ : c₀ ≤ B) (hc₁ : c₁ ≤ B) (hm : S.m ≤ B) :
    ∑ c, slpMeasure (etaSLP S c₀ c₁ c) ≤ S.r * (260 * B ^ 7) := by
  have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin S.r))
    (fun c => slpMeasure (etaSLP S c₀ c₁ c)) (260 * B ^ 7) fun c _ =>
      (slpMeasure_toSLP_le _).trans (meas_etaT_le S hB hn hc₀ hc₁ hm _)
  simpa using this

theorem sum_slpMeasure_uSLP_le {c₀ c₁ : ℕ} {l : ℤ} (hc₀ : c₀ ≤ B) (hc₁ : c₁ ≤ B)
    (hl : l.natAbs ≤ B) (hm : S.m ≤ B) :
    ∑ j, slpMeasure (uSLP S c₀ c₁ l j) ≤ S.r * 2 * (400 * B ^ 7) := by
  have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (S.r * 2)))
    (fun j => slpMeasure (uSLP S c₀ c₁ l j)) (400 * B ^ 7) fun j _ =>
      (slpMeasure_toSLP_le _).trans (meas_uT_le S hB hn hc₀ hc₁ hl hm _)
  simpa using this

end GaloisGroups

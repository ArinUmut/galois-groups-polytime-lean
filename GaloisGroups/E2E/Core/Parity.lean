import Mathlib
import GaloisGroups.E2E.Core.TransCost
import GaloisGroups.E2E.Core.Giant

/-!
# The parity test: `G ≤ A_n` iff `δ²` is a square (Theorem 2.4)

For monic irreducible `f ∈ ℤ[X]` with labels `ℓ` and `δ = ∏_{i<j} (α_j - α_i)`:

* `vdmC_eq_sfEmb`: `δ` is the image of the Vandermonde determinant of the labelled roots in the
  splitting field;
* `galLab_le_alternating_iff`: `G ≤ A_n` iff `δ ∈ ℚ`;
* `vdmC_sq_int`: `δ² ∈ ℤ`;
* `irreducible_X_sq_sub_iff`: `X² - D` is irreducible over `ℤ` iff `D` is not the square of a
  rational number;
* `galLab_le_alternating_iff_irreducible`: `G ≤ A_n` iff `X² - δ²` is reducible.
-/

namespace GaloisGroups.E2E.Core

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

noncomputable section

variable {f : ℤ[X]}

/-- `δ = ∏_{i<j} (α_j - α_i)` for the complex labels. -/
def vdmC (ℓ : Labelling f) : ℂ := vdm fun i => (ℓ i : ℂ)

theorem vdmC_eq_sfEmb (ℓ : Labelling f) :
    vdmC ℓ = sfEmb (fQ f) ℂ (vdm (sfLab (fQ f) ℂ ℓ)) := by
  have h := map_vdm ((sfEmb (fQ f) ℂ : (fQ f).SplittingField →ₐ[ℚ] ℂ) :
    (fQ f).SplittingField →+* ℂ) (sfLab (fQ f) ℂ ℓ)
  change _ = ((sfEmb (fQ f) ℂ : (fQ f).SplittingField →ₐ[ℚ] ℂ) :
    (fQ f).SplittingField →+* ℂ) _
  rw [h]
  unfold vdmC
  congr 1
  funext i
  exact (algebraMap_splittingFieldLabel (fQ f) ℂ ℓ i).symm

/-- **`G ≤ A_n` iff `δ ∈ ℚ`.** -/
theorem galLab_le_alternating_iff (hm : f.Monic) (hirr : Irreducible f) (ℓ : Labelling f) :
    GalLab f ℓ ≤ alternatingGroup (Fin f.natDegree) ↔ ∃ q : ℚ, (q : ℂ) = vdmC ℓ := by
  have hsep : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  rw [GalLab, galPermGroup_le_alternating_iff (fQ f) ℂ hsep two_ne_zero ℓ, mem_bot,
    vdmC_eq_sfEmb]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [← hq, AlgHom.commutes]
    simp
  · rintro ⟨q, hq⟩
    refine ⟨q, (sfEmb (fQ f) ℂ).injective ?_⟩
    change sfEmb (fQ f) ℂ (algebraMap ℚ _ q) = sfEmb (fQ f) ℂ _
    rw [AlgHom.commutes, ← hq]
    simp

theorem isIntegral_vdmC (hm : f.Monic) (ℓ : Labelling f) : IsIntegral ℤ (vdmC ℓ) := by
  have hmem : vdmC ℓ ∈ integralClosure ℤ ℂ := by
    rw [vdmC, vdm_eq_prod]
    refine Subalgebra.prod_mem _ fun i _ => Subalgebra.prod_mem _ fun j _ => ?_
    exact Subalgebra.sub_mem _ (isIntegral_root hm (ℓ j)) (isIntegral_root hm (ℓ i))
  exact hmem

/-- **`δ² ∈ ℤ`.** -/
theorem vdmC_sq_int (hm : f.Monic) (hirr : Irreducible f) (ℓ : Labelling f) :
    ∃ z : ℤ, (z : ℂ) = vdmC ℓ ^ 2 := by
  have hsep : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  obtain ⟨q, hq⟩ := mem_bot.1 (vdm_sq_mem_bot (fQ f) ℂ hsep ℓ)
  have hqC : (q : ℂ) = vdmC ℓ ^ 2 := by
    rw [vdmC_eq_sfEmb, ← map_pow, ← hq, AlgHom.commutes]; simp
  have hint : IsIntegral ℤ (q : ℂ) := by rw [hqC]; exact (isIntegral_vdmC hm ℓ).pow 2
  have hintq : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).1
      (by simpa using hint)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hintq
  exact ⟨z, by rw [← hqC, ← hz]; simp⟩

/-- `δ ∈ ℚ` iff the integer `δ²` is a rational square. -/
theorem rat_iff_sq (ℓ : Labelling f) {D : ℤ} (hD : (D : ℂ) = vdmC ℓ ^ 2) :
    (∃ q : ℚ, (q : ℂ) = vdmC ℓ) ↔ ∃ q : ℚ, q ^ 2 = D := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have : ((q ^ 2 : ℚ) : ℂ) = ((D : ℚ) : ℂ) := by push_cast; rw [hq, hD]
    exact_mod_cast this
  · rintro ⟨q, hq⟩
    have h2 : vdmC ℓ ^ 2 = (q : ℂ) ^ 2 := by
      rw [← hD]; exact_mod_cast hq.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact ⟨q, h.symm⟩
    · exact ⟨-q, by push_cast; rw [h]⟩

/-- **`X² - D` is irreducible iff `D` is not a rational square.** -/
theorem irreducible_X_sq_sub_iff (D : ℤ) :
    Irreducible (X ^ 2 - C D : ℤ[X]) ↔ ¬ ∃ q : ℚ, q ^ 2 = D := by
  have hmon : (X ^ 2 - C D : ℤ[X]).Monic := monic_X_pow_sub_C D two_ne_zero
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
  have hmap : (X ^ 2 - C D : ℤ[X]).map (Int.castRingHom ℚ) = X ^ 2 - C (D : ℚ) := by simp
  rw [hmap]
  have hmQ : (X ^ 2 - C (D : ℚ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hdeg : (X ^ 2 - C (D : ℚ)).natDegree = 2 := natDegree_X_pow_sub_C (D : ℚ)
  rw [hmQ.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  constructor
  · rintro h ⟨q, hq⟩
    apply h q
    rw [mem_roots hmQ.ne_zero]
    simp [hq]
  · rintro h q hq
    rw [mem_roots hmQ.ne_zero] at hq
    exact h ⟨q, by simpa [sub_eq_zero] using hq⟩

/-- **The parity criterion.** -/
theorem galLab_le_alternating_iff_irreducible (hm : f.Monic) (hirr : Irreducible f)
    (ℓ : Labelling f) {D : ℤ} (hD : (D : ℂ) = vdmC ℓ ^ 2) :
    GalLab f ℓ ≤ alternatingGroup (Fin f.natDegree) ↔ ¬ Irreducible (X ^ 2 - C D : ℤ[X]) := by
  rw [galLab_le_alternating_iff hm hirr, rat_iff_sq ℓ hD, irreducible_X_sq_sub_iff, not_not]

/-! ### The program -/

/-- The inner product `∏_{j > i} (c_j - c_i)` times `acc`. -/
def vdmInner {n : ℕ} (c : List (ℚ × ℚ)) (i : Fin n) (acc : ℚ × ℚ) (j : Fin n) : ℚ × ℚ :=
  cmul acc (csub (c.getD j (0, 0)) (c.getD i (0, 0)))

/-- The approximate `δ`. -/
def vdmVal (n : ℕ) (c : List (ℚ × ℚ)) : ℚ × ℚ :=
  (List.finRange n).foldl (fun (acc : ℚ × ℚ) (i : Fin n) =>
    (above i).foldl (vdmInner c i) acc) (1, 0)

/-- The approximate `δ` as a program.

Uncharged local steps: the index lists `above i` (`O(n²)` cells in all); every pair is charged by its queries. -/
def vdmP (n : ℕ) (c : List (ℚ × ℚ)) : GProg (ℚ × ℚ) :=
  (List.finRange n).foldlM (fun (acc : ℚ × ℚ) (i : Fin n) =>
    (above i).foldlM (fun (acc : ℚ × ℚ) (j : Fin n) => do
    let d ← csubP (c.getD j (0, 0)) (c.getD i (0, 0))
    cmulP acc d) acc) (1, 0)

/-- Precision of the parity test. -/
def parPrec (f : ℤ[X]) : ℕ := (2 * polySize f + 4) * f.natDegree ^ 2 + 2 * f.natDegree + 5

theorem intPoly_sq (D : ℤ) : intPoly [-D, 0, 1] = X ^ 2 - C D := by
  ext k
  rw [coeff_intPoly]
  rcases k with _ | _ | _ | k <;>
    simp only [coeff_sub, coeff_X_pow, coeff_C, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil] <;> norm_num

/-- **The parity test**: `true` iff `δ²` is a square, i.e. `G ≤ A_n`.

Uncharged local steps: building `intPoly [-D, 0, 1]` and the length test of the factor list; constant. -/
def parityP (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg Bool := do
  let c ← labApproxP f a (parPrec f)
  let d ← vdmP f.natDegree c
  let s ← cmulP d d
  let D ← qroundP s.1
  let F ← factorQP (intPoly [-D, 0, 1])
  pure (!lengthOne F)

variable {O : GOracle}

theorem run_vdmP (hO : Level0Spec O) (n : ℕ) (c : List (ℚ × ℚ)) :
    (vdmP n c).run O = vdmVal n c := by
  rw [vdmP, run_foldlM, vdmVal]
  congr 1
  funext acc i
  rw [run_foldlM]
  congr 1
  funext acc j
  simp [vdmInner, run_csubP hO, run_cmulP hO]

theorem toC_foldl_vdmInner {n : ℕ} (c : List (ℚ × ℚ)) (i : Fin n) (l : List (Fin n))
    (acc : ℚ × ℚ) : toC (l.foldl (vdmInner c i) acc) =
      toC acc * (l.map fun j : Fin n => toC (c.getD (j : ℕ) (0, 0)) -
        toC (c.getD (i : ℕ) (0, 0))).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, ih, vdmInner, toC_cmul, toC_csub, List.map_cons, List.prod_cons]; ring

theorem toC_vdmVal (n : ℕ) (c : List (ℚ × ℚ)) :
    toC (vdmVal n c) = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (toC (c.getD (j : ℕ) (0, 0)) - toC (c.getD (i : ℕ) (0, 0))) := by
  have key : ∀ (l : List (Fin n)) (acc : ℚ × ℚ),
      toC (l.foldl (fun (acc : ℚ × ℚ) (i : Fin n) =>
        (above i).foldl (vdmInner c i) acc) acc) =
        toC acc * (l.map fun i : Fin n => ∏ j ∈ Finset.Ioi i,
          (toC (c.getD (j : ℕ) (0, 0)) - toC (c.getD (i : ℕ) (0, 0)))).prod := by
    intro l
    induction l with
    | nil => intro; simp
    | cons i l ih =>
      intro acc
      rw [List.foldl_cons, ih, toC_foldl_vdmInner, prod_above, List.map_cons,
        List.prod_cons]
      ring
  rw [vdmVal, key, ← Fin.prod_univ_def]
  have : toC ((1 : ℚ), (0 : ℚ)) = 1 := by apply Complex.ext <;> simp [toC]
  rw [this, one_mul]

theorem nat_sq_le_two_pow (n : ℕ) : ((n : ℝ) ^ 2) ≤ 2 ^ (2 * n) := by
  have h : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  calc (n : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]

/-- **Accuracy of the approximate `δ²`.** -/
theorem vdm_sq_err (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) :
    ‖toC (vdmVal f.natDegree ((labApproxP f a (parPrec f)).run O)) ^ 2 - vdmC ℓ ^ 2‖ < 1 / 2 := by
  have ⟨hm, _, _, _⟩ := hg
  obtain ⟨-, hc⟩ := labApprox_spec hO hg (parPrec f)
  set c := (labApproxP f a (parPrec f)).run O
  set n := f.natDegree
  set s := polySize f
  set P := parPrec f
  set ε : ℝ := ((2 : ℝ) ^ P)⁻¹
  have hε0 : 0 ≤ ε := by positivity
  have hcε : ∀ i : Fin n, ‖toC (c.getD i (0, 0)) - (ℓ i : ℂ)‖ ≤ ε := fun i => by
    have := (hc i).le; rwa [zpow_neg, zpow_natCast] at this
  set T := (Finset.univ : Finset (Fin n)).sigma fun i => Finset.Ioi i
  set F : (Σ _ : Fin n, Fin n) → ℂ := fun x => (ℓ x.2 : ℂ) - ℓ x.1
  set Gf : (Σ _ : Fin n, Fin n) → ℂ := fun x => toC (c.getD x.2 (0, 0)) - toC (c.getD x.1 (0, 0))
  have hδ : vdmC ℓ = ∏ x ∈ T, F x := by rw [vdmC, vdm_eq_prod, Finset.prod_sigma]
  have hδt : toC (vdmVal n c) = ∏ x ∈ T, Gf x := by rw [toC_vdmVal, Finset.prod_sigma]
  have hR : ∀ i : Fin n, ‖(ℓ i : ℂ)‖ ≤ 2 ^ s := fun i => norm_root_le hm (ℓ i).2
  have hFB : ∀ x ∈ T, ‖F x‖ ≤ 2 * 2 ^ s := fun x _ => by
    have := norm_sub_le (ℓ x.2 : ℂ) (ℓ x.1); have := hR x.1; have := hR x.2; simp only [F]; linarith
  have hFG : ∀ x ∈ T, ‖Gf x - F x‖ ≤ 2 * ε := fun x _ => by
    have h1 := hcε x.1
    have h2 := hcε x.2
    have : Gf x - F x = (toC (c.getD x.2 (0, 0)) - ℓ x.2) - (toC (c.getD x.1 (0, 0)) - ℓ x.1) := by
      simp only [Gf, F]; ring
    rw [this]
    have := norm_sub_le (toC (c.getD x.2 (0, 0)) - ℓ x.2) (toC (c.getD x.1 (0, 0)) - ℓ x.1)
    linarith
  have hcard : T.card ≤ n ^ 2 := by
    rw [Finset.card_sigma]
    calc ∑ i : Fin n, (Finset.Ioi i).card ≤ ∑ _i : Fin n, n :=
          Finset.sum_le_sum fun i _ => (Finset.card_le_univ _).trans (by simp)
      _ = n ^ 2 := by simp [sq]
  have hP : (2 : ℝ) * ε ≤ 1 := by
    have : (2 : ℝ) ≤ 2 ^ P := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) (by simp only [P, parPrec]; omega)
    simp only [ε]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact this
  -- the error of `δ`
  have he := norm_prod_sub_prod_le T F Gf (by positivity) (by positivity) hFB hFG
  have he2 := pow_sub_pow_le' (R := 2 * 2 ^ s) (by positivity) (by positivity) hP T.card
  set e := ‖∏ x ∈ T, Gf x - ∏ x ∈ T, F x‖
  have hB : (2 * 2 ^ s + 1 : ℝ) ≤ 2 ^ (s + 2) := by
    have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]; linarith
  have he3 : e ≤ ε * 2 ^ (2 * n + 1 + (s + 2) * n ^ 2) := by
    refine he.trans (he2.trans ?_)
    have h1 : (T.card : ℝ) ≤ 2 ^ (2 * n) := by
      have : (T.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hcard
      exact this.trans (nat_sq_le_two_pow n)
    have h2 : (2 * 2 ^ s + 1 : ℝ) ^ T.card ≤ 2 ^ ((s + 2) * n ^ 2) := by
      calc (2 * 2 ^ s + 1 : ℝ) ^ T.card ≤ (2 ^ (s + 2)) ^ T.card := pow_le_pow_left₀ (by positivity) hB _
        _ ≤ (2 ^ (s + 2)) ^ (n ^ 2) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hcard
        _ = 2 ^ ((s + 2) * n ^ 2) := by rw [← pow_mul]
    calc (T.card : ℝ) * (2 * ε) * (2 * 2 ^ s + 1) ^ T.card
        ≤ 2 ^ (2 * n) * (2 * ε) * 2 ^ ((s + 2) * n ^ 2) := by gcongr
      _ = ε * 2 ^ (2 * n + 1 + (s + 2) * n ^ 2) := by rw [pow_add, pow_add]; ring
  -- the size of `δ`
  have hδb : ‖vdmC ℓ‖ ≤ 2 ^ ((s + 1) * n ^ 2) := by
    rw [hδ]
    refine (Finset.norm_prod_le _ _).trans ?_
    calc ∏ x ∈ T, ‖F x‖ ≤ ∏ _x ∈ T, (2 * 2 ^ s : ℝ) := by
          gcongr with x hx
          exact hFB x hx
      _ = (2 * 2 ^ s) ^ T.card := by rw [Finset.prod_const]
      _ ≤ (2 * 2 ^ s) ^ (n ^ 2) := pow_le_pow_right₀ (by
          have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num); linarith) hcard
      _ = 2 ^ ((s + 1) * n ^ 2) := by rw [← pow_succ', ← pow_mul]
  -- the error of `δ²`
  have he1 : e ≤ 1 := by
    refine he3.trans ?_
    simp only [ε]
    rw [← div_eq_inv_mul, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by simp only [P, parPrec]; nlinarith)
  rw [hδt]
  have hsq : (∏ x ∈ T, Gf x) ^ 2 - vdmC ℓ ^ 2 =
      ((∏ x ∈ T, Gf x) - vdmC ℓ) * ((∏ x ∈ T, Gf x) - vdmC ℓ + 2 * vdmC ℓ) := by ring
  rw [hsq, norm_mul, hδ]
  have h4 : ‖(∏ x ∈ T, Gf x) - ∏ x ∈ T, F x + 2 * ∏ x ∈ T, F x‖ ≤ e + 2 * 2 ^ ((s + 1) * n ^ 2) := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_two, ← hδ]
    linarith
  have hPdef : P = (2 * s + 4) * n ^ 2 + 2 * n + 5 := rfl
  calc e * ‖(∏ x ∈ T, Gf x) - ∏ x ∈ T, F x + 2 * ∏ x ∈ T, F x‖
      ≤ (ε * 2 ^ (2 * n + 1 + (s + 2) * n ^ 2)) * (1 + 2 * 2 ^ ((s + 1) * n ^ 2)) :=
        mul_le_mul he3 (by linarith) (norm_nonneg _) (by positivity)
    _ ≤ (ε * 2 ^ (2 * n + 1 + (s + 2) * n ^ 2)) * 2 ^ ((s + 1) * n ^ 2 + 2) := by
        gcongr
        have : (1 : ℝ) ≤ 2 ^ ((s + 1) * n ^ 2) := one_le_pow₀ (by norm_num)
        rw [pow_add]; linarith
    _ = ε * 2 ^ (2 * n + 3 + (2 * s + 3) * n ^ 2) := by
        rw [mul_assoc, ← pow_add]; congr 2; ring
    _ ≤ ε * 2 ^ (P - 2) := by
        gcongr
        · norm_num
        · rw [hPdef]
          have : (2 * s + 3) * n ^ 2 ≤ (2 * s + 4) * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
          omega
    _ = 1 / 4 := by
        simp only [ε]
        have hP2 : P = (P - 2) + 2 := by rw [hPdef]; omega
        conv_lhs => rw [hP2, pow_add, mul_inv]
        field_simp
        norm_num
    _ < 1 / 2 := by norm_num

/-- **Correctness of the parity test.** -/
theorem parity_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) :
    (parityP f a).run O = true ↔ GalLab f ℓ ≤ alternatingGroup (Fin f.natDegree) := by
  have ⟨hm, hirr, _, _⟩ := hg
  obtain ⟨z, hz⟩ := vdmC_sq_int hm hirr ℓ
  set c := (labApproxP f a (parPrec f)).run O
  set d := vdmVal f.natDegree c
  have herr := vdm_sq_err hO hg
  change ‖toC d ^ 2 - vdmC ℓ ^ 2‖ < 1 / 2 at herr
  have hround : round (cmul d d).1 = z := by
    have h1 : toC (cmul d d) = toC d ^ 2 := by rw [toC_cmul, sq]
    have h2 : |((cmul d d).1 : ℝ) - z| < 1 / 2 := by
      have : ((cmul d d).1 : ℝ) - z = (toC (cmul d d) - (z : ℂ)).re := by simp [toC]
      rw [this]
      refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
      rw [h1, hz]
      exact herr
    rw [← Rat.round_cast (α := ℝ)]
    exact round_eq_of_abs_sub_lt h2
  have hmon : (X ^ 2 - C z : ℤ[X]).Monic := monic_X_pow_sub_C z two_ne_zero
  obtain ⟨hF1, hF2⟩ := hO.lll _ hmon
  have hrun : (parityP f a).run O = !lengthOne (ansFactorQ O (X ^ 2 - C z)) := by
    simp only [parityP, Prog.run_bind, run_vdmP hO, run_cmulP hO, run_qroundP hO, run_factorQP, intPoly_sq,
      Prog.run_pure']
    rw [hround]
  rw [hrun, galLab_le_alternating_iff_irreducible hm hirr ℓ hz, ← lengthOne_iff_irreducible hF1 hF2]
  simp

/-! ### Cost of the parity test -/

section Cost

variable {n D W d Q : ℕ} (hO : Level0Spec O) (hD : 0 < D) (hDd : D ≤ 2 ^ d) {c : List (ℚ × ℚ)}
  (hc : ∀ i : Fin n, CSmall D 1 W (c.getD i (0, 0)))
include hO hD hDd hc

/-- The query-size bound of the product loop. -/
def vdmSize (Q W d : ℕ) : ℕ := 2 * (1 + Q * (W + 2) + (W + 1) + 2 * ((Q + 1) * d) + 4)

theorem vdm_inner_inv (i : Fin n) :
    ∀ (l : List (Fin n)) (acc : ℚ × ℚ) (k : ℕ), CSmall D k (1 + k * (W + 2)) acc →
      k + l.length ≤ Q →
      (l.foldlM (fun (acc : ℚ × ℚ) (j : Fin n) => do
          let d ← csubP (c.getD j (0, 0)) (c.getD i (0, 0))
          cmulP acc d) acc).AllQ O (fun q => q.size ≤ vdmSize Q W d) ∧
        CSmall D (k + l.length) (1 + (k + l.length) * (W + 2))
          ((l.foldlM (fun (acc : ℚ × ℚ) (j : Fin n) => do
            let d ← csubP (c.getD j (0, 0)) (c.getD i (0, 0))
            cmulP acc d) acc).run O) := by
  intro l
  induction l with
  | nil => intro acc k h _; exact ⟨trivial, by simpa using h⟩
  | cons j l ih =>
    intro acc k hacc hk
    simp only [List.length_cons] at hk
    have hsub : CSmall D 1 (W + 1) (csub (c.getD j (0, 0)) (c.getD i (0, 0))) := (hc j).csub (hc i)
    have hmul := hacc.cmul hsub
    obtain ⟨h1, h2⟩ := ih (cmul acc (csub (c.getD j (0, 0)) (c.getD i (0, 0)))) (k + 1)
      (hmul.mono (by omega) (by ring_nf; omega)) (by omega)
    rw [List.foldlM_cons, allQ_bind]
    simp only [Prog.run_bind, run_csubP hO, run_cmulP hO, List.foldlM_cons, allQ_bind] at h1 h2 ⊢
    refine ⟨⟨⟨allQ_mono O (fun q hq => ?_) _ (allQ_csubP hO hD hDd (hc j) (hc i)),
      allQ_mono O (fun q hq => ?_) _ (allQ_cmulP hO hD hDd hacc hsub)⟩, h1⟩, ?_⟩
    · have : 1 * d ≤ (Q + 1) * d := Nat.mul_le_mul_right _ (by omega)
      unfold vdmSize; omega
    · have e1 : (k + 1) * d ≤ (Q + 1) * d := Nat.mul_le_mul_right _ (by omega)
      have e2 : k * (W + 2) ≤ Q * (W + 2) := Nat.mul_le_mul_right _ (by omega)
      unfold vdmSize; omega
    · exact h2.mono (by simp; omega) (by simp; ring_nf; omega)

theorem vdm_outer_inv :
    ∀ (l : List (Fin n)) (acc : ℚ × ℚ) (k : ℕ), CSmall D k (1 + k * (W + 2)) acc →
      k + l.length * n ≤ Q →
      (l.foldlM (fun (acc : ℚ × ℚ) (i : Fin n) =>
          (above i).foldlM (fun (acc : ℚ × ℚ) (j : Fin n) => do
            let d ← csubP (c.getD j (0, 0)) (c.getD i (0, 0))
            cmulP acc d) acc) acc).AllQ O (fun q => q.size ≤ vdmSize Q W d) ∧
        ∃ k', k' ≤ Q ∧ CSmall D k' (1 + k' * (W + 2))
          ((l.foldlM (fun (acc : ℚ × ℚ) (i : Fin n) =>
            (above i).foldlM (fun (acc : ℚ × ℚ) (j : Fin n) => do
              let d ← csubP (c.getD j (0, 0)) (c.getD i (0, 0))
              cmulP acc d) acc) acc).run O) := by
  intro l
  induction l with
  | nil => intro acc k h hk; exact ⟨trivial, k, by simpa using hk, by simpa using h⟩
  | cons i l ih =>
    intro acc k hacc hk
    simp only [List.length_cons] at hk
    have hlen : (above i).length ≤ n := by
      exact length_above_le i
    have hk' : k + (above i).length ≤ Q := by
      have : l.length * n + n = (l.length + 1) * n := by ring
      omega
    obtain ⟨h1, h2⟩ := vdm_inner_inv hO hD hDd hc i _ acc k hacc hk'
    obtain ⟨h3, h4⟩ := ih _ _ h2 (by
      have : l.length * n + n = (l.length + 1) * n := by ring
      omega)
    rw [List.foldlM_cons, allQ_bind]
    simp only [Prog.run_bind, List.foldlM_cons]
    exact ⟨⟨h1, h3⟩, h4⟩


/-- Query sizes and the result of `vdmP`. -/
theorem vdmP_inv (hQ : n * n ≤ Q) :
    (vdmP n c).AllQ O (fun q => q.size ≤ vdmSize Q W d) ∧
      CSmall D Q (1 + Q * (W + 2)) ((vdmP n c).run O) := by
  obtain ⟨h1, k', hk', h2⟩ := vdm_outer_inv (Q := Q) (W := W) (d := d) hO hD hDd hc
    (List.finRange n) (1, 0) 0 ((show CSmall D 0 1 ((1 : ℚ), (0 : ℚ)) from
      ⟨⟨⟨1, by simp⟩, by norm_num⟩, ⟨⟨0, by simp⟩, by norm_num⟩⟩).mono le_rfl (by omega))
    (by rw [List.length_finRange]; omega)
  rw [vdmP]
  exact ⟨h1, h2.mono hk' (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk') 1)⟩

end Cost

theorem queries_vdmP (n : ℕ) (c : List (ℚ × ℚ)) : (vdmP n c).queries O ≤ n * (n * 8) := by
  rw [vdmP]
  have := queries_foldlM_le (O := O) (c := n * 8) (fun (acc : ℚ × ℚ) (i : Fin n) =>
    (above i).foldlM (fun (acc : ℚ × ℚ) (j : Fin n) => do
      let d ← csubP (c.getD j (0, 0)) (c.getD i (0, 0))
      cmulP acc d) acc) (List.finRange n) (1, 0) (fun s i _ => by
        refine (queries_foldlM_le O (c := 8) _ _ _ fun s j _ => by simp).trans ?_
        · exact Nat.mul_le_mul_right _ (length_above_le i))
  rwa [List.length_finRange] at this

theorem polySize_X_sq_sub (z : ℤ) : polySize (X ^ 2 - C z : ℤ[X]) = bitLen z + 3 := by
  unfold polySize
  rw [natDegree_X_pow_sub_C, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (X ^ 2 - C z : ℤ[X]).coeff 0 = -z := by
    simp only [coeff_sub, coeff_X_pow, coeff_C]; norm_num
  have h1 : (X ^ 2 - C z : ℤ[X]).coeff 1 = 0 := by
    simp only [coeff_sub, coeff_X_pow, coeff_C]; norm_num
  have h2 : (X ^ 2 - C z : ℤ[X]).coeff 2 = 1 := by
    simp only [coeff_sub, coeff_X_pow, coeff_C]; norm_num
  rw [h0, h1, h2]
  simp only [bitLen, Int.natAbs_neg, Int.natAbs_zero, Int.natAbs_one, Nat.size_zero, Nat.size_one]

/-- **Cost of the parity test.** -/
theorem parity_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (parityP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let PP : ℕ → ℕ := fun Y => (2 * Y + 4) * Y ^ 2 + 2 * Y + 5
  let Wf : ℕ → ℕ := fun Y => labW KA (Y + PP Y)
  let df : ℕ → ℕ := fun Y => 2 * Wf Y * Y
  let Qf : ℕ → ℕ := fun Y => Y * Y
  let mf : ℕ → ℕ := fun Y => 1 + Qf Y * (Wf Y + 2)
  let S1 : ℕ → ℕ := fun Y => 2 * (1 + Qf Y * (Wf Y + 2) + (Wf Y + 1) + 2 * ((Qf Y + 1) * df Y) + 4)
  let S2 : ℕ → ℕ := fun Y => 2 * (mf Y + mf Y + 2 * ((Qf Y + Qf Y) * df Y) + 4)
  let R : ℕ → ℕ := fun Y => mf Y + mf Y + 1 + 2 * ((Qf Y + Qf Y) * df Y) + 4
  let G : ℕ → ℕ := fun Y => Kl * (Y + PP Y + 2) ^ Kl + Y * (Y * 8) * (K₀ * (S1 Y + 2) ^ K₀) +
    6 * (K₀ * (S2 Y + 2) ^ K₀) + 1 * (K₀ * (R Y + 2) ^ K₀) + K₀ * (R Y + 6) ^ K₀
  have hPP : PolyB PP := polyB_add (polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_const 2)
    polyB_id) (polyB_const 4)) (polyB_pow polyB_id 2)) (polyB_mul (polyB_const 2) polyB_id))
    (polyB_const 5)
  have hW : PolyB Wf := polyB_comp (h := labW KA) (g := fun Y => Y + PP Y) (polyB_labW KA)
    (polyB_add polyB_id hPP)
  have hd : PolyB df := polyB_mul (polyB_mul (polyB_const 2) hW) polyB_id
  have hQ : PolyB Qf := polyB_mul polyB_id polyB_id
  have hm : PolyB mf := polyB_add (polyB_const 1) (polyB_mul hQ (polyB_add hW (polyB_const 2)))
  have hS1 : PolyB S1 := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_const 1) (polyB_mul hQ (polyB_add hW (polyB_const 2)))) (polyB_add hW (polyB_const 1)))
    (polyB_mul (polyB_const 2) (polyB_mul (polyB_add hQ (polyB_const 1)) hd))) (polyB_const 4))
  have hQd : PolyB fun Y => 2 * ((Qf Y + Qf Y) * df Y) :=
    polyB_mul (polyB_const 2) (polyB_mul (polyB_add hQ hQ) hd)
  have hS2 : PolyB S2 := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add hm hm) hQd)
    (polyB_const 4))
  have hR : PolyB R := polyB_add (polyB_add (polyB_add (polyB_add hm hm) (polyB_const 1)) hQd)
    (polyB_const 4)
  have hG : PolyB G := polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add (polyB_add polyB_id hPP) (polyB_const 2)) Kl))
    (polyB_mul (polyB_mul polyB_id (polyB_mul polyB_id (polyB_const 8)))
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hS1 (polyB_const 2)) K₀))))
    (polyB_mul (polyB_const 6) (polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add hS2 (polyB_const 2)) K₀))))
    (polyB_mul (polyB_const 1) (polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add hR (polyB_const 2)) K₀))))
    (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hR (polyB_const 6)) K₀))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a => le_trans ?_ (hK (inSize f a))⟩
  set Y := inSize f a
  set n := f.natDegree
  have hn : n ≤ Y := by have := natDegree_le_polySize f; simp only [Y, inSize]; omega
  have hps : polySize f ≤ Y := by simp only [Y, inSize]; omega
  have hP : parPrec f ≤ PP Y := by
    simp only [parPrec, PP]
    have := Nat.mul_le_mul (by omega : 2 * polySize f + 4 ≤ 2 * Y + 4) (Nat.pow_le_pow_left hn 2)
    have e : (2 * polySize f + 4) * f.natDegree ^ 2 = (2 * polySize f + 4) * n ^ 2 := rfl
    omega
  obtain ⟨hD0, hDd, hx⟩ := labApprox_small hO hKA f a (parPrec f)
  have hWY : labW KA (inSize f a + parPrec f) ≤ Wf Y := labW_mono KA (by omega)
  have hDd' : labDen O f a (parPrec f) ≤ 2 ^ df Y := hDd.trans (Nat.pow_le_pow_right
    (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hWY) hn))
  set c := (labApproxP f a (parPrec f)).run O
  have hc : ∀ i : Fin n, CSmall (labDen O f a (parPrec f)) 1 (Wf Y) (c.getD i (0, 0)) :=
    fun i => (hx i).mono le_rfl hWY
  obtain ⟨hv1, hv2⟩ := vdmP_inv (Q := Qf Y) (W := Wf Y) (d := df Y) hO hD0 hDd' hc
    (Nat.mul_le_mul hn hn)
  set dd := (vdmP n c).run O
  have hs := hv2.cmul hv2
  have hr : ratSize (cmul dd dd).1 ≤ R Y := ratSize_le_of_small hD0 hDd' hs.1
  -- the stages
  have hc1 : (labApproxP f a (parPrec f)).cost O ≤ Kl * (Y + PP Y + 2) ^ Kl :=
    (hKl f a _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hc2 : (vdmP n c).cost O ≤ Y * (Y * 8) * (K₀ * (S1 Y + 2) ^ K₀) :=
    (cost_le_of_allQ_size O hK₀ _ hv1).trans (Nat.mul_le_mul_right _ ((queries_vdmP n c).trans
      (Nat.mul_le_mul hn (Nat.mul_le_mul_right _ hn))))
  have hc3 : (cmulP dd dd).cost O ≤ 6 * (K₀ * (S2 Y + 2) ^ K₀) := by
    have := cost_le_of_allQ_size O hK₀ _ (allQ_cmulP hO hD0 hDd' hv2 hv2)
    rw [queries_cmulP] at this
    exact this
  have hc4 : (qroundP (cmul dd dd).1).cost O ≤ 1 * (K₀ * (R Y + 2) ^ K₀) := by
    have := cost_le_of_allQ_size O hK₀ (qroundP (cmul dd dd).1) (S := R Y) (by
      change Query.size (.prim (.qround _)) ≤ _ ∧ True
      exact ⟨by simp only [Query.size, PrimOp.size]; exact hr, trivial⟩)
    rwa [show (qroundP (cmul dd dd).1).queries O = 1 from queries_primP O _] at this
  have hc5 : (factorQP (X ^ 2 - C (round (cmul dd dd).1))).cost O ≤ K₀ * (R Y + 6) ^ K₀ := by
    change O.cost (.factorQ _) + 0 ≤ _
    rw [add_zero]
    refine (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    simp only [Query.size, polySize_X_sq_sub]
    have := bitLen_round_le (cmul dd dd).1
    omega
  simp only [parityP, Prog.cost_bind, Prog.cost_pure', add_zero, run_cmulP hO, run_qroundP hO,
    intPoly_sq]
  change (labApproxP f a (parPrec f)).cost O + ((vdmP n c).cost O + ((cmulP dd dd).cost O +
    ((qroundP (cmul dd dd).1).cost O + (factorQP (X ^ 2 - C (round (cmul dd dd).1))).cost O))) ≤ G Y
  simp only [G]
  omega

end

end GaloisGroups.E2E.Core

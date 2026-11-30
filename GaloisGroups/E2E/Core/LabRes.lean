import Mathlib
import GaloisGroups.E2E.Core.SymSLP
import GaloisGroups.E2E.Core.TransCost

/-!
# Labelled resolvents (B.6–B.8, Lemma 2.5; contract `IsLabelledResolventAlg`)

For straight-line expressions `E_0, …, E_{N-1}` with a `G`-stable multiset of values,
`labResP f a N E` computes `H = ∏_j (X - E_j(α))` (`symPolySLPP`), approximations `ṽ_j` of the
values to `resPrec` bits, and tests whether all pairs are farther apart than `2^{-K-1}`
(`K = resK`). Distinct values are at least `2^{-K}` apart (`stable_sep` applied to the differences
`E_i - E_j`, `res_sep`), so the test decides injectivity, and in the injective case the `ṽ_j`
label the values (`labRes_spec`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

/-- The separation exponent: distinct values are at least `2^{-K}` apart. -/
def resK (f : ℤ[X]) (N : ℕ) (E : Fin N → SLP f.natDegree) : ℕ :=
  (((List.ofFn E).map slpΔ).sum * (polySize f + 2) + 2) * (N * N + 1) ^ 2

/-- The precision of the approximations. -/
def resPrec (f : ℤ[X]) (N : ℕ) (E : Fin N → SLP f.natDegree) : ℕ :=
  resK f N E + 3 + ((List.ofFn E).map slpΔ).sum * (polySize f + 4)

/-- The approximate values. -/
def resVals (f : ℤ[X]) (N : ℕ) (E : Fin N → SLP f.natDegree) (c : List (ℚ × ℚ)) :
    List (ℚ × ℚ) :=
  List.ofFn fun j => (E j).evalApprox (resPrec f N E) fun i => c.getD i (0, 0)

/-- **Labelled resolvents.**

Uncharged local steps:
* `SLP.evalApprox (resPrec f N E)` of each `E_j` at the labelled approximations: one rounded complex
  operation per gate, `Σ_j size E_j` in all, charged by `stepsP (Σ_j size E_j)`;
* the final `if` on the Boolean result of the pair test: constant. -/
def labResP (f : ℤ[X]) (a : List (ℚ × ℚ)) (N : ℕ) (E : Fin N → SLP f.natDegree) :
    GProg (Option (ℤ[X] × List (ℚ × ℚ))) := do
  let H ← symPolySLPP f a (List.ofFn E)
  let c ← labApproxP f a (resPrec f N E)
  stepsP ((List.ofFn E).map SLP.size).sum
  let θ ← powQP (1 / 4) (resK f N E + 1)
  let ok ← pairCheckP θ (resVals f N E c)
  pure (if ok then some (H, resVals f N E c) else none)

variable {O : GOracle}

theorem run_labResP (hO : Level0Spec O) (f : ℤ[X]) (a : List (ℚ × ℚ)) (N : ℕ)
    (E : Fin N → SLP f.natDegree) :
    (labResP f a N E).run O =
      if (pairCheckP ((1 / 4) ^ (resK f N E + 1))
          (resVals f N E ((labApproxP f a (resPrec f N E)).run O))).run O
      then some ((symPolySLPP f a (List.ofFn E)).run O,
        resVals f N E ((labApproxP f a (resPrec f N E)).run O))
      else none := by
  simp only [labResP, Prog.run_bind, run_powQP hO, Prog.run_pure']

theorem univ_val_map_eq_ofFn {α : Type*} {N : ℕ} (g : Fin N → α) :
    (Finset.univ.val.map g : Multiset α) = ↑(List.ofFn g) := by
  simp [List.ofFn_eq_map, Fin.univ_def]

theorem sum_ofFn_eq {N : ℕ} (g : Fin N → ℕ) : (List.ofFn g).sum = ∑ j, g j := by
  rw [List.sum_ofFn]

/-- **Separation of distinct values.** -/
theorem res_sep {f : ℤ[X]} (hm : f.Monic) (ℓ : Labelling f) {N : ℕ} (E : Fin N → SLP f.natDegree)
    (hstab : ∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun j => slpVal ℓ ((E j).relabel π)) =
      Finset.univ.val.map fun j => slpVal ℓ (E j))
    {i j : Fin N} (hij : slpVal ℓ (E i) ≠ slpVal ℓ (E j)) :
    ((2 : ℝ) ^ resK f N E)⁻¹ ≤ ‖slpVal ℓ (E i) - slpVal ℓ (E j)‖ := by
  classical
  set s := polySize f
  set Δ := ((List.ofFn E).map slpΔ).sum
  set v : Fin N → ℂ := fun j => slpVal ℓ (E j)
  let F : Fin N × Fin N → MvPolynomial (Fin f.natDegree) ℤ :=
    fun p => (E p.1).toMvPolynomial - (E p.2).toMvPolynomial
  have hFv : ∀ p, exprVal ℓ (F p) = v p.1 - v p.2 := fun p => by
    simp [F, v, exprVal, slpVal_eq_exprVal]
  have hmemv : ∀ π ∈ GalLab f ℓ, ∀ k, ∃ k', slpVal ℓ ((E k).relabel π) = v k' := by
    intro π hπ k
    have h := hstab π hπ
    have hk : slpVal ℓ ((E k).relabel π) ∈ (Finset.univ.val.map fun j => slpVal ℓ (E j)) := by
      rw [← h]; exact Multiset.mem_map.2 ⟨k, by simp, rfl⟩
    obtain ⟨k', -, hk'⟩ := Multiset.mem_map.1 hk
    exact ⟨k', hk'.symm⟩
  have hFst : ∀ π ∈ GalLab f ℓ, ∀ p, ∃ q,
      exprVal ℓ (MvPolynomial.rename π (F p)) = exprVal ℓ (F q) := by
    intro π hπ p
    obtain ⟨k₁, hk₁⟩ := hmemv π hπ p.1
    obtain ⟨k₂, hk₂⟩ := hmemv π hπ p.2
    refine ⟨(k₁, k₂), ?_⟩
    rw [hFv]
    simp only [F, map_sub]
    rw [show exprVal ℓ (MvPolynomial.rename π (E p.1).toMvPolynomial -
        MvPolynomial.rename π (E p.2).toMvPolynomial) =
        exprVal ℓ (MvPolynomial.rename π (E p.1).toMvPolynomial) -
        exprVal ℓ (MvPolynomial.rename π (E p.2).toMvPolynomial) by simp [exprVal],
      ← slpVal_relabel_eq_exprVal_rename, ← slpVal_relabel_eq_exprVal_rename, hk₁, hk₂]
  have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ s := fun k => norm_root_le hm (ℓ k).2
  have hvb : ∀ k, ‖v k‖ ≤ 2 ^ (Δ * (s + 2)) := fun k => by
    have hΔk : slpΔ (E k) ≤ Δ := by
      simp only [Δ]
      exact List.le_sum_of_mem (List.mem_map.2 ⟨E k, List.mem_ofFn' _ _ |>.2 ⟨k, rfl⟩, rfl⟩)
    exact (slp_val_le (E k) (fun i => (ℓ i : ℂ)) hroot).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔk))
  have hB1 : (1 : ℝ) ≤ 2 ^ (Δ * (s + 2) + 1) := one_le_pow₀ (by norm_num)
  have hFB : ∀ p, ‖exprVal ℓ (F p)‖ ≤ 2 ^ (Δ * (s + 2) + 1) := fun p => by
    rw [hFv, pow_succ]
    linarith [norm_sub_le (v p.1) (v p.2), hvb p.1, hvb p.2]
  have hsep := stable_sep hm ℓ F hFst hB1 hFB (i, j) (by rw [hFv]; exact sub_ne_zero.2 hij)
  rw [hFv, Fintype.card_prod, Fintype.card_fin] at hsep
  have hK : ((2 * 2 ^ (Δ * (s + 2) + 1) : ℝ) ^ ((N * N + 1) ^ 2))⁻¹ = ((2 : ℝ) ^ resK f N E)⁻¹ := by
    congr 1
    rw [← pow_succ', ← pow_mul]
    congr 1
    all_goals (simp only [resK, Δ, s]; try ring)
  rw [hK] at hsep
  exact hsep

theorem quarter_pow_cast' (K : ℕ) : (((1 / 4 : ℚ) ^ K : ℚ) : ℝ) = (((2 : ℝ) ^ K)⁻¹) ^ 2 := by
  push_cast; rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [one_div, inv_pow]

theorem getD_resVals (f : ℤ[X]) (N : ℕ) (E : Fin N → SLP f.natDegree) (c : List (ℚ × ℚ))
    (j : Fin N) : (resVals f N E c).getD j (0, 0) =
      (E j).evalApprox (resPrec f N E) fun i => c.getD i (0, 0) := by
  rw [resVals, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem slpΔ_le_sum_ofFn {n N : ℕ} (E : Fin N → SLP n) (j : Fin N) :
    slpΔ (E j) ≤ ((List.ofFn E).map slpΔ).sum :=
  List.le_sum_of_mem (List.mem_map.2 ⟨E j, (List.mem_ofFn' _ _).2 ⟨j, rfl⟩, rfl⟩)

/-- **Accuracy of the approximate values.** -/
theorem resVals_err (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (N : ℕ) (E : Fin N → SLP f.natDegree) (j : Fin N) :
    ‖toC ((resVals f N E ((labApproxP f a (resPrec f N E)).run O)).getD j (0, 0)) -
        slpVal ℓ (E j)‖ ≤ ((2 : ℝ) ^ (resK f N E + 3))⁻¹ := by
  have hm := hg.1
  obtain ⟨-, hc⟩ := labApprox_spec hO hg (resPrec f N E)
  set P := resPrec f N E
  set s := polySize f
  set Δ := ((List.ofFn E).map slpΔ).sum
  have hΔj := slpΔ_le_sum_ofFn E j
  have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ s := fun k => norm_root_le hm (ℓ k).2
  have hxy : ∀ k : Fin f.natDegree, ‖toC (((labApproxP f a P).run O).getD k (0, 0)) - (ℓ k : ℂ)‖ ≤
      ((2 : ℝ) ^ P)⁻¹ := fun k => by
    have := (hc k).le
    rwa [zpow_neg, zpow_natCast] at this
  have hPdef : P = resK f N E + 3 + Δ * (s + 4) := rfl
  have hp : slpΔ (E j) * (s + 4) ≤ P :=
    calc slpΔ (E j) * (s + 4) ≤ Δ * (s + 4) := Nat.mul_le_mul_right _ hΔj
      _ ≤ P := by rw [hPdef]; omega
  rw [getD_resVals]
  refine (slp_err (E j) (fun k => (ℓ k : ℂ)) _ hroot hxy hp).trans ?_
  calc ((2 : ℝ) ^ P)⁻¹ * 2 ^ (slpΔ (E j) * (s + 4)) ≤ ((2 : ℝ) ^ P)⁻¹ * 2 ^ (Δ * (s + 4)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
          (Nat.mul_le_mul_right _ hΔj)) (by positivity)
    _ = ((2 : ℝ) ^ (resK f N E + 3))⁻¹ := by
        rw [hPdef, pow_add, mul_inv]
        field_simp

/-- **The pair test decides injectivity.** -/
theorem labRes_check (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (N : ℕ) (E : Fin N → SLP f.natDegree)
    (hstab : ∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun j => slpVal ℓ ((E j).relabel π)) =
      Finset.univ.val.map fun j => slpVal ℓ (E j)) :
    (pairCheckP ((1 / 4) ^ (resK f N E + 1))
        (resVals f N E ((labApproxP f a (resPrec f N E)).run O))).run O = true ↔
      Function.Injective fun j => slpVal ℓ (E j) := by
  set vals := resVals f N E ((labApproxP f a (resPrec f N E)).run O)
  set K := resK f N E
  set u : ℝ := ((2 : ℝ) ^ K)⁻¹
  have hu : 0 < u := by positivity
  have hvlen : vals.length = N := by simp [vals, resVals]
  have herr : ∀ j : Fin N, ‖toC (vals.getD j (0, 0)) - slpVal ℓ (E j)‖ ≤ u / 8 := fun j => by
    refine (resVals_err hO hg N E j).trans (le_of_eq ?_)
    simp only [u]; rw [pow_add, mul_inv]; norm_num; ring
  have hθ : ((((1 / 4 : ℚ) ^ (K + 1)) : ℚ) : ℝ) = (u / 2) ^ 2 := by
    rw [quarter_pow_cast']
    congr 1
    simp only [u]
    rw [pow_succ, mul_inv]
    ring
  rw [run_pairCheckP hO]
  constructor
  · intro hok i j hij
    by_contra hne
    have h1 := hok i j (by rw [hvlen]; exact i.2) (by rw [hvlen]; exact j.2)
      (fun h => hne (Fin.ext h))
    rw [← Rat.cast_lt (K := ℝ), distSq_cast, hθ] at h1
    have e1 := herr i
    have e2 := herr j
    have hij' : slpVal ℓ (E i) = slpVal ℓ (E j) := hij
    have : ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ ≤ u / 4 := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC (vals.getD i (0, 0))) (slpVal ℓ (E j))
        (toC (vals.getD j (0, 0)))
      rw [norm_sub_rev (slpVal ℓ (E j))] at this
      rw [hij'] at e1
      linarith
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith
  · intro hinj i j hi hj hij
    rw [hvlen] at hi hj
    have hne : slpVal ℓ (E ⟨i, hi⟩) ≠ slpVal ℓ (E ⟨j, hj⟩) :=
      fun h => hij (congrArg Fin.val (hinj h))
    have hsep := res_sep hg.1 ℓ E hstab hne
    have e1 : ‖toC (vals.getD i (0, 0)) - slpVal ℓ (E ⟨i, hi⟩)‖ ≤ u / 8 := herr ⟨i, hi⟩
    have e2 : ‖toC (vals.getD j (0, 0)) - slpVal ℓ (E ⟨j, hj⟩)‖ ≤ u / 8 := herr ⟨j, hj⟩
    have tri : ‖slpVal ℓ (E ⟨i, hi⟩) - slpVal ℓ (E ⟨j, hj⟩)‖ ≤
        ‖slpVal ℓ (E ⟨i, hi⟩) - toC (vals.getD i (0, 0))‖ +
        ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ +
        ‖toC (vals.getD j (0, 0)) - slpVal ℓ (E ⟨j, hj⟩)‖ := by
      calc _ = ‖(slpVal ℓ (E ⟨i, hi⟩) - toC (vals.getD i (0, 0))) +
            (toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))) +
            (toC (vals.getD j (0, 0)) - slpVal ℓ (E ⟨j, hj⟩))‖ := by congr 1; ring
        _ ≤ _ := norm_add₃_le
    rw [norm_sub_rev (slpVal ℓ (E ⟨i, hi⟩)) (toC (vals.getD i (0, 0)))] at tri
    have h3 : 3 * u / 4 ≤ ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ := by
      change u ≤ _ at hsep
      linarith
    rw [← Rat.cast_lt (K := ℝ), distSq_cast, hθ]
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    nlinarith

/-- **Correctness of `labResP`.** -/
theorem labRes_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (N : ℕ) (E : Fin N → SLP f.natDegree)
    (hstab : ∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun j => slpVal ℓ ((E j).relabel π)) =
      Finset.univ.val.map fun j => slpVal ℓ (E j)) :
    ((labResP f a N E).run O = none ↔ ¬ Function.Injective fun j => slpVal ℓ (E j)) ∧
      ∀ H b, (labResP f a N E).run O = some (H, b) →
        H.map (Int.castRingHom ℂ) = ∏ j, (X - C (slpVal ℓ (E j))) ∧
        ApproxLabels b fun j => slpVal ℓ (E j) := by
  have hcheck := labRes_check hO hg N E hstab
  set vals := resVals f N E ((labApproxP f a (resPrec f N E)).run O)
  have hstab' : ∀ π ∈ GalLab f ℓ, ((List.ofFn E).map fun P => slpVal ℓ (P.relabel π) :
      Multiset ℂ) = ((List.ofFn E).map (slpVal ℓ) : Multiset ℂ) := by
    intro π hπ
    have h := hstab π hπ
    rw [univ_val_map_eq_ofFn, univ_val_map_eq_ofFn] at h
    simpa [List.map_ofFn, Function.comp_def] using h
  have hH := symPolySLP_spec hO hg (List.ofFn E) hstab'
  rw [List.map_ofFn, List.prod_ofFn] at hH
  rw [run_labResP hO]
  by_cases hok : (pairCheckP ((1 / 4) ^ (resK f N E + 1)) vals).run O = true
  · have hinj := hcheck.1 hok
    rw [if_pos hok]
    refine ⟨by simp [hinj], fun H b hHb => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hHb)
    refine ⟨by simpa using hH, by simp [vals, resVals], fun i j hij => ?_⟩
    have hne : slpVal ℓ (E i) ≠ slpVal ℓ (E j) := fun h => hij (hinj h)
    have hsep := res_sep hg.1 ℓ E hstab hne
    have e1 : ‖toC (vals.getD i (0, 0)) - slpVal ℓ (E i)‖ ≤ ((2 : ℝ) ^ (resK f N E + 3))⁻¹ :=
      resVals_err hO hg N E i
    have hu : ((2 : ℝ) ^ (resK f N E + 3))⁻¹ = ((2 : ℝ) ^ resK f N E)⁻¹ / 8 := by
      rw [pow_add, mul_inv]; norm_num; ring
    rw [hu] at e1
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ resK f N E)⁻¹ := by positivity
    have := norm_sub_le_norm_sub_add_norm_sub (slpVal ℓ (E i)) (toC (vals.getD i (0, 0)))
      (slpVal ℓ (E j))
    rw [norm_sub_rev (slpVal ℓ (E i)) (toC (vals.getD i (0, 0)))] at this
    linarith
  · have hok' : (pairCheckP ((1 / 4) ^ (resK f N E + 1)) vals).run O = false := by simpa using hok
    rw [hok']
    simp only [Bool.false_eq_true, ↓reduceIte, true_iff, reduceCtorEq, false_imp_iff,
      implies_true, and_true]
    exact fun hinj => hok (hcheck.2 hinj)

/-! ### Sizes and cost -/

/-- **Output size and cost of `labResP`.** -/
theorem labRes_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a N (E : Fin N → SLP f.natDegree),
      (∀ H b, (labResP f a N E).run O = some (H, b) → polySize H + approxListSize b ≤
          K * (f.natDegree + inSize f a + N + ∑ j, slpMeasure (E j) + 2) ^ K) ∧
        (labResP f a N E).cost O ≤
          K * (f.natDegree + inSize f a + N + ∑ j, slpMeasure (E j) + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := symPolySLP_cost hO hA
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let ΔB : ℕ → ℕ := fun X => X * ((X + 1) ^ 2 * (X + 1) + 1)
  let KB : ℕ → ℕ := fun X => (ΔB X * (X + 2) + 2) * (X * X + 1) ^ 2
  let PB : ℕ → ℕ := fun X => KB X + 3 + ΔB X * (X + 4)
  let E' : ℕ → ℕ := fun X => (X + PB X) + matchExp (X + PB X) (X + PB X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let m : ℕ → ℕ := fun X => (X + W X + 2) * X
  let AV : ℕ → ℕ := fun X => 2 * (m X + 2 * PB X + 4) + 6
  let G : ℕ → ℕ := fun X => Ks * (X + 2) ^ Ks + (K₁ * (X + PB X + 2) ^ K₁ + (X * (K₀ * 3 ^ K₀) +
    ((KB X + 1) * (K₀ * ((KB X + 2) * 6 + 4 + 2) ^ K₀) +
      X * X * 6 * (K₀ * (16 * AV X + (4 * (KB X + 1) + 4) + 2) ^ K₀)))) + (X * AV X + 1)
  have hΔB : PolyB ΔB := polyB_mul polyB_id (polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id
    (polyB_const 1)) 2) (polyB_add polyB_id (polyB_const 1))) (polyB_const 1))
  have hKB : PolyB KB := polyB_mul (polyB_add (polyB_mul hΔB (polyB_add polyB_id (polyB_const 2)))
    (polyB_const 2)) (polyB_pow (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1)) 2)
  have hPB : PolyB PB := polyB_add (polyB_add hKB (polyB_const 3))
    (polyB_mul hΔB (polyB_add polyB_id (polyB_const 4)))
  have hXP : PolyB fun X => X + PB X := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + PB X) polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hm : PolyB m := polyB_mul (polyB_add (polyB_add polyB_id hW) (polyB_const 2)) polyB_id
  have hAV : PolyB AV := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_add hm
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))) (polyB_const 6)
  have hG : PolyB G := polyB_add (polyB_add (polyB_mul (polyB_const Ks) (polyB_pow (polyB_add
    polyB_id (polyB_const 2)) Ks)) (polyB_add (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add
      hXP (polyB_const 2)) K₁)) (polyB_add (polyB_mul polyB_id (polyB_const _)) (polyB_add
        (polyB_mul (polyB_add hKB (polyB_const 1)) (polyB_mul (polyB_const K₀) (polyB_pow
          (polyB_add (polyB_add (polyB_mul (polyB_add hKB (polyB_const 2)) (polyB_const 6))
            (polyB_const 4)) (polyB_const 2)) K₀))) (polyB_mul (polyB_mul (polyB_mul polyB_id
              polyB_id) (polyB_const 6)) (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add
                (polyB_add (polyB_mul (polyB_const 16) hAV) (polyB_add (polyB_mul (polyB_const 4)
                  (polyB_add hKB (polyB_const 1))) (polyB_const 4))) (polyB_const 2)) K₀)))))))
    (polyB_add (polyB_mul polyB_id hAV) (polyB_const 1))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a N E => ?_⟩
  set X := f.natDegree + inSize f a + N + ∑ j, slpMeasure (E j)
  have hKX := hK X
  have hin : inSize f a ≤ X := by omega
  have hps : polySize f ≤ X := by unfold inSize at hin; omega
  have hNX : N ≤ X := by omega
  have hsumL : ((List.ofFn E).map slpMeasure).sum = ∑ j, slpMeasure (E j) := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  have hlenL : (List.ofFn E).length = N := List.length_ofFn
  have hmeas : ((List.ofFn E).map slpMeasure).sum ≤ X := by rw [hsumL]; omega
  have hΔ : ((List.ofFn E).map slpΔ).sum ≤ ΔB X := sum_slpΔ_le _ (by rw [hlenL]; exact hNX) hmeas
  have hKr : resK f N E ≤ KB X := by
    simp only [resK, KB]
    have e1 : ((List.ofFn E).map slpΔ).sum * (polySize f + 2) ≤ ΔB X * (X + 2) :=
      Nat.mul_le_mul hΔ (by omega)
    have e2 : (N * N + 1) ^ 2 ≤ (X * X + 1) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.mul_le_mul hNX hNX; omega) 2
    exact Nat.mul_le_mul (by omega) e2
  have hPr : resPrec f N E ≤ PB X := by
    simp only [resPrec, PB]
    have := Nat.mul_le_mul hΔ (by omega : polySize f + 4 ≤ X + 4)
    omega
  have hXs : f.natDegree + inSize f a + (List.ofFn E).length + ((List.ofFn E).map slpMeasure).sum
      ≤ X := by rw [hlenL, hsumL]
  obtain ⟨hKs1, hKs2⟩ := hKs f a (List.ofFn E)
  have hKsX : ∀ v, v ≤ Ks * (f.natDegree + inSize f a + (List.ofFn E).length +
      ((List.ofFn E).map slpMeasure).sum + 2) ^ Ks → v ≤ Ks * (X + 2) ^ Ks := fun v hv =>
    hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  set P := resPrec f N E
  set c := (labApproxP f a P).run O
  set P' := matchPrec f a P
  have hP' : P' ≤ E' X := by
    have h1 := matchPrec_le f a P
    have h2 := matchExp_mono (n := inSize f a + P) (n' := X + PB X)
      (T := inSize f a + P + 2) (T' := X + PB X + 2) (by omega) (by omega)
    simp only [E']; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (X + E' X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  have hy : ∀ i, approxSize (c.getD i (0, 0)) ≤ W X := fun i =>
    (approxSize_getD_le hcw i).trans (by simp only [W]; omega)
  set vals := resVals f N E c
  have hmemE : ∀ j : Fin N, (E j).size ≤ X ∧ (E j).deg ≤ X := fun j => by
    have h1 : slpMeasure (E j) ≤ ∑ j, slpMeasure (E j) :=
      Finset.single_le_sum (f := fun j => slpMeasure (E j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : (E j).size + (E j).deg = slpMeasure (E j) := rfl
    omega
  have hD0 : 0 < 2 ^ P := by positivity
  have hval : ∀ w ∈ vals, approxSize w ≤ AV X - 6 := by
    intro w hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hw
    have hs := cSmall_evalApprox (E j) P (fun i => c.getD i (0, 0)) (fun i => hy i) (hmemE j).1
      (hmemE j).2
    have h1 := ratSize_le_of_small hD0 (le_refl (2 ^ P)) hs.1
    have h2 := ratSize_le_of_small hD0 (le_refl (2 ^ P)) hs.2
    show approxSize ((E j).evalApprox P fun i => c.getD i (0, 0)) ≤ _
    have hmX : m X = (X + W X + 2) * X := rfl
    unfold approxSize
    simp only [AV]
    omega
  have hvlen : vals.length = N := by simp [vals, resVals]
  have hvsum : approxListSize vals ≤ X * AV X + 1 := by
    unfold approxListSize
    have := List.sum_le_length_nsmul (vals.map approxSize) (AV X - 6) fun d hd => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd; exact hval w hw
    rw [List.length_map, smul_eq_mul, hvlen] at this
    have e : N * (AV X - 6) ≤ X * AV X := Nat.mul_le_mul hNX (by omega)
    omega
  constructor
  · intro H b hHb
    rw [run_labResP hO] at hHb
    split_ifs at hHb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hHb)
    have h1 := hKsX _ hKs1
    show polySize ((symPolySLPP f a (List.ofFn E)).run O) + approxListSize vals ≤ _
    refine le_trans ?_ hKX
    simp only [G]
    omega
  · have hc0 := hKsX _ hKs2
    have hc1 : (labApproxP f a P).cost O ≤ K₁ * (X + PB X + 2) ^ K₁ :=
      (hK₁ f a P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc2 : (stepsP ((List.ofFn E).map SLP.size).sum).cost O ≤ X * (K₀ * 3 ^ K₀) := by
      refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
      have : ((List.ofFn E).map SLP.size).sum ≤ ((List.ofFn E).map slpMeasure).sum :=
        List.sum_le_sum fun Q _ => by
          have h2 : Q.size + Q.deg = slpMeasure Q := rfl
          omega
      omega
    have hr14 : ratSize (1 / 4 : ℚ) = 6 := by simp [ratSize, bitLen]; decide
    have hr1 : ratSize (1 : ℚ) = 4 := by simp [ratSize, bitLen]
    have hc3 : (powQP (1 / 4) (resK f N E + 1)).cost O ≤
        (KB X + 1) * (K₀ * ((KB X + 2) * 6 + 4 + 2) ^ K₀) := by
      have h := cost_powQP hO hK₀ (1 / 4) (resK f N E + 1)
      rw [hr14, hr1] at h
      refine h.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      have := Nat.mul_le_mul_right 6 (by omega : resK f N E + 1 + 1 ≤ KB X + 2)
      omega
    have hc4 : (pairCheckP ((1 / 4) ^ (resK f N E + 1)) vals).cost O ≤
        X * X * 6 * (K₀ * (16 * AV X + (4 * (KB X + 1) + 4) + 2) ^ K₀) := by
      have hv : ∀ k, approxSize (vals.getD k (0, 0)) ≤ AV X := fun k =>
        (approxSize_getD_le hval k).trans (by simp only [AV]; omega)
      refine (cost_le_of_allQ_size O hK₀ _ (allQ_mono O (fun q hq => ?_) _
        (allQ_pairCheckP hO _ vals hv))).trans (Nat.mul_le_mul ?_ le_rfl)
      · have := ratSize_quarter_pow (resK f N E + 1)
        omega
      · refine (queries_pairCheckP _ vals).trans ?_
        rw [hvlen]
        exact Nat.mul_le_mul (Nat.mul_le_mul hNX hNX) le_rfl
    simp only [labResP, Prog.cost_bind, Prog.cost_pure', run_powQP hO]
    change (symPolySLPP f a (List.ofFn E)).cost O + ((labApproxP f a P).cost O +
      ((stepsP ((List.ofFn E).map SLP.size).sum).cost O +
        ((powQP (1 / 4) (resK f N E + 1)).cost O +
          ((pairCheckP ((1 / 4) ^ (resK f N E + 1)) vals).cost O + 0)))) ≤ _
    refine le_trans ?_ hKX
    simp only [G]
    omega

/-- **Contract `IsLabelledResolventAlg`** for `labResP`. -/
theorem labResP_isLabelledResolventAlg : IsLabelledResolventAlg labResP := by
  intro O hO
  refine ⟨fun f a ℓ N E hg hstab => labRes_spec hO hg N E hstab, fun hA => ?_⟩
  obtain ⟨K, hK⟩ := labRes_cost hO hA
  exact ⟨K, fun f a N E H b h => (hK f a N E).1 H b h, fun f a N E => (hK f a N E).2⟩

end GaloisGroups.E2E.Core
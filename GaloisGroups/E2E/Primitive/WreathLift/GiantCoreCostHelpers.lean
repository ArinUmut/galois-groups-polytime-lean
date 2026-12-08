import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreRecSpec

/-!
# Cost Helpers for the Giant-Core Tree SLP Algorithm

Provides the initial star-tree invariants (`natDegree_lt_polySize`, `star_finRange_props`),
the single-exponential scale `giantCoreScale`, unconditional bounds on `findSepIntP`,
polynomial cost bounds for `findBlockProdsP` and `combineSLPsP`, call-count recurrence
arithmetic (`call_count_step_bound`), and the Case I child-fold cost bound
`cost_runCaseIChildrenP_le`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section StarAndScale

variable {O : GOracle}

theorem natDegree_lt_polySize (f : ℤ[X]) : f.natDegree < polySize f := by
  have h1 : f.natDegree + 1 ≤ polySize f := by
    unfold polySize
    calc f.natDegree + 1 = ∑ _i ∈ Finset.range (f.natDegree + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) :=
          Finset.sum_le_sum fun _ _ => by unfold bitLen; omega
  omega

/-- Properties of the initial star tree `RootTree.star (List.finRange n)` for `0 < n`. -/
theorem star_finRange_props {n : ℕ} (hn : 0 < n) :
    let T₀ := RootTree.star (List.finRange n)
    T₀.Valid ∧
    T₀.leaves = List.finRange n ∧
    (∀ H : Subgroup (Perm (Fin n)), InAutTree H T₀) ∧
    fixKer T₀ = ⊥ := by
  intro T₀
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hV : T₀.Valid := RootTree.valid_star hne (List.nodup_finRange n)
  have hL : T₀.leaves = List.finRange n := RootTree.leaves_star (List.finRange n)
  have hAut : ∀ H : Subgroup (Perm (Fin n)), InAutTree H T₀ := by
    intro H g _
    cases hfr : List.finRange n with
    | nil => exact absurd hfr hne
    | cons x₀ tl =>
      cases tl with
      | nil =>
        have hn1 : n = 1 := by
          have := congrArg List.length hfr; simp at this; exact this
        have hfix : g x₀ = x₀ := by ext; have := x₀.isLt; have := (g x₀).isLt; omega
        simp only [T₀, RootTree.star, hfr]
        exact TreeMapsTo.leaf hfix
      | cons x₁ tl' =>
        simp only [T₀, RootTree.star, hfr]
        have hlen : ((x₀ :: x₁ :: tl').map RootTree.leaf).length = n := by
          rw [List.length_map, ← hfr, List.length_finRange]
        let τ : Perm (Fin ((x₀ :: x₁ :: tl').map RootTree.leaf).length) :=
          (finCongr hlen).symm.permCongr g
        refine TreeMapsTo.node rfl τ fun i => ?_
        have hget : ∀ (j : Fin ((x₀ :: x₁ :: tl').map RootTree.leaf).length),
            ((x₀ :: x₁ :: tl').map RootTree.leaf)[j] = RootTree.leaf (finCongr hlen j) := by
          intro j
          simp only [Fin.getElem_fin, List.getElem_map]
          congr 1
          have hj_n : j.1 < n := by have := j.isLt; omega
          have hj_lt : j.1 < (List.finRange n).length := by rw [List.length_finRange]; exact hj_n
          have hidx : (x₀ :: x₁ :: tl')[j.1]'(by simpa using j.isLt) =
              (List.finRange n)[j.1]'hj_lt := by
            simp [hfr]
          rw [hidx, List.getElem_finRange]
          rfl
        simp only [finCongr_refl, Equiv.refl_apply]
        rw [hget i, hget (τ i)]
        refine TreeMapsTo.leaf ?_
        simp [τ, Equiv.permCongr_apply]
  have hfk : fixKer T₀ = ⊥ := by
    ext g; simp only [fixKer, Subgroup.mem_mk, Subgroup.mem_bot, hL, List.mem_finRange, true_implies]
    exact ⟨fun h => Equiv.ext h, fun h x => by rw [h]; rfl⟩
  exact ⟨hV, hL, hAut, hfk⟩

/-- Unconditional upper bound on the integer returned by `findSepIntP`: always lies in
`[start, start + bound]`, even without assuming a separating witness exists. -/
theorem findSepIntP_run_bounds (O : GOracle) (start bound : ℕ) (test : ℤ → GProg Bool) :
    (start : ℤ) ≤ (findSepIntP start bound test).run O ∧
    (findSepIntP start bound test).run O ≤ ((start + bound : ℕ) : ℤ) := by
  have haux : ∀ (rem cur : ℕ) (fb : ℤ),
      (start : ℤ) ≤ fb → fb ≤ ((start + bound : ℕ) : ℤ) →
      start ≤ cur → cur + rem ≤ start + bound + 1 →
      (start : ℤ) ≤ (findSepIntAux test fb cur rem).run O ∧
      (findSepIntAux test fb cur rem).run O ≤ ((start + bound : ℕ) : ℤ) := by
    intro rem; induction rem with
    | zero => intro _ _ h1 h2 _ _; exact ⟨h1, h2⟩
    | succ r ih =>
      intro cur fb h1 h2 hsc hle
      simp only [findSepIntAux, Prog.run_bind]
      split_ifs
      · simp only [Prog.run_pure']; omega
      · exact ih (cur + 1) fb h1 h2 (by omega) (by omega)
  exact haux (bound + 1) start (start : ℤ) le_rfl (by omega) le_rfl (by omega)

/-- Uniform cost scale `M + 2 ^ (6 * n) + inSize f a` for a recursive call of `giantCoreRecP`. -/
def giantCoreScale (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) : ℕ :=
  M + 2 ^ (6 * f.natDegree) + inSize f a

theorem giantCoreScale_le_bounds (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) :
    let n := f.natDegree
    let X := giantCoreScale f a M
    n ≤ X ∧ M ≤ X ∧ inSize f a ≤ X ∧ 4 ^ n ≤ X ∧ 8 ^ n ≤ X ∧ 64 ^ n ≤ X := by
  intro n X
  have hn : f.natDegree ≤ inSize f a := (natDegree_lt_polySize f).le.trans (by unfold inSize; omega)
  have h64 : 64 ^ f.natDegree = 2 ^ (6 * f.natDegree) := by rw [pow_mul]; norm_num
  have h8 : 8 ^ f.natDegree ≤ 64 ^ f.natDegree := Nat.pow_le_pow_left (by norm_num) f.natDegree
  have h4 : 4 ^ f.natDegree ≤ 64 ^ f.natDegree := Nat.pow_le_pow_left (by norm_num) f.natDegree
  dsimp only [n, X, giantCoreScale]
  refine ⟨hn.trans (Nat.le_add_left _ _),
    (Nat.le_add_right M _).trans (Nat.le_add_right _ _),
    Nat.le_add_left _ _,
    (h4.trans h64.le).trans ((Nat.le_add_left _ M).trans (Nat.le_add_right _ _)),
    (h8.trans h64.le).trans ((Nat.le_add_left _ M).trans (Nat.le_add_right _ _)),
    h64.le.trans ((Nat.le_add_left _ M).trans (Nat.le_add_right _ _))⟩

/-- Cost bound for `findBlockProdsP` in terms of `X = giantCoreScale f a M`. -/
theorem cost_findBlockProdsP_polyB (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (Ls : List (List (Fin f.natDegree))) (r : ℕ),
      0 < f.natDegree → Ls.length ≤ f.natDegree →
      (∀ L ∈ Ls, L.length ≤ f.natDegree) → r ≤ f.natDegree →
      (findBlockProdsP f a M Ls r).cost O ≤ K * (giantCoreScale f a M + 2) ^ K := by
  obtain ⟨Ksd, hKsd⟩ := cost_sepDistinctSLPsP hO hA
  let G : ℕ → ℕ := fun X =>
    (X ^ 3 + 1) * (Ksd * (X + X + X * (14 * X + 12) + X + 2) ^ Ksd)
  have hG : PolyB G :=
    polyB_mul (polyB_add (polyB_pow polyB_id 3) (polyB_const 1))
      (polyB_mul (polyB_const Ksd) (polyB_pow
        (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id)
          (polyB_mul polyB_id (polyB_add (polyB_mul (polyB_const 14) polyB_id) (polyB_const 12))))
          polyB_id) (polyB_const 2)) Ksd))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a M Ls r hn hLlen hLmem hr => ?_⟩
  set X := giantCoreScale f a M
  obtain ⟨hnX, hMX, hinX, -, -, -⟩ := giantCoreScale_le_bounds f a M
  simp only [findBlockProdsP, Prog.cost_bind, Prog.cost_pure', add_zero]
  refine (cost_findSepIntP_le O 0 (r ^ 3)
    (Ksd * (X + X + X * (14 * X + 12) + X + 2) ^ Ksd) _ fun k hk => ?_).trans ?_
  · refine (hKsd f a M _).trans (Nat.mul_le_mul_left Ksd (Nat.pow_le_pow_left ?_ Ksd))
    have hk_le : ((0 + k : ℕ) : ℤ) ≤ ((f.natDegree ^ 3 : ℕ) : ℤ) :=
      Int.ofNat_le.2 (by simpa using hk.trans (Nat.pow_le_pow_left hr 3))
    have htb : bitLen ((0 + k : ℕ) : ℤ) ≤ 8 * f.natDegree + 6 :=
      (giantCore_const_bitLen_le hn).1 _ (by omega) hk_le
    have hsum : ((Ls.map (blockProdAtSLP f.natDegree ((0 + k : ℕ) : ℤ))).map slpMeasure).sum ≤
        X * (14 * X + 12) := by
      have aux : ∀ ls : List (List (Fin f.natDegree)), (∀ L ∈ ls, L.length ≤ f.natDegree) →
          ((ls.map (blockProdAtSLP f.natDegree ((0 + k : ℕ) : ℤ))).map slpMeasure).sum ≤
            ls.length * (14 * X + 12) := by
        intro ls; induction ls with
        | nil => intro _; simp
        | cons L tl ih =>
          intro hls
          have h1 := blockProdAtSLP_spec.{0} f.natDegree ((0 + k : ℕ) : ℤ) L
          have hLle := hls L (by simp)
          have hb1 : bitLen 1 = 2 := by decide
          have hm : slpMeasure (blockProdAtSLP f.natDegree ((0 + k : ℕ) : ℤ) L) ≤ 14 * X + 12 := by
            unfold slpMeasure; omega
          have htl := ih fun L' hL' => hls L' (by simp [hL'])
          have hmul : (tl.length + 1) * (14 * X + 12) = tl.length * (14 * X + 12) + (14 * X + 12) :=
            Nat.succ_mul _ _
          rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, hmul]
          omega
      exact (aux Ls hLmem).trans (Nat.mul_le_mul_right _ (hLlen.trans hnX))
    rw [List.length_map]; omega
  · exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.pow_le_pow_left (hr.trans hnX) 3) 1)).trans (hK X)

/-- Cost bound for `combineSLPsP` when `z₁, z₂` have `≤ 40 * n ^ 4` gates, degree `≤ 20 * n ^ 2`,
constants `ConstBitsLe (8 * n + 6)`, and `ts.length ≤ 8 ^ n`. -/
theorem cost_combineSLPsP_polyB (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (z₁ z₂ : SLP f.natDegree)
      (ts : List (Perm (Fin f.natDegree))),
      0 < f.natDegree →
      z₁.WellFormed → z₂.WellFormed →
      z₁.gates.length ≤ 40 * f.natDegree ^ 4 → z₂.gates.length ≤ 40 * f.natDegree ^ 4 →
      z₁.deg ≤ 20 * f.natDegree ^ 2 → z₂.deg ≤ 20 * f.natDegree ^ 2 →
      z₁.ConstBitsLe (8 * f.natDegree + 6) → z₂.ConstBitsLe (8 * f.natDegree + 6) →
      ts.length ≤ 8 ^ f.natDegree →
      (combineSLPsP f a M z₁ z₂ ts).cost O ≤ K * (giantCoreScale f a M + 2) ^ K := by
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  let G : ℕ → ℕ := fun X =>
    (X + 1) * (Ksp * (X + (1300 * X ^ 5 + 20 * X ^ 2 + 12) + X + X + 2) ^ Ksp)
  have hG : PolyB G :=
    polyB_mul (polyB_add polyB_id (polyB_const 1))
      (polyB_mul (polyB_const Ksp) (polyB_pow
        (polyB_add (polyB_add (polyB_add (polyB_add polyB_id
          (polyB_add (polyB_add (polyB_mul (polyB_const 1300) (polyB_pow polyB_id 5))
            (polyB_mul (polyB_const 20) (polyB_pow polyB_id 2))) (polyB_const 12)))
          polyB_id) polyB_id) (polyB_const 2)) Ksp))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a M z₁ z₂ ts hn hW₁ hW₂ hG₁ hG₂ hD₁ hD₂ hC₁ hC₂ hts => ?_⟩
  let X := giantCoreScale f a M
  obtain ⟨hnX, hMX, hinX, -, h8X, -⟩ := giantCoreScale_le_bounds f a M
  simp only [combineSLPsP, Prog.cost_bind, Prog.cost_pure', add_zero]
  refine (cost_findSepIntP_le O 1 ts.length
    (Ksp * (X + (1300 * X ^ 5 + 20 * X ^ 2 + 12) + X + X + 2) ^ Ksp) _ fun k hk => ?_).trans ?_
  · unfold sepFromOneP
    refine (hKsp f a M _ _).trans (Nat.mul_le_mul_left Ksp (Nat.pow_le_pow_left ?_ Ksp))
    have hμ_le : ((1 + k : ℕ) : ℤ) ≤ ((1 + 8 ^ f.natDegree : ℕ) : ℤ) :=
      Int.ofNat_le.2 (by omega)
    have hμ_bits : bitLen ((1 + k : ℕ) : ℤ) ≤ 8 * f.natDegree + 6 :=
      (giantCore_const_bitLen_le hn).2.1 _ (by omega) hμ_le
    have hsp := slpAddConstMul_spec.{0} hW₁ hW₂ ((1 + k : ℕ) : ℤ)
    have hs1 : z₁.size ≤ 40 * f.natDegree ^ 4 * (8 * f.natDegree + 7) :=
      (SLP.size_le_of_constBitsLe hC₁).trans (Nat.mul_le_mul_right _ hG₁)
    have hs2 : z₂.size ≤ 40 * f.natDegree ^ 4 * (8 * f.natDegree + 7) :=
      (SLP.size_le_of_constBitsLe hC₂).trans (Nat.mul_le_mul_right _ hG₂)
    have hmeas : slpMeasure (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)) ≤ 1300 * X ^ 5 + 20 * X ^ 2 + 12 := by
      have hn1 : 1 ≤ f.natDegree := hn
      have h1 : f.natDegree ≤ f.natDegree ^ 5 := le_self_pow₀ hn1 (by omega)
      have h4 : f.natDegree ^ 4 ≤ f.natDegree ^ 5 := Nat.pow_le_pow_right hn1 (by omega)
      have h45 : f.natDegree ^ 4 * f.natDegree = f.natDegree ^ 5 := by ring
      have h5 : 40 * f.natDegree ^ 4 * (8 * f.natDegree + 7) +
          40 * f.natDegree ^ 4 * (8 * f.natDegree + 7) + (8 * f.natDegree + 6) + 3 ≤
          1300 * f.natDegree ^ 5 + 9 := by
        nlinarith only [hn1, h1, h4, h45]
      have h5X : 1300 * f.natDegree ^ 5 ≤ 1300 * X ^ 5 :=
        Nat.mul_le_mul_left 1300 (Nat.pow_le_pow_left hnX 5)
      have h2X : 20 * f.natDegree ^ 2 ≤ 20 * X ^ 2 :=
        Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hnX 2)
      unfold slpMeasure
      have hsz : (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)).size ≤ 1300 * X ^ 5 + 9 := by omega
      have hdg : (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)).deg ≤ 20 * X ^ 2 + 2 := by omega
      omega
    rw [List.length_map]; omega
  · exact (Nat.mul_le_mul_right _ (by omega : ts.length + 1 ≤ X + 1)).trans (hK X)

/-- Call-count arithmetic helper for Case I / Step A.1 / Case II / Case III. -/
theorem call_count_step_bound {r L : ℕ} :
    (2 ≤ r → 1 + 2 ^ (2 * r - 1 + L) ≤ 2 ^ (2 * r + L)) ∧
    (2 ≤ L → 1 + 2 ^ (2 * r + (L - 2)) ≤ 2 ^ (2 * r + L)) ∧
    (5 ≤ r → 5 ≤ L → 1 + 2 ^ (2 * r - 3 + L) + 2 ^ (2 * r + (L - 5)) ≤ 2 ^ (2 * r + L)) := by
  refine ⟨fun hr => ?_, fun hL => ?_, fun hr hL => ?_⟩
  · have h1 : 1 ≤ 2 ^ (2 * r - 1 + L) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (2 * r - 1 + L) + 2 ^ (2 * r - 1 + L) = 2 ^ (2 * r + L) := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    omega
  · have h1 : 1 ≤ 2 ^ (2 * r + (L - 2)) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 * 2 ^ (2 * r + (L - 2)) ≤ 2 ^ (2 * r + L) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have h1 : 2 ^ (2 * r + (L - 5)) ≤ 2 ^ (2 * r - 3 + L) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2 ^ (2 * r - 3 + L) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * 2 ^ (2 * r - 3 + L) ≤ 2 ^ (2 * r + L) := by
      have : 4 * 2 ^ (2 * r - 3 + L) = 2 ^ (2 * r - 3 + L + 2) := by rw [pow_add]; ring
      rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- Parameterized single-exponential scale `giantCoreScaleOn f a M r₀ = M + 2^(6*r₀) + inSize f a`.
Equals `giantCoreScale f a M` when `r₀ = f.natDegree`, and avoids `2^(6*n)` on small subtrees of size `≤ r₀`. -/
def giantCoreScaleOn (f : ℤ[X]) (a : List (ℚ × ℚ)) (M r₀ : ℕ) : ℕ :=
  M + 2 ^ (6 * r₀) + inSize f a

theorem giantCoreScaleOn_self (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) :
    giantCoreScaleOn f a M f.natDegree = giantCoreScale f a M := rfl

theorem giantCoreScaleOn_le_bounds (f : ℤ[X]) (a : List (ℚ × ℚ)) (M r₀ : ℕ) :
    let n := f.natDegree
    let X := giantCoreScaleOn f a M r₀
    n ≤ X ∧ M ≤ X ∧ inSize f a ≤ X ∧ 4 ^ r₀ ≤ X ∧ 8 ^ r₀ ≤ X ∧ 64 ^ r₀ ≤ X := by
  intro n X
  have hn : f.natDegree ≤ inSize f a := (natDegree_lt_polySize f).le.trans (by unfold inSize; omega)
  have h64 : 64 ^ r₀ = 2 ^ (6 * r₀) := by rw [pow_mul]; norm_num
  have h8 : 8 ^ r₀ ≤ 64 ^ r₀ := Nat.pow_le_pow_left (by norm_num) r₀
  have h4 : 4 ^ r₀ ≤ 64 ^ r₀ := Nat.pow_le_pow_left (by norm_num) r₀
  dsimp only [n, X, giantCoreScaleOn]
  refine ⟨hn.trans (Nat.le_add_left _ _),
    (Nat.le_add_right M _).trans (Nat.le_add_right _ _),
    Nat.le_add_left _ _,
    h4.trans (by rw [h64]; exact (Nat.le_add_left _ M).trans (Nat.le_add_right _ _)),
    h8.trans (by rw [h64]; exact (Nat.le_add_left _ M).trans (Nat.le_add_right _ _)),
    by rw [h64]; exact (Nat.le_add_left _ M).trans (Nat.le_add_right _ _)⟩

/-- Cost bound for `findBlockProdsP` in terms of `X = giantCoreScaleOn f a M r₀`. -/
theorem cost_findBlockProdsP_polyB_on (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M r₀ : ℕ) (Ls : List (List (Fin f.natDegree))) (r : ℕ),
      0 < f.natDegree → Ls.length ≤ f.natDegree →
      (∀ L ∈ Ls, L.length ≤ f.natDegree) → r ≤ f.natDegree →
      (findBlockProdsP f a M Ls r).cost O ≤ K * (giantCoreScaleOn f a M r₀ + 2) ^ K := by
  obtain ⟨Ksd, hKsd⟩ := cost_sepDistinctSLPsP hO hA
  let G : ℕ → ℕ := fun X =>
    (X ^ 3 + 1) * (Ksd * (X + X + X * (14 * X + 12) + X + 2) ^ Ksd)
  have hG : PolyB G := polyB_mul (polyB_add (polyB_pow polyB_id 3) (polyB_const 1))
    (polyB_mul (polyB_const Ksd) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id)
      (polyB_mul polyB_id (polyB_add (polyB_mul (polyB_const 14) polyB_id) (polyB_const 12))))
      polyB_id) (polyB_const 2)) Ksd))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a M r₀ Ls r hn hLlen hLmem hr => ?_⟩
  set X := giantCoreScaleOn f a M r₀
  obtain ⟨hnX, hMX, hinX, -, -, -⟩ := giantCoreScaleOn_le_bounds f a M r₀
  simp only [findBlockProdsP, Prog.cost_bind, Prog.cost_pure', add_zero]
  refine (cost_findSepIntP_le O 0 (r ^ 3)
    (Ksd * (X + X + X * (14 * X + 12) + X + 2) ^ Ksd) _ fun k hk => ?_).trans ?_
  · refine (hKsd f a M _).trans (Nat.mul_le_mul_left Ksd (Nat.pow_le_pow_left ?_ Ksd))
    have htb : bitLen ((0 + k : ℕ) : ℤ) ≤ 8 * f.natDegree + 6 :=
      (giantCore_const_bitLen_le hn).1 _ (by omega)
        (Int.ofNat_le.2 (by simpa using hk.trans (Nat.pow_le_pow_left hr 3)))
    have hsum_le : ((Ls.map (blockProdAtSLP f.natDegree ((0 + k : ℕ) : ℤ))).map slpMeasure).sum ≤
        Ls.length * (14 * X + 12) := by
      have aux : ∀ l : List (List (Fin f.natDegree)),
          (∀ L ∈ l, L.length ≤ f.natDegree) →
          ((l.map (blockProdAtSLP f.natDegree ((0 + k : ℕ) : ℤ))).map slpMeasure).sum ≤
            l.length * (14 * X + 12) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons L tl ih =>
          intro hl
          have hsp := blockProdAtSLP_spec.{0} f.natDegree ((0 + k : ℕ) : ℤ) L
          have hL : L.length ≤ f.natDegree := hl L (by simp)
          have h1 : bitLen (1 : ℤ) = 2 := by decide
          have hmeas : slpMeasure (blockProdAtSLP f.natDegree ((0 + k : ℕ) : ℤ) L) ≤ 14 * X + 12 := by
            unfold slpMeasure
            rw [hsp.2.2.2.2, h1]
            have := hsp.2.2.2.1
            omega
          have htl := ih fun L' hL' => hl L' (by simp [hL'])
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          calc slpMeasure (blockProdAtSLP f.natDegree ((0 + k : ℕ) : ℤ) L) +
                ((tl.map (blockProdAtSLP f.natDegree ((0 + k : ℕ) : ℤ))).map slpMeasure).sum
              ≤ (14 * X + 12) + tl.length * (14 * X + 12) := Nat.add_le_add hmeas htl
            _ = (tl.length + 1) * (14 * X + 12) := by ring
      exact aux Ls hLmem
    have hlen : (Ls.map (blockProdAtSLP f.natDegree ((0 + k : ℕ) : ℤ))).length ≤ X := by
      rw [List.length_map]; exact hLlen.trans hnX
    have hmul : Ls.length * (14 * X + 12) ≤ X * (14 * X + 12) :=
      Nat.mul_le_mul_right _ (hLlen.trans hnX)
    omega
  · refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.pow_le_pow_left (hr.trans hnX) 3) 1)).trans ?_
    exact hK X

/-- Cost bound for `combineSLPsP` in terms of `X = giantCoreScaleOn f a M r₀`, assuming `ts.length ≤ 8 ^ r₀`. -/
theorem cost_combineSLPsP_polyB_on (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M r₀ : ℕ) (z₁ z₂ : SLP f.natDegree)
      (ts : List (Perm (Fin f.natDegree))),
      0 < f.natDegree → r₀ ≤ f.natDegree →
      z₁.WellFormed → z₂.WellFormed →
      z₁.gates.length ≤ 40 * f.natDegree ^ 4 → z₂.gates.length ≤ 40 * f.natDegree ^ 4 →
      z₁.deg ≤ 20 * f.natDegree ^ 2 → z₂.deg ≤ 20 * f.natDegree ^ 2 →
      z₁.ConstBitsLe (8 * f.natDegree + 6) → z₂.ConstBitsLe (8 * f.natDegree + 6) →
      ts.length ≤ 8 ^ r₀ →
      (combineSLPsP f a M z₁ z₂ ts).cost O ≤ K * (giantCoreScaleOn f a M r₀ + 2) ^ K := by
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  let G : ℕ → ℕ := fun X =>
    (X + 1) * (Ksp * (X + (1300 * X ^ 5 + 20 * X ^ 2 + 12) + X + X + 2) ^ Ksp)
  have hG : PolyB G := polyB_mul (polyB_add polyB_id (polyB_const 1))
    (polyB_mul (polyB_const Ksp) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id
      (polyB_add (polyB_add (polyB_mul (polyB_const 1300) (polyB_pow polyB_id 5))
        (polyB_mul (polyB_const 20) (polyB_pow polyB_id 2))) (polyB_const 12)))
      polyB_id) polyB_id) (polyB_const 2)) Ksp))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a M r₀ z₁ z₂ ts hn hr₀_le hW1 hW2 hG1 hG2 hD1 hD2 hC1 hC2 hts => ?_⟩
  let X := giantCoreScaleOn f a M r₀
  obtain ⟨hnX, hMX, hinX, -, h8X, -⟩ := giantCoreScaleOn_le_bounds f a M r₀
  have h8r0_n : 8 ^ r₀ ≤ 8 ^ f.natDegree := Nat.pow_le_pow_right (by norm_num) hr₀_le
  simp only [combineSLPsP, Prog.cost_bind, Prog.cost_pure', add_zero]
  refine (cost_findSepIntP_le O 1 ts.length
    (Ksp * (X + (1300 * X ^ 5 + 20 * X ^ 2 + 12) + X + X + 2) ^ Ksp) _ fun k hk => ?_).trans ?_
  · unfold sepFromOneP
    refine (hKsp f a M _ _).trans (Nat.mul_le_mul_left Ksp (Nat.pow_le_pow_left ?_ Ksp))
    have hμ_le : ((1 + k : ℕ) : ℤ) ≤ ((1 + 8 ^ f.natDegree : ℕ) : ℤ) := by
      have : 1 + k ≤ 1 + 8 ^ f.natDegree := by omega
      exact Int.ofNat_le.2 this
    have hμ_bits : bitLen ((1 + k : ℕ) : ℤ) ≤ 8 * f.natDegree + 6 :=
      (giantCore_const_bitLen_le hn).2.1 _ (by omega) hμ_le
    have hsp := slpAddConstMul_spec.{0} hW1 hW2 ((1 + k : ℕ) : ℤ)
    have hcb := slpAddConstMul_constBitsLe hC1 hC2 hμ_bits
    have hsz : (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)).size ≤ 1300 * X ^ 5 + 10 := by
      have h1 := SLP.size_le_of_constBitsLe hcb
      have hgl : (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)).gates.length ≤ 80 * f.natDegree ^ 4 + 3 := by
        rw [hsp.2.2.1]; omega
      have hmul : (80 * f.natDegree ^ 4 + 3) * (8 * f.natDegree + 6 + 1) =
          640 * f.natDegree ^ 5 + 560 * f.natDegree ^ 4 + 24 * f.natDegree + 21 := by ring
      have hn15 : f.natDegree ≤ f.natDegree ^ 5 := le_self_pow₀ hn (by omega)
      have hn45 : f.natDegree ^ 4 ≤ f.natDegree ^ 5 := Nat.pow_le_pow_right hn (by omega)
      have h5X : 1300 * f.natDegree ^ 5 ≤ 1300 * X ^ 5 :=
        Nat.mul_le_mul_left 1300 (Nat.pow_le_pow_left hnX 5)
      have h2 := h1.trans (Nat.mul_le_mul_right _ hgl)
      omega
    have hdg : (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)).deg ≤ 20 * X ^ 2 + 2 := by
      have h2X : f.natDegree ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hnX 2
      have h3 := hsp.2.2.2.1
      omega
    have hpr : (ts.map fun g => ((1 : Perm (Fin f.natDegree)), g)).length ≤ X := by
      rw [List.length_map]; exact hts.trans h8X
    unfold slpMeasure; omega
  · refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hts.trans h8X) 1)).trans ?_
    exact hK X

/-- Cost bound for `runCaseIChildrenP` when each child call satisfies `GiantCoreRecSpec` and
the single-exponential cost invariant. -/
theorem cost_runCaseIChildrenP_le (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hn : 0 < f.natDegree) {M C_comb C_step : ℕ}
    {recCall : List (Perm (Fin f.natDegree)) → RootTree f.natDegree → GProg (GiantCoreOut f.natDegree)}
    {cs : List (RootTree f.natDegree)} (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin f.natDegree))} {aGens : List (Perm (Fin f.natDegree))}
    (haGens : genGroup aGens = A) (haLen : aGens.length ≤ f.natDegree * f.natDegree)
    (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (hTopTriv : ∀ g ∈ A, topPermOfTree cs g = 1)
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    (hCombCost : ∀ (z₁ z₂ : SLP f.natDegree) (ts : List (Perm (Fin f.natDegree))),
      z₁.WellFormed → z₂.WellFormed →
      z₁.gates.length ≤ 40 * f.natDegree ^ 4 → z₂.gates.length ≤ 40 * f.natDegree ^ 4 →
      z₁.deg ≤ 20 * f.natDegree ^ 2 → z₂.deg ≤ 20 * f.natDegree ^ 2 →
      z₁.ConstBitsLe (8 * f.natDegree + 6) → z₂.ConstBitsLe (8 * f.natDegree + 6) →
      ts.length ≤ 8 ^ (RootTree.node cs).leaves.length → (combineSLPsP f a M z₁ z₂ ts).cost O ≤ C_comb)
    (hRecSpec : ∀ (gens : List (Perm (Fin f.natDegree))) (c : RootTree f.natDegree),
      c ∈ cs → genGroup gens ≤ A → gens.length ≤ f.natDegree * f.natDegree →
      (genGroup gens).relIndex (GalLab f ℓ) * treePotential (genGroup gens) c ≤ M →
      GiantCoreRecSpec f ℓ (genGroup gens) c ((recCall gens c).run O))
    (hRecCost : ∀ (gens : List (Perm (Fin f.natDegree))) (c : RootTree f.natDegree),
      c ∈ cs → genGroup gens ≤ A → gens.length ≤ f.natDegree * f.natDegree →
      (genGroup gens).relIndex (GalLab f ℓ) * treePotential (genGroup gens) c ≤ M →
      (recCall gens c).cost O ≤ 2 ^ (2 * c.leaves.length + potLog (genGroup gens) c) * C_step) :
    (runCaseIChildrenP f a M recCall cs aGens).cost O ≤
      cs.length * C_comb +
        2 ^ (2 * (RootTree.node cs).leaves.length - 1 + potLog A (.node cs)) * C_step := by
  cases hV with
  | node hd2 hch hnd =>
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  have hA_fixChild : ∀ c ∈ cs, A ≤ autTree c := fun c hc g hgA => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    have hsp := topPermOfTree_spec hVnode (hAaut hgA) ⟨i, hi⟩
    have h1 : topPermOfTree cs g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hTopTriv g hgA]; rfl
    exact (congrArg (fun idx => cs[idx]) h1) ▸ hsp
  have hpot_node : treePotential A (.node cs) = treePotentialList A cs := by
    have hact : nodeActionOf A cs = .triv := by unfold nodeActionOf; exact ite_eq_left hTopTriv
    simp [treePotential, hact, phi]
  let n := f.natDegree
  have hr_le_n : (RootTree.node cs).leaves.length ≤ n := by
    have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  have hcs_le_n : cs.length ≤ n := by
    have aux : ∀ l : List (RootTree n), (∀ c ∈ l, 1 ≤ c.leaves.length) → l.length ≤ (RootTree.leavesList l).length := by
      intro l; induction l with
      | nil => intro _; simp [RootTree.leavesList]
      | cons c tl ih =>
        intro h; have h1 := h c (by simp); have h2 := ih fun x hx => h x (by simp [hx])
        simp only [RootTree.leavesList, List.length_append, List.length_cons]; omega
    exact (aux cs fun c hc => RootTree.leaves_length_pos_of_valid (hch c hc)).trans hr_le_n
  let mergeZ : Option (SLP n) → Option (SLP n) → List (Perm (Fin n)) → GProg (Option (SLP n)) :=
    fun z1Opt z2Opt cos =>
      Option.elim z1Opt (pure z2Opt) fun z1 =>
        Option.elim z2Opt (pure (some z1)) fun z2 => do
          let zComb ← combineSLPsP f a M z1 z2 cos
          pure (some zComb)
  let stepFn : (List (Perm (Fin n)) × List (Perm (Fin n)) × Option (SLP n) × List (RootTree n)) →
      RootTree n →
      GProg (List (Perm (Fin n)) × List (Perm (Fin n)) × Option (SLP n) × List (RootTree n)) :=
    fun st c => do
      let (curGens, curCosets, curZOpt, builtRev) := st
      let outC ← recCall curGens c
      let newCosets := composeTransversals curCosets outC.cosets
      let newZOpt ← mergeZ curZOpt outC.zSLP newCosets.tail
      pure (outC.uGens, newCosets, newZOpt, outC.tree :: builtRev)
  let CInv : List (RootTree n) → List (RootTree n) →
      (List (Perm (Fin n)) × List (Perm (Fin n)) × Option (SLP n) × List (RootTree n)) → Prop :=
    fun pref rem st =>
      let B := genGroup st.1
      let built := st.2.2.2.reverse
      B ≤ A ∧
      st.1.length ≤ n * n ∧
      (∀ t ∈ built, t.Valid) ∧
      IsLeftTransversal A B st.2.1 ∧
      B.relIndex A * treePotentialList B built * treePotentialList B rem ≤ treePotentialList A cs ∧
      (∀ z, st.2.2.1 = some z →
        z.WellFormed ∧
        z.gates.length ≤ pref.length * (30 * n ^ 3 + 3) ∧
        z.deg ≤ 14 * n ^ 2 + 2 * pref.length ∧
        z.ConstBitsLe (8 * n + 6))
  have hstep : ∀ (rem pref : List (RootTree n)) (st),
      cs = pref ++ rem → CInv pref rem st →
      (rem.foldlM stepFn st).cost O ≤
        rem.length * C_comb +
          (rem.map fun c => 2 ^ (2 * c.leaves.length + potLog A (.node cs)) * C_step).sum := by
    intro rem; induction rem with
    | nil => intro _ _ _ _; simp
    | cons c rest ih =>
      intro pref st hcs hinv
      rcases st with ⟨curGens, curCosets, curZOpt, builtRev⟩
      obtain ⟨hB_le, hcurLen, hbuiltV, hBtr, hBpot, hzBnd⟩ := hinv
      let B := genGroup curGens; let built := builtRev.reverse
      have hc_mem : c ∈ cs := by rw [hcs]; simp
      have hcV : c.Valid := hch c hc_mem
      have hB_aut_c : B ≤ autTree c := hB_le.trans (hA_fixChild c hc_mem)
      have hB_inf_c : B ⊓ autTree c = B := inf_eq_left.2 hB_aut_c
      have hpot_built_pos : 1 ≤ treePotentialList B built := treePotentialList_pos B built hbuiltV
      have hpot_rest_pos : 1 ≤ treePotentialList B rest := treePotentialList_pos B rest fun t ht =>
        hch t (by rw [hcs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
      have hBpot_c : B.relIndex A * treePotential B c ≤ treePotentialList A cs := by
        have hsplit : treePotentialList B (c :: rest) = treePotential B c * treePotentialList B rest := by
          simp [treePotentialList, hB_inf_c]
        rw [hsplit] at hBpot
        calc B.relIndex A * treePotential B c
            = B.relIndex A * 1 * (treePotential B c * 1) := by ring
          _ ≤ B.relIndex A * treePotentialList B built * (treePotential B c * treePotentialList B rest) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hpot_built_pos) (Nat.mul_le_mul_left _ hpot_rest_pos)
          _ ≤ treePotentialList A cs := hBpot
      have hB_M : B.relIndex (GalLab f ℓ) * treePotential B c ≤ M := by
        have hmul := Subgroup.relIndex_mul_relIndex B A (GalLab f ℓ) hB_le hAG
        calc B.relIndex (GalLab f ℓ) * treePotential B c
            = A.relIndex (GalLab f ℓ) * (B.relIndex A * treePotential B c) := by rw [← hmul]; ring
          _ ≤ A.relIndex (GalLab f ℓ) * treePotentialList A cs := Nat.mul_le_mul_left _ hBpot_c
          _ ≤ M := hpot_node ▸ hM
      have houtC := hRecSpec curGens c hc_mem hB_le hcurLen hB_M
      have hcostC := hRecCost curGens c hc_mem hB_le hcurLen hB_M
      have hpot_log_le : potLog B c ≤ potLog A (.node cs) := potLog_le_iff.2 (by
        rw [hpot_node]; exact (Nat.le_mul_of_pos_left _ (relIndex_pos' B A)).trans hBpot_c)
      have hcostC' : (recCall curGens c).cost O ≤ 2 ^ (2 * c.leaves.length + potLog A (.node cs)) * C_step :=
        hcostC.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left hpot_log_le _)))
      let outC := (recCall curGens c).run O
      let C := genGroup outC.uGens
      have hC_le_B : C ≤ B := houtC.u_le
      have hC_le_A : C ≤ A := hC_le_B.trans hB_le
      let newCosets := composeTransversals curCosets outC.cosets
      have hCtr : IsLeftTransversal A C newCosets :=
        isLeftTransversal_compose hC_le_B hB_le hBtr houtC.cosets_trans
      have hC_inf_outC : C ⊓ autTree outC.tree = C := inf_eq_left.2 houtC.inAutTree
      have hCpot_step : C.relIndex A * treePotentialList C (built ++ [outC.tree]) * treePotentialList C rest ≤
          treePotentialList A cs := by
        have hmul := Subgroup.relIndex_mul_relIndex C B A hC_le_B hB_le
        have h1 : treePotentialList C (built ++ [outC.tree]) =
            treePotentialList C built * treePotential C outC.tree := by
          simp [treePotentialList_append, treePotentialList, hC_inf_outC]
        have h2 : treePotentialList B (c :: rest) = treePotential B c * treePotentialList B rest := by
          simp [treePotentialList, hB_inf_c]
        rw [h1, ← hmul]
        calc C.relIndex B * B.relIndex A * (treePotentialList C built * treePotential C outC.tree) *
              treePotentialList C rest
            = B.relIndex A * treePotentialList C built * (C.relIndex B * treePotential C outC.tree) *
              treePotentialList C rest := by ring
          _ ≤ B.relIndex A * treePotentialList B built * treePotential B c * treePotentialList B rest :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
                (treePotentialList_mono hC_le_B built)) houtC.pot_conserve)
                (treePotentialList_mono hC_le_B rest)
          _ = B.relIndex A * treePotentialList B built * treePotentialList B (c :: rest) := by
              rw [Nat.mul_assoc _ (treePotential B c), ← h2]
          _ ≤ treePotentialList A cs := hBpot
      have hnewCosets_len : newCosets.tail.length ≤ 8 ^ (RootTree.node cs).leaves.length := by
        have htl : newCosets.tail.length ≤ newCosets.length := by cases newCosets <;> simp
        refine htl.trans ?_
        rw [isLeftTransversal_length_eq_relIndex hC_le_A hCtr]
        have hpos1 : 1 ≤ treePotentialList C (built ++ [outC.tree]) :=
          treePotentialList_pos C _ fun t ht => by
            rcases List.mem_append.1 ht with ht | ht
            · exact hbuiltV t ht
            · rw [List.mem_singleton.1 ht]; exact houtC.tree_valid
        have hpos2 : 1 ≤ treePotentialList C rest := treePotentialList_pos C rest fun t ht =>
          hch t (by rw [hcs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
        have h1 : C.relIndex A ≤ treePotential A (.node cs) := by
          rw [hpot_node]
          calc C.relIndex A = C.relIndex A * 1 * 1 := by ring
            _ ≤ C.relIndex A * treePotentialList C (built ++ [outC.tree]) * treePotentialList C rest :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hpos1) hpos2
            _ ≤ treePotentialList A cs := hCpot_step
        exact h1.trans ((treePotential_pos_and_le A hVnode).2.trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ 1)))
      have hpref_lt_n : pref.length < n := by
        have : pref.length + 1 ≤ cs.length := by rw [hcs, List.length_append, List.length_cons]; omega
        omega
      have hc_le_n : c.leaves.length ≤ n := by
        have := (RootTree.leaves_nodup_of_valid hcV).length_le_card; simpa [Fintype.card_fin] using this
      have hD_c_le : potLog B c - potLog C outC.tree ≤ 3 * n := by
        have := potLog_le_three_mul B hcV; omega
      have hcomb_and_next :
          (mergeZ curZOpt outC.zSLP newCosets.tail).cost O ≤ C_comb ∧
          ∀ z, (mergeZ curZOpt outC.zSLP newCosets.tail).run O = some z →
            z.WellFormed ∧
            z.gates.length ≤ (pref.length + 1) * (30 * n ^ 3 + 3) ∧
            z.deg ≤ 14 * n ^ 2 + 2 * (pref.length + 1) ∧
            z.ConstBitsLe (8 * n + 6) := by
        cases hcz : curZOpt with
        | none =>
          cases hoz : outC.zSLP with
          | none => simp [mergeZ]
          | some z2 =>
            obtain ⟨hW2, _, hCB2, hG2, hDeg2, _⟩ := houtC.zSLP_some z2 hoz
            have hG2' : z2.gates.length ≤ 30 * n ^ 3 := by
              have h1 := hG2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hc_le_n 2)) hD_c_le)
              have h2 : 10 * n ^ 2 * (3 * n) = 30 * n ^ 3 := by ring
              omega
            have hD2' : z2.deg ≤ 14 * n ^ 2 := by
              have h1 := hDeg2.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hc_le_n 2))
                (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hc_le_n) hD_c_le))
              have h2 : 2 * n ^ 2 + 4 * n * (3 * n) = 14 * n ^ 2 := by ring
              omega
            refine ⟨by simp [mergeZ], fun z hz => ?_⟩
            simp only [mergeZ, Option.elim, Prog.run_pure', Option.some.injEq] at hz; subst hz
            have hG2_step : z2.gates.length ≤ (pref.length + 1) * (30 * n ^ 3 + 3) :=
              hG2'.trans ((by omega : 30 * n ^ 3 ≤ 1 * (30 * n ^ 3 + 3)).trans
                (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
            refine ⟨hW2, hG2_step, by omega, hCB2⟩
        | some z1 =>
          obtain ⟨hW1, hG1, hD1, hC1⟩ := hzBnd z1 hcz
          cases hoz : outC.zSLP with
          | none =>
            refine ⟨by simp [mergeZ], fun z hz => ?_⟩
            simp only [mergeZ, Option.elim, Prog.run_pure', Option.some.injEq] at hz; subst hz
            refine ⟨hW1, hG1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), by omega, hC1⟩
          | some z2 =>
            obtain ⟨hW2, _, hC2, hG2, hD2, _⟩ := houtC.zSLP_some z2 hoz
            have hG2' : z2.gates.length ≤ 30 * n ^ 3 := by
              have h1 := hG2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hc_le_n 2)) hD_c_le)
              have h2 : 10 * n ^ 2 * (3 * n) = 30 * n ^ 3 := by ring
              omega
            have hD2' : z2.deg ≤ 14 * n ^ 2 := by
              have h1 := hD2.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hc_le_n 2))
                (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hc_le_n) hD_c_le))
              have h2 : 2 * n ^ 2 + 4 * n * (3 * n) = 14 * n ^ 2 := by ring
              omega
            have hG1_40 : z1.gates.length ≤ 40 * n ^ 4 := by
              have h1 : pref.length * (30 * n ^ 3 + 3) ≤ n * (30 * n ^ 3 + 3) :=
                Nat.mul_le_mul_right _ (by omega)
              have hmul : n * (30 * n ^ 3 + 3) = 30 * n ^ 4 + 3 * n := by ring
              have hn4 : n ≤ n ^ 4 := le_self_pow₀ hn (by omega)
              omega
            have hG2_40 : z2.gates.length ≤ 40 * n ^ 4 := by
              have h1 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by omega)
              omega
            have hD1_20 : z1.deg ≤ 20 * n ^ 2 := by
              have hn1 : n ≤ n ^ 2 := le_self_pow₀ hn (by omega); omega
            have hD2_20 : z2.deg ≤ 20 * n ^ 2 := by omega
            have hcc := hCombCost z1 z2 newCosets.tail hW1 hW2 hG1_40 hG2_40 hD1_20 hD2_20 hC1 hC2 hnewCosets_len
            refine ⟨by simp [mergeZ, hcc], fun z hz => ?_⟩
            simp only [mergeZ, Option.elim, Prog.run_bind, Prog.run_pure', Option.some.injEq] at hz
            unfold combineSLPsP at hz
            simp only [Prog.run_bind, Prog.run_pure'] at hz
            subst hz
            let μ := (findSepIntP 1 newCosets.tail.length
              (fun μ => sepFromOneP f a M (slpAddConstMul z1 z2 μ) newCosets.tail)).run O
            have hμb := findSepIntP_run_bounds O 1 newCosets.tail.length
              (fun μ => sepFromOneP f a M (slpAddConstMul z1 z2 μ) newCosets.tail)
            have hμ_bits : bitLen μ ≤ 8 * n + 6 :=
              (giantCore_const_bitLen_le hn).2.1 μ (by omega)
                (hμb.2.trans (Int.ofNat_le.2 (by
                  have hnew_n : newCosets.tail.length ≤ 8 ^ n :=
                    hnewCosets_len.trans (Nat.pow_le_pow_right (by norm_num) hr_le_n)
                  dsimp only [n] at hnew_n; omega)))
            have hsp := slpAddConstMul_spec.{0} hW1 hW2 μ
            refine ⟨hsp.1, ?_, ?_, slpAddConstMul_constBitsLe hC1 hC2 hμ_bits⟩
            · rw [hsp.2.2.1, Nat.add_mul, one_mul]; omega
            · exact hsp.2.2.2.1.trans (by omega)
      simp only [List.foldlM_cons, Prog.cost_bind]
      have hcs' : cs = (pref ++ [c]) ++ rest := by simpa [List.append_assoc] using hcs
      have hstep_run : (stepFn (curGens, curCosets, curZOpt, builtRev) c).run O =
          (outC.uGens, newCosets, (mergeZ curZOpt outC.zSLP newCosets.tail).run O, outC.tree :: builtRev) := by
        simp [stepFn, outC, newCosets]
      have hstep_cost : (stepFn (curGens, curCosets, curZOpt, builtRev) c).cost O =
          (recCall curGens c).cost O + (mergeZ curZOpt outC.zSLP newCosets.tail).cost O := by
        simp [stepFn, outC, newCosets]
      have hnextInv : CInv (pref ++ [c]) rest
          (outC.uGens, newCosets, (mergeZ curZOpt outC.zSLP newCosets.tail).run O, outC.tree :: builtRev) := by
        refine ⟨hC_le_A, houtC.uGens_len, ?_, hCtr, ?_, ?_⟩
        · intro t ht; simp only [List.reverse_cons, List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl; exact hbuiltV t ht; exact houtC.tree_valid
        · simpa [built] using hCpot_step
        · intro z hz; simpa [List.length_append] using hcomb_and_next.2 z hz
      have hrest := ih (pref ++ [c]) _ hcs' hnextInv
      rw [hstep_run, hstep_cost]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [Nat.succ_mul]
      have := hcomb_and_next.1
      omega
  have hfold_cost : ∀ (f1 f2 : (List (Perm (Fin n)) × List (Perm (Fin n)) × Option (SLP n) × List (RootTree n)) →
        RootTree n → GProg (List (Perm (Fin n)) × List (Perm (Fin n)) × Option (SLP n) × List (RootTree n))),
      (∀ st c, (f1 st c).run O = (f2 st c).run O ∧ (f1 st c).cost O = (f2 st c).cost O) →
      ∀ (l : List (RootTree n)) st, (l.foldlM f1 st).cost O = (l.foldlM f2 st).cost O := by
    intro f1 f2 hf l; induction l with
    | nil => intro _; rfl
    | cons c tl ih =>
      intro st; simp only [List.foldlM_cons, Prog.cost_bind, (hf st c).1, (hf st c).2, ih]
  have hinit : CInv [] cs (aGens, [1], none, []) :=
    ⟨haGens.le, haLen, by simp, haGens.symm ▸ isLeftTransversal_self A,
      by dsimp only; rw [haGens, Subgroup.relIndex_self]; simp [treePotentialList], fun _ h => by cases h⟩
  have hmain := hstep cs [] (aGens, [1], none, []) rfl hinit
  unfold runCaseIChildrenP
  simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
  rw [hfold_cost _ stepFn (fun ⟨curGens, curCosets, curZOpt, builtRev⟩ c => by
    constructor
    · simp only [stepFn, Prog.run_bind]
      cases curZOpt <;> cases ((recCall curGens c).run O).zSLP <;> simp [mergeZ, Prog.run_pure']
    · simp only [stepFn, Prog.cost_bind]
      cases curZOpt <;> cases ((recCall curGens c).run O).zSLP <;> simp [mergeZ, Prog.cost_pure'])]
  refine hmain.trans (Nat.add_le_add_left ?_ _)
  have hsum_eq : (cs.map fun c => 2 ^ (2 * c.leaves.length + potLog A (.node cs)) * C_step).sum =
      ((cs.map fun c => 2 ^ (2 * c.leaves.length)).sum) * (2 ^ potLog A (.node cs) * C_step) := by
    have aux : ∀ (l : List (RootTree n)) (L : ℕ),
        (l.map fun c => 2 ^ (2 * c.leaves.length + L) * C_step).sum =
        (l.map fun c => 2 ^ (2 * c.leaves.length)).sum * (2 ^ L * C_step) := by
      intro l L; induction l with
      | nil => simp
      | cons c tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, pow_add, add_mul]; ring
    exact aux cs (potLog A (.node cs))
  rw [hsum_eq]
  have hpow_sum := sum_two_pow_two_mul_le (cs.map fun c => c.leaves.length) (by simp [hd2])
    (fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact RootTree.leaves_length_pos_of_valid (hch c hc))
  have hr_sum : (cs.map fun c => c.leaves.length).sum = (RootTree.node cs).leaves.length := by
    have aux : ∀ l : List (RootTree n), (l.map fun c => c.leaves.length).sum = (RootTree.leavesList l).length := by
      intro l; induction l with
      | nil => simp [RootTree.leavesList]
      | cons c tl ih => simp [RootTree.leavesList, ih]
    exact aux cs
  rw [hr_sum, List.map_map] at hpow_sum
  calc ((cs.map fun c => 2 ^ (2 * c.leaves.length)).sum) * (2 ^ potLog A (.node cs) * C_step)
      ≤ 2 ^ (2 * (RootTree.node cs).leaves.length - 1) * (2 ^ potLog A (.node cs) * C_step) :=
        Nat.mul_le_mul_right _ hpow_sum
    _ = 2 ^ (2 * (RootTree.node cs).leaves.length - 1 + potLog A (.node cs)) * C_step := by
        rw [pow_add]; ring

end StarAndScale

end GaloisGroups.E2E.Primitive

import Mathlib
import GaloisGroups.E2E.Core.SymPoly

/-!
# Approximations of expression values

* `labApprox_small`: the outputs of `labApproxP f a P` satisfy the size invariant
  `CSmall D 1 W` for the common denominator `D ≤ 2^{2nW}` and `W` polynomial in
  `size f + size a + P`.
* `valsP f a P E`: approximations `ṽ_j` of the values `E_j(α)`, with
  `|ṽ_j - E_j(α)| ≤ 2^{-P} 2^{Δ(s+4)}` (`vals_spec`, `Δ = Σ mvSize`, `s = size f`), the size
  invariant of the outputs (`vals_small`) and the cost (`vals_cost`).
* `symPoly_outSize`: the bit size of the output of `symPolyP` is polynomial in the input size.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

variable {O : GOracle}

/-- The labelled approximations as a function on labels. -/
def labPts (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ) (i : Fin f.natDegree) : ℚ × ℚ :=
  ((labApproxP f a P).run O).getD i (0, 0)

/-- Their common denominator. -/
def labDen (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ) : ℕ :=
  ∏ i : Fin f.natDegree, ((labPts O f a P i).1.den * (labPts O f a P i).2.den)

/-- The size bound of the labelled approximations. -/
def labW (KA : ℕ) (X : ℕ) : ℕ :=
  KA * (X + (X + matchExp X (X + 2) + 2) + 2) ^ KA + 12

theorem polyB_labW (KA : ℕ) : PolyB (labW KA) := by
  unfold labW
  exact polyB_add (polyB_mul (polyB_const KA) (polyB_pow (polyB_add (polyB_add polyB_id
    (polyB_add (polyB_add polyB_id polyB_matchExp) (polyB_const 2))) (polyB_const 2)) KA))
    (polyB_const 12)

theorem labW_mono (KA : ℕ) {X Y : ℕ} (h : X ≤ Y) : labW KA X ≤ labW KA Y := by
  unfold labW
  have := matchExp_mono (n := X) (n' := Y) (T := X + 2) (T' := Y + 2) h (by omega)
  have : (X + (X + matchExp X (X + 2) + 2) + 2) ^ KA ≤ (Y + (Y + matchExp Y (Y + 2) + 2) + 2) ^ KA :=
    Nat.pow_le_pow_left (by omega) _
  have := Nat.mul_le_mul_left KA this
  omega

/-- **Size invariant of the labelled approximations.** -/
theorem labApprox_small (hO : Level0Spec O) {KA : ℕ}
    (hKA : ∀ q : Query, ansSize q (O.ans q) ≤ KA * (q.size + 2) ^ KA) (f : ℤ[X])
    (a : List (ℚ × ℚ)) (P : ℕ) :
    0 < labDen O f a P ∧
      labDen O f a P ≤ 2 ^ (2 * labW KA (inSize f a + P) * f.natDegree) ∧
      ∀ i, CSmall (labDen O f a P) 1 (labW KA (inSize f a + P)) (labPts O f a P i) := by
  set X := inSize f a + P
  set c := (labApproxP f a P).run O
  set P' := matchPrec f a P
  have hP' : P' ≤ X + matchExp X (X + 2) + 2 := matchPrec_le f a P
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + (X + matchExp X (X + 2) + 2) + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤
          KA * (X + (X + matchExp X (X + 2) + 2) + 2) ^ KA := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
        have : polySize f ≤ X := by simp only [X, inSize]; omega
        omega
      omega
    · rw [approxSize_zero]; omega
  have hsize : ∀ i, approxSize (labPts O f a P i) ≤ labW KA X := fun i =>
    (approxSize_getD_le hcw i).trans (by unfold labW; omega)
  refine ⟨Finset.prod_pos fun i _ => by positivity, ?_, fun i => ?_⟩
  · have hfac : ∀ i ∈ (Finset.univ : Finset (Fin f.natDegree)),
        (labPts O f a P i).1.den * (labPts O f a P i).2.den ≤ 2 ^ labW KA X * 2 ^ labW KA X := by
      intro i _
      have h := hsize i
      unfold approxSize at h
      exact Nat.mul_le_mul ((den_le_two_pow _).trans (Nat.pow_le_pow_right (by norm_num)
        (by omega))) ((den_le_two_pow _).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    calc labDen O f a P ≤ ∏ _i : Fin f.natDegree, (2 ^ labW KA X * 2 ^ labW KA X) :=
          Finset.prod_le_prod' hfac
      _ = 2 ^ (2 * labW KA X * f.natDegree) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add, ← pow_mul]; ring_nf
  · have h := hsize i
    unfold approxSize at h
    have hd1 : (labPts O f a P i).1.den ∣ labDen O f a P :=
      dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hd2 : (labPts O f a P i).2.den ∣ labDen O f a P :=
      dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have h1 : Small (labDen O f a P) 1 (labW KA X) (labPts O f a P i).1 :=
      (small_of_den_dvd _ hd1).mono le_rfl (by omega)
    have h2 : Small (labDen O f a P) 1 (labW KA X) (labPts O f a P i).2 :=
      (small_of_den_dvd _ hd2).mono le_rfl (by omega)
    exact ⟨h1, h2⟩

/-! ### Values of expressions -/

/-- Approximations of the values of the expressions `E`.

Uncharged local steps: as `evalMvP` (not computable); `valsS` is the computable form. -/
def valsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ) (E : List (MvPolynomial (Fin f.natDegree) ℤ)) :
    GProg (List (ℚ × ℚ)) := do
  let c ← labApproxP f a P
  E.mapM fun Ej => evalMvP (fun i => c.getD i (0, 0)) Ej

theorem run_valsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ)
    (E : List (MvPolynomial (Fin f.natDegree) ℤ)) :
    (valsP f a P E).run O = E.map fun Ej => (evalMvP (labPts O f a P) Ej).run O := by
  simp only [valsP, Prog.run_bind, Prog.run_mapM]
  rfl

/-- **Accuracy of the values.** -/
theorem vals_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (P : ℕ) (Ej : MvPolynomial (Fin f.natDegree) ℤ) :
    ‖toC ((evalMvP (labPts O f a P) Ej).run O) - exprVal ℓ Ej‖ ≤
      ((2 : ℝ) ^ P)⁻¹ * 2 ^ (mvSize Ej * (polySize f + 4)) := by
  have ⟨hm, _, _, _⟩ := hg
  obtain ⟨-, hc⟩ := labApprox_spec hO hg P
  rw [toC_run_evalMvP hO]
  have hxy : ∀ k, ‖toC (labPts O f a P k) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ P)⁻¹ := fun k => by
    have := (hc k).le
    rwa [zpow_neg, zpow_natCast] at this
  have h := norm_aeval_sub_le Ej (R := 2 ^ polySize f) (one_le_pow₀ (by norm_num))
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    (fun k => norm_root_le hm (ℓ k).2) hxy
  exact h.trans (err_le _ _ (by positivity))

theorem vals_small (hO : Level0Spec O) {KA : ℕ}
    (hKA : ∀ q : Query, ansSize q (O.ans q) ≤ KA * (q.size + 2) ^ KA) (f : ℤ[X])
    (a : List (ℚ × ℚ)) (P : ℕ) (Ej : MvPolynomial (Fin f.natDegree) ℤ) :
    CSmall (labDen O f a P) (mvSize Ej) (mvSize Ej * (labW KA (inSize f a + P) + 3))
      ((evalMvP (labPts O f a P) Ej).run O) :=
  cSmall_run_evalMvP hO (labApprox_small hO hKA f a P).2.2 Ej

/-- **Cost of the values.** -/
theorem vals_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a P E, (valsP f a P E).cost O ≤
      K * (f.natDegree + inSize f a + P + (E.map mvSize).sum + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let W : ℕ → ℕ := labW KA
  let d : ℕ → ℕ := fun X => 2 * W X * X
  let G : ℕ → ℕ := fun X => K₁ * (X + 2) ^ K₁ +
    (X * (6 * X + 2)) * (K₀ * (evalSize X (W X) (d X) + 2) ^ K₀)
  have hW : PolyB W := polyB_labW KA
  have hd : PolyB d := polyB_mul (polyB_mul (polyB_const 2) hW) polyB_id
  have hG : PolyB G := polyB_add (polyB_mul (polyB_const K₁)
    (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₁))
    (polyB_mul (polyB_mul polyB_id (polyB_add (polyB_mul (polyB_const 6) polyB_id)
      (polyB_const 2))) (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add
        (polyB_mono (polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add
          (polyB_mul polyB_id (polyB_add hW (polyB_const 3))) hW) (polyB_mul (polyB_const 2)
          (polyB_mul (polyB_add polyB_id (polyB_const 1)) hd))) (polyB_const 4)))
          fun X => le_rfl) (polyB_const 2)) K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a P E =>
    le_trans ?_ (hK (f.natDegree + inSize f a + P + (E.map mvSize).sum))⟩
  set X := f.natDegree + inSize f a + P + (E.map mvSize).sum
  obtain ⟨hD0, hDd, hx⟩ := labApprox_small hO hKA f a P
  have hWX : labW KA (inSize f a + P) ≤ W X := labW_mono KA (by omega)
  have hDd' : labDen O f a P ≤ 2 ^ d X := hDd.trans (Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hWX) (by omega)))
  have hx' : ∀ i, CSmall (labDen O f a P) 1 (W X) (labPts O f a P i) := fun i =>
    (hx i).mono le_rfl hWX
  have hΔX : (E.map mvSize).sum ≤ X := by omega
  have hc1 : (labApproxP f a P).cost O ≤ K₁ * (X + 2) ^ K₁ :=
    (hK₁ f a P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hc2 : (E.mapM fun Ej => evalMvP (labPts O f a P) Ej).cost O ≤
      (X * (6 * X + 2)) * (K₀ * (evalSize X (W X) (d X) + 2) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rw [allQ_mapM]
      intro Ej hEj
      exact allQ_mono O (fun q hq => hq.trans (evalSize_mono
        (mvSize_le_sum hEj |>.trans hΔX) le_rfl le_rfl)) _ (allQ_evalMvP hO hD0 hDd' hx' Ej)
    · rw [queries_mapM]
      have h := List.sum_le_sum (l := E) (f := fun Ej => (evalMvP (labPts O f a P) Ej).queries O)
        (g := fun Ej => mvSize Ej * (6 * X + 2)) fun Ej hEj =>
          (queries_evalMvP_le _ Ej).trans (Nat.mul_le_mul_left _ (by
            have := mvSize_le_sum hEj; omega))
      rw [List.sum_map_mul_right] at h
      exact h.trans (Nat.mul_le_mul_right _ hΔX)
  simp only [valsP, Prog.cost_bind]
  change (labApproxP f a P).cost O +
    (E.mapM fun Ej => evalMvP (labPts O f a P) Ej).cost O ≤ G X
  simp only [G]
  omega

/-! ### Size of the output of `symPolyP` -/

theorem bitLen_round_le (q : ℚ) : bitLen (round q) ≤ ratSize q + 1 := by
  have h1 : |(round q : ℚ)| ≤ |q| + 1 := by
    have := abs_sub_round q
    calc |(round q : ℚ)| = |q - (q - round q)| := by ring_nf
      _ ≤ |q| + |q - round q| := abs_sub _ _
      _ ≤ |q| + 1 := by linarith
  have h2 : |q| ≤ |(q.num : ℚ)| := by
    have hq : q = q.num / q.den := (Rat.num_div_den q).symm
    have hden : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
    rw [hq, abs_div, abs_of_pos (by positivity : (0 : ℚ) < q.den)]
    rw [← Rat.num_div_den q] at *
    simp only [Rat.num_div_den] at *
    exact div_le_self (abs_nonneg _) hden
  have h3 : (round q).natAbs ≤ q.num.natAbs + 1 := by
    have : |(round q : ℚ)| ≤ |(q.num : ℚ)| + 1 := by linarith
    have : ((round q).natAbs : ℚ) ≤ (q.num.natAbs : ℚ) + 1 := by
      rw [Nat.cast_natAbs, Nat.cast_natAbs]; push_cast; exact_mod_cast this
    exact_mod_cast this
  unfold ratSize bitLen
  have h4 := Nat.size_le_size h3
  have h5 := nat_size_add_le q.num.natAbs 1
  have h6 : Nat.size 1 = 1 := by decide
  omega

theorem natDegree_intPoly_le (zs : List ℤ) : (intPoly zs).natDegree ≤ zs.length := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_intPoly, List.getD_eq_default _ _ (by exact_mod_cast hk.le)]

theorem polySize_intPoly_le (zs : List ℤ) : polySize (intPoly zs) ≤ (zs.map bitLen).sum + 2 := by
  unfold polySize
  have hsub : Finset.range ((intPoly zs).natDegree + 1) ⊆ Finset.range (zs.length + 1) :=
    Finset.range_mono (by have := natDegree_intPoly_le zs; omega)
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  simp only [coeff_intPoly]
  rw [Finset.sum_range_succ, List.getD_eq_default _ _ le_rfl, bitLen_zero]
  have : ∑ x ∈ Finset.range zs.length, bitLen (zs.getD x 0) = (zs.map bitLen).sum := by
    clear hsub
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [ih]; ring
  omega

/-- **The output of `symPolyP` has polynomial bit size.** -/
theorem symPoly_outSize (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a E, polySize ((symPolyP f a E).run O) ≤
      K * (f.natDegree + inSize f a + (E.map mvSize).sum + 2) ^ K := by
  obtain ⟨KA, hKA⟩ := hA
  let SP : ℕ → ℕ := fun X => symExp X X X
  let W : ℕ → ℕ := fun X => labW KA (X + SP X)
  let d : ℕ → ℕ := fun X => 2 * W X * X
  let G : ℕ → ℕ := fun X => (X + 1) * (1 + X * (X * (W X + 3) + 2) + 2 * (X * X * d X) + 5) + 2
  have hSP : PolyB SP := by
    have := polyB_add (polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
      (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 2))) (polyB_const 3)))
      (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 4)))) (polyB_const 2)
    exact polyB_mono this fun X => by simp only [SP, symExp]; omega
  have hW : PolyB W := polyB_comp (h := labW KA) (g := fun X => X + SP X) (polyB_labW KA)
    (polyB_add polyB_id hSP)
  have hd : PolyB d := polyB_mul (polyB_mul (polyB_const 2) hW) polyB_id
  have hG : PolyB G := polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
    (polyB_add (polyB_add (polyB_add (polyB_const 1) (polyB_mul polyB_id (polyB_add
      (polyB_mul polyB_id (polyB_add hW (polyB_const 3))) (polyB_const 2))))
      (polyB_mul (polyB_const 2) (polyB_mul (polyB_mul polyB_id polyB_id) hd)))
      (polyB_const 5))) (polyB_const 2)
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a E => le_trans ?_ (hK (f.natDegree + inSize f a + (E.map mvSize).sum))⟩
  set X := f.natDegree + inSize f a + (E.map mvSize).sum
  have hMΔ : E.length ≤ (E.map mvSize).sum := length_le_mvSize_sum E
  have hps : polySize f ≤ X := by simp only [X, inSize]; omega
  have hΔX : (E.map mvSize).sum ≤ X := by omega
  have hP : symPrec f E ≤ SP X := symExp_mono (by omega) hΔX hps
  obtain ⟨hD0, hDd, hx⟩ := labApprox_small hO hKA f a (symPrec f E)
  have hWX : labW KA (inSize f a + symPrec f E) ≤ W X := labW_mono KA (by omega)
  have hDd' : labDen O f a (symPrec f E) ≤ 2 ^ d X := hDd.trans (Nat.pow_le_pow_right
    (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hWX) (by omega)))
  set vals := E.map fun Ej => (evalMvP (labPts O f a (symPrec f E)) Ej).run O
  have hvals : ∀ v ∈ vals, CSmall (labDen O f a (symPrec f E)) (E.map mvSize).sum
      ((E.map mvSize).sum * (W X + 3)) v := by
    intro v hv
    obtain ⟨Ej, hEj, rfl⟩ := List.mem_map.1 hv
    exact (vals_small hO hKA f a _ Ej).mono (mvSize_le_sum hEj)
      (Nat.mul_le_mul (mvSize_le_sum hEj) (by omega))
  have hpc := cSmall_prodLin vals hvals
  rw [List.length_map] at hpc
  rw [run_symPolyP hO]
  change polySize (intPoly ((prodLin vals).map fun z => round z.1)) ≤ G X
  refine (polySize_intPoly_le _).trans ?_
  have hz : ∀ z ∈ prodLin vals, bitLen (round z.1) ≤
      1 + X * (X * (W X + 3) + 2) + 2 * (X * X * d X) + 5 := by
    intro z hz
    have h1 := bitLen_round_le z.1
    have h2 := ratSize_le_of_small hD0 hDd' (hpc z hz).1
    have e1 : 1 + E.length * ((E.map mvSize).sum * (W X + 3) + 2) ≤ 1 + X * (X * (W X + 3) + 2) :=
      by have := Nat.mul_le_mul (by omega : E.length ≤ X)
          (by have := Nat.mul_le_mul_right (W X + 3) hΔX; omega :
            (E.map mvSize).sum * (W X + 3) + 2 ≤ X * (W X + 3) + 2); omega
    have e2 : E.length * (E.map mvSize).sum * d X ≤ X * X * d X :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hΔX) le_rfl
    omega
  have hsum := List.sum_le_sum (l := prodLin vals) (f := fun z => bitLen (round z.1))
    (g := fun _ => 1 + X * (X * (W X + 3) + 2) + 2 * (X * X * d X) + 5) hz
  rw [List.map_map] at *
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_prodLin] at hsum
  have hvl : vals.length = E.length := List.length_map _
  rw [hvl] at hsum
  have : (E.length + 1) * (1 + X * (X * (W X + 3) + 2) + 2 * (X * X * d X) + 5) ≤
      (X + 1) * (1 + X * (X * (W X + 3) + 2) + 2 * (X * X * d X) + 5) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [G]
  change ((prodLin vals).map (bitLen ∘ fun z => round z.1)).sum + 2 ≤ _
  have : ((prodLin vals).map (bitLen ∘ fun z => round z.1)).sum =
      ((prodLin vals).map fun z => bitLen (round z.1)).sum := rfl
  omega

end

end GaloisGroups.E2E.Core

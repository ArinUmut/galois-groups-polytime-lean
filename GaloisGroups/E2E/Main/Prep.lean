import Mathlib
import GaloisGroups.E2E.Three.Spec2
import GaloisGroups.E2E.Core.MonicC
import GaloisGroups.E2E.Core.MatchLabel
import GaloisGroups.E2E.Core.LabApprox
import GaloisGroups.E2E.Core.Landau

/-!
# Input preparation: the monic reduction and the initial labels (B.1, B.2, §2.1)

`prepP f` returns `(g, a, b)`: the monic polynomial `g = a_n^{n-1} f(x/a_n)` (WP-1b's computable
`monicReduceC`), Pan's approximations `a` of the roots of `g` to `sepPrec g` bits, which label them
(the precision is below a quarter of the root separation `rootSep`), and `b = a / a_n`, which labels
the roots `α_i = β_i / a_n` of `f`.

* `prep_correct`: the correctness clause of `IsPrepA3Alg`;
* `prep_cost`: cost and the size of `(g, a)` polynomial in `size f`;
* `prepP_isPrepA3Alg`: **`IsPrepA3Alg prepP`**, the contract of the three-transitive package.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv GaloisGroups.E2E.Core

/-- The approximation `z / c`. -/
def divApprox (c : ℚ) (z : ℚ × ℚ) : ℚ × ℚ := (z.1 / c, z.2 / c)

/-- **Input preparation** (B.1 with B.2 and the labels of §2.1).

Uncharged local steps:
* `monicReduceC f`: the `n + 1` coefficients `f_i a_n^{n-1-i}` (products of integers of bit size at
  most `(n + 2)^2 size f`);
* `sepPrec g`: arithmetic on `size g` and `deg g`;
* the `2n` rational divisions of `divApprox`, charged one step per approximation (`stepsP`). -/
def prepP (f : ℤ[X]) : GProg (ℤ[X] × List (ℚ × ℚ) × List (ℚ × ℚ)) :=
  approxP (monicReduceC f) (sepPrec (monicReduceC f)) >>= fun a =>
  stepsP a.length >>= fun _ =>
  pure (monicReduceC f, a, a.map (divApprox (f.leadingCoeff : ℚ)))

variable {O : GOracle}

theorem run_prepP (f : ℤ[X]) :
    (prepP f).run O = (monicReduceC f, ansRoots O (monicReduceC f) (sepPrec (monicReduceC f)),
      (ansRoots O (monicReduceC f) (sepPrec (monicReduceC f))).map
        (divApprox (f.leadingCoeff : ℚ))) := by
  simp only [prepP, Prog.run_bind, Prog.run_pure']
  rfl

theorem mul_toC_divApprox {c : ℚ} (hc : c ≠ 0) (z : ℚ × ℚ) :
    (c : ℂ) * toC (divApprox c z) = toC z := by
  apply Complex.ext
  · simp only [toC, divApprox, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul,
      sub_zero]
    push_cast
    field_simp
  · simp only [toC, divApprox, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul,
      add_zero]
    push_cast
    field_simp

/-- Pan's approximations to `sepPrec g` bits label the roots of a monic separable `g`. -/
theorem exists_labelledBy_pan (hO : Level0Spec O) {g : ℤ[X]} (hm : g.Monic)
    (hsep : (fQ g).Separable) :
    ∃ ℓ : Labelling g, LabelledBy (fQ g) (ansRoots O g (sepPrec g)) ℓ := by
  set P := sepPrec g
  set a := ansRoots O g P with ha
  obtain ⟨ℓ', hℓ'⟩ := hO.pan g P hm hsep
  have hcard : Fintype.card ((fQ g).rootSet ℂ) = g.natDegree := by
    rw [card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)]
    exact natDegree_fQ
  have hlen : a.length = g.natDegree := by
    have := Fintype.card_congr ℓ'
    rwa [Fintype.card_fin, hcard] at this
  refine ⟨(finCongr hlen).symm.trans ℓ', hlen, fun i j hij => ?_⟩
  set i' : Fin a.length := (finCongr hlen).symm i
  set j' : Fin a.length := (finCongr hlen).symm j
  have hget : a.getD i (0, 0) = a.get i' := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact i.2)]; rfl
  have hij' : i' ≠ j' := fun h => hij ((finCongr hlen).symm.injective h)
  have hne : ℓ' i' ≠ ℓ' j' := fun h => hij' (ℓ'.injective h)
  have hsepij := rootSep hm hsep (ℓ' i').2 (ℓ' j').2 (fun h => hne (Subtype.ext h))
  have hε := hℓ' i'
  show ‖toC (a.getD i (0, 0)) - ℓ' i'‖ < ‖toC (a.getD i (0, 0)) - ℓ' j'‖
  rw [hget]
  -- `2^{-P} ≤ sep / 8`
  have hP : (2 : ℝ) ^ (-(P : ℤ)) * 8 = ((2 : ℝ) ^ ((polySize g + 1) * g.natDegree ^ 2))⁻¹ := by
    have hPz : (P : ℤ) = (((polySize g + 1) * g.natDegree ^ 2 : ℕ) : ℤ) + 3 := by
      simp [P, sepPrec]
    rw [hPz, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, mul_assoc]
    norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(P : ℤ)) := by positivity
  have hεi : ‖toC (a.get i') - ℓ' i'‖ < (2 : ℝ) ^ (-(P : ℤ)) := hε
  have htri := norm_sub_le_norm_sub_add_norm_sub ((ℓ' i' : ℂ)) (toC (a.get i')) (ℓ' j' : ℂ)
  have hrev : ‖(ℓ' i' : ℂ) - toC (a.get i')‖ = ‖toC (a.get i') - ℓ' i'‖ := norm_sub_rev _ _
  linarith

/-- The size of the computable monic reduction, for every `f`. -/
theorem polySize_monicReduceC_le (f : ℤ[X]) :
    polySize (monicReduceC f) ≤ (f.natDegree + 2) ^ 2 * polySize f + 2 := by
  by_cases hf : f = 0
  · subst hf
    have h1 : monicReduceC (0 : ℤ[X]) = 1 := by
      ext k
      rw [coeff_monicReduceC, coeff_one]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [show k ≠ 0 by omega, show ¬ k ≤ 0 by omega]
    rw [h1]
    simp [polySize, bitLen]
  · rw [monicReduceC_eq hf]
    exact (polySize_monicReduce_le hf).trans (Nat.le_add_right _ _)

theorem natDegree_monicReduceC_le (f : ℤ[X]) : (monicReduceC f).natDegree ≤ f.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_monicReduceC, if_neg (by omega)]

/-- **Correctness of the preparation** (the first clause of `IsPrepA3Alg`). -/
theorem prep_correct (hO : Level0Spec O) (f : ℤ[X]) (hf : InputOK f) :
    ∃ (hdeg : (monicReduceC f).natDegree = f.natDegree) (ℓg : Labelling (monicReduceC f))
      (ℓf : Labelling f),
      GoodInput (monicReduceC f) (ansRoots O (monicReduceC f) (sepPrec (monicReduceC f))) ℓg ∧
      LabelledBy (fQ f) ((ansRoots O (monicReduceC f) (sepPrec (monicReduceC f))).map
        (divApprox (f.leadingCoeff : ℚ))) ℓf ∧
      GalLab f ℓf = (GalLab _ ℓg).map (permCongrHom (finCongr hdeg)).toMonoidHom := by
  have hf0 : f ≠ 0 := hf.1.ne_zero
  have h1 : 1 ≤ f.natDegree := hf.2
  rw [monicReduceC_eq hf0]
  set g := monicReduce f with hgdef
  have hdeg : g.natDegree = f.natDegree := natDegree_monicReduce
  have hm : g.Monic := monicReduce_monic hf0
  have hirr : Irreducible g := irreducible_monicReduce hf.1 h1
  have hsep : (fQ g).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  obtain ⟨ℓg, hlab⟩ := exists_labelledBy_pan hO hm hsep
  set a := ansRoots O g (sepPrec g)
  set c : ℚ := (f.leadingCoeff : ℚ) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]; exact_mod_cast leadingCoeff_ne_zero.2 hf0
  set ℓf' : Fin g.natDegree ≃ (fQ f).rootSet ℂ := ℓg.trans (scaleRoot hf0 h1).symm
  have hmon : monicLabel hf0 h1 ℓf' = ℓg := by
    ext i
    simp [monicLabel, ℓf']
  set ℓf : Labelling f := (finCongr hdeg).symm.trans ℓf'
  refine ⟨hdeg, ℓg, ℓf, ⟨hm, hirr, hlab⟩, ⟨?_, fun i j hij => ?_⟩, ?_⟩
  · rw [List.length_map, hlab.1, hdeg]
  · -- `‖b_i - α_j‖ = ‖a_i - β_j‖ / |c|`
    have hcC : ((c : ℚ) : ℂ) = (f.leadingCoeff : ℂ) := by rw [hcdef]; push_cast; rfl
    have hval : ∀ k : Fin f.natDegree,
        (c : ℂ) * (ℓf k : ℂ) = (ℓg ((finCongr hdeg).symm k) : ℂ) := by
      intro k
      simp only [ℓf, ℓf', Equiv.trans_apply]
      rw [hcC]
      change (f.leadingCoeff : ℂ) * ((f.leadingCoeff : ℂ)⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel₀ (lc_ne_zero hf0), one_mul]
    have hi : (i : ℕ) < a.length := by rw [hlab.1, hdeg]; exact i.2
    have hgetb : (a.map (divApprox c)).getD i (0, 0) = divApprox c (a.getD i (0, 0)) := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
    have hkey : ∀ k : Fin f.natDegree,
        ‖toC (a.getD i (0, 0)) - (ℓg ((finCongr hdeg).symm k) : ℂ)‖ =
          ‖(c : ℂ)‖ * ‖toC ((a.map (divApprox c)).getD i (0, 0)) - (ℓf k : ℂ)‖ := by
      intro k
      rw [← norm_mul, mul_sub, hgetb, mul_toC_divApprox hc, hval]
    have hcpos : 0 < ‖(c : ℂ)‖ := norm_pos_iff.2 (by exact_mod_cast hc)
    have hl := hlab.2 ((finCongr hdeg).symm i) ((finCongr hdeg).symm j)
      (fun h => hij ((finCongr hdeg).symm.injective h))
    have hgi : a.getD ((finCongr hdeg).symm i : ℕ) (0, 0) = a.getD i (0, 0) := rfl
    rw [hgi, hkey i, hkey j] at hl
    exact lt_of_mul_lt_mul_left hl hcpos.le
  · ext π
    rw [Subgroup.mem_map_equiv]
    unfold GalLab
    rw [show ℓf = (finCongr hdeg).symm.trans ℓf' from rfl, mem_galPermGroup_trans,
      ← galPermGroup_monicLabel hf0 h1 ℓf', hmon]
    rfl

/-- The size bound used in the cost of the preparation. -/
theorem prep_sizes (f : ℤ[X]) :
    polySize (monicReduceC f) + sepPrec (monicReduceC f) ≤
      2 * ((polySize f + 2) ^ 2 * polySize f + 3) * (polySize f + 1) ^ 2 + 3 := by
  have hp := polySize_monicReduceC_le f
  have hn := natDegree_monicReduceC_le f
  have hnf := natDegree_le_polySize f
  have hn2 : (monicReduceC f).natDegree ^ 2 ≤ (polySize f + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hq : (f.natDegree + 2) ^ 2 ≤ (polySize f + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  unfold sepPrec
  have h3 : polySize (monicReduceC f) ≤ (polySize f + 2) ^ 2 * polySize f + 2 :=
    hp.trans (by gcongr)
  have h4 : 1 ≤ (polySize f + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h5 : (polySize (monicReduceC f) + 1) * (monicReduceC f).natDegree ^ 2 ≤
      ((polySize f + 2) ^ 2 * polySize f + 3) * (polySize f + 1) ^ 2 :=
    Nat.mul_le_mul (by omega) hn2
  nlinarith

/-- **Cost of the preparation** and the size of `(g, a)` (the second clause of `IsPrepA3Alg`). -/
theorem prep_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f, (prepP f).cost O ≤ K * (polySize f + 2) ^ K ∧
      inSize ((prepP f).run O).1 ((prepP f).run O).2.1 ≤ K * (polySize f + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let Q : ℕ → ℕ := fun X => 2 * ((X + 2) ^ 2 * X + 3) * (X + 1) ^ 2 + 3
  have hQ : PolyB Q := polyB_add (polyB_mul (polyB_mul (polyB_const 2)
    (polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id (polyB_const 2)) 2) polyB_id)
      (polyB_const 3))) (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)) (polyB_const 3)
  let C1 : ℕ → ℕ := fun X => K₀ * (Q X + 2) ^ K₀
  let C2 : ℕ → ℕ := fun X => KA * (Q X + 2) ^ KA
  let T : ℕ → ℕ := fun X => C1 X + C2 X * (K₀ * 3 ^ K₀) + (Q X + C2 X)
  have hT : PolyB T := polyB_add (polyB_add
    (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hQ (polyB_const 2)) K₀))
    (polyB_mul (polyB_mul (polyB_const KA) (polyB_pow (polyB_add hQ (polyB_const 2)) KA))
      (polyB_const _))) (polyB_add hQ
    (polyB_mul (polyB_const KA) (polyB_pow (polyB_add hQ (polyB_const 2)) KA)))
  obtain ⟨K, hK⟩ := hT
  refine ⟨K, fun f => ?_⟩
  set X := polySize f
  set g := monicReduceC f
  set a := ansRoots O g (sepPrec g) with ha
  have hs : polySize g + sepPrec g ≤ Q X := prep_sizes f
  have hcq : O.cost (.approxRoots g (sepPrec g)) ≤ C1 X :=
    (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp [Query.size]; omega) _))
  have hsz : approxListSize a ≤ C2 X :=
    (hKA (.approxRoots g (sepPrec g))).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp [Query.size]; omega) _))
  have hlen : a.length ≤ C2 X := (length_le_approxListSize a).trans hsz
  have hcost : (prepP f).cost O ≤ C1 X + C2 X * (K₀ * 3 ^ K₀) := by
    have h2 := cost_stepsP hK₀ (O := O) a.length
    have h3 : (approxP g (sepPrec g)).cost O = O.cost (.approxRoots g (sepPrec g)) :=
      Prog.cost_ask O _
    have h5 := Nat.mul_le_mul_right (K₀ * 3 ^ K₀) hlen
    simp only [prepP, Prog.cost_bind, Prog.cost_pure', add_zero]
    change (approxP g (sepPrec g)).cost O + (stepsP a.length).cost O ≤ _
    omega
  have hin : inSize ((prepP f).run O).1 ((prepP f).run O).2.1 ≤ Q X + C2 X := by
    rw [run_prepP]
    change polySize g + approxListSize a ≤ _
    omega
  have hT' : C1 X + C2 X * (K₀ * 3 ^ K₀) + (Q X + C2 X) ≤ K * (X + 2) ^ K := hK X
  exact ⟨hcost.trans (le_trans (Nat.le_add_right _ _) hT'),
    hin.trans (le_trans (Nat.le_add_left _ _) hT')⟩

/-- **`IsPrepA3Alg prepP`**: the input preparation of Theorems A, A3 and A4. -/
theorem prepP_isPrepA3Alg : IsPrepA3Alg prepP := by
  intro O hO
  refine ⟨fun f hf => ?_, fun hA => prep_cost hO hA⟩
  rw [run_prepP]
  exact prep_correct hO f hf

end GaloisGroups.E2E

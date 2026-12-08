import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBase
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingJoin
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingSocle
import GaloisGroups.E2E.CameronGalois.Resolvents
import GaloisGroups.E2E.Galois.Lemma23
import GaloisGroups.E2E.Core.ResolventInt

/-!
# Field-Theory and Numerical Helpers for `giantLinkingP_sound` (`GiantLinkingField`)

Supplies:
1. Exact specifications for `nfIsZeroCoeff` and `nfIsDegOne` (zero-padding-safe linear factor
   detection over `K.field`).
2. `nfPolyMul` evaluation (`toC_nfPolyMul_field`) and `LabelledBy` / root-separation lemmas for
   `(h₂'.toK K₀)` and `(nfPolyMul h₁' h₂').toK F₁₂`.
3. Galois-correspondence and resolvent lemmas on `GiantRelSystem`: irreducibility of `h₁'` and
   `h₂'` over `F₁₂`, fixed-field characterization of `F₁₂` and `Kₓ`, and `galPermGroup`
   identification for `h₂'` over `Kₓ` and `h₁' * h₂'` over `F₁₂`.
-/

set_option autoImplicit false
set_option maxErrors 500

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Modular coefficient-zero test `nfIsZeroCoeff` and `nfIsDegOne` -/

section NfDegOne

private lemma coeff_listToPoly' (l : List ℚ) (i : ℕ) : (listToPoly l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [listToPoly]
  | cons a l ih =>
    cases i with
    | zero => simp [listToPoly]
    | succ i => simp [listToPoly, ih, Polynomial.coeff_X_mul]

private lemma getD_qpolyAdd (a b : List ℚ) (i : ℕ) :
    (qpolyAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [qpolyAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp [qpolyAdd]
    | cons y ys =>
      cases i with
      | zero => simp [qpolyAdd]
      | succ i => simp only [qpolyAdd, List.getD_cons_succ, ih]

private lemma getD_qpolyScale (c : ℚ) (a : List ℚ) (i : ℕ) :
    (qpolyScale c a).getD i 0 = c * a.getD i 0 := by
  induction a generalizing i with
  | nil => simp [qpolyScale]
  | cons x xs ih =>
    cases i with
    | zero => simp [qpolyScale]
    | succ i => simp only [qpolyScale, List.map_cons, List.getD_cons_succ] at ih ⊢; exact ih i

private lemma length_qpolyModStep_le {d : ℕ} (μ₀ s : List ℚ)
    (_hs : s.length ≤ d + 1) : (qpolyModStep d μ₀ s).length ≤ d := by
  unfold qpolyModStep
  split_ifs with hle
  · exact hle
  · exact (List.length_take).trans_le (Nat.min_le_left _ _)

private lemma length_qpolyModμ_le {d : ℕ} (hd : 0 < d) (μ₀ : List ℚ) :
    ∀ c : List ℚ, (qpolyModμ d μ₀ c).length ≤ d
  | [] => by simp [qpolyModμ]
  | a :: rest => by
    simp only [qpolyModμ]
    refine length_qpolyModStep_le μ₀ _ ?_
    refine (length_qpolyAdd_le _ _).trans ?_
    have hr := length_qpolyModμ_le hd μ₀ rest
    simp only [List.length_cons, List.length_nil]
    omega

private lemma length_le_qpolyAdd_left (a b : List ℚ) : a.length ≤ (qpolyAdd a b).length := by
  induction a generalizing b with
  | nil => simp
  | cons _ _ ih =>
    cases b with
    | nil => simp [qpolyAdd]
    | cons _ _ =>
      simp only [qpolyAdd, List.length_cons]
      exact Nat.succ_le_succ (ih _)

private lemma eltVal_qpolyModStep {K : NFData} (hK : K.Valid) (s : List ℚ)
    (hs : s.length ≤ K.μ.natDegree + 1) :
    let d := K.μ.natDegree
    let μ₀ := (List.range d).map fun i => (K.μ.coeff i : ℚ)
    eltVal K (qpolyModStep d μ₀ s) = eltVal K s := by
  intro d μ₀
  unfold qpolyModStep
  split_ifs with hle
  · rfl
  · set top := s.getD d 0
    have hdeg_s : s.length = d + 1 := by omega
    have hpoly_eq : listToPoly ((qpolyAdd s (qpolyScale (-top) μ₀)).take d) =
        listToPoly s - Polynomial.C top * fQ K.μ := by
      ext j
      rw [coeff_listToPoly', Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_listToPoly']
      by_cases hj : j < d
      · have hj_lt : j < (qpolyAdd s (qpolyScale (-top) μ₀)).length :=
          lt_of_lt_of_le (by omega : j < s.length) (length_le_qpolyAdd_left _ _)
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
          ← List.getD_eq_getElem?_getD, getD_qpolyAdd, getD_qpolyScale]
        have hμj : μ₀.getD j 0 = (K.μ.coeff j : ℚ) := by
          rw [List.getD_eq_getElem?_getD]
          simp [μ₀, hj]
        have hfQj : (fQ K.μ).coeff j = (K.μ.coeff j : ℚ) := by simp [fQ]
        rw [hμj, hfQj]
        ring
      · have hge : d ≤ j := by omega
        have htake_len : ((qpolyAdd s (qpolyScale (-top) μ₀)).take d).length ≤ d :=
          List.length_take_le _ _
        have hget0 : ((qpolyAdd s (qpolyScale (-top) μ₀)).take d).getD j 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rw [hget0]
        by_cases hjd : j = d
        · subst hjd
          have htop : s.getD d 0 = top := rfl
          have hfQd : (fQ K.μ).coeff d = 1 := by
            rw [show (fQ K.μ).coeff d = (K.μ.coeff d : ℚ) from by simp [fQ]]
            exact_mod_cast hK.1.coeff_natDegree
          rw [htop, hfQd, mul_one, sub_self]
        · have hgt : d + 1 ≤ j := by omega
          have hs0 : s.getD j 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          have hfQ0 : (fQ K.μ).coeff j = 0 := by
            have hd_fQ : (fQ K.μ).natDegree ≤ d := by
              rw [show fQ K.μ = K.μ.map (Int.castRingHom ℚ) from rfl]
              exact Polynomial.natDegree_map_le
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd_fQ (by omega))
          rw [hs0, hfQ0, mul_zero, sub_zero]
    rw [eltVal, hpoly_eq, map_sub, map_mul]
    have hroot : Polynomial.aeval K.gen (fQ K.μ) = 0 :=
      (Polynomial.mem_rootSet_of_ne (by
        have hmon : (fQ K.μ).Monic := hK.1.map (Int.castRingHom ℚ)
        exact hmon.ne_zero)).1 (K.gen_isRoot hK)
    rw [hroot, mul_zero, sub_zero]
    rfl

private lemma eltVal_qpolyModμ {K : NFData} (hK : K.Valid) :
    ∀ c : List ℚ,
      eltVal K (qpolyModμ K.μ.natDegree ((List.range K.μ.natDegree).map fun i => (K.μ.coeff i : ℚ)) c) =
        eltVal K c
  | [] => by simp [qpolyModμ]
  | a :: rest => by
    have hirrQ : Irreducible (fQ K.μ) := irreducible_map_rat hK.1.isPrimitive hK.2.1
    have hd_pos : 0 < K.μ.natDegree := by
      have hpos : 0 < (fQ K.μ).natDegree := hirrQ.natDegree_pos
      have hle : (fQ K.μ).natDegree ≤ K.μ.natDegree := Polynomial.natDegree_map_le
      omega
    set d := K.μ.natDegree
    set μ₀ := (List.range d).map fun i => (K.μ.coeff i : ℚ)
    set r := qpolyModμ d μ₀ rest
    have hih := eltVal_qpolyModμ hK rest
    have hrlen : r.length ≤ d := length_qpolyModμ_le hd_pos μ₀ rest
    have hslen : (qpolyAdd [a] (0 :: r)).length ≤ d + 1 := by
      refine (length_qpolyAdd_le _ _).trans ?_
      simp only [List.length_cons, List.length_nil]
      omega
    have hstep := eltVal_qpolyModStep hK (qpolyAdd [a] (0 :: r)) hslen
    change eltVal K (qpolyModStep d μ₀ (qpolyAdd [a] (0 :: r))) = eltVal K (a :: rest)
    rw [hstep]
    have hadd_poly : listToPoly (qpolyAdd [a] (0 :: r)) = Polynomial.C a + Polynomial.X * listToPoly r := by
      ext i
      rw [coeff_listToPoly', getD_qpolyAdd, Polynomial.coeff_add, Polynomial.coeff_C]
      cases i with
      | zero => simp
      | succ i => simp [coeff_listToPoly', Polynomial.coeff_X_mul]
    have hcons : listToPoly (a :: rest) = Polynomial.C a + Polynomial.X * listToPoly rest := rfl
    rw [eltVal, hadd_poly, eltVal, hcons, map_add, map_add, map_mul, map_mul]
    have ih' : Polynomial.aeval K.gen (listToPoly r) = Polynomial.aeval K.gen (listToPoly rest) := hih
    rw [ih']

private lemma listToPoly_eq_zero_iff_all_zero (r : List ℚ) :
    listToPoly r = 0 ↔ r.all (fun q => decide (q = 0)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h q hq
    rw [decide_eq_true_eq]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    have hc := congrArg (fun p : ℚ[X] => p.coeff i) h
    rw [coeff_listToPoly', Polynomial.coeff_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some] at hc
    exact hc
  · intro h
    ext i
    rw [coeff_listToPoly', Polynomial.coeff_zero, List.getD_eq_getElem?_getD]
    cases hi : r[i]? with
    | none => rfl
    | some q =>
      have hq : q ∈ r := List.mem_of_getElem? hi
      exact of_decide_eq_true (h q hq)

private lemma natDegree_listToPoly_lt (r : List ℚ) {d : ℕ} (_hd : 0 < d) (hr : r.length ≤ d)
    (hne : listToPoly r ≠ 0) : (listToPoly r).natDegree < d := by
  by_contra hge
  have hle : d ≤ (listToPoly r).natDegree := by omega
  have hlead : (listToPoly r).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hne
  rw [Polynomial.leadingCoeff, coeff_listToPoly', List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by omega), Option.getD_none] at hlead
  exact hlead rfl

theorem nfIsZeroCoeff_iff {K : NFData} (hK : K.Valid) (c : List ℚ) :
    nfIsZeroCoeff K c = true ↔ eltVal K c = 0 := by
  have hirrQ : Irreducible (fQ K.μ) := irreducible_map_rat hK.1.isPrimitive hK.2.1
  have hd_pos : 0 < K.μ.natDegree := by
    have h1 := hirrQ.natDegree_pos
    have h2 : (fQ K.μ).natDegree ≤ K.μ.natDegree := Polynomial.natDegree_map_le
    omega
  have hd_ne : K.μ.natDegree ≠ 0 := hd_pos.ne'
  set d := K.μ.natDegree
  set μ₀ := (List.range d).map fun i => (K.μ.coeff i : ℚ)
  set r := qpolyModμ d μ₀ c
  have hspec : nfIsZeroCoeff K c = r.all fun q => decide (q = 0) := by
    dsimp only [nfIsZeroCoeff]
    split_ifs with hz
    · exact absurd hz hd_ne
    · rfl
  rw [hspec, ← listToPoly_eq_zero_iff_all_zero, ← eltVal_qpolyModμ hK c]
  constructor
  · intro hr0
    rw [eltVal, hr0, map_zero]
  · intro hae
    by_contra hne
    have hmonQ : (fQ K.μ).Monic := hK.1.map (Int.castRingHom ℚ)
    have hrt : Polynomial.aeval K.gen (fQ K.μ) = 0 :=
      (Polynomial.mem_rootSet_of_ne hmonQ.ne_zero).1 (K.gen_isRoot hK)
    have hmin : minpoly ℚ K.gen = fQ K.μ :=
      (minpoly.eq_of_irreducible_of_monic hirrQ hrt hmonQ).symm
    have hdvd : fQ K.μ ∣ listToPoly r := by
      rw [← hmin]
      exact minpoly.dvd ℚ K.gen hae
    have hdeg_le : (fQ K.μ).natDegree ≤ (listToPoly r).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    have hfQ_deg : (fQ K.μ).natDegree = d := by
      rw [show fQ K.μ = K.μ.map (Int.castRingHom ℚ) from rfl]
      exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    have hlt := natDegree_listToPoly_lt r hd_pos (length_qpolyModμ_le hd_pos μ₀ c) hne
    omega

theorem nfIsDegOne_spec {K : NFData} (hK : K.Valid) {g : NFPoly}
    (hmon : (g.toK K).Monic) (hirr : Irreducible (g.toK K)) :
    nfIsDegOne K g = true ↔ (g.toK K).natDegree = 1 := by
  have hcoeff : ∀ (l : NFPoly) (i : ℕ),
      (l.toK K).coeff i = ⟨eltVal K (l.getD i []), eltVal_mem K (l.getD i [])⟩ := by
    intro l
    induction l with
    | nil =>
      intro i
      apply Subtype.ext
      simp [NFPoly.toK, eltVal, listToPoly]
    | cons c cs ih =>
      intro i
      cases i with
      | zero => simp [NFPoly.toK]
      | succ i =>
        simp only [NFPoly.toK, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
          Polynomial.coeff_X_mul, List.getD_cons_succ]
        exact ih i
  have hzero_val : ∀ c, nfIsZeroCoeff K c = true ↔
      (⟨eltVal K c, eltVal_mem K c⟩ : K.field) = 0 := by
    intro c
    rw [nfIsZeroCoeff_iff hK]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hdrop : (g.drop 2).all (nfIsZeroCoeff K) = true ↔
      ∀ i, 2 ≤ i → (g.toK K).coeff i = 0 := by
    rw [List.all_eq_true]
    constructor
    · intro h i hi
      rw [hcoeff g i]
      by_cases hil : i < g.length
      · have hmem : g[i] ∈ g.drop 2 := by
          have : i - 2 < (g.drop 2).length := by simp; omega
          have heq : (g.drop 2)[i - 2] = g[i] := by simp [List.getElem_drop]; congr 1; omega
          rw [← heq]
          exact List.getElem_mem _
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
        exact (hzero_val g[i]).1 (h g[i] hmem)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        apply Subtype.ext; simp [eltVal, listToPoly]
    · intro h c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
      have hjg : 2 + j < g.length := by simp at hj; omega
      have heq : (g.drop 2)[j] = g[2 + j] := List.getElem_drop
      rw [heq, hzero_val]
      have hc0 := h (2 + j) (by omega)
      rwa [hcoeff g (2 + j), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hjg, Option.getD_some] at hc0
  rw [nfIsDegOne, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hzero_val, hdrop]
  constructor
  · rintro ⟨⟨hg2, h1ne⟩, h2zero⟩
    have hle1 : (g.toK K).natDegree ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (g.toK K).natDegree := by omega
      have hlc : (g.toK K).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hmon.ne_zero
      exact hlc (h2zero _ hge2)
    have hge1 : 1 ≤ (g.toK K).natDegree := hirr.natDegree_pos
    omega
  · intro hdeg
    have hg2 : 2 ≤ g.length := by
      by_contra hlt
      have h1 : g.length ≤ 1 := by omega
      have hc0 : (g.toK K).coeff 1 = 0 := by
        rw [hcoeff g 1, List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, Option.getD_none]
        apply Subtype.ext; simp [eltVal, listToPoly]
      have hlc : (g.toK K).leadingCoeff = 1 := hmon.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg, hc0] at hlc
      exact zero_ne_one hlc
    have h1ne : (⟨eltVal K (g.getD 1 []), eltVal_mem K (g.getD 1 [])⟩ : K.field) ≠ 0 := by
      rw [← hcoeff g 1, ← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
      exact one_ne_zero
    have h2zero : ∀ i, 2 ≤ i → (g.toK K).coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact ⟨⟨hg2, h1ne⟩, h2zero⟩

theorem nfIsDegOne_root {K : NFData} (hK : K.Valid) {g : NFPoly}
    (hmon : (g.toK K).Monic) (hirr : Irreducible (g.toK K))
    (hdeg1 : nfIsDegOne K g = true) :
    g.toC K = Polynomial.C (eltVal K (g.getD 0 [])) + Polynomial.X ∧
      ∀ z : ℂ, z ∈ (g.toK K).rootSet ℂ ↔ z = eltVal K (qpolyNeg (g.getD 0 [])) := by
  have hd : (g.toK K).natDegree = 1 := (nfIsDegOne_spec hK hmon hirr).1 hdeg1
  have h1 : (g.toK K).coeff 1 = 1 := by
    rw [← hd, ← Polynomial.leadingCoeff]; exact hmon.leadingCoeff
  have hKeq : g.toK K = Polynomial.C ((g.toK K).coeff 0) + Polynomial.X := by
    ext i
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero => simp [h1]
      | succ i =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X]
        simp
  have hc0 : ((g.toK K).coeff 0 : ℂ) = eltVal K (g.getD 0 []) := by
    cases g with
    | nil => simp [NFPoly.toK] at hd
    | cons c cs => simp [NFPoly.toK]
  have hC : g.toC K = Polynomial.C (eltVal K (g.getD 0 [])) + Polynomial.X := by
    rw [← NFPoly.map_toK, hKeq, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
    exact congrArg (fun z => Polynomial.C z + Polynomial.X) hc0
  refine ⟨hC, fun z => ?_⟩
  rw [Polynomial.mem_rootSet_of_ne hirr.ne_zero]
  have haev : Polynomial.aeval z (g.toK K) = z + eltVal K (g.getD 0 []) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, NFPoly.map_toK, hC,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_comm]
  rw [haev, add_eq_zero_iff_eq_neg]
  have hneg : eltVal K (qpolyNeg (g.getD 0 [])) = -eltVal K (g.getD 0 []) := by
    have hmp : listToPoly (qpolyNeg (g.getD 0 [])) = -listToPoly (g.getD 0 []) := by
      induction (g.getD 0 []) with
      | nil => simp [qpolyNeg, listToPoly]
      | cons a l ih =>
        simp only [qpolyNeg, List.map_cons, listToPoly, Polynomial.C_neg] at ih ⊢
        rw [ih]; ring
    rw [eltVal, hmp, map_neg, eltVal]
  rw [hneg]

end NfDegOne

/-! ## 2. Product polynomial, `LabelledBy`, and `GiantRelSystem` Galois helpers -/

section RelSystemGalois

theorem toC_nfPolyMul_field (K : NFData) (g₁ g₂ : NFPoly) :
    (nfPolyMul g₁ g₂).toC K = g₁.toC K * g₂.toC K := by
  have hadd : ∀ a b : NFPoly, (nfPolyAdd a b).toC K = a.toC K + b.toC K := fun a => by
    induction a with
    | nil => intro b; cases b <;> simp [nfPolyAdd, NFPoly.toC]
    | cons x xs ih =>
      intro b; cases b with
      | nil => simp [nfPolyAdd, NFPoly.toC]
      | cons y ys => simp only [nfPolyAdd, NFPoly.toC, eltVal_qpolyAdd, ih, map_add]; ring
  induction g₁ with
  | nil => simp [nfPolyMul, nfPolyMulAux, NFPoly.toC]
  | cons c cs ih =>
    simp only [nfPolyMul, nfPolyMulAux]
    rw [hadd]
    have hprod : NFPoly.toC K (g₂.map fun d => qpolyMul c d) = Polynomial.C (eltVal K c) * NFPoly.toC K g₂ := by
      clear ih
      induction g₂ with
      | nil => simp [NFPoly.toC]
      | cons d ds ihd =>
        simp only [List.map_cons, NFPoly.toC, eltVal_qpolyMul, map_mul]
        rw [ihd]; ring
    have htail : NFPoly.toC K ([] :: nfPolyMulAux cs g₂) = Polynomial.X * (NFPoly.toC K cs * NFPoly.toC K g₂) := by
      simp only [NFPoly.toC, eltVal, listToPoly, map_zero, zero_add]
      exact congrArg (Polynomial.X * ·) ih
    rw [hprod, htail]
    change Polynomial.C (eltVal K c) * NFPoly.toC K g₂ + Polynomial.X * (NFPoly.toC K cs * NFPoly.toC K g₂) =
      (Polynomial.C (eltVal K c) + Polynomial.X * NFPoly.toC K cs) * NFPoly.toC K g₂
    ring

theorem toK_nfPolyMul_field (K : NFData) (g₁ g₂ : NFPoly) :
    (nfPolyMul g₁ g₂).toK K = g₁.toK K * g₂.toK K := by
  apply Polynomial.map_injective (algebraMap K.field ℂ) (algebraMap K.field ℂ).injective
  rw [Polynomial.map_mul, NFPoly.map_toK, NFPoly.map_toK, NFPoly.map_toK, toC_nfPolyMul_field]

theorem separable_of_toC_prod {K : NFData} {g : NFPoly} {ι : Type*} [Fintype ι]
    {v : ι → ℂ} (hv : Function.Injective v)
    (hg : g.toC K = ∏ x : ι, (Polynomial.X - Polynomial.C (v x))) :
    (g.toK K).Separable := by
  rw [toK_separable_iff, hg]
  exact Polynomial.separable_prod_X_sub_C_iff.2 hv

theorem labelledBy_of_rootSet_prod {K : NFData} {g : NFPoly} {m : ℕ}
    {θ : Fin m → ℂ} (hθ_inj : Function.Injective θ)
    (hg : g.toC K = ∏ x : Fin m, (Polynomial.X - Polynomial.C (θ x)))
    (hg_ne : g.toK K ≠ 0)
    {a : List (ℚ × ℚ)} (ha : a.length = m)
    (hsep : ∀ x y : Fin m, x ≠ y → 3 * ‖toC (a.getD x.1 (0, 0)) - θ x‖ < ‖θ x - θ y‖) :
    ∃ e : Fin a.length ≃ (g.toK K).rootSet ℂ,
      (∀ i : Fin a.length, (e i : ℂ) = θ ⟨i.1, ha ▸ i.2⟩) ∧
      LabelledBy (g.toK K) a e := by
  have hmem : ∀ x : Fin m, θ x ∈ (g.toK K).rootSet ℂ := fun x => by
    rw [Polynomial.mem_rootSet_of_ne hg_ne, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      NFPoly.map_toK, hg, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp)
  have hiff : ∀ z : ℂ, z ∈ (g.toK K).rootSet ℂ ↔ ∃ x : Fin m, z = θ x := fun z => by
    rw [Polynomial.mem_rootSet_of_ne hg_ne, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      NFPoly.map_toK, hg, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    refine ⟨fun ⟨x, _, hx⟩ => ⟨x, ?_⟩, ?_⟩
    · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx
      exact hx
    · rintro ⟨x, rfl⟩
      exact ⟨x, Finset.mem_univ x, by simp⟩
  let e : Fin a.length ≃ (g.toK K).rootSet ℂ :=
    Equiv.ofBijective (fun i => ⟨θ ⟨i.1, ha ▸ i.2⟩, hmem _⟩)
      ⟨fun i j h => by
        have h1 : (⟨i.1, ha ▸ i.2⟩ : Fin m) = ⟨j.1, ha ▸ j.2⟩ :=
          hθ_inj (congrArg Subtype.val h)
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h1),
       fun z => by
        obtain ⟨x, hx⟩ := (hiff z.1).1 z.2
        exact ⟨⟨x.1, ha.symm ▸ x.2⟩, Subtype.ext hx.symm⟩⟩
  refine ⟨e, fun _ => rfl, rfl, fun i j hij => ?_⟩
  let xi : Fin m := ⟨i.1, ha ▸ i.2⟩
  let xj : Fin m := ⟨j.1, ha ▸ j.2⟩
  have hxij : xi ≠ xj := fun h => hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
  have h3 := hsep xi xj hxij
  have htri : ‖θ xi - θ xj‖ ≤
      ‖toC (a.getD xi.1 (0, 0)) - θ xi‖ + ‖toC (a.getD xi.1 (0, 0)) - θ xj‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (θ xi) (toC (a.getD xi.1 (0, 0))) (θ xj)
    rwa [norm_sub_rev (θ xi) (toC (a.getD xi.1 (0, 0)))] at this
  have hxi_val : (xi : ℕ) = i.1 := rfl
  rw [hxi_val] at h3 htri
  change ‖toC (a.getD i.1 (0, 0)) - θ xi‖ < ‖toC (a.getD i.1 (0, 0)) - θ xj‖
  linarith [norm_nonneg (toC (a.getD i.1 (0, 0)) - θ xi)]

private noncomputable def fixedByAut (L : IntermediateField ℚ ℂ) (σ : L ≃ₐ[ℚ] L) :
    IntermediateField ℚ ℂ where
  carrier := {z : ℂ | ∃ hz : z ∈ L, (σ ⟨z, hz⟩ : ℂ) = z}
  mul_mem' := by
    rintro a b ⟨ha, haσ⟩ ⟨hb, hbσ⟩
    refine ⟨L.mul_mem ha hb, ?_⟩
    change ((σ (⟨a, ha⟩ * ⟨b, hb⟩) : L) : ℂ) = a * b
    rw [map_mul]
    change (σ ⟨a, ha⟩ : ℂ) * (σ ⟨b, hb⟩ : ℂ) = a * b
    rw [haσ, hbσ]
  add_mem' := by
    rintro a b ⟨ha, haσ⟩ ⟨hb, hbσ⟩
    refine ⟨L.add_mem ha hb, ?_⟩
    change ((σ (⟨a, ha⟩ + ⟨b, hb⟩) : L) : ℂ) = a + b
    rw [map_add]
    change (σ ⟨a, ha⟩ : ℂ) + (σ ⟨b, hb⟩ : ℂ) = a + b
    rw [haσ, hbσ]
  algebraMap_mem' q := ⟨L.algebraMap_mem q, by
    have hq : (algebraMap ℚ L q : ℂ) = (q : ℂ) := by simp
    change ((σ (algebraMap ℚ L q) : L) : ℂ) = (q : ℂ)
    rw [σ.commutes q, hq]⟩
  inv_mem' := by
    rintro a ⟨ha, haσ⟩
    refine ⟨L.inv_mem ha, ?_⟩
    by_cases ha0 : a = 0
    · have hz1 : (⟨a⁻¹, L.inv_mem ha⟩ : L) = 0 := Subtype.ext (by simp [ha0])
      rw [hz1, map_zero]
      simp [ha0]
    · have hmul : (⟨a, ha⟩ : L) * ⟨a⁻¹, L.inv_mem ha⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ ha0)
      have hmap := congrArg (fun u : L => (u : ℂ)) (congrArg σ hmul)
      rw [map_mul, map_one] at hmap
      have hmulC : (σ ⟨a, ha⟩ : ℂ) * (σ ⟨a⁻¹, L.inv_mem ha⟩ : ℂ) = 1 := hmap
      rw [haσ] at hmulC
      exact mul_left_cancel₀ ha0 (hmulC.trans (mul_inv_cancel₀ ha0).symm)

lemma baseNF_field_le_L {m r : ℕ} {baseNF : Fin r → NFData} {relPolys : Fin r → NFPoly}
    {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) (c : Fin r) :
    (baseNF c).field ≤ hs.L := by
  rw [NFData.field, IntermediateField.adjoin_le_iff]
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  exact hz ▸ hs.base_mem_L c

lemma fixingSubgroup_baseNF_pair_iff {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) (c₁ c₂ : Fin r)
    {F₁₂ : NFData}
    (hF₁₂ : F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ) :
    F₁₂.field ≤ hs.L ∧
      ∀ (σ : hs.L ≃ₐ[ℚ] hs.L),
        (∀ y (hy : y ∈ F₁₂.field),
          (σ ⟨y, (show F₁₂.field ≤ hs.L by rw [hF₁₂]; exact sup_le (baseNF_field_le_L hs c₁) (baseNF_field_le_L hs c₂)) hy⟩ : ℂ) = y) ↔
        ((hs.ρ σ).right c₁ = c₁ ∧ (hs.ρ σ).right c₂ = c₂) := by
  have hsub : F₁₂.field ≤ hs.L := by
    rw [hF₁₂]
    exact sup_le (baseNF_field_le_L hs c₁) (baseNF_field_le_L hs c₂)
  refine ⟨hsub, fun σ => ?_⟩
  constructor
  · intro hfix
    have h1 : (σ ⟨(baseNF c₁).gen, hs.base_mem_L c₁⟩ : ℂ) = (baseNF c₁).gen := by
      have hm : (baseNF c₁).gen ∈ F₁₂.field := by
        rw [hF₁₂]
        exact IsConcreteLE.le_iff.1 (le_sup_left : (baseNF c₁).field ≤ _)
          (IntermediateField.mem_adjoin_simple_self ℚ _)
      exact hfix _ hm
    have h2 : (σ ⟨(baseNF c₂).gen, hs.base_mem_L c₂⟩ : ℂ) = (baseNF c₂).gen := by
      have hm : (baseNF c₂).gen ∈ F₁₂.field := by
        rw [hF₁₂]
        exact IsConcreteLE.le_iff.1 (le_sup_right : _ ≤ (baseNF c₁).field ⊔ (baseNF c₂).field)
          (IntermediateField.mem_adjoin_simple_self ℚ _)
      exact hfix _ hm
    exact ⟨hs.base_inj ((hs.ρ_base σ c₁).symm.trans h1),
      hs.base_inj ((hs.ρ_base σ c₂).symm.trans h2)⟩
  · rintro ⟨hr₁, hr₂⟩ y hy
    have hF_le : F₁₂.field ≤ fixedByAut hs.L σ := by
      rw [hF₁₂]
      refine sup_le ?_ ?_
      · rw [NFData.field, IntermediateField.adjoin_le_iff]
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        refine ⟨hs.base_mem_L c₁, ?_⟩
        rw [hs.ρ_base σ c₁, hr₁]
      · rw [NFData.field, IntermediateField.adjoin_le_iff]
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        refine ⟨hs.base_mem_L c₂, ?_⟩
        rw [hs.ρ_base σ c₂, hr₂]
    obtain ⟨hyL, hyσ⟩ := hF_le hy
    exact hyσ

lemma mem_adjoin_F₁₂_of_fixed {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) (c₁ c₂ : Fin r) (x : Fin m)
    {F₁₂ Kx : NFData}
    (hF₁₂ : F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ)
    (hKx : Kx.field = (IntermediateField.adjoin F₁₂.field ({hs.θ c₁ x} : Set ℂ)).restrictScalars ℚ) :
    Kx.field ≤ hs.L ∧
      (∀ (σ : hs.L ≃ₐ[ℚ] hs.L),
        (∀ y (hy : y ∈ Kx.field),
          (σ ⟨y, (show Kx.field ≤ hs.L from by
            rw [hKx, IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
            rintro z (hz | hz)
            · exact (fixingSubgroup_baseNF_pair_iff hs c₁ c₂ hF₁₂).1 hz
            · rw [Set.mem_singleton_iff] at hz; exact hz ▸ hs.θ_mem_L c₁ x) hy⟩ : ℂ) = y) ↔
        ((hs.ρ σ).right c₁ = c₁ ∧ (hs.ρ σ).right c₂ = c₂ ∧ (hs.ρ σ).left c₁ x = x)) ∧
      (∀ z (hz : z ∈ hs.L),
        (∀ σ : hs.L ≃ₐ[ℚ] hs.L,
          (hs.ρ σ).right c₁ = c₁ → (hs.ρ σ).right c₂ = c₂ → (hs.ρ σ).left c₁ x = x →
          (σ ⟨z, hz⟩ : ℂ) = z) →
        z ∈ Kx.field) := by
  have hF₁₂_sub := (fixingSubgroup_baseNF_pair_iff hs c₁ c₂ hF₁₂).1
  have hF₁₂_fix := (fixingSubgroup_baseNF_pair_iff hs c₁ c₂ hF₁₂).2
  have hKx_sub : Kx.field ≤ hs.L := by
    rw [hKx, IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro z (hz | hz)
    · exact hF₁₂_sub hz
    · rw [Set.mem_singleton_iff] at hz; exact hz ▸ hs.θ_mem_L c₁ x
  refine ⟨hKx_sub, fun σ => ?_, fun z hz hfixed => ?_⟩
  · constructor
    · intro hfix
      have hpair : (hs.ρ σ).right c₁ = c₁ ∧ (hs.ρ σ).right c₂ = c₂ := (hF₁₂_fix σ).1 fun y hy => by
        have hyKx : y ∈ Kx.field := by
          rw [hKx, IntermediateField.restrictScalars_adjoin]
          exact IntermediateField.subset_adjoin ℚ _ (Or.inl hy)
        exact hfix y hyKx
      have hθ : hs.θ c₁ x ∈ Kx.field := by
        rw [hKx, IntermediateField.restrictScalars_adjoin]
        exact IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
      have hx_fix := hfix _ hθ
      have hx_eq : hs.θ ((hs.ρ σ).right c₁) ((hs.ρ σ).left ((hs.ρ σ).right c₁) x) = hs.θ c₁ x :=
        (hs.ρ_θ σ c₁ x).symm.trans hx_fix
      have hpair_eq := hs.θ_inj (a₁ := ((hs.ρ σ).right c₁, (hs.ρ σ).left ((hs.ρ σ).right c₁) x))
        (a₂ := (c₁, x)) hx_eq
      exact ⟨hpair.1, hpair.2, by
        have h2 := (Prod.ext_iff.1 hpair_eq).2
        simpa [hpair.1] using h2⟩
    · rintro ⟨hr₁, hr₂, hx_fix⟩ y hy
      have hKx_le : Kx.field ≤ fixedByAut hs.L σ := by
        rw [hKx, IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
        rintro w (hw | hw)
        · exact ⟨hF₁₂_sub hw, (hF₁₂_fix σ).2 ⟨hr₁, hr₂⟩ w hw⟩
        · rw [Set.mem_singleton_iff] at hw
          subst w
          refine ⟨hs.θ_mem_L c₁ x, ?_⟩
          rw [hs.ρ_θ σ c₁ x, hr₁, hx_fix]
      exact (hKx_le hy).2
  · have : FiniteDimensional ℚ hs.L := hs.fin_L
    have : IsGalois ℚ hs.L := hs.gal_L
    let S : Set hs.L := {⟨(baseNF c₁).gen, hs.base_mem_L c₁⟩,
      ⟨(baseNF c₂).gen, hs.base_mem_L c₂⟩, ⟨hs.θ c₁ x, hs.θ_mem_L c₁ x⟩}
    let M : IntermediateField ℚ hs.L := IntermediateField.adjoin ℚ S
    have hM_sub : ∀ u : hs.L, u ∈ M → (u : ℂ) ∈ Kx.field := by
      intro u hu
      have hle : M ≤ IntermediateField.comap hs.L.val Kx.field := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w (rfl | rfl | rfl)
        · change (baseNF c₁).gen ∈ Kx.field
          rw [hKx, IntermediateField.restrictScalars_adjoin]
          exact IntermediateField.subset_adjoin ℚ _ (Or.inl (by
            rw [hF₁₂]
            exact IsConcreteLE.le_iff.1 (le_sup_left : (baseNF c₁).field ≤ _)
              (IntermediateField.mem_adjoin_simple_self ℚ _)))
        · change (baseNF c₂).gen ∈ Kx.field
          rw [hKx, IntermediateField.restrictScalars_adjoin]
          exact IntermediateField.subset_adjoin ℚ _ (Or.inl (by
            rw [hF₁₂]
            exact IsConcreteLE.le_iff.1 (le_sup_right : _ ≤ (baseNF c₁).field ⊔ (baseNF c₂).field)
              (IntermediateField.mem_adjoin_simple_self ℚ _)))
        · change hs.θ c₁ x ∈ Kx.field
          rw [hKx, IntermediateField.restrictScalars_adjoin]
          exact IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
      exact hle hu
    have hzM : (⟨z, hz⟩ : hs.L) ∈ M := by
      rw [← IsGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
      intro σ hσ
      rw [GaloisGroups.fixingSubgroup_adjoin, _root_.mem_fixingSubgroup_iff] at hσ
      have h1 : (σ ⟨(baseNF c₁).gen, hs.base_mem_L c₁⟩ : ℂ) = (baseNF c₁).gen :=
        congrArg Subtype.val (hσ _ (Or.inl rfl))
      have h2 : (σ ⟨(baseNF c₂).gen, hs.base_mem_L c₂⟩ : ℂ) = (baseNF c₂).gen :=
        congrArg Subtype.val (hσ _ (Or.inr (Or.inl rfl)))
      have h3 : (σ ⟨hs.θ c₁ x, hs.θ_mem_L c₁ x⟩ : ℂ) = hs.θ c₁ x :=
        congrArg Subtype.val (hσ _ (Or.inr (Or.inr rfl)))
      have hr₁ : (hs.ρ σ).right c₁ = c₁ := hs.base_inj ((hs.ρ_base σ c₁).symm.trans h1)
      have hr₂ : (hs.ρ σ).right c₂ = c₂ := hs.base_inj ((hs.ρ_base σ c₂).symm.trans h2)
      have hx_fix : (hs.ρ σ).left c₁ x = x := by
        have heq := (hs.ρ_θ σ c₁ x).symm.trans h3
        have hp := (Prod.ext_iff.1 (hs.θ_inj
          (a₁ := ((hs.ρ σ).right c₁, (hs.ρ σ).left ((hs.ρ σ).right c₁) x)) (a₂ := (c₁, x)) heq)).2
        simpa [hr₁] using hp
      exact Subtype.ext (hfixed σ hr₁ hr₂ hx_fix)
    exact hM_sub ⟨z, hz⟩ hzM

noncomputable def liftAutToSubfield {F : NFData} {L : IntermediateField ℚ ℂ}
    (hSub : F.field ≤ L) (σ : L ≃ₐ[ℚ] L)
    (hfix : ∀ y (hy : y ∈ F.field), (σ ⟨y, hSub hy⟩ : ℂ) = y) :
    let : Algebra F.field L := (IntermediateField.inclusion hSub).toAlgebra
    L ≃ₐ[F.field] L :=
  let : Algebra F.field L := (IntermediateField.inclusion hSub).toAlgebra
  { toFun := σ
    invFun := σ.symm
    left_inv := σ.left_inv
    right_inv := σ.right_inv
    map_mul' := σ.map_mul'
    map_add' := σ.map_add'
    commutes' := fun y => Subtype.ext (hfix y.1 y.2) }

theorem mem_galPermGroup_F12_rel {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) (c₁ c₂ c : Fin r)
    {F₁₂ : NFData} {hc : NFPoly}
    (hF₁₂ : F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ)
    (hhc : hc.toC F₁₂ = ∏ x : Fin m, (Polynomial.X - Polynomial.C (hs.θ c x)))
    (e : Fin m ≃ (hc.toK F₁₂).rootSet ℂ)
    (he : ∀ x : Fin m, (e x : ℂ) = hs.θ c x)
    (hc_mem : c = c₁ ∨ c = c₂) (π : Perm (Fin m)) :
    π ∈ galPermGroup (hc.toK F₁₂) ℂ e ↔
      ∃ w ∈ G, w.right c₁ = c₁ ∧ w.right c₂ = c₂ ∧ w.left c = π := by
  classical
  have hsub := (fixingSubgroup_baseNF_pair_iff hs c₁ c₂ hF₁₂).1
  have hfix := (fixingSubgroup_baseNF_pair_iff hs c₁ c₂ hF₁₂).2
  let : Algebra F₁₂.field hs.L := (IntermediateField.inclusion hsub).toAlgebra
  have : IsScalarTower ℚ F₁₂.field hs.L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F₁₂.field hs.L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ℚ hs.L := hs.fin_L
  have : IsGalois ℚ hs.L := hs.gal_L
  have : IsGalois F₁₂.field hs.L := IsGalois.tower_top_of_isGalois ℚ F₁₂.field hs.L
  have : FiniteDimensional F₁₂.field hs.L := FiniteDimensional.right ℚ F₁₂.field hs.L
  have : Fact (((hc.toK F₁₂).map (algebraMap F₁₂.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let v : Fin m → hs.L := fun x => ⟨hs.θ c x, hs.θ_mem_L c x⟩
  have hv_inj : Function.Injective v := fun x y h =>
    (Prod.ext_iff.1 (hs.θ_inj (a₁ := (c, x)) (a₂ := (c, y)) (congrArg Subtype.val h))).2
  have hφ_c : ∀ φ : hs.L ≃ₐ[F₁₂.field] hs.L, (hs.ρ (φ.restrictScalars ℚ)).right c = c := fun φ => by
    have hpair := (hfix (φ.restrictScalars ℚ)).1 fun y hy =>
      congrArg Subtype.val (φ.commutes ⟨y, hy⟩)
    rcases hc_mem with rfl | rfl <;> tauto
  let act : (hs.L ≃ₐ[F₁₂.field] hs.L) →* Perm (Fin m) :=
    { toFun := fun φ => (hs.ρ (φ.restrictScalars ℚ)).left c
      map_one' := by
        change (hs.ρ 1).left c = 1
        rw [map_one]; rfl
      map_mul' := fun φ₁ φ₂ => by
        change (hs.ρ (φ₁.restrictScalars ℚ * φ₂.restrictScalars ℚ)).left c = _
        rw [map_mul, Wr.mul_left_apply, Perm.inv_eq_iff_eq.2 (hφ_c φ₁).symm] }
  have hveq : ∀ (φ : hs.L ≃ₐ[F₁₂.field] hs.L) (x : Fin m), v (act φ x) = φ (v x) := fun φ x => by
    apply Subtype.ext
    have hact := hs.ρ_θ (φ.restrictScalars ℚ) c x
    rw [hφ_c φ] at hact
    exact hact.symm
  have hP : (hc.toK F₁₂).map (algebraMap F₁₂.field hs.L) = ∏ x : Fin m, (Polynomial.X - Polynomial.C (v x)) := by
    apply Polynomial.map_injective (algebraMap hs.L ℂ) (algebraMap hs.L ℂ).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F₁₂.field hs.L ℂ, NFPoly.map_toK, hhc,
      Polynomial.map_prod]
    exact Finset.prod_congr rfl fun x _ => by simp [v]
  rw [mem_galPermGroup_resolvent_of_tower act v hv_inj hveq (hc.toK F₁₂) hP (Equiv.refl _) e he]
  constructor
  · rintro ⟨φ, hφ⟩
    have hpair := (hfix (φ.restrictScalars ℚ)).1 fun y hy =>
      congrArg Subtype.val (φ.commutes ⟨y, hy⟩)
    refine ⟨hs.ρ (φ.restrictScalars ℚ),
      Eq.mp (congrArg (fun S : Subgroup (Wr m r) => hs.ρ (φ.restrictScalars ℚ) ∈ S) hs.ρ_range)
        ⟨φ.restrictScalars ℚ, rfl⟩,
      hpair.1, hpair.2, Equiv.ext hφ⟩
  · rintro ⟨w, hwG, hr₁, hr₂, rfl⟩
    have hwr : w ∈ hs.ρ.range :=
      Eq.mp (congrArg (fun S : Subgroup (Wr m r) => w ∈ S) hs.ρ_range.symm) hwG
    obtain ⟨σ, rfl⟩ := hwr
    let φ := liftAutToSubfield hsub σ ((hfix σ).2 ⟨hr₁, hr₂⟩)
    refine ⟨φ, fun x => rfl⟩

theorem mem_galPermGroup_Kx_h2 {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) (c₁ c₂ : Fin r) (x : Fin m)
    {F₁₂ Kx : NFData} {h₂' : NFPoly}
    (hF₁₂ : F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ)
    (hKx : Kx.field = (IntermediateField.adjoin F₁₂.field ({hs.θ c₁ x} : Set ℂ)).restrictScalars ℚ)
    (hh₂ : h₂'.toC Kx = ∏ y : Fin m, (Polynomial.X - Polynomial.C (hs.θ c₂ y)))
    (e₂ : Fin m ≃ (h₂'.toK Kx).rootSet ℂ)
    (he₂ : ∀ y : Fin m, (e₂ y : ℂ) = hs.θ c₂ y)
    (π : Perm (Fin m)) :
    π ∈ galPermGroup (h₂'.toK Kx) ℂ e₂ ↔
      ∃ w ∈ G, w.right c₁ = c₁ ∧ w.right c₂ = c₂ ∧ w.left c₁ x = x ∧ w.left c₂ = π := by
  classical
  have hsub := (mem_adjoin_F₁₂_of_fixed hs c₁ c₂ x hF₁₂ hKx).1
  have hfix := (mem_adjoin_F₁₂_of_fixed hs c₁ c₂ x hF₁₂ hKx).2.1
  let _instAlg : Algebra Kx.field hs.L := (IntermediateField.inclusion hsub).toAlgebra
  have : IsScalarTower ℚ Kx.field hs.L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Kx.field hs.L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ℚ hs.L := hs.fin_L
  have : IsGalois ℚ hs.L := hs.gal_L
  have : IsGalois Kx.field hs.L := IsGalois.tower_top_of_isGalois ℚ Kx.field hs.L
  have : FiniteDimensional Kx.field hs.L := FiniteDimensional.right ℚ Kx.field hs.L
  have : Fact (((h₂'.toK Kx).map (algebraMap Kx.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let v : Fin m → hs.L := fun y => ⟨hs.θ c₂ y, hs.θ_mem_L c₂ y⟩
  have hv_inj : Function.Injective v := fun y₁ y₂ h =>
    (Prod.ext_iff.1 (hs.θ_inj (a₁ := (c₂, y₁)) (a₂ := (c₂, y₂)) (congrArg Subtype.val h))).2
  have hφ_c₂ : ∀ φ : hs.L ≃ₐ[Kx.field] hs.L, (hs.ρ (φ.restrictScalars ℚ)).right c₂ = c₂ := fun φ =>
    ((hfix (φ.restrictScalars ℚ)).1 fun y hy => congrArg Subtype.val (φ.commutes ⟨y, hy⟩)).2.1
  let act : (hs.L ≃ₐ[Kx.field] hs.L) →* Perm (Fin m) :=
    { toFun := fun φ => (hs.ρ (φ.restrictScalars ℚ)).left c₂
      map_one' := by
        change (hs.ρ 1).left c₂ = 1
        rw [map_one]; rfl
      map_mul' := fun φ₁ φ₂ => by
        change (hs.ρ (φ₁.restrictScalars ℚ * φ₂.restrictScalars ℚ)).left c₂ = _
        rw [map_mul, Wr.mul_left_apply, Perm.inv_eq_iff_eq.2 (hφ_c₂ φ₁).symm] }
  have hveq : ∀ (φ : hs.L ≃ₐ[Kx.field] hs.L) (y : Fin m), v (act φ y) = φ (v y) := fun φ y => by
    apply Subtype.ext
    have hact := hs.ρ_θ (φ.restrictScalars ℚ) c₂ y
    rw [hφ_c₂ φ] at hact
    exact hact.symm
  have hP : (h₂'.toK Kx).map (algebraMap Kx.field hs.L) = ∏ y : Fin m, (Polynomial.X - Polynomial.C (v y)) := by
    apply Polynomial.map_injective (algebraMap hs.L ℂ) (algebraMap hs.L ℂ).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq Kx.field hs.L ℂ, NFPoly.map_toK, hh₂,
      Polynomial.map_prod]
    exact Finset.prod_congr rfl fun y _ => by simp [v]
  rw [mem_galPermGroup_resolvent_of_tower act v hv_inj hveq (h₂'.toK Kx) hP (Equiv.refl _) e₂ he₂]
  constructor
  · rintro ⟨φ, hφ⟩
    have htrip := (hfix (φ.restrictScalars ℚ)).1 fun y hy =>
      congrArg Subtype.val (φ.commutes ⟨y, hy⟩)
    refine ⟨hs.ρ (φ.restrictScalars ℚ),
      Eq.mp (congrArg (fun S : Subgroup (Wr m r) => hs.ρ (φ.restrictScalars ℚ) ∈ S) hs.ρ_range)
        ⟨φ.restrictScalars ℚ, rfl⟩,
      htrip.1, htrip.2.1, htrip.2.2, Equiv.ext hφ⟩
  · rintro ⟨w, hwG, hr₁, hr₂, hx_fix, rfl⟩
    have hwr : w ∈ hs.ρ.range :=
      Eq.mp (congrArg (fun S : Subgroup (Wr m r) => w ∈ S) hs.ρ_range.symm) hwG
    obtain ⟨σ, rfl⟩ := hwr
    let φ := liftAutToSubfield hsub σ ((hfix σ).2 ⟨hr₁, hr₂, hx_fix⟩)
    refine ⟨φ, fun y => rfl⟩

theorem irred_rel_over_F12 {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) (c₁ c₂ c : Fin r)
    {F₁₂ : NFData} {hc : NFPoly}
    (hF₁₂ : F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ)
    (hmon : (hc.toK F₁₂).Monic)
    (hhc : hc.toC F₁₂ = ∏ x : Fin m, (Polynomial.X - Polynomial.C (hs.θ c x)))
    (hc_mem : c = c₁ ∨ c = c₂) :
    Irreducible (hc.toK F₁₂) := by
  have hθ_inj_c : Function.Injective (hs.θ c) := fun x y h =>
    (Prod.ext_iff.1 (hs.θ_inj (a₁ := (c, x)) (a₂ := (c, y)) h)).2
  have hsep : (hc.toK F₁₂).Separable := separable_of_toC_prod hθ_inj_c hhc
  have : Fact (((hc.toK F₁₂).map (algebraMap F₁₂.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hiff_root : ∀ z : ℂ, z ∈ (hc.toK F₁₂).rootSet ℂ ↔ ∃ x : Fin m, z = hs.θ c x := fun z => by
    rw [Polynomial.mem_rootSet_of_ne hmon.ne_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      NFPoly.map_toK, hhc, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    refine ⟨fun ⟨x, _, hx⟩ => ⟨x, ?_⟩, fun ⟨x, hx⟩ => ⟨x, Finset.mem_univ x, ?_⟩⟩
    · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx
      exact hx
    · simp [hx]
  have hmem_rt : ∀ x : Fin m, hs.θ c x ∈ (hc.toK F₁₂).rootSet ℂ := fun x =>
    (hiff_root _).2 ⟨x, rfl⟩
  let e₀ : Fin m ≃ (hc.toK F₁₂).rootSet ℂ :=
    Equiv.ofBijective (fun x => ⟨hs.θ c x, hmem_rt x⟩)
      ⟨fun x y h => hθ_inj_c (congrArg Subtype.val h),
       fun z => by obtain ⟨x, hx⟩ := (hiff_root z.1).1 z.2; exact ⟨x, Subtype.ext hx.symm⟩⟩
  have hgal_tr : IsPretransitive (galPermGroup (hc.toK F₁₂) ℂ e₀) (Fin m) := by
    refine ⟨fun x y => ?_⟩
    have hAm := alternatingGroup.isPretransitive_of_three_le_card (Fin m)
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; have := hs.hm; omega)
    obtain ⟨t, hay⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin m)) x y
    obtain ⟨n, hn, hnc⟩ := commOf_proj_surjective hs.hm hs.htop hs.hA hs.hC c t
    have hn_mem : SemidirectProduct.inl n ∈ G := commOf_le hn
    have hmem : t.1 ∈ galPermGroup (hc.toK F₁₂) ℂ e₀ :=
      (mem_galPermGroup_F12_rel hs c₁ c₂ c hF₁₂ hhc e₀ (fun _ => rfl) hc_mem t.1).2
        ⟨SemidirectProduct.inl n, hn_mem, rfl, rfl, hnc⟩
    exact ⟨⟨t.1, hmem⟩, hay⟩
  let r0 : (hc.toK F₁₂).rootSet ℂ := e₀ ⟨0, by have := hs.hm; omega⟩
  have hr0 : Polynomial.aeval (r0 : ℂ) (hc.toK F₁₂) = 0 :=
    (Polynomial.mem_rootSet_of_ne hmon.ne_zero).1 r0.2
  have hint : IsIntegral F₁₂.field (r0 : ℂ) := ⟨hc.toK F₁₂, hmon, hr0⟩
  set q := minpoly F₁₂.field (r0 : ℂ)
  have hall : ∀ z : (hc.toK F₁₂).rootSet ℂ, Polynomial.aeval (z : ℂ) q = 0 := fun z => by
    obtain ⟨⟨_, σ, rfl⟩, hσ⟩ := hgal_tr.exists_smul_eq (e₀.symm r0) (e₀.symm z)
    have hrσ : σ • r0 = z := by
      have h2 := congrArg e₀ hσ
      change e₀ (galPerm (hc.toK F₁₂) ℂ e₀ σ (e₀.symm r0)) = e₀ (e₀.symm z) at h2
      rwa [galPerm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    let sf := splittingFieldLabel (hc.toK F₁₂) ℂ e₀
    have hsf0 : algebraMap (hc.toK F₁₂).SplittingField ℂ (sf (e₀.symm r0)) = (r0 : ℂ) := by
      simpa using algebraMap_splittingFieldLabel (hc.toK F₁₂) ℂ e₀ (e₀.symm r0)
    have hsf_z : algebraMap (hc.toK F₁₂).SplittingField ℂ (σ (sf (e₀.symm r0))) = (z : ℂ) := by
      rw [← splittingFieldLabel_galPerm (hc.toK F₁₂) ℂ e₀ σ (e₀.symm r0),
        algebraMap_splittingFieldLabel, galPerm_apply, Equiv.apply_symm_apply, hrσ]
    have h0_sf : Polynomial.aeval (sf (e₀.symm r0) : (hc.toK F₁₂).SplittingField) q = 0 := by
      apply (algebraMap (hc.toK F₁₂).SplittingField ℂ).injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, hsf0]
      exact minpoly.aeval F₁₂.field (r0 : ℂ)
    have hσ_sf := Polynomial.aeval_algHom_apply σ.toAlgHom (sf (e₀.symm r0) : (hc.toK F₁₂).SplittingField) q
    rw [h0_sf, map_zero] at hσ_sf
    rw [← hsf_z]
    change Polynomial.aeval (algebraMap (hc.toK F₁₂).SplittingField ℂ (σ.toAlgHom _)) q = 0
    rw [Polynomial.aeval_algebraMap_apply, hσ_sf, map_zero]
  have hle_deg : (hc.toK F₁₂).natDegree ≤ q.natDegree := by
    let _instFin : Fintype (q.rootSet ℂ) := Fintype.ofFinite _
    have hcard_r := Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits ((hc.toK F₁₂).map (algebraMap F₁₂.field ℂ)))
    have hle1 : Fintype.card ((hc.toK F₁₂).rootSet ℂ) ≤ Fintype.card (q.rootSet ℂ) :=
      Fintype.card_le_of_injective
        (fun z => ⟨z.1, (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hint)).2 (hall z)⟩)
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hle2 : Fintype.card (q.rootSet ℂ) ≤ q.natDegree := by
      rw [show Fintype.card (q.rootSet ℂ) = (q.aroots ℂ).toFinset.card from by
        rw [← Set.toFinset_card]; congr 1; ext z; rw [Set.mem_toFinset]; rfl]
      exact (Multiset.toFinset_card_le _).trans (by
        simpa [Polynomial.natDegree_map_eq_of_injective (algebraMap F₁₂.field ℂ).injective] using
          Polynomial.card_roots' (q.map (algebraMap F₁₂.field ℂ)))
    omega
  obtain ⟨u, hu⟩ := minpoly.dvd F₁₂.field (r0 : ℂ) hr0
  have hu0 : u ≠ 0 := fun h0 => hmon.ne_zero (by simpa [h0] using hu)
  have hu_deg : u.natDegree = 0 := by
    have hdm : (q * u).natDegree = q.natDegree + u.natDegree :=
      Polynomial.natDegree_mul (minpoly.ne_zero hint) hu0
    rw [← hu] at hdm; omega
  have hu_eq : u = Polynomial.C 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hint).leadingCoeff, one_mul] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg, ← Polynomial.leadingCoeff_C (u.coeff 0),
      ← Polynomial.eq_C_of_natDegree_eq_zero hu_deg, ← hlc]
  rw [hu, hu_eq, map_one, mul_one]
  exact minpoly.irreducible hint

end RelSystemGalois

end GaloisGroups.E2E.Primitive


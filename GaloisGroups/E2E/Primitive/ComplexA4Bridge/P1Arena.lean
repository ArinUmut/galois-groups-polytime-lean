import Mathlib
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.DispatchAlpha0
import GaloisGroups.E2E.Core.SymSLP
import GaloisGroups.E2E.Core.LabRes
import GaloisGroups.E2E.Core.TupleOrb
import GaloisGroups.E2E.Core.TransTest
import GaloisGroups.E2E.Core.TransCost

/-!
# Computable cyclotomic polynomials, `P_1^{(m)}(T; X)`, Vandermonde curve, and outer solver

This module implements the shared Vandermonde / `P_1^{(m)}` machinery used across `FamL`, `FamP`,
and downstream `PhaseD_AS` / `PhaseB_PA_Classical`:

* `cyclotomicList`, `cyclotomicZ`: computable `ℤ[X]` cyclotomic polynomial obtained by exact
  monic division in `List ℤ`, with `cyclotomicZ_eq_cyclotomic`, `cyclotomicZ_monic`,
  `cyclotomicZ_natDegree`, and `cyclotomicZ_polySize_le`;
* `SLPArena`: append-only gate builder over `SLP n` with shared subexpressions and exact prefix
  value preservation (`embedSLP`, `arenaLinComb`, `arenaHorner`, `arenaBerkowitz`, `p1ResSLP`);
* `berkowitzCoeffs_eq_charpoly` and `eval_p1ResSLP`: Samuelson–Berkowitz characteristic polynomial
  identity over arbitrary commutative rings and Vandermonde eigenvector identification
  `slpVal ℓ (p1ResSLP m t₀ F) = ∏ ζ ∈ (cyclotomic m ℂ).rootSet ℂ, ((t₀ : ℂ) - F(ζ))`;
* `vdmCurveAt`, `poly_ne_zero_of_box`, `linForm_vdm_ne_zero`, `vdm_curve_hits_box`: the
  3-parameter Vandermonde curve `U (v(u) + t v(w))` and deterministic hitting bound;
* `pairCheckResP`, `p1VandermondeSepP`, `vdmBoxScanP`, `p1OuterP`: computable Vandermonde separator
  scanner and resolvent-Landau outer coset filter with soundness, completeness, and cost bounds.
-/

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Polynomial Equiv Matrix
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ### Computable `List ℤ` arithmetic and `cyclotomicZ` -/

/-- Trim trailing zeros of a `List ℤ` polynomial representation. -/
def listZTrim : List ℤ → List ℤ
  | [] => []
  | x :: xs =>
    let xs' := listZTrim xs
    match xs' with
    | [] => if x = 0 then [] else [x]
    | _ => x :: xs'

/-- Addition of `List ℤ` polynomials (constant term first). -/
def listZAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listZAdd xs ys

/-- Subtraction of `List ℤ` polynomials. -/
def listZSub : List ℤ → List ℤ → List ℤ
  | [], ys => ys.map (-·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: listZSub xs ys

/-- Scalar multiple of a `List ℤ` polynomial. -/
def listZScale (c : ℤ) (xs : List ℤ) : List ℤ := xs.map (c * ·)

/-- Shift by `X^k` (prepend `k` zeros). -/
def listZShift (k : ℕ) (xs : List ℤ) : List ℤ := List.replicate k 0 ++ xs

/-- Coefficient list of `X^m - 1` (`m ≥ 1`). -/
def listZXPowSubOne (m : ℕ) : List ℤ :=
  if m = 0 then [] else (-1 : ℤ) :: (List.replicate (m - 1) 0 ++ [1])

/-- One division step of `rem` by monic `b`, returning `(q_new, rem_new)`. -/
def divMonicStep (rem b q : List ℤ) : List ℤ × List ℤ :=
  let lr := rem.length
  let lb := b.length
  if lb = 0 ∨ lr < lb then (q, rem)
  else
    let k := lr - lb
    let c := rem.getLastD 0
    let sub := listZShift k (listZScale c b)
    let rem' := (listZSub rem sub).dropLast
    let qTerm := listZShift k [c]
    (listZAdd q qTerm, rem')

/-- Bounded-fuel monic polynomial division in `List ℤ`, returning `(quotient, remainder)`. -/
def listZDivMonicFuel : ℕ → List ℤ → List ℤ → List ℤ → List ℤ × List ℤ
  | 0, rem, _, q => (q, rem)
  | fuel + 1, rem, b, q =>
    if rem.length < b.length ∨ b.length = 0 then (q, rem)
    else
      let (q', rem') := divMonicStep rem b q
      listZDivMonicFuel fuel rem' b q'

/-- Exact quotient of `a` by monic `b` in `List ℤ`. -/
def listZDivMonic (a b : List ℤ) : List ℤ :=
  listZTrim (listZDivMonicFuel a.length a b []).1

/-- Recursive computable coefficient list of the `m`-th cyclotomic polynomial. -/
def cyclotomicList (m : ℕ) : List ℤ :=
  if hm : m ≤ 1 then
    if m = 0 then [1] else [-1, 1]
  else
    let rawDivs := (List.range m).filter (fun d => decide (0 < d ∧ d ∣ m))
    rawDivs.attach.foldl (fun (acc : List ℤ) (d : {d : ℕ // d ∈ rawDivs}) =>
      have : d.1 < m := List.mem_range.1 (List.mem_filter.1 d.2).1
      listZDivMonic acc (cyclotomicList d.1)) (listZXPowSubOne m)
termination_by m
decreasing_by
  exact List.mem_range.1 (List.mem_filter.1 d.2).1

/-- Computable integer cyclotomic polynomial `Φ_m ∈ ℤ[X]`. -/
def cyclotomicZ (m : ℕ) : ℤ[X] := intPoly (cyclotomicList m)

section CyclotomicProofs

theorem coeff_intPoly_eq {xs : List ℤ} (k : ℕ) :
    (intPoly xs).coeff k = xs.getD k 0 := rfl

private theorem intPoly_nil : intPoly ([] : List ℤ) = 0 := by
  ext k; simp [coeff_intPoly_eq]

private theorem intPoly_cons (a : ℤ) (xs : List ℤ) :
    intPoly (a :: xs) = C a + X * intPoly xs := by
  ext k
  cases k with
  | zero => simp [coeff_intPoly_eq]
  | succ k => simp only [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, coeff_intPoly_eq]; rfl

theorem intPoly_append (xs ys : List ℤ) :
    intPoly (xs ++ ys) = intPoly xs + X ^ xs.length * intPoly ys := by
  induction xs with
  | nil => simp [intPoly_nil]
  | cons a xs ih =>
    simp only [List.cons_append, List.length_cons, intPoly_cons, ih, pow_succ']
    ring

theorem intPoly_replicate_zero (k : ℕ) : intPoly (List.replicate k 0) = 0 := by
  induction k with
  | zero => exact intPoly_nil
  | succ k ih => simp [List.replicate_succ, intPoly_cons, ih]

theorem intPoly_listZShift (k : ℕ) (xs : List ℤ) :
    intPoly (listZShift k xs) = X ^ k * intPoly xs := by
  unfold listZShift
  rw [intPoly_append, intPoly_replicate_zero, List.length_replicate, zero_add]

theorem intPoly_listZScale (c : ℤ) (xs : List ℤ) :
    intPoly (listZScale c xs) = C c * intPoly xs := by
  unfold listZScale
  induction xs with
  | nil => simp [intPoly_nil]
  | cons a xs ih =>
    simp only [List.map_cons, intPoly_cons, ih, map_mul]
    ring

theorem intPoly_listZAdd (xs ys : List ℤ) :
    intPoly (listZAdd xs ys) = intPoly xs + intPoly ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listZAdd, intPoly_nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listZAdd, intPoly_nil]
    | cons y ys =>
      simp only [listZAdd, intPoly_cons, ih, map_add]
      ring

theorem intPoly_listZSub (xs ys : List ℤ) :
    intPoly (listZSub xs ys) = intPoly xs - intPoly ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [listZSub, intPoly_nil]
    | cons y ys =>
      simp only [listZSub]
      have hneg : ∀ zs : List ℤ, intPoly (zs.map (-·)) = -intPoly zs := by
        intro zs
        induction zs with
        | nil => simp [intPoly_nil]
        | cons z zs ihz =>
          simp only [List.map_cons, intPoly_cons, ihz, map_neg]
          ring
      rw [hneg (y :: ys), intPoly_nil, zero_sub]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listZSub, intPoly_nil]
    | cons y ys =>
      simp only [listZSub, intPoly_cons, ih, map_sub]
      ring

theorem intPoly_listZTrim (xs : List ℤ) : intPoly (listZTrim xs) = intPoly xs := by
  induction xs with
  | nil => simp [listZTrim]
  | cons x xs ih =>
    simp only [listZTrim]
    cases h : listZTrim xs with
    | nil =>
      rw [h] at ih
      have hx : intPoly xs = 0 := by rw [← ih, intPoly_nil]
      split_ifs with hx0
      · simp [intPoly_nil, intPoly_cons, hx0, hx]
      · simp [intPoly_nil, intPoly_cons, hx]
    | cons y ys =>
      rw [h] at ih
      rw [intPoly_cons, ih, ← intPoly_cons]

theorem listZTrim_last_ne_zero (xs : List ℤ) :
    listZTrim xs = [] ∨ (listZTrim xs).getLastD 0 ≠ 0 := by
  induction xs with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [listZTrim]
    rcases ih with h | h
    · rw [h]
      split_ifs with hx
      · left; rfl
      · right; simp [hx]
    · cases htr : listZTrim xs with
      | nil => rw [htr] at h; simp at h
      | cons y ys =>
        rw [htr] at h
        right
        simpa [List.getLastD] using h

theorem intPoly_listZXPowSubOne {m : ℕ} (hm : 1 ≤ m) :
    intPoly (listZXPowSubOne m) = X ^ m - 1 := by
  have hm0 : m ≠ 0 := by omega
  simp only [listZXPowSubOne, hm0, ↓reduceIte]
  rw [intPoly_cons, intPoly_append, intPoly_replicate_zero, List.length_replicate, zero_add]
  have h1 : intPoly [1] = (1 : ℤ[X]) := by simp [intPoly_cons, intPoly_nil]
  rw [h1, map_neg, map_one, mul_one, ← pow_succ', Nat.sub_add_cancel hm]
  ring

theorem length_listZAdd (xs ys : List ℤ) :
    (listZAdd xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listZAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listZAdd]
    | cons y ys => simp [listZAdd, ih, Nat.succ_max_succ]

theorem length_listZSub (xs ys : List ℤ) :
    (listZSub xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listZSub]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listZSub]
    | cons y ys => simp [listZSub, ih, Nat.succ_max_succ]

theorem length_listZShift (k : ℕ) (xs : List ℤ) :
    (listZShift k xs).length = k + xs.length := by
  simp [listZShift]

theorem length_listZScale (c : ℤ) (xs : List ℤ) :
    (listZScale c xs).length = xs.length := by
  simp [listZScale]

private theorem dropLast_eq_init_intPoly {zs : List ℤ} (hne : zs ≠ [])
    (hlast : zs.getLastD 0 = 0) :
    intPoly zs.dropLast = intPoly zs := by
  rcases zs.eq_nil_or_concat with rfl | ⟨pref, a, rfl⟩
  · contradiction
  · rw [List.concat_eq_append] at hlast ⊢
    have ha : a = 0 := by simpa [List.getLastD_concat] using hlast
    subst ha
    rw [List.dropLast_concat, intPoly_append]
    have hz : intPoly [0] = 0 := by simp [intPoly_cons, intPoly_nil]
    rw [hz, mul_zero, add_zero]

private theorem divMonicStep_spec {rem b q : List ℤ} (hb0 : 0 < b.length)
    (hb1 : b.getLastD 0 = 1) (hle : b.length ≤ rem.length) :
    let res := divMonicStep rem b q
    intPoly rem = intPoly (listZShift (rem.length - b.length) [rem.getLastD 0]) * intPoly b +
      intPoly res.2 ∧
    intPoly res.1 = intPoly q + intPoly (listZShift (rem.length - b.length) [rem.getLastD 0]) ∧
    res.2.length = rem.length - 1 := by
  have hnot : ¬ (b.length = 0 ∨ rem.length < b.length) := by omega
  simp only [divMonicStep, hnot, ↓reduceIte]
  set k := rem.length - b.length
  set c := rem.getLastD 0
  set sub := listZShift k (listZScale c b)
  set diff := listZSub rem sub
  have hsub_len : sub.length = rem.length := by
    rw [length_listZShift, length_listZScale]; omega
  have hdiff_len : diff.length = rem.length := by
    rw [length_listZSub, hsub_len, max_self]
  have hdiff_ne : diff ≠ [] := by
    intro h; rw [h, List.length_nil] at hdiff_len; omega
  have hsub_last : sub.getLastD 0 = c := by
    have hs1 : sub[rem.length - 1]'(by omega) = c := by
      simp only [sub, listZShift, listZScale]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem_map]
      have hid : rem.length - 1 - k = b.length - 1 := by omega
      simp only [hid]
      have hbl : b.getLastD 0 = b[b.length - 1]'(by omega) := by
        rcases b.eq_nil_or_concat with rfl | ⟨p, x, rfl⟩
        · simp at hb0
        · simp [List.concat_eq_append]
      rw [← hbl, hb1, mul_one]
    rcases sub.eq_nil_or_concat with hnil | ⟨p, x, hpx⟩
    · rw [hnil] at hsub_len; simp at hsub_len; omega
    · rw [List.concat_eq_append] at hpx
      rw [hpx, List.getLastD_concat]
      have hp : p.length = rem.length - 1 := by
        have := congrArg List.length hpx; rw [hsub_len] at this; simp at this; omega
      have := hs1
      simp only [hpx] at this
      rw [List.getElem_append_right (by omega)] at this
      simpa [hp] using this
  have hrem_last : rem.getLastD 0 = rem[rem.length - 1]'(by omega) := by
    rcases rem.eq_nil_or_concat with rfl | ⟨p, x, rfl⟩
    · exfalso; simp only [List.length_nil] at hle; omega
    · simp [List.concat_eq_append]
  have hdiff_last : diff.getLastD 0 = 0 := by
    have hd1 : diff[rem.length - 1]'(by omega) = 0 := by
      have hcoeff : (intPoly diff).coeff (rem.length - 1) =
          (intPoly rem).coeff (rem.length - 1) - (intPoly sub).coeff (rem.length - 1) := by
        rw [intPoly_listZSub, coeff_sub]
      rw [coeff_intPoly_eq, coeff_intPoly_eq, coeff_intPoly_eq,
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by omega)] at hcoeff
      rw [hcoeff]
      have hs2 : sub[rem.length - 1]'(by omega) = c := by
        have hb' : sub.getLastD 0 = sub[rem.length - 1]'(by omega) := by
          rcases sub.eq_nil_or_concat with hn | ⟨p, x, hpx⟩
          · rw [hn] at hsub_len; simp at hsub_len; omega
          · rw [List.concat_eq_append] at hpx
            have hp : p.length = rem.length - 1 := by
              have := congrArg List.length hpx; rw [hsub_len] at this; simp at this; omega
            simp [hpx, hp]
        rw [← hb', hsub_last]
      rw [← hrem_last, hs2, sub_self]
    rcases diff.eq_nil_or_concat with hn | ⟨p, x, hpx⟩
    · contradiction
    · rw [List.concat_eq_append] at hpx
      have hp : p.length = rem.length - 1 := by
        have := congrArg List.length hpx; rw [hdiff_len] at this; simp at this; omega
      rw [hpx, List.getLastD_concat]
      have := hd1
      simp only [hpx] at this
      rw [List.getElem_append_right (by omega)] at this
      simpa [hp] using this
  have hdrop : intPoly diff.dropLast = intPoly diff := dropLast_eq_init_intPoly hdiff_ne hdiff_last
  have hqterm : intPoly (listZShift k [c]) * intPoly b = intPoly sub := by
    rw [intPoly_listZShift, intPoly_listZShift, intPoly_listZScale]
    have hc1 : intPoly [c] = C c := by simp [intPoly_cons, intPoly_nil]
    rw [hc1]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hdrop, intPoly_listZSub, hqterm]; ring
  · rw [intPoly_listZAdd]
  · rw [List.length_dropLast, hdiff_len]

theorem listZDivMonicFuel_spec (fuel : ℕ) (rem b q : List ℤ)
    (hb0 : 0 < b.length) (hb1 : b.getLastD 0 = 1) (hf : rem.length ≤ fuel) :
    let res := listZDivMonicFuel fuel rem b q
    intPoly rem + intPoly q * intPoly b = intPoly res.1 * intPoly b + intPoly res.2 ∧
      res.2.length < b.length := by
  induction fuel generalizing rem q with
  | zero =>
    have hr0 : rem.length = 0 := by omega
    simp only [listZDivMonicFuel]
    exact ⟨by ring, by omega⟩
  | succ fuel ih =>
    simp only [listZDivMonicFuel]
    split_ifs with hstop
    · refine ⟨by ring, ?_⟩
      rcases hstop with hlt | hbz
      · exact hlt
      · omega
    · have hle : b.length ≤ rem.length := by omega
      have hstep := divMonicStep_spec (q := q) hb0 hb1 hle
      set resStep := divMonicStep rem b q
      have hrem_len : resStep.2.length ≤ fuel := by rw [hstep.2.2]; omega
      obtain ⟨heq, hlt⟩ := ih resStep.2 resStep.1 hrem_len
      refine ⟨?_, hlt⟩
      rw [← heq, hstep.1, hstep.2.1]
      ring

theorem natDegree_intPoly_lt_length {l : List ℤ} (hl : 0 < l.length) :
    (intPoly l).natDegree < l.length := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    simp only [List.length_cons]
    cases l with
    | nil => simp [intPoly_cons, intPoly_nil]
    | cons b l' =>
      rw [intPoly_cons]
      have hl' : 0 < (b :: l').length := by simp
      have ih' := ih hl'
      have h1 : (C a + X * intPoly (b :: l')).natDegree ≤
          max (C a).natDegree (X * intPoly (b :: l')).natDegree := natDegree_add_le _ _
      have h2 : (X * intPoly (b :: l')).natDegree ≤ 1 + (intPoly (b :: l')).natDegree := by
        calc (X * intPoly (b :: l')).natDegree ≤ X.natDegree + (intPoly (b :: l')).natDegree :=
              natDegree_mul_le
          _ ≤ 1 + (intPoly (b :: l')).natDegree := by simp [natDegree_X]
      have hca : (C a).natDegree = 0 := natDegree_C a
      omega

theorem monic_intPoly_trimmed {l : List ℤ} (hm : (intPoly l).Monic) :
    0 < (listZTrim l).length ∧ (listZTrim l).getLastD 0 = 1 ∧
      (listZTrim l).length = (intPoly l).natDegree + 1 := by
  have htr : intPoly (listZTrim l) = intPoly l := intPoly_listZTrim l
  have hm' : (intPoly (listZTrim l)).Monic := by rwa [htr]
  rcases listZTrim_last_ne_zero l with hnil | hne
  · rw [hnil, intPoly_nil] at hm'
    exact absurd hm' not_monic_zero
  · have hpos : 0 < (listZTrim l).length := by
      cases h : listZTrim l with
      | nil => rw [h] at hne; simp at hne
      | cons _ _ => simp
    have hdeg_lt := natDegree_intPoly_lt_length hpos
    have hcoeff : (intPoly (listZTrim l)).coeff ((listZTrim l).length - 1) = (listZTrim l).getLastD 0 := by
      rw [coeff_intPoly_eq]
      rcases (listZTrim l).eq_nil_or_concat with h | ⟨p, a, hp⟩
      · rw [h] at hpos; simp at hpos
      · simp [hp]
    have hnd_eq : (intPoly (listZTrim l)).natDegree = (listZTrim l).length - 1 := by
      apply le_antisymm (by omega)
      apply le_natDegree_of_ne_zero
      rw [hcoeff]
      exact hne
    have hlead : (intPoly (listZTrim l)).leadingCoeff = (listZTrim l).getLastD 0 := by
      rw [leadingCoeff, hnd_eq, hcoeff]
    have h1 : (listZTrim l).getLastD 0 = 1 := by rw [← hlead, hm'.leadingCoeff]
    refine ⟨hpos, h1, ?_⟩
    rw [← htr, hnd_eq]
    omega

theorem listZDivMonic_mul_eq {a b : List ℤ} (hbm : (intPoly b).Monic)
    (hb0 : 0 < b.length) (hb1 : b.getLastD 0 = 1)
    (hblen : b.length = (intPoly b).natDegree + 1)
    (hdvd : intPoly b ∣ intPoly a) :
    intPoly (listZDivMonic a b) * intPoly b = intPoly a := by
  unfold listZDivMonic
  rw [intPoly_listZTrim]
  obtain ⟨heq, hrem_len⟩ := listZDivMonicFuel_spec a.length a b [] hb0 hb1 le_rfl
  simp only [intPoly_nil, zero_mul, add_zero] at heq
  set r := (listZDivMonicFuel a.length a b []).2
  have hrdvd : intPoly b ∣ intPoly r := by
    have : intPoly r = intPoly a - intPoly (listZDivMonicFuel a.length a b []).1 * intPoly b := by
      rw [heq]; ring
    rw [this]
    exact dvd_sub hdvd (dvd_mul_left _ _)
  have hr0 : intPoly r = 0 := by
    by_contra hrne
    have hrlen_pos : 0 < r.length := by
      cases hr : r with
      | nil => rw [hr] at hrne; exact False.elim (hrne intPoly_nil)
      | cons _ _ => simp
    have hdeg_lt : (intPoly r).natDegree < (intPoly b).natDegree := by
      have := natDegree_intPoly_lt_length hrlen_pos
      omega
    obtain ⟨q', hq'⟩ := hrdvd
    have hq'0 : q' ≠ 0 := by
      intro h; rw [h, mul_zero] at hq'; exact hrne hq'
    have hmul : (intPoly r).natDegree = (intPoly b).natDegree + q'.natDegree := by
      rw [hq']
      exact hbm.natDegree_mul' hq'0
    omega
  rw [heq, hr0, add_zero]

private theorem foldl_listZDivMonic_spec {α : Type*} [DecidableEq α] (ds : List α) (val : α → ℕ)
    (init : List ℤ) (P : α → ℤ[X])
    (hdiv : (∏ d ∈ ds.toFinset, P d) ∣ intPoly init)
    (hm : ∀ d ∈ ds, (P d).Monic)
    (hnd : ds.Nodup)
    (hspec : ∀ d ∈ ds,
      let bd := cyclotomicList (val d)
      intPoly bd = P d ∧ 0 < bd.length ∧ bd.getLastD 0 = 1 ∧ bd.length = (P d).natDegree + 1) :
    intPoly (ds.foldl (fun acc d => listZDivMonic acc (cyclotomicList (val d))) init) *
        (∏ d ∈ ds.toFinset, P d) = intPoly init := by
  induction ds generalizing init with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have hd_notin : d ∉ ds := (List.nodup_cons.1 hnd).1
    have hds_nd : ds.Nodup := (List.nodup_cons.1 hnd).2
    have htoF : (d :: ds).toFinset = insert d ds.toFinset := List.toFinset_cons
    rw [htoF, Finset.prod_insert (by simpa using hd_notin)] at hdiv ⊢
    obtain ⟨hPd_eq, hbd0, hbd1, hbdlen⟩ := hspec d (List.mem_cons.2 (Or.inl rfl))
    have hPd_m : (P d).Monic := hm d (List.mem_cons.2 (Or.inl rfl))
    have hdvd_d : intPoly (cyclotomicList (val d)) ∣ intPoly init := by
      rw [hPd_eq]; exact dvd_trans (dvd_mul_right _ _) hdiv
    set init' := listZDivMonic init (cyclotomicList (val d))
    have hmul_d : intPoly init' * P d = intPoly init := by
      rw [← hPd_eq]
      exact listZDivMonic_mul_eq (by rw [hPd_eq]; exact hPd_m) hbd0 hbd1
        (by rw [hPd_eq]; exact hbdlen) hdvd_d
    have hdiv_ds : (∏ x ∈ ds.toFinset, P x) ∣ intPoly init' := by
      rw [← hmul_d] at hdiv
      have hreg : IsRegular (P d) := hPd_m.isRegular
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨k, ?_⟩
      apply hreg.right
      calc intPoly init' * P d = P d * (∏ x ∈ ds.toFinset, P x) * k := hk
        _ = ((∏ x ∈ ds.toFinset, P x) * k) * P d := by ring
    have ih_res := ih init' hdiv_ds (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hds_nd
      (fun x hx => hspec x (List.mem_cons_of_mem _ hx))
    calc intPoly (ds.foldl _ init') * (P d * ∏ x ∈ ds.toFinset, P x)
        = (intPoly (ds.foldl _ init') * ∏ x ∈ ds.toFinset, P x) * P d := by ring
      _ = intPoly init' * P d := by rw [ih_res]
      _ = intPoly init := hmul_d

theorem cyclotomicList_spec (m : ℕ) :
    intPoly (cyclotomicList m) = Polynomial.cyclotomic m ℤ ∧
      (0 < m →
        0 < (cyclotomicList m).length ∧ (cyclotomicList m).getLastD 0 = 1 ∧
        (cyclotomicList m).length = (Polynomial.cyclotomic m ℤ).natDegree + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : cyclotomicList 0 = [1] := by rw [cyclotomicList]; simp
      rw [h0]
      simp [intPoly_cons, intPoly_nil, Polynomial.cyclotomic_zero]
    · by_cases hm1 : m = 1
      · subst hm1
        have h1 : cyclotomicList 1 = [-1, 1] := by rw [cyclotomicList]; simp
        rw [h1]
        have hcyc : intPoly ([-1, 1] : List ℤ) = Polynomial.cyclotomic 1 ℤ := by
          simp [intPoly_cons, intPoly_nil, Polynomial.cyclotomic_one]
          ring
        refine ⟨hcyc, fun _ => ⟨by simp, rfl, ?_⟩⟩
        rw [Polynomial.cyclotomic_one, ← C_1, Polynomial.natDegree_X_sub_C]
        norm_num
      · have hmpos : 0 < m := by omega
        have hm_not1 : ¬ m ≤ 1 := by omega
        set rawDivs := (List.range m).filter (fun d => decide (0 < d ∧ d ∣ m))
        set ds := rawDivs.attach
        have hcyc_gt : cyclotomicList m =
            ds.foldl (fun (acc : List ℤ) (d : {d : ℕ // d ∈ rawDivs}) =>
              listZDivMonic acc (cyclotomicList d.1)) (listZXPowSubOne m) := by
          rw [cyclotomicList]
          simp only [hm_not1, ↓reduceDIte]
          rfl
        have hraw_nd : rawDivs.Nodup := (List.nodup_range).filter _
        have hds_nd : ds.Nodup := List.Nodup.attach hraw_nd
        have htoF : ds.toFinset.image Subtype.val = m.properDivisors := by
          ext d
          simp only [Finset.mem_image, List.mem_toFinset, ds, rawDivs, List.mem_attach,
            true_and, Subtype.exists, List.mem_filter, List.mem_range, decide_eq_true_eq,
            Nat.mem_properDivisors]
          constructor
          · rintro ⟨a, ⟨ham, _, hadvd⟩, rfl⟩
            exact ⟨hadvd, ham⟩
          · rintro ⟨hadvd, hlt⟩
            refine ⟨d, ⟨hlt, ?_, hadvd⟩, rfl⟩
            exact Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hadvd; omega
        have hinj : Set.InjOn Subtype.val (ds.toFinset : Set {d : ℕ // d ∈ rawDivs}) := by
          intro a _ b _ h; exact Subtype.ext h
        have hprod_eq : (∏ d ∈ ds.toFinset, Polynomial.cyclotomic d.1 ℤ) =
            ∏ d ∈ m.properDivisors, Polynomial.cyclotomic d ℤ := by
          rw [← htoF, Finset.prod_image hinj]
        have hXpow : (∏ d ∈ m.properDivisors, Polynomial.cyclotomic d ℤ) * Polynomial.cyclotomic m ℤ =
            X ^ m - 1 := by
          have h := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hmpos ℤ
          have hdiv_eq : m.divisors = insert m m.properDivisors :=
            (Nat.insert_self_properDivisors hmpos.ne').symm
          rw [hdiv_eq, Finset.prod_insert (by simp [Nat.mem_properDivisors])] at h
          rw [mul_comm]; exact h
        have hdiv_init : (∏ d ∈ ds.toFinset, Polynomial.cyclotomic d.1 ℤ) ∣
            intPoly (listZXPowSubOne m) := by
          rw [hprod_eq, intPoly_listZXPowSubOne (by omega)]
          exact ⟨Polynomial.cyclotomic m ℤ, hXpow.symm⟩
        have hfold := foldl_listZDivMonic_spec ds Subtype.val (listZXPowSubOne m)
          (fun d => Polynomial.cyclotomic d.1 ℤ) hdiv_init
          (fun d _ => Polynomial.cyclotomic.monic d.1 ℤ) hds_nd
          (fun d _ => by
            have hd_lt : d.1 < m := List.mem_range.1 (List.mem_filter.1 d.2).1
            have hd_pos : 0 < d.1 := (of_decide_eq_true (List.mem_filter.1 d.2).2).1
            have hih := ih d.1 hd_lt
            exact ⟨hih.1, hih.2 hd_pos⟩)
        rw [hprod_eq] at hfold
        set res := ds.foldl (fun (acc : List ℤ) (d : {d : ℕ // d ∈ rawDivs}) =>
          listZDivMonic acc (cyclotomicList d.1)) (listZXPowSubOne m)
        have hres_eq : intPoly res = Polynomial.cyclotomic m ℤ := by
          have hprod_mon : (∏ d ∈ m.properDivisors, Polynomial.cyclotomic d ℤ).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun d _ => Polynomial.cyclotomic.monic d ℤ
          apply hprod_mon.isRegular.right
          dsimp only
          rw [hfold, intPoly_listZXPowSubOne (by omega), mul_comm (Polynomial.cyclotomic m ℤ), ← hXpow]
        have htrim : listZTrim res = res := by
          have h1mem : 1 ∈ rawDivs := by
            simp only [rawDivs, List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨by omega, by omega, one_dvd m⟩
          have hds_ne : ds ≠ [] := by
            intro h
            have : 1 ∈ ds.map Subtype.val :=
              List.mem_map.2 ⟨⟨1, h1mem⟩, List.mem_attach _ _, rfl⟩
            rw [h] at this
            simp at this
          rcases ds.eq_nil_or_concat with h | ⟨pref, last, hds⟩
          · contradiction
          · rw [List.concat_eq_append] at hds
            dsimp only [res]
            simp only [hds, List.foldl_append, List.foldl_cons, List.foldl_nil, listZDivMonic]
            have htr_id : ∀ xs : List ℤ, listZTrim (listZTrim xs) = listZTrim xs := by
              intro xs
              induction xs with
              | nil => rfl
              | cons x xs ihx =>
                rw [listZTrim]
                cases h : listZTrim xs with
                | nil =>
                  dsimp only
                  split_ifs with hx0 <;> simp [listZTrim, hx0]
                | cons y ys =>
                  rw [h] at ihx
                  dsimp only
                  rw [listZTrim]
                  simp only [ihx]
            exact htr_id _
        have hm_trim := monic_intPoly_trimmed (l := res)
          (by rw [hres_eq]; exact Polynomial.cyclotomic.monic m ℤ)
        rw [htrim, hres_eq] at hm_trim
        rw [hcyc_gt]
        exact ⟨hres_eq, fun _ => hm_trim⟩

theorem cyclotomicZ_eq_cyclotomic (m : ℕ) : cyclotomicZ m = Polynomial.cyclotomic m ℤ :=
  (cyclotomicList_spec m).1

theorem cyclotomicZ_monic (m : ℕ) : (cyclotomicZ m).Monic := by
  rw [cyclotomicZ_eq_cyclotomic]; exact Polynomial.cyclotomic.monic m ℤ

theorem cyclotomicZ_natDegree (m : ℕ) : (cyclotomicZ m).natDegree = Nat.totient m := by
  rw [cyclotomicZ_eq_cyclotomic]; exact Polynomial.natDegree_cyclotomic m ℤ

theorem cyclotomicZ_map_C (m : ℕ) :
    (cyclotomicZ m).map (Int.castRingHom ℂ) = Polynomial.cyclotomic m ℂ := by
  rw [cyclotomicZ_eq_cyclotomic, ← Polynomial.map_cyclotomic m (Int.castRingHom ℂ)]

theorem cyclotomicZ_polySize_le (m : ℕ) :
    polySize (cyclotomicZ m) ≤ (m + 1) * (m + 2) := by
  by_cases hm : m = 0
  · subst hm
    have h0 : cyclotomicZ 0 = 1 := by rw [cyclotomicZ_eq_cyclotomic, Polynomial.cyclotomic_zero]
    have hb : bitLen 1 = 2 := by simp [bitLen]
    simp [polySize, h0, hb]
  · set P := cyclotomicZ m
    have hP_mon : P.Monic := cyclotomicZ_monic m
    have hP_deg : P.natDegree = Nat.totient m := cyclotomicZ_natDegree m
    have htot : Nat.totient m ≤ m := Nat.totient_le m
    have hPC : P.map (Int.castRingHom ℂ) = Polynomial.cyclotomic m ℂ := cyclotomicZ_map_C m
    have hspl : (P.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
    have hmonC : (P.map (Int.castRingHom ℂ)).Monic := hP_mon.map _
    have hroots_norm : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ (1 : ℝ) := by
      intro z hz
      rw [hPC] at hz
      have hdvd : Polynomial.cyclotomic m ℂ ∣ X ^ m - 1 := Polynomial.cyclotomic.dvd_X_pow_sub_one m ℂ
      have hroot : (X ^ m - 1 : ℂ[X]).IsRoot z := by
        obtain ⟨q, hq⟩ := hdvd
        rw [IsRoot, hq, eval_mul, (mem_roots (Polynomial.cyclotomic_ne_zero m ℂ)).1 hz, zero_mul]
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hroot
      have hn : ‖z‖ ^ m = 1 := by rw [← norm_pow, hroot, norm_one]
      by_contra hgt
      have h1 : (1 : ℝ) < ‖z‖ := not_le.1 hgt
      have hpow : (1 : ℝ) < ‖z‖ ^ m := one_lt_pow₀ h1 hm
      linarith
    have hcoeff_bound : ∀ k, |(P.coeff k : ℝ)| ≤ (2 : ℝ) ^ m := by
      intro k
      have hnorm : |(P.coeff k : ℝ)| = ‖(P.map (Int.castRingHom ℂ)).coeff k‖ := by
        rw [coeff_map, eq_intCast, Complex.norm_intCast]
      rw [hnorm]
      have hprod : P.map (Int.castRingHom ℂ) =
          ((P.map (Int.castRingHom ℂ)).roots.map fun a => X - C a).prod :=
        hspl.eq_prod_roots_of_monic hmonC
      have hgen : ∀ (rs : Multiset ℂ), (∀ z ∈ rs, ‖z‖ ≤ (1 : ℝ)) →
          ∀ j, ‖((rs.map fun a => (X - C a : ℂ[X])).prod).coeff j‖ ≤ (2 : ℝ) ^ Multiset.card rs := by
        intro rs hrs
        induction rs using Multiset.induction_on with
        | empty =>
          intro j; simp [coeff_one]; split_ifs <;> norm_num
        | cons a rs' ih =>
          intro j
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
          have ha : ‖a‖ ≤ 1 := hrs a (Multiset.mem_cons_self a rs')
          have ih' := ih (fun z hz => hrs z (Multiset.mem_cons_of_mem hz))
          have hsub : (X - C a) * (rs'.map fun b => X - C b).prod =
              X * (rs'.map fun b => X - C b).prod - C a * (rs'.map fun b => X - C b).prod := by ring
          rw [hsub, coeff_sub, coeff_C_mul]
          cases j with
          | zero =>
            simp only [coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
            calc ‖a‖ * ‖(rs'.map fun b => X - C b).prod.coeff 0‖
                ≤ 1 * 2 ^ Multiset.card rs' := mul_le_mul ha (ih' 0) (norm_nonneg _) (by positivity)
              _ ≤ 2 * 2 ^ Multiset.card rs' := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Multiset.card rs')]
          | succ j =>
            rw [coeff_X_mul]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
            have h1 := ih' j
            have h2 := mul_le_mul ha (ih' (j + 1)) (norm_nonneg _) (by positivity)
            linarith
      have hcard : Multiset.card (P.map (Int.castRingHom ℂ)).roots ≤ m := by
        rw [← hspl.natDegree_eq_card_roots, natDegree_map_eq_of_injective (RingHom.injective_int _) P, hP_deg]
        exact htot
      calc ‖(P.map (Int.castRingHom ℂ)).coeff k‖
          = ‖((P.map (Int.castRingHom ℂ)).roots.map fun a => (X - C a : ℂ[X])).prod.coeff k‖ := by
              rw [← hprod]
        _ ≤ (2 : ℝ) ^ Multiset.card (P.map (Int.castRingHom ℂ)).roots := hgen _ hroots_norm k
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hcard
    have hbit : ∀ k, bitLen (P.coeff k) ≤ m + 2 := fun k => by
      have hc := hcoeff_bound k
      have habs : (P.coeff k).natAbs ≤ 2 ^ m := by
        rw [← Int.cast_abs (R := ℝ), ← Nat.cast_natAbs] at hc
        exact_mod_cast hc
      have hsz : Nat.size (P.coeff k).natAbs ≤ m + 1 :=
        Nat.size_le.2 (lt_of_le_of_lt habs (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)))
      unfold bitLen; omega
    unfold polySize
    calc ∑ k ∈ Finset.range (P.natDegree + 1), bitLen (P.coeff k)
        ≤ ∑ _k ∈ Finset.range (P.natDegree + 1), (m + 2) := Finset.sum_le_sum fun k _ => hbit k
      _ = (P.natDegree + 1) * (m + 2) := by simp
      _ ≤ (m + 1) * (m + 2) := Nat.mul_le_mul_right _ (by omega)

end CyclotomicProofs
/-! ### Append-only `SLP` Arena with shared subexpressions -/

/-- State of an append-only straight-line program builder over `n` variables. -/
structure SLPArena (n : ℕ) where
  gates : List (SLPGate n)
  degs : List ℕ
  deriving Repr

namespace SLPArena

/-- Empty arena. -/
def empty (n : ℕ) : SLPArena n := ⟨[], []⟩

/-- Emit a gate and return `(arena', idx)`. -/
def emit {n : ℕ} (a : SLPArena n) (g : SLPGate n) : SLPArena n × ℕ :=
  (⟨a.gates ++ [g], a.degs ++ [g.deg a.degs]⟩, a.gates.length)

def emitConst {n : ℕ} (a : SLPArena n) (c : ℤ) : SLPArena n × ℕ := a.emit (.const c)
def emitVar {n : ℕ} (a : SLPArena n) (v : Fin n) : SLPArena n × ℕ := a.emit (.var v)
def emitAdd {n : ℕ} (a : SLPArena n) (j k : ℕ) : SLPArena n × ℕ := a.emit (.add j k)
def emitSub {n : ℕ} (a : SLPArena n) (j k : ℕ) : SLPArena n × ℕ := a.emit (.sub j k)
def emitMul {n : ℕ} (a : SLPArena n) (j k : ℕ) : SLPArena n × ℕ := a.emit (.mul j k)

/-- Build an `SLP n` whose output is the value of gate `idx`. -/
def toSLPAt {n : ℕ} (a : SLPArena n) (idx : ℕ) : SLP n :=
  if idx + 1 = a.gates.length then ⟨a.gates⟩
  else
    let (a1, z) := a.emitConst 0
    let (a2, _) := a1.emitAdd idx z
    ⟨a2.gates⟩

/-- Shift a single gate `g` at original index `idx` by `off`, redirecting out-of-bounds references
to `idx + off` (which still evaluates to `0`). -/
def shiftGate {n : ℕ} (off idx : ℕ) : SLPGate n → SLPGate n
  | .const c => .const c
  | .var v => .var v
  | .add j k => .add (if j < idx then j + off else idx + off) (if k < idx then k + off else idx + off)
  | .sub j k => .sub (if j < idx then j + off else idx + off) (if k < idx then k + off else idx + off)
  | .mul j k => .mul (if j < idx then j + off else idx + off) (if k < idx then k + off else idx + off)

def embedLoop {n : ℕ} (off idx : ℕ) (cur : SLPArena n) : List (SLPGate n) → SLPArena n × ℕ
  | [] => (cur, off + idx - 1)
  | g :: rest =>
    let (cur', _) := cur.emit (shiftGate off idx g)
    embedLoop off (idx + 1) cur' rest

/-- Embed an arbitrary `P : SLP n` into an arena, returning `(arena', rootIdx)`. -/
def embedSLP {n : ℕ} (a : SLPArena n) (P : SLP n) : SLPArena n × ℕ :=
  match P.gates with
  | [] => a.emitConst 0
  | gs => embedLoop a.gates.length 0 a gs

/-- Emit `∑_{(c, idx) ∈ ts} c * val(idx)`. -/
def emitLinComb {n : ℕ} (a : SLPArena n) (ts : List (ℤ × ℕ)) : SLPArena n × ℕ :=
  let (a0, z0) := a.emitConst 0
  ts.foldl (fun (st : SLPArena n × ℕ) (p : ℤ × ℕ) =>
    if p.1 = (0 : ℤ) then st
    else
      let (a1, hc) := st.1.emitConst p.1
      let (a2, hm) := a1.emitMul hc p.2
      a2.emitAdd st.2 hm) (a0, z0)

/-- Emit Horner evaluation `∑_{i < cs.length} val(cs[i]) * val(x)^i` (`cs` constant-first). -/
def emitHorner {n : ℕ} (a : SLPArena n) (cs : List ℕ) (x : ℕ) : SLPArena n × ℕ :=
  match cs.reverse with
  | [] => a.emitConst 0
  | cLast :: rest =>
    rest.foldl (fun (st : SLPArena n × ℕ) ci =>
      let (a1, hp) := st.1.emitMul st.2 x
      a1.emitAdd hp ci) (a, cLast)

/-- Emit sum of a list of handles. -/
def emitSum {n : ℕ} (a : SLPArena n) (xs : List ℕ) : SLPArena n × ℕ :=
  match xs with
  | [] => a.emitConst 0
  | x :: xs' => xs'.foldl (fun st y => st.1.emitAdd st.2 y) (a, x)

/-- Emit product of a list of handles. -/
def emitProd {n : ℕ} (a : SLPArena n) (xs : List ℕ) : SLPArena n × ℕ :=
  match xs with
  | [] => a.emitConst 1
  | x :: xs' => xs'.foldl (fun st y => st.1.emitMul st.2 y) (a, x)

section Semantics

variable {n : ℕ}

/-- Evaluation of gate `j` in arena `a` at `x : Fin n → R`. -/
def valAt {R : Type*} [CommRing R] (a : SLPArena n) (x : Fin n → R) (j : ℕ) : R :=
  (slpScan (fun vs g => g.eval x vs) a.gates []).getD j 0

theorem slpScan_length_eq {α : Type*} (step : List α → SLPGate n → α)
    (gs : List (SLPGate n)) (acc : List α) :
    (slpScan step gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [slpScan]
  | cons g gs ih =>
    rw [slpScan_cons, ih]
    simp; omega

theorem slpScan_prefix_append {α : Type*} (step : List α → SLPGate n → α)
    (gs : List (SLPGate n)) (acc : List α) (d : α) {j : ℕ} (hj : j < acc.length) :
    (slpScan step gs acc).getD j d = acc.getD j d := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    rw [slpScan_cons, ih (acc ++ [step acc g]) (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj,
      List.getElem_append_left hj]

theorem valAt_append {R : Type*} [CommRing R] (a b : SLPArena n) (hpref : a.gates <+: b.gates)
    (x : Fin n → R) {j : ℕ} (hj : j < a.gates.length) :
    valAt b x j = valAt a x j := by
  obtain ⟨extra, hbg⟩ := hpref
  unfold valAt
  rw [← hbg, slpScan_append]
  apply slpScan_prefix_append
  rw [slpScan_length_eq, List.length_nil, zero_add]
  exact hj

theorem emit_prefix (a : SLPArena n) (g : SLPGate n) : a.gates <+: (a.emit g).1.gates :=
  ⟨[g], rfl⟩

theorem emit_valAt {R : Type*} [CommRing R] (a : SLPArena n) (g : SLPGate n) (x : Fin n → R) :
    (a.emit g).2 = a.gates.length ∧ (a.emit g).2 < (a.emit g).1.gates.length ∧
      valAt (a.emit g).1 x (a.emit g).2 = g.eval x (slpScan (fun vs g => g.eval x vs) a.gates []) := by
  refine ⟨rfl, by simp [emit], ?_⟩
  unfold valAt
  dsimp only [emit]
  rw [slpScan_append, slpScan_cons, slpScan_nil]
  have hlen : (slpScan (fun vs g => g.eval x vs) a.gates []).length = a.gates.length := by
    rw [slpScan_length_eq, List.length_nil, zero_add]
  rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
  simp [hlen]

theorem emitConst_val {R : Type*} [CommRing R] (a : SLPArena n) (c : ℤ) (x : Fin n → R) :
    a.gates <+: (a.emitConst c).1.gates ∧ (a.emitConst c).2 < (a.emitConst c).1.gates.length ∧
      valAt (a.emitConst c).1 x (a.emitConst c).2 = (c : R) := by
  have h := emit_valAt a (.const c) x
  exact ⟨emit_prefix a _, h.2.1, by simpa [emitConst, SLPGate.eval] using h.2.2⟩

theorem emitVar_val {R : Type*} [CommRing R] (a : SLPArena n) (v : Fin n) (x : Fin n → R) :
    a.gates <+: (a.emitVar v).1.gates ∧ (a.emitVar v).2 < (a.emitVar v).1.gates.length ∧
      valAt (a.emitVar v).1 x (a.emitVar v).2 = x v := by
  have h := emit_valAt a (.var v) x
  exact ⟨emit_prefix a _, h.2.1, by simpa [emitVar, SLPGate.eval] using h.2.2⟩

theorem emitAdd_val {R : Type*} [CommRing R] (a : SLPArena n) (j k : ℕ) (x : Fin n → R) :
    a.gates <+: (a.emitAdd j k).1.gates ∧ (a.emitAdd j k).2 < (a.emitAdd j k).1.gates.length ∧
      valAt (a.emitAdd j k).1 x (a.emitAdd j k).2 = valAt a x j + valAt a x k := by
  have h := emit_valAt a (.add j k) x
  exact ⟨emit_prefix a _, h.2.1, by simpa [emitAdd, valAt, SLPGate.eval] using h.2.2⟩

theorem emitSub_val {R : Type*} [CommRing R] (a : SLPArena n) (j k : ℕ) (x : Fin n → R) :
    a.gates <+: (a.emitSub j k).1.gates ∧ (a.emitSub j k).2 < (a.emitSub j k).1.gates.length ∧
      valAt (a.emitSub j k).1 x (a.emitSub j k).2 = valAt a x j - valAt a x k := by
  have h := emit_valAt a (.sub j k) x
  exact ⟨emit_prefix a _, h.2.1, by simpa [emitSub, valAt, SLPGate.eval] using h.2.2⟩

theorem emitMul_val {R : Type*} [CommRing R] (a : SLPArena n) (j k : ℕ) (x : Fin n → R) :
    a.gates <+: (a.emitMul j k).1.gates ∧ (a.emitMul j k).2 < (a.emitMul j k).1.gates.length ∧
      valAt (a.emitMul j k).1 x (a.emitMul j k).2 = valAt a x j * valAt a x k := by
  have h := emit_valAt a (.mul j k) x
  exact ⟨emit_prefix a _, h.2.1, by simpa [emitMul, valAt, SLPGate.eval] using h.2.2⟩

theorem eval_toSLPAt {R : Type*} [CommRing R] (a : SLPArena n) {idx : ℕ}
    (hidx : idx < a.gates.length) (x : Fin n → R) :
    (a.toSLPAt idx).eval x = valAt a x idx := by
  unfold toSLPAt
  split_ifs with heq
  · unfold SLP.eval SLP.values valAt
    have hlen : (slpScan (fun vs g => g.eval x vs) a.gates []).length = a.gates.length := by
      rw [slpScan_length_eq, List.length_nil, zero_add]
    rw [getLastD_eq_getD, hlen, show a.gates.length - 1 = idx by omega]
  · set p1 := a.emitConst 0
    set p2 := p1.1.emitAdd idx p1.2
    have hc := emitConst_val a 0 x
    have ha := emitAdd_val p1.1 idx p1.2 x
    have hv : valAt p2.1 x p2.2 = valAt p1.1 x idx + valAt p1.1 x p1.2 := ha.2.2
    have hidx1 : valAt p1.1 x idx = valAt a x idx := valAt_append a p1.1 hc.1 x hidx
    have hzero : valAt p1.1 x p1.2 = 0 := by simpa using hc.2.2
    have heval : (⟨p2.1.gates⟩ : SLP n).eval x = valAt p2.1 x p2.2 := by
      unfold SLP.eval SLP.values valAt
      have hl : (slpScan (fun vs g => g.eval x vs) p2.1.gates []).length = p2.1.gates.length := by
        rw [slpScan_length_eq, List.length_nil, zero_add]
      rw [getLastD_eq_getD, hl]
      have hp2idx : p2.2 = p2.1.gates.length - 1 := by
        simp only [p2, p1, emitAdd, emitConst, emit, List.length_append, List.length_singleton]
        omega
      rw [← hp2idx]
    rw [heval, hv, hidx1, hzero, add_zero]
private theorem embedLoop_spec {n : ℕ} {R : Type*} [CommRing R] (off idx : ℕ) (cur : SLPArena n)
    (gs : List (SLPGate n)) (x : Fin n → R) (acc : List R)
    (hoff : cur.gates.length = off + idx)
    (hacc : acc.length = idx)
    (hmatch : ∀ k < idx, valAt cur x (off + k) = acc.getD k 0) :
    let res := embedLoop off idx cur gs
    cur.gates <+: res.1.gates ∧
    (gs = [] → res.2 = off + idx - 1) ∧
    (0 < gs.length → res.2 = off + idx + gs.length - 1 ∧
      res.2 < res.1.gates.length ∧
      valAt res.1 x res.2 = (slpScan (fun vs g => g.eval x vs) gs acc).getLastD 0) := by
  induction gs generalizing idx cur acc with
  | nil =>
    dsimp only
    simp only [embedLoop, List.length_nil, Nat.lt_irrefl, IsEmpty.forall_iff,
      implies_true, and_true]
    exact List.prefix_rfl
  | cons g gs ih =>
    dsimp only
    simp only [embedLoop]
    let g' := shiftGate off idx g
    set cur' := (cur.emit g').1
    have hcur_pref : cur.gates <+: cur'.gates := emit_prefix cur g'
    have hstep := emit_valAt cur g' x
    have hlen' : cur'.gates.length = off + (idx + 1) := by
      simp only [cur', emit, List.length_append, List.length_singleton, hoff]; omega
    have hgeval : g'.eval x (slpScan (fun vs g => g.eval x vs) cur.gates []) = g.eval x acc := by
      have href : ∀ j, (slpScan (fun vs g => g.eval x vs) cur.gates []).getD
          (if j < idx then j + off else idx + off) 0 = acc.getD j 0 := by
        intro j
        by_cases hj : j < idx
        · simp only [hj, ↓reduceIte]
          rw [add_comm j off]
          exact hmatch j hj
        · simp only [hj, ↓reduceIte]
          have hoob1 : (slpScan (fun vs g => g.eval x vs) cur.gates []).length ≤ idx + off := by
            rw [slpScan_length_eq, List.length_nil, zero_add, hoff]; omega
          rw [List.getD_eq_default _ _ hoob1, List.getD_eq_default _ _ (by omega)]
      cases g with
      | const c => rfl
      | var v => rfl
      | add j k => dsimp only [g', shiftGate, SLPGate.eval]; exact congrArg₂ (· + ·) (href j) (href k)
      | sub j k => dsimp only [g', shiftGate, SLPGate.eval]; exact congrArg₂ (· - ·) (href j) (href k)
      | mul j k => dsimp only [g', shiftGate, SLPGate.eval]; exact congrArg₂ (· * ·) (href j) (href k)
    have hmatch' : ∀ k < idx + 1, valAt cur' x (off + k) = (acc ++ [g.eval x acc]).getD k 0 := by
      intro k hk
      by_cases hlt : k < idx
      · rw [valAt_append cur cur' hcur_pref x (by rw [hoff]; omega), hmatch k hlt,
          List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by omega)]
      · have hkeq : k = idx := by omega
        subst k
        have hidx_eq : off + idx = cur.gates.length := hoff.symm
        have hvv : valAt cur' x (off + idx) = g'.eval x (slpScan (fun vs g => g.eval x vs) cur.gates []) := by
          rw [hidx_eq]; exact hstep.2.2
        rw [hvv, hgeval, List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_right (by omega)]
        simp [hacc]
    have ih_res := ih (idx + 1) cur' (acc ++ [g.eval x acc]) hlen' (by simp [hacc]) hmatch'
    refine ⟨hcur_pref.trans ih_res.1, fun h => by simp at h, fun _ => ?_⟩
    cases gs with
    | nil =>
      have hres_eq : embedLoop off (idx + 1) cur' [] = (cur', off + (idx + 1) - 1) := rfl
      refine ⟨by simp [hres_eq], by simp [hres_eq, hlen'], ?_⟩
      simp only [slpScan_cons, slpScan_nil]
      have hlast : (acc ++ [g.eval x acc]).getLastD 0 = g.eval x acc := by simp
      rw [hlast]
      rw [show (embedLoop off (idx + 1) cur' []).2 = cur.gates.length from by simp [hres_eq]; omega]
      exact hstep.2.2.trans hgeval
    | cons g2 gs2 =>
      obtain ⟨_, _, hne⟩ := ih_res
      obtain ⟨h1, h2, h3⟩ := hne (by simp)
      refine ⟨by simp at h1 ⊢; omega, h2, ?_⟩
      rw [slpScan_cons]
      exact h3

theorem embedSLP_val {n : ℕ} {R : Type*} [CommRing R] (a : SLPArena n) (P : SLP n) (x : Fin n → R) :
    a.gates <+: (a.embedSLP P).1.gates ∧ (a.embedSLP P).2 < (a.embedSLP P).1.gates.length ∧
      valAt (a.embedSLP P).1 x (a.embedSLP P).2 = P.eval x := by
  unfold embedSLP
  cases hP : P.gates with
  | nil =>
    have hc := emitConst_val a 0 x
    refine ⟨hc.1, hc.2.1, ?_⟩
    rw [hc.2.2]
    simp [SLP.eval, SLP.values, hP, slpScan]
  | cons g gs =>
    have h := embedLoop_spec a.gates.length 0 a (g :: gs) x [] (by omega) rfl (fun k hk => by omega)
    obtain ⟨hpref, _, hpos⟩ := h
    obtain ⟨_, hlt, heval⟩ := hpos (by simp)
    refine ⟨hpref, hlt, ?_⟩
    rw [heval]
    unfold SLP.eval SLP.values
    rw [hP]

theorem emitLinComb_val {n : ℕ} {R : Type*} [CommRing R] (a : SLPArena n) (ts : List (ℤ × ℕ))
    (x : Fin n → R) (hbnd : ∀ p ∈ ts, p.2 < a.gates.length) :
    a.gates <+: (a.emitLinComb ts).1.gates ∧ (a.emitLinComb ts).2 < (a.emitLinComb ts).1.gates.length ∧
      valAt (a.emitLinComb ts).1 x (a.emitLinComb ts).2 =
        (ts.map fun p => (p.1 : R) * valAt a x p.2).sum := by
  unfold emitLinComb
  set st0 := a.emitConst 0
  have hc0 := emitConst_val a 0 x
  have hgen : ∀ (l : List (ℤ × ℕ)) (st : SLPArena n × ℕ),
      a.gates <+: st.1.gates → st.2 < st.1.gates.length →
      (∀ p ∈ l, p.2 < a.gates.length) →
      let res := l.foldl (fun (st : SLPArena n × ℕ) (p : ℤ × ℕ) =>
        if p.1 = (0 : ℤ) then st
        else
          let (a1, hc) := st.1.emitConst p.1
          let (a2, hm) := a1.emitMul hc p.2
          a2.emitAdd st.2 hm) st
      a.gates <+: res.1.gates ∧ res.2 < res.1.gates.length ∧
        valAt res.1 x res.2 = valAt st.1 x st.2 + (l.map fun p => (p.1 : R) * valAt a x p.2).sum := by
    intro l
    induction l with
    | nil => intro st hpref hlt _; exact ⟨hpref, hlt, by simp⟩
    | cons p l ih =>
      intro st hpref hlt hbl
      simp only [List.foldl_cons]
      have hp_lt : p.2 < a.gates.length := hbl p (List.mem_cons.2 (Or.inl rfl))
      have hl_lt : ∀ q ∈ l, q.2 < a.gates.length := fun q hq => hbl q (List.mem_cons_of_mem _ hq)
      split_ifs with hp0
      · have ih_r := ih st hpref hlt hl_lt
        refine ⟨ih_r.1, ih_r.2.1, ?_⟩
        rw [ih_r.2.2, List.map_cons, List.sum_cons, hp0]
        simp
      · set st1 := st.1.emitConst p.1
        set st2 := st1.1.emitMul st1.2 p.2
        set st3 := st2.1.emitAdd st.2 st2.2
        have h1 := emitConst_val st.1 p.1 x
        have h2 := emitMul_val st1.1 st1.2 p.2 x
        have h3 := emitAdd_val st2.1 st.2 st2.2 x
        have hpref_st3 : a.gates <+: st3.1.gates := hpref.trans (h1.1.trans (h2.1.trans h3.1))
        have hval_st3 : valAt st3.1 x st3.2 = valAt st.1 x st.2 + (p.1 : R) * valAt a x p.2 := by
          rw [h3.2.2]
          have hv1 : valAt st2.1 x st.2 = valAt st.1 x st.2 :=
            valAt_append st.1 st2.1 (h1.1.trans h2.1) x hlt
          have hv2 : valAt st2.1 x st2.2 = (p.1 : R) * valAt a x p.2 := by
            rw [h2.2.2]
            have hhc : valAt st1.1 x st1.2 = (p.1 : R) := h1.2.2
            have hp2 : valAt st1.1 x p.2 = valAt a x p.2 :=
              valAt_append a st1.1 (hpref.trans h1.1) x hp_lt
            rw [hhc, hp2]
          rw [hv1, hv2]
        have ih_r := ih st3 hpref_st3 h3.2.1 hl_lt
        refine ⟨ih_r.1, ih_r.2.1, ?_⟩
        rw [ih_r.2.2, hval_st3, List.map_cons, List.sum_cons]
        ring
  have hres := hgen ts st0 hc0.1 hc0.2.1 hbnd
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [hres.2.2, hc0.2.2, Int.cast_zero, zero_add]

theorem emitHorner_val {n : ℕ} {R : Type*} [CommRing R] (a : SLPArena n) (cs : List ℕ) (xIdx : ℕ)
    (x : Fin n → R) (hx : xIdx < a.gates.length) (hcs : ∀ c ∈ cs, c < a.gates.length) :
    a.gates <+: (a.emitHorner cs xIdx).1.gates ∧ (a.emitHorner cs xIdx).2 < (a.emitHorner cs xIdx).1.gates.length ∧
      valAt (a.emitHorner cs xIdx).1 x (a.emitHorner cs xIdx).2 =
        ∑ i : Fin cs.length, valAt a x (cs.get i) * (valAt a x xIdx) ^ (i : ℕ) := by
  unfold emitHorner
  cases hrev : cs.reverse with
  | nil =>
    have hcs0 : cs = [] := List.reverse_eq_nil_iff.1 hrev
    subst hcs0
    have hc := emitConst_val a 0 x
    exact ⟨hc.1, hc.2.1, by simp [hc.2.2]⟩
  | cons cLast rest =>
    have hstep : ∀ (l : List ℕ) (st : SLPArena n × ℕ),
        a.gates <+: st.1.gates → st.2 < st.1.gates.length →
        (∀ c ∈ l, c < a.gates.length) →
        let res := l.foldl (fun (st : SLPArena n × ℕ) ci =>
          let (a1, hp) := st.1.emitMul st.2 xIdx
          a1.emitAdd hp ci) st
        a.gates <+: res.1.gates ∧ res.2 < res.1.gates.length ∧
          valAt res.1 x res.2 =
            valAt st.1 x st.2 * (valAt a x xIdx) ^ l.length +
              ∑ i : Fin l.length, valAt a x (l.get i) * (valAt a x xIdx) ^ (l.length - 1 - i.1) := by
      intro l
      induction l with
      | nil => intro st hpref hlt _; exact ⟨hpref, hlt, by simp⟩
      | cons ci l ih =>
        intro st hpref hlt hbl
        simp only [List.foldl_cons]
        have hci : ci < a.gates.length := hbl ci (List.mem_cons.2 (Or.inl rfl))
        have hl : ∀ c ∈ l, c < a.gates.length := fun c hc => hbl c (List.mem_cons_of_mem _ hc)
        set st1 := st.1.emitMul st.2 xIdx
        set st2 := st1.1.emitAdd st1.2 ci
        have h1 := emitMul_val st.1 st.2 xIdx x
        have h2 := emitAdd_val st1.1 st1.2 ci x
        have hpref2 : a.gates <+: st2.1.gates := hpref.trans (h1.1.trans h2.1)
        have hval2 : valAt st2.1 x st2.2 = valAt st.1 x st.2 * valAt a x xIdx + valAt a x ci := by
          rw [h2.2.2]
          have hm : valAt st1.1 x st1.2 = valAt st.1 x st.2 * valAt a x xIdx := by
            rw [h1.2.2, valAt_append a st.1 hpref x hx]
          have hc' : valAt st1.1 x ci = valAt a x ci :=
            valAt_append a st1.1 (hpref.trans h1.1) x hci
          rw [hm, hc']
        have ih_r := ih st2 hpref2 h2.2.1 hl
        refine ⟨ih_r.1, ih_r.2.1, ?_⟩
        rw [ih_r.2.2, hval2]
        simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
          List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ,
          Nat.sub_zero, Nat.add_sub_cancel]
        rw [pow_succ', add_mul, mul_assoc]
        have heq_sub : ∀ i : Fin l.length, l.length - (i.1 + 1) = l.length - 1 - i.1 :=
          fun i => by omega
        simp_rw [heq_sub]
        ring
    have hcLast_mem : cLast ∈ cs := by
      have : cLast ∈ cs.reverse := by rw [hrev]; exact List.mem_cons.2 (Or.inl rfl)
      exact List.mem_reverse.1 this
    have hrest_mem : ∀ c ∈ rest, c < a.gates.length := fun c hc => by
      have : c ∈ cs.reverse := by rw [hrev]; exact List.mem_cons_of_mem _ hc
      exact hcs c (List.mem_reverse.1 this)
    have res := hstep rest (a, cLast) List.prefix_rfl (hcs cLast hcLast_mem) hrest_mem
    refine ⟨res.1, res.2.1, ?_⟩
    rw [res.2.2]
    have hlen : cs.length = rest.length + 1 := by
      have := congrArg List.length hrev
      rw [List.length_reverse] at this
      simp [this]
    have hcs_eq : cs = rest.reverse ++ [cLast] := by
      rw [← List.reverse_reverse cs, hrev, List.reverse_cons]
    have hsum_rev : ∀ (k : ℕ) (f : ℕ → R),
        ∑ i : Fin k, f (k - 1 - i.1) = ∑ i : Fin k, f i.1 := by
      intro k f
      exact (Fin.sum_univ_eq_sum_range (fun j => f (k - 1 - j)) k).trans
        (by rw [Finset.sum_range_reflect f k, ← Fin.sum_univ_eq_sum_range])
    have hl' : rest.length < cs.length := by omega
    have hlast_get : cs.get ⟨rest.length, hl'⟩ = cLast := by
      simp [List.get_eq_getElem, hcs_eq]
    have hrest_get : ∀ i : Fin rest.length,
        cs.get ⟨rest.length - 1 - i.1, by omega⟩ = rest.get i := by
      intro i
      simp only [List.get_eq_getElem]
      have hlt_rev : rest.length - 1 - i.1 < rest.reverse.length := by simp; omega
      have h1 : cs[rest.length - 1 - i.1]'(by omega) =
          (rest.reverse ++ [cLast])[rest.length - 1 - i.1]'(by simp; omega) := by simp [hcs_eq]
      rw [h1, List.getElem_append_left hlt_rev, List.getElem_reverse]
      congr 1; omega
    calc valAt a x cLast * valAt a x xIdx ^ rest.length +
          ∑ i : Fin rest.length, valAt a x (rest.get i) * valAt a x xIdx ^ (rest.length - 1 - i.1)
        = valAt a x (cs.get ⟨rest.length, hl'⟩) * valAt a x xIdx ^ rest.length +
          ∑ i : Fin rest.length, valAt a x (cs.get ⟨rest.length - 1 - i.1, by omega⟩) *
            valAt a x xIdx ^ (rest.length - 1 - i.1) := by
          rw [hlast_get]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrest_get i]
      _ = valAt a x (cs.get ⟨rest.length, hl'⟩) * valAt a x xIdx ^ rest.length +
          ∑ i : Fin rest.length, valAt a x (cs.get ⟨i.1, by omega⟩) * valAt a x xIdx ^ i.1 := by
          congr 1
          have hsr := hsum_rev rest.length
            (fun j => if hj : j < cs.length then valAt a x (cs.get ⟨j, hj⟩) * valAt a x xIdx ^ j else 0)
          have hlhs : (∑ i : Fin rest.length, valAt a x (cs.get ⟨rest.length - 1 - i.1, by omega⟩) *
              valAt a x xIdx ^ (rest.length - 1 - i.1)) =
              ∑ i : Fin rest.length, if hj : rest.length - 1 - i.1 < cs.length then
                valAt a x (cs.get ⟨rest.length - 1 - i.1, hj⟩) * valAt a x xIdx ^ (rest.length - 1 - i.1)
              else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [dif_pos (by omega)]
          have hrhs : (∑ i : Fin rest.length, valAt a x (cs.get ⟨i.1, by omega⟩) * valAt a x xIdx ^ i.1) =
              ∑ i : Fin rest.length, if hj : i.1 < cs.length then
                valAt a x (cs.get ⟨i.1, hj⟩) * valAt a x xIdx ^ i.1
              else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [dif_pos (by omega)]
          rw [hlhs, hrhs]
          exact hsr
      _ = ∑ i : Fin (rest.length + 1),
            valAt a x (cs.get (i.cast hlen.symm)) * valAt a x xIdx ^ (i : ℕ) := by
          rw [Fin.sum_univ_castSucc]
          exact add_comm _ _
      _ = ∑ i : Fin cs.length, valAt a x (cs.get i) * valAt a x xIdx ^ (i : ℕ) := by
          exact Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => rfl

theorem emitSum_val {n : ℕ} {R : Type*} [CommRing R] (a : SLPArena n) (xs : List ℕ) (x : Fin n → R)
    (hxs : ∀ y ∈ xs, y < a.gates.length) :
    a.gates <+: (a.emitSum xs).1.gates ∧ (a.emitSum xs).2 < (a.emitSum xs).1.gates.length ∧
      valAt (a.emitSum xs).1 x (a.emitSum xs).2 = (xs.map (valAt a x)).sum := by
  unfold emitSum
  cases xs with
  | nil =>
    have hc := emitConst_val a 0 x
    exact ⟨hc.1, hc.2.1, by simp [hc.2.2]⟩
  | cons y ys =>
    have hstep : ∀ (l : List ℕ) (st : SLPArena n × ℕ),
        a.gates <+: st.1.gates → st.2 < st.1.gates.length →
        (∀ z ∈ l, z < a.gates.length) →
        let res := l.foldl (fun st z => st.1.emitAdd st.2 z) st
        a.gates <+: res.1.gates ∧ res.2 < res.1.gates.length ∧
          valAt res.1 x res.2 = valAt st.1 x st.2 + (l.map (valAt a x)).sum := by
      intro l
      induction l with
      | nil => intro st hpref hlt _; exact ⟨hpref, hlt, by simp⟩
      | cons z zs ih =>
        intro st hpref hlt hbl
        simp only [List.foldl_cons]
        have hz : z < a.gates.length := hbl z (List.mem_cons.2 (Or.inl rfl))
        have h1 := emitAdd_val st.1 st.2 z x
        have hpref1 : a.gates <+: (st.1.emitAdd st.2 z).1.gates := hpref.trans h1.1
        have hval1 : valAt (st.1.emitAdd st.2 z).1 x (st.1.emitAdd st.2 z).2 =
            valAt st.1 x st.2 + valAt a x z := by
          rw [h1.2.2, valAt_append a st.1 hpref x hz]
        have ih_r := ih (st.1.emitAdd st.2 z) hpref1 h1.2.1 fun w hw => hbl w (List.mem_cons_of_mem _ hw)
        refine ⟨ih_r.1, ih_r.2.1, ?_⟩
        rw [ih_r.2.2, hval1, List.map_cons, List.sum_cons, add_assoc]
    have hy : y < a.gates.length := hxs y (List.mem_cons.2 (Or.inl rfl))
    have hys : ∀ z ∈ ys, z < a.gates.length := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    have res := hstep ys (a, y) List.prefix_rfl hy hys
    refine ⟨res.1, res.2.1, ?_⟩
    rw [res.2.2, List.map_cons, List.sum_cons]

theorem emitProd_val {n : ℕ} {R : Type*} [CommRing R] (a : SLPArena n) (xs : List ℕ) (x : Fin n → R)
    (hxs : ∀ y ∈ xs, y < a.gates.length) :
    a.gates <+: (a.emitProd xs).1.gates ∧ (a.emitProd xs).2 < (a.emitProd xs).1.gates.length ∧
      valAt (a.emitProd xs).1 x (a.emitProd xs).2 = (xs.map (valAt a x)).prod := by
  unfold emitProd
  cases xs with
  | nil =>
    have hc := emitConst_val a 1 x
    exact ⟨hc.1, hc.2.1, by simp [hc.2.2]⟩
  | cons y ys =>
    have hstep : ∀ (l : List ℕ) (st : SLPArena n × ℕ),
        a.gates <+: st.1.gates → st.2 < st.1.gates.length →
        (∀ z ∈ l, z < a.gates.length) →
        let res := l.foldl (fun st z => st.1.emitMul st.2 z) st
        a.gates <+: res.1.gates ∧ res.2 < res.1.gates.length ∧
          valAt res.1 x res.2 = valAt st.1 x st.2 * (l.map (valAt a x)).prod := by
      intro l
      induction l with
      | nil => intro st hpref hlt _; exact ⟨hpref, hlt, by simp⟩
      | cons z zs ih =>
        intro st hpref hlt hbl
        simp only [List.foldl_cons]
        have hz : z < a.gates.length := hbl z (List.mem_cons.2 (Or.inl rfl))
        have h1 := emitMul_val st.1 st.2 z x
        have hpref1 : a.gates <+: (st.1.emitMul st.2 z).1.gates := hpref.trans h1.1
        have hval1 : valAt (st.1.emitMul st.2 z).1 x (st.1.emitMul st.2 z).2 =
            valAt st.1 x st.2 * valAt a x z := by
          rw [h1.2.2, valAt_append a st.1 hpref x hz]
        have ih_r := ih (st.1.emitMul st.2 z) hpref1 h1.2.1 fun w hw => hbl w (List.mem_cons_of_mem _ hw)
        refine ⟨ih_r.1, ih_r.2.1, ?_⟩
        rw [ih_r.2.2, hval1, List.map_cons, List.prod_cons, mul_assoc]
    have hy : y < a.gates.length := hxs y (List.mem_cons.2 (Or.inl rfl))
    have hys : ∀ z ∈ ys, z < a.gates.length := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    have res := hstep ys (a, y) List.prefix_rfl hy hys
    refine ⟨res.1, res.2.1, ?_⟩
    rw [res.2.2, List.map_cons, List.prod_cons]

end Semantics

end SLPArena
/-! ### Companion matrix, Samuelson–Berkowitz, and `P_1^{(m)}(T; X)` SLP -/

/-- Pure computable integer companion matrix from coefficient list `cl` (`deg = r`, monic). -/
def companionListZ (cl : List ℤ) (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j =>
    if (i : ℕ) = (j : ℕ) + 1 then 1
    else if (j : ℕ) + 1 = r then -(cl.getD (i : ℕ) 0)
    else 0

/-- Pure computable identity matrix over `ℤ`. -/
def matIdZ (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => if i = j then 1 else 0

/-- Pure computable `ℤ` matrix multiplication (`r × r`). -/
def matMulZ (r : ℕ) (A B : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => (List.finRange r).foldl (fun acc k => acc + A i k * B k j) 0

/-- Pure computable list `[M^0, M^1, ..., M^(k-1)]`. -/
def matPowListZ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) : ℕ → List (Matrix (Fin r) (Fin r) ℤ)
  | 0 => []
  | 1 => [matIdZ r]
  | k + 1 =>
    let prev := matPowListZ r M k
    match prev.getLast? with
    | none => [matIdZ r]
    | some P => prev ++ [matMulZ r P M]

theorem matIdZ_eq (r : ℕ) : matIdZ r = (1 : Matrix (Fin r) (Fin r) ℤ) := by
  ext i j
  simp [matIdZ, Matrix.one_apply]

theorem matMulZ_eq {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ) :
    matMulZ r A B = A * B := by
  ext i j
  simp only [matMulZ, Matrix.of_apply, Matrix.mul_apply]
  have hfold : ∀ (l : List (Fin r)) (init : ℤ),
      l.foldl (fun acc k => acc + A i k * B k j) init = init + (l.map fun k => A i k * B k j).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      ring
  rw [hfold, zero_add, Fin.sum_univ_def]

theorem matPowListZ_spec (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) :
    (matPowListZ r M k).length = k ∧
      ∀ j : ℕ, j < k → (matPowListZ r M k).getD j (matIdZ r) = M ^ j := by
  induction k with
  | zero => simp [matPowListZ]
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨rfl, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp [matPowListZ, matIdZ_eq]
    | succ k' =>
      obtain ⟨hlen, hget⟩ := ih
      simp only [matPowListZ]
      have hlast_eq : (matPowListZ r M (k' + 1)).getLast? = some (M ^ k') := by
        rw [List.getLast?_eq_getElem?, hlen]
        have he : (matPowListZ r M (k' + 1))[k']'(by omega) = M ^ k' := by
          have := hget k' (by omega)
          rwa [List.getD_eq_getElem _ _ (by omega)] at this
        rw [List.getElem?_eq_getElem (by omega)]
        simp only [Nat.add_sub_cancel, he]
      rw [hlast_eq]
      refine ⟨by simp [hlen], fun j hj => ?_⟩
      by_cases hlt : j < k' + 1
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_left (by omega)]
        have := hget j hlt
        rwa [List.getD_eq_getElem _ _ (by omega)] at this
      · have hjeq : j = k' + 1 := by omega
        subst hjeq
        rw [List.getD_eq_getElem _ _ (by simp [hlen]),
          List.getElem_append_right (by omega)]
        simp [hlen, matMulZ_eq, pow_succ]

/-- Algebraic Samuelson–Berkowitz vector sequence `s ↦ (row0 ⬝ᵥ M'^s *ᵥ col0)`. -/
def berkowitzVecSeq {R : Type*} [CommRing R] (m : ℕ) (row0 : Fin m → R)
    (M' : Matrix (Fin m) (Fin m) R) : ℕ → (Fin m → R) → List R
  | 0, _ => []
  | s + 1, v => (∑ j : Fin m, row0 j * v j) :: berkowitzVecSeq m row0 M' s (fun i => ∑ j : Fin m, M' i j * v j)

/-- Algebraic Samuelson–Berkowitz coefficients of `M.charpoly` (`constant term first`, length `r + 1`)
over any commutative ring `R`. -/
def berkowitzCoeffs {R : Type*} [CommRing R] :
    (r : ℕ) → Matrix (Fin r) (Fin r) R → List R
  | 0, _ => [1]
  | m + 1, M =>
    let a : R := M 0 0
    let row0 : Fin m → R := fun j => M 0 j.succ
    let col0 : Fin m → R := fun i => M i.succ 0
    let M' : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => M i.succ j.succ
    let p : List R := berkowitzCoeffs m M'
    let cSeq : List R := berkowitzVecSeq m row0 M' m col0
    List.ofFn fun k : Fin (m + 2) =>
      let prevP : R := if 0 < k.1 then p.getD (k.1 - 1) 0 else 0
      let currP : R := p.getD k.1 0
      let base : R := prevP - a * currP
      let corr : R :=
        if k.1 < m then
          ∑ s : Fin (m - k.1), p.getD (k.1 + 1 + s.1) 0 * cSeq.getD s.1 0
        else 0
      base - corr

theorem berkowitzCoeffs_length {R : Type*} [CommRing R] (r : ℕ) (M : Matrix (Fin r) (Fin r) R) :
    (berkowitzCoeffs r M).length = r + 1 := by
  cases r <;> simp [berkowitzCoeffs]

theorem berkowitzVecSeq_getD {R : Type*} [CommRing R] (m : ℕ) (row0 : Fin m → R)
    (M' : Matrix (Fin m) (Fin m) R) (k : ℕ) (v : Fin m → R) (s : ℕ) (hs : s < k) :
    (berkowitzVecSeq m row0 M' k v).getD s 0 = ∑ j : Fin m, row0 j * ((M' ^ s) *ᵥ v) j := by
  induction k generalizing v s with
  | zero => omega
  | succ k ih =>
    cases s with
    | zero =>
      simp [berkowitzVecSeq, Matrix.one_mulVec]
    | succ s =>
      simp only [berkowitzVecSeq, List.getD_cons_succ]
      rw [ih (fun i => ∑ j : Fin m, M' i j * v j) s (by omega)]
      have hmv : ((M' ^ (s + 1)) *ᵥ v) = (M' ^ s) *ᵥ (M' *ᵥ v) := by
        rw [pow_succ, Matrix.mulVec_mulVec]
      rw [hmv]
      rfl

/-- Arena vector sequence helper for Samuelson–Berkowitz. -/
def arenaBerkowitzVecSeq {n m : ℕ} (row0 : Fin m → ℕ) (M' : Matrix (Fin m) (Fin m) ℕ) :
    ℕ → SLPArena n → (Fin m → ℕ) → SLPArena n × List ℕ
  | 0, cur, _ => (cur, [])
  | s + 1, cur, v =>
    let (cur1, prods) := (List.finRange m).foldl (fun (st : SLPArena n × List ℕ) j =>
      let (c', h) := st.1.emitMul (row0 j) (v j)
      (c', st.2 ++ [h])) (cur, [])
    let (cur2, cs) := cur1.emitSum prods
    let (cur3, vNextList) := (List.finRange m).foldl (fun (st : SLPArena n × List ℕ) i =>
      let (c', ps) := (List.finRange m).foldl (fun (st2 : SLPArena n × List ℕ) j =>
        let (c'', h) := st2.1.emitMul (M' i j) (v j)
        (c'', st2.2 ++ [h])) (st.1, [])
      let (cSum, vi) := c'.emitSum ps
      (cSum, st.2 ++ [vi])) (cur2, [])
    let vNext : Fin m → ℕ := fun i => vNextList.getD i.1 0
    let (cur4, rest) := arenaBerkowitzVecSeq row0 M' s cur3 vNext
    (cur4, cs :: rest)

/-- Arena version of Samuelson–Berkowitz: given an `r × r` matrix of arena handles, emits the
`r + 1` characteristic polynomial coefficient handles (`constant term first`). -/
def arenaBerkowitz {n : ℕ} :
    (r : ℕ) → SLPArena n → Matrix (Fin r) (Fin r) ℕ → SLPArena n × List ℕ
  | 0, ar, _ =>
    let (ar1, h1) := ar.emitConst 1
    (ar1, [h1])
  | m + 1, ar, M =>
    let a := M 0 0
    let row0 : Fin m → ℕ := fun j => M 0 j.succ
    let col0 : Fin m → ℕ := fun i => M i.succ 0
    let M' : Matrix (Fin m) (Fin m) ℕ := Matrix.of fun i j => M i.succ j.succ
    let (ar1, p) := arenaBerkowitz m ar M'
    let (ar2, cSeq) := arenaBerkowitzVecSeq row0 M' m ar1 col0
    let (arZ, hz) := ar2.emitConst 0
    (List.finRange (m + 2)).foldl (fun (st : SLPArena n × List ℕ) k =>
      let prevP : ℕ := if 0 < k.1 then p.getD (k.1 - 1) hz else hz
      let currP : ℕ := p.getD k.1 hz
      let (c1, hMul) := st.1.emitMul a currP
      let (c2, hBase) := c1.emitSub prevP hMul
      if hk : k.1 < m then
        let (c3, corrTerms) := (List.finRange (m - k.1)).foldl (fun (st2 : SLPArena n × List ℕ) s =>
          let psHandle := p.getD (k.1 + 1 + s.1) hz
          let csHandle := cSeq.getD s.1 hz
          let (c', h) := st2.1.emitMul psHandle csHandle
          (c', st2.2 ++ [h])) (c2, [])
        let (c4, hCorr) := c3.emitSum corrTerms
        let (c5, hCoeff) := c4.emitSub hBase hCorr
        (c5, st.2 ++ [hCoeff])
      else
        (c2, st.2 ++ [hBase])) (arZ, [])
private theorem arenaBerkowitzVecSeq_val {n m : ℕ} {R : Type*} [CommRing R]
    (ar : SLPArena n) (row0 : Fin m → ℕ) (M' : Matrix (Fin m) (Fin m) ℕ)
    (hrow : ∀ j, row0 j < ar.gates.length) (hM' : ∀ i j, M' i j < ar.gates.length)
    (s : ℕ) (cur : SLPArena n) (v : Fin m → ℕ) (vVal : Fin m → R) (x : Fin n → R)
    (hpref_cur : ar.gates <+: cur.gates) (hv_lt : ∀ i, v i < cur.gates.length)
    (hv_val : ∀ i, SLPArena.valAt cur x (v i) = vVal i) :
    let res := arenaBerkowitzVecSeq row0 M' s cur v
    cur.gates <+: res.1.gates ∧ res.2.length = s ∧
    (∀ h ∈ res.2, h < res.1.gates.length) ∧
    res.2.map (SLPArena.valAt res.1 x) =
      berkowitzVecSeq m (fun j => SLPArena.valAt ar x (row0 j))
        (Matrix.of fun i j => SLPArena.valAt ar x (M' i j)) s vVal := by
  induction s generalizing cur v vVal with
  | zero => simp [arenaBerkowitzVecSeq, berkowitzVecSeq]
  | succ s ihs =>
    dsimp only [arenaBerkowitzVecSeq, berkowitzVecSeq]
    have hprods : ∀ (l : List (Fin m)) (st : SLPArena n × List ℕ),
        cur.gates <+: st.1.gates → (∀ h ∈ st.2, h < st.1.gates.length) →
        let r1 := l.foldl (fun (st : SLPArena n × List ℕ) j =>
          let (c', h) := st.1.emitMul (row0 j) (v j)
          (c', st.2 ++ [h])) st
        cur.gates <+: r1.1.gates ∧ (∀ h ∈ r1.2, h < r1.1.gates.length) ∧
        r1.2.map (SLPArena.valAt r1.1 x) =
          st.2.map (SLPArena.valAt st.1 x) ++
            l.map (fun j => SLPArena.valAt ar x (row0 j) * vVal j) := by
      intro l
      induction l with
      | nil => intro st hpr hhs; exact ⟨hpr, hhs, by simp⟩
      | cons j l ihl =>
        intro st hpr hhs
        simp only [List.foldl_cons]
        set st1 := st.1.emitMul (row0 j) (v j)
        have hm1 := SLPArena.emitMul_val st.1 (row0 j) (v j) x
        have hpr1 : cur.gates <+: st1.1.gates := hpr.trans hm1.1
        have hhs1 : ∀ h ∈ st.2 ++ [st1.2], h < st1.1.gates.length := by
          intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact lt_of_lt_of_le (hhs h hh) hm1.1.length_le
          · rw [List.mem_singleton.1 hh]; exact hm1.2.1
        have hmap1 : (st.2 ++ [st1.2]).map (SLPArena.valAt st1.1 x) =
            st.2.map (SLPArena.valAt st.1 x) ++ [SLPArena.valAt ar x (row0 j) * vVal j] := by
          rw [List.map_append, List.map_singleton]
          congr 1
          · refine List.map_congr_left fun h hh => SLPArena.valAt_append _ _ hm1.1 x (hhs h hh)
          · simp only [List.cons.injEq, and_true]
            rw [hm1.2.2, SLPArena.valAt_append ar st.1 (hpref_cur.trans hpr) x (hrow j),
              SLPArena.valAt_append cur st.1 hpr x (hv_lt j), hv_val j]
        have ihr := ihl (st1.1, st.2 ++ [st1.2]) hpr1 hhs1
        refine ⟨ihr.1, ihr.2.1, ?_⟩
        rw [ihr.2.2, hmap1, List.append_assoc]
        simp
    set stP := (List.finRange m).foldl _ (cur, ([] : List ℕ))
    have hstP := hprods (List.finRange m) (cur, []) List.prefix_rfl (by simp)
    set cur2 := (stP.1.emitSum stP.2).1
    set cs := (stP.1.emitSum stP.2).2
    have hsum_cs := SLPArena.emitSum_val stP.1 stP.2 x hstP.2.1
    have hcs_val : SLPArena.valAt cur2 x cs = ∑ j : Fin m, SLPArena.valAt ar x (row0 j) * vVal j := by
      rw [hsum_cs.2.2, hstP.2.2]
      simp [Fin.sum_univ_def]
    have hmatvec : ∀ (l : List (Fin m)) (st : SLPArena n × List ℕ),
        cur2.gates <+: st.1.gates → (∀ h ∈ st.2, h < st.1.gates.length) →
        let r2 := l.foldl (fun (st : SLPArena n × List ℕ) i =>
          let (c', ps) := (List.finRange m).foldl (fun (st2 : SLPArena n × List ℕ) j =>
            let (c'', h) := st2.1.emitMul (M' i j) (v j)
            (c'', st2.2 ++ [h])) (st.1, [])
          let (cSum, vi) := c'.emitSum ps
          (cSum, st.2 ++ [vi])) st
        cur2.gates <+: r2.1.gates ∧ r2.2.length = st.2.length + l.length ∧
        (∀ h ∈ r2.2, h < r2.1.gates.length) ∧
        r2.2.map (SLPArena.valAt r2.1 x) =
          st.2.map (SLPArena.valAt st.1 x) ++
            l.map (fun i => ∑ j : Fin m, SLPArena.valAt ar x (M' i j) * vVal j) := by
      intro l
      induction l with
      | nil => intro st hpr hhs; exact ⟨hpr, by simp, hhs, by simp⟩
      | cons i l ihl =>
        intro st hpr hhs
        simp only [List.foldl_cons]
        have hrowL : ∀ (lj : List (Fin m)) (st2 : SLPArena n × List ℕ),
            st.1.gates <+: st2.1.gates → (∀ h ∈ st2.2, h < st2.1.gates.length) →
            let rRow := lj.foldl (fun (st2 : SLPArena n × List ℕ) j =>
              let (c'', h) := st2.1.emitMul (M' i j) (v j)
              (c'', st2.2 ++ [h])) st2
            st.1.gates <+: rRow.1.gates ∧ (∀ h ∈ rRow.2, h < rRow.1.gates.length) ∧
            rRow.2.map (SLPArena.valAt rRow.1 x) =
              st2.2.map (SLPArena.valAt st2.1 x) ++
                lj.map (fun j => SLPArena.valAt ar x (M' i j) * vVal j) := by
          intro lj
          induction lj with
          | nil => intro st2 hpr2 hhs2; exact ⟨hpr2, hhs2, by simp⟩
          | cons j lj ihlj =>
            intro st2 hpr2 hhs2
            simp only [List.foldl_cons]
            set s2 := st2.1.emitMul (M' i j) (v j)
            have hm2 := SLPArena.emitMul_val st2.1 (M' i j) (v j) x
            have hpr2' : st.1.gates <+: s2.1.gates := hpr2.trans hm2.1
            have hhs2' : ∀ h ∈ st2.2 ++ [s2.2], h < s2.1.gates.length := by
              intro h hh
              rcases List.mem_append.1 hh with hh | hh
              · exact lt_of_lt_of_le (hhs2 h hh) hm2.1.length_le
              · rw [List.mem_singleton.1 hh]; exact hm2.2.1
            have hmap2 : (st2.2 ++ [s2.2]).map (SLPArena.valAt s2.1 x) =
                st2.2.map (SLPArena.valAt st2.1 x) ++ [SLPArena.valAt ar x (M' i j) * vVal j] := by
              rw [List.map_append, List.map_singleton]
              congr 1
              · refine List.map_congr_left fun h hh => SLPArena.valAt_append _ _ hm2.1 x (hhs2 h hh)
              · simp only [List.cons.injEq, and_true]
                have hcur_to_st : cur.gates <+: st.1.gates := hstP.1.trans (hsum_cs.1.trans hpr)
                rw [hm2.2.2, SLPArena.valAt_append ar st2.1 (hpref_cur.trans (hcur_to_st.trans hpr2)) x (hM' i j),
                  SLPArena.valAt_append cur st2.1 (hcur_to_st.trans hpr2) x (hv_lt j), hv_val j]
            have ihrj := ihlj (s2.1, st2.2 ++ [s2.2]) hpr2' hhs2'
            refine ⟨ihrj.1, ihrj.2.1, ?_⟩
            rw [ihrj.2.2, hmap2, List.append_assoc]
            simp
        set rRow := (List.finRange m).foldl _ (st.1, ([] : List ℕ))
        have hrRow := hrowL (List.finRange m) (st.1, []) List.prefix_rfl (by simp)
        set cSum := (rRow.1.emitSum rRow.2).1
        set vi := (rRow.1.emitSum rRow.2).2
        have hsum_vi := SLPArena.emitSum_val rRow.1 rRow.2 x hrRow.2.1
        have hpr_cSum : st.1.gates <+: cSum.gates := hrRow.1.trans hsum_vi.1
        have hhs_cSum : ∀ h ∈ st.2 ++ [vi], h < cSum.gates.length := by
          intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact lt_of_lt_of_le (hhs h hh) hpr_cSum.length_le
          · rw [List.mem_singleton.1 hh]; exact hsum_vi.2.1
        have hmap_cSum : (st.2 ++ [vi]).map (SLPArena.valAt cSum x) =
            st.2.map (SLPArena.valAt st.1 x) ++ [∑ j : Fin m, SLPArena.valAt ar x (M' i j) * vVal j] := by
          rw [List.map_append, List.map_singleton]
          congr 1
          · refine List.map_congr_left fun h hh => SLPArena.valAt_append _ _ hpr_cSum x (hhs h hh)
          · simp only [List.cons.injEq, and_true]
            rw [hsum_vi.2.2, hrRow.2.2]
            simp [Fin.sum_univ_def]
        have ihr := ihl (cSum, st.2 ++ [vi]) (hpr.trans hpr_cSum) hhs_cSum
        refine ⟨ihr.1, by rw [ihr.2.1]; simp; omega, ihr.2.2.1, ?_⟩
        rw [ihr.2.2.2, hmap_cSum, List.append_assoc]
        simp
    set r2 := (List.finRange m).foldl _ (cur2, ([] : List ℕ))
    have hr2 := hmatvec (List.finRange m) (cur2, []) List.prefix_rfl (by simp)
    set cur3 := r2.1
    set vNextList := r2.2
    have hvNext_len : vNextList.length = m := by rw [hr2.2.1]; simp
    set vNext : Fin m → ℕ := fun i => vNextList.getD i.1 0
    have hvNext_lt : ∀ i, vNext i < cur3.gates.length := fun i => by
      apply hr2.2.2.1
      dsimp only [vNext]
      rw [List.getD_eq_getElem _ _ (by rw [hvNext_len]; exact i.isLt)]
      exact List.getElem_mem (by rw [hvNext_len]; exact i.isLt)
    have hvNext_val : ∀ i, SLPArena.valAt cur3 x (vNext i) =
        ∑ j : Fin m, SLPArena.valAt ar x (M' i j) * vVal j := fun i => by
      have hlist := congrArg (fun l => l.getD i.1 0) hr2.2.2.2
      simp only [List.map_nil, List.nil_append] at hlist
      have hidx1 : i.1 < vNextList.length := by rw [hvNext_len]; exact i.isLt
      have hidx2 : i.1 < (List.finRange m).length := by simp [i.isLt]
      have hl : (vNextList.map (SLPArena.valAt cur3 x)).getD i.1 0 = SLPArena.valAt cur3 x vNextList[i.1] := by
        rw [List.getD_eq_getElem _ _ (by simp [hidx1]), List.getElem_map]
      have hr : (((List.finRange m).map (fun i => ∑ j : Fin m, SLPArena.valAt ar x (M' i j) * vVal j)).getD i.1 0) =
          ∑ j : Fin m, SLPArena.valAt ar x (M' i j) * vVal j := by
        rw [List.getD_eq_getElem _ _ (by simp [hidx2]), List.getElem_map, List.getElem_finRange]; rfl
      dsimp only [vNext]
      rw [List.getD_eq_getElem _ _ hidx1, ← hl, hlist, hr]
    have hpref_ar_cur3 : ar.gates <+: cur3.gates := hpref_cur.trans (hstP.1.trans (hsum_cs.1.trans hr2.1))
    have ihs_r := ihs cur3 vNext (fun i => ∑ j : Fin m, SLPArena.valAt ar x (M' i j) * vVal j)
      hpref_ar_cur3 hvNext_lt hvNext_val
    set cur4 := (arenaBerkowitzVecSeq row0 M' s cur3 vNext).1
    refine ⟨hstP.1.trans (hsum_cs.1.trans (hr2.1.trans ihs_r.1)), by simp [ihs_r.2.1], ?_, ?_⟩
    · intro h hh
      rcases List.mem_cons.1 hh with rfl | hh
      · exact lt_of_lt_of_le hsum_cs.2.1 (hr2.1.trans ihs_r.1).length_le
      · exact ihs_r.2.2.1 h hh
    · rw [List.map_cons, ihs_r.2.2.2, SLPArena.valAt_append cur2 cur4 (hr2.1.trans ihs_r.1) x hsum_cs.2.1, hcs_val]
      rfl

theorem arenaBerkowitz_val {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) (ar : SLPArena n)
    (M : Matrix (Fin r) (Fin r) ℕ) (x : Fin n → R)
    (hM : ∀ i j, M i j < ar.gates.length) :
    let res := arenaBerkowitz r ar M
    ar.gates <+: res.1.gates ∧ res.2.length = r + 1 ∧
    (∀ h ∈ res.2, h < res.1.gates.length) ∧
    res.2.map (SLPArena.valAt res.1 x) = berkowitzCoeffs r (M.map (SLPArena.valAt ar x)) := by
  induction r generalizing ar with
  | zero =>
    simp only [arenaBerkowitz, berkowitzCoeffs]
    have hc := SLPArena.emitConst_val ar 1 x
    refine ⟨hc.1, rfl, fun h hh => by simp at hh; subst hh; exact hc.2.1, ?_⟩
    simp [hc.2.2]
  | succ m ih =>
    dsimp only [arenaBerkowitz]
    set a := M 0 0
    set row0 : Fin m → ℕ := fun j => M 0 j.succ
    set col0 : Fin m → ℕ := fun i => M i.succ 0
    set M' : Matrix (Fin m) (Fin m) ℕ := Matrix.of fun i j => M i.succ j.succ
    have hM' : ∀ i j, M' i j < ar.gates.length := fun i j => hM i.succ j.succ
    obtain ⟨hpref1, hplen, hp_lt, hpeq⟩ := ih ar M' hM'
    set ar1 := (arenaBerkowitz m ar M').1
    set p := (arenaBerkowitz m ar M').2
    have hcol_lt : ∀ i : Fin m, col0 i < ar1.gates.length := fun i =>
      lt_of_lt_of_le (hM i.succ 0) hpref1.length_le
    have hcol_val : ∀ i : Fin m, SLPArena.valAt ar1 x (col0 i) = SLPArena.valAt ar x (col0 i) := fun i =>
      SLPArena.valAt_append ar ar1 hpref1 x (hM i.succ 0)
    have hvec := arenaBerkowitzVecSeq_val ar row0 M' (fun j => hM 0 j.succ) hM' m ar1 col0
      (fun i => SLPArena.valAt ar x (col0 i)) x hpref1 hcol_lt hcol_val
    set ar2 := (arenaBerkowitzVecSeq row0 M' m ar1 col0).1
    set cSeq := (arenaBerkowitzVecSeq row0 M' m ar1 col0).2
    set arZ := (ar2.emitConst 0).1
    set hz := (ar2.emitConst 0).2
    have hcZ := SLPArena.emitConst_val ar2 0 x
    have hpref_ar_arZ : ar.gates <+: arZ.gates := hpref1.trans (hvec.1.trans hcZ.1)
    have hp_lt_arZ : ∀ h ∈ p, h < arZ.gates.length := fun h hh =>
      lt_of_lt_of_le (hp_lt h hh) (hvec.1.trans hcZ.1).length_le
    have hc_lt_arZ : ∀ h ∈ cSeq, h < arZ.gates.length := fun h hh =>
      lt_of_lt_of_le (hvec.2.2.1 h hh) hcZ.1.length_le
    have hp_getD_val : ∀ (stA : SLPArena n) (j : ℕ), arZ.gates <+: stA.gates →
        SLPArena.valAt stA x (p.getD j hz) = (p.map (SLPArena.valAt ar1 x)).getD j 0 := fun stA j hpr => by
      by_cases hj : j < p.length
      · have hmem : p[j]'hj ∈ p := List.getElem_mem hj
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
          SLPArena.valAt_append arZ stA hpr x (hp_lt_arZ _ hmem),
          SLPArena.valAt_append ar1 arZ (hvec.1.trans hcZ.1) x (hp_lt _ hmem)]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega),
          SLPArena.valAt_append arZ stA hpr x hcZ.2.1, hcZ.2.2]
        simp
    have hc_getD_val : ∀ (stA : SLPArena n) (j : ℕ), arZ.gates <+: stA.gates →
        SLPArena.valAt stA x (cSeq.getD j hz) = (cSeq.map (SLPArena.valAt ar2 x)).getD j 0 := fun stA j hpr => by
      by_cases hj : j < cSeq.length
      · have hmem : cSeq[j]'hj ∈ cSeq := List.getElem_mem hj
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
          SLPArena.valAt_append arZ stA hpr x (hc_lt_arZ _ hmem),
          SLPArena.valAt_append ar2 arZ hcZ.1 x (hvec.2.2.1 _ hmem)]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega),
          SLPArena.valAt_append arZ stA hpr x hcZ.2.1, hcZ.2.2]
        simp
    have hcoeffLoop : ∀ (lk : List (Fin (m + 2))) (st : SLPArena n × List ℕ),
        arZ.gates <+: st.1.gates → (∀ h ∈ st.2, h < st.1.gates.length) →
        let rK := lk.foldl (fun (st : SLPArena n × List ℕ) k =>
          let prevP : ℕ := if 0 < k.1 then p.getD (k.1 - 1) hz else hz
          let currP : ℕ := p.getD k.1 hz
          let (c1, hMul) := st.1.emitMul a currP
          let (c2, hBase) := c1.emitSub prevP hMul
          if hk : k.1 < m then
            let (c3, corrTerms) := (List.finRange (m - k.1)).foldl (fun (st2 : SLPArena n × List ℕ) s =>
              let psHandle := p.getD (k.1 + 1 + s.1) hz
              let csHandle := cSeq.getD s.1 hz
              let (c', h) := st2.1.emitMul psHandle csHandle
              (c', st2.2 ++ [h])) (c2, [])
            let (c4, hCorr) := c3.emitSum corrTerms
            let (c5, hCoeff) := c4.emitSub hBase hCorr
            (c5, st.2 ++ [hCoeff])
          else
            (c2, st.2 ++ [hBase])) st
        arZ.gates <+: rK.1.gates ∧ rK.2.length = st.2.length + lk.length ∧
        (∀ h ∈ rK.2, h < rK.1.gates.length) ∧
        rK.2.map (SLPArena.valAt rK.1 x) =
          st.2.map (SLPArena.valAt st.1 x) ++
            lk.map (fun k : Fin (m + 2) =>
              let p' := berkowitzCoeffs m (M'.map (SLPArena.valAt ar x))
              let c' := berkowitzVecSeq m (fun j => SLPArena.valAt ar x (row0 j))
                (Matrix.of fun i j => SLPArena.valAt ar x (M' i j)) m (fun i => SLPArena.valAt ar x (col0 i))
              let prevP := if 0 < k.1 then p'.getD (k.1 - 1) 0 else 0
              let currP := p'.getD k.1 0
              let base := prevP - SLPArena.valAt ar x a * currP
              let corr := if k.1 < m then ∑ s : Fin (m - k.1), p'.getD (k.1 + 1 + s.1) 0 * c'.getD s.1 0 else 0
              base - corr) := by
      intro lk
      induction lk with
      | nil => intro st hpr hhs; exact ⟨hpr, by simp, hhs, by simp⟩
      | cons k lk ihlk =>
        intro st hpr hhs
        simp only [List.foldl_cons]
        set prevP : ℕ := if 0 < k.1 then p.getD (k.1 - 1) hz else hz
        set currP : ℕ := p.getD k.1 hz
        set s1 := st.1.emitMul a currP
        set s2 := s1.1.emitSub prevP s1.2
        have hm1 := SLPArena.emitMul_val st.1 a currP x
        have hs1 := SLPArena.emitSub_val s1.1 prevP s1.2 x
        have ha_st : SLPArena.valAt st.1 x a = SLPArena.valAt ar x a :=
          SLPArena.valAt_append ar st.1 (hpref_ar_arZ.trans hpr) x (hM 0 0)
        have hcurrP_st : SLPArena.valAt st.1 x currP =
            (berkowitzCoeffs m (M'.map (SLPArena.valAt ar x))).getD k.1 0 := by
          rw [hp_getD_val st.1 k.1 hpr, hpeq]
        have hprevP_s1 : SLPArena.valAt s1.1 x prevP =
            (if 0 < k.1 then (berkowitzCoeffs m (M'.map (SLPArena.valAt ar x))).getD (k.1 - 1) 0 else 0) := by
          by_cases hk0 : 0 < k.1
          · simp only [hk0, ↓reduceIte, prevP]
            rw [hp_getD_val s1.1 (k.1 - 1) (hpr.trans hm1.1), hpeq]
          · simp only [hk0, ↓reduceIte, prevP]
            rw [SLPArena.valAt_append arZ s1.1 (hpr.trans hm1.1) x hcZ.2.1, hcZ.2.2, Int.cast_zero]
        have hs2_val : SLPArena.valAt s2.1 x s2.2 =
            (if 0 < k.1 then (berkowitzCoeffs m (M'.map (SLPArena.valAt ar x))).getD (k.1 - 1) 0 else 0) -
              SLPArena.valAt ar x a * (berkowitzCoeffs m (M'.map (SLPArena.valAt ar x))).getD k.1 0 := by
          rw [hs1.2.2, hprevP_s1, hm1.2.2, ha_st, hcurrP_st]
        split_ifs with hk
        · have hcorr_fold : ∀ (ls : List (Fin (m - k.1))) (st2 : SLPArena n × List ℕ),
              s2.1.gates <+: st2.1.gates → (∀ h ∈ st2.2, h < st2.1.gates.length) →
              let rc := ls.foldl (fun (st2 : SLPArena n × List ℕ) s =>
                let psH := p.getD (k.1 + 1 + s.1) hz
                let csH := cSeq.getD s.1 hz
                let (c', h) := st2.1.emitMul psH csH
                (c', st2.2 ++ [h])) st2
              s2.1.gates <+: rc.1.gates ∧ (∀ h ∈ rc.2, h < rc.1.gates.length) ∧
              rc.2.map (SLPArena.valAt rc.1 x) =
                st2.2.map (SLPArena.valAt st2.1 x) ++
                  ls.map (fun s =>
                    (berkowitzCoeffs m (M'.map (SLPArena.valAt ar x))).getD (k.1 + 1 + s.1) 0 *
                      (berkowitzVecSeq m (fun j => SLPArena.valAt ar x (row0 j))
                        (Matrix.of fun i j => SLPArena.valAt ar x (M' i j)) m
                        (fun i => SLPArena.valAt ar x (col0 i))).getD s.1 0) := by
            intro ls
            induction ls with
            | nil => intro st2 hpr2 hhs2; exact ⟨hpr2, hhs2, by simp⟩
            | cons s ls ihls =>
              intro st2 hpr2 hhs2
              simp only [List.foldl_cons]
              set psH := p.getD (k.1 + 1 + s.1) hz
              set csH := cSeq.getD s.1 hz
              set t1 := st2.1.emitMul psH csH
              have hmt := SLPArena.emitMul_val st2.1 psH csH x
              have hpr2' : s2.1.gates <+: t1.1.gates := hpr2.trans hmt.1
              have hhs2' : ∀ h ∈ st2.2 ++ [t1.2], h < t1.1.gates.length := by
                intro h hh
                rcases List.mem_append.1 hh with hh | hh
                · exact lt_of_lt_of_le (hhs2 h hh) hmt.1.length_le
                · rw [List.mem_singleton.1 hh]; exact hmt.2.1
              have hmap2 : (st2.2 ++ [t1.2]).map (SLPArena.valAt t1.1 x) =
                  st2.2.map (SLPArena.valAt st2.1 x) ++
                    [(berkowitzCoeffs m (M'.map (SLPArena.valAt ar x))).getD (k.1 + 1 + s.1) 0 *
                      (berkowitzVecSeq m (fun j => SLPArena.valAt ar x (row0 j))
                        (Matrix.of fun i j => SLPArena.valAt ar x (M' i j)) m
                        (fun i => SLPArena.valAt ar x (col0 i))).getD s.1 0] := by
                rw [List.map_append, List.map_singleton]
                congr 1
                · refine List.map_congr_left fun h hh => SLPArena.valAt_append _ _ hmt.1 x (hhs2 h hh)
                · simp only [List.cons.injEq, and_true]
                  rw [hmt.2.2, hp_getD_val st2.1 _ (hpr.trans (hm1.1.trans (hs1.1.trans hpr2))),
                    hc_getD_val st2.1 _ (hpr.trans (hm1.1.trans (hs1.1.trans hpr2))), hpeq, hvec.2.2.2]
              have ihrs := ihls (t1.1, st2.2 ++ [t1.2]) hpr2' hhs2'
              refine ⟨ihrs.1, ihrs.2.1, ?_⟩
              rw [ihrs.2.2, hmap2, List.append_assoc]
              simp
          set rc := (List.finRange (m - k.1)).foldl _ (s2.1, ([] : List ℕ))
          have hrc := hcorr_fold (List.finRange (m - k.1)) (s2.1, []) List.prefix_rfl (by simp)
          set c4 := (rc.1.emitSum rc.2).1
          set hCorr := (rc.1.emitSum rc.2).2
          set c5 := (c4.emitSub s2.2 hCorr).1
          set hCoeff := (c4.emitSub s2.2 hCorr).2
          have hsumC := SLPArena.emitSum_val rc.1 rc.2 x hrc.2.1
          have hsubC := SLPArena.emitSub_val c4 s2.2 hCorr x
          have hpr_c5 : st.1.gates <+: c5.gates := hm1.1.trans (hs1.1.trans (hrc.1.trans (hsumC.1.trans hsubC.1)))
          have hhs_c5 : ∀ h ∈ st.2 ++ [hCoeff], h < c5.gates.length := by
            intro h hh
            rcases List.mem_append.1 hh with hh | hh
            · exact lt_of_lt_of_le (hhs h hh) hpr_c5.length_le
            · rw [List.mem_singleton.1 hh]; exact hsubC.2.1
          have hcoeff_val : SLPArena.valAt c5 x hCoeff =
              (if 0 < k.1 then (berkowitzCoeffs m (M'.map (SLPArena.valAt ar x))).getD (k.1 - 1) 0 else 0) -
                SLPArena.valAt ar x a * (berkowitzCoeffs m (M'.map (SLPArena.valAt ar x))).getD k.1 0 -
                (if k.1 < m then ∑ s : Fin (m - k.1),
                  (berkowitzCoeffs m (M'.map (SLPArena.valAt ar x))).getD (k.1 + 1 + s.1) 0 *
                    (berkowitzVecSeq m (fun j => SLPArena.valAt ar x (row0 j))
                      (Matrix.of fun i j => SLPArena.valAt ar x (M' i j)) m
                      (fun i => SLPArena.valAt ar x (col0 i))).getD s.1 0 else 0) := by
            rw [if_pos hk, hsubC.2.2, SLPArena.valAt_append s2.1 c4 (hrc.1.trans hsumC.1) x hs1.2.1,
              hs2_val, hsumC.2.2, hrc.2.2]
            simp [Fin.sum_univ_def]
          have ih_k := ihlk (c5, st.2 ++ [hCoeff]) (hpr.trans hpr_c5) hhs_c5
          refine ⟨ih_k.1, by rw [ih_k.2.1]; simp; omega, ih_k.2.2.1, ?_⟩
          rw [ih_k.2.2.2, List.map_append, List.map_singleton, List.append_assoc]
          congr 1
          · refine List.map_congr_left fun h hh => SLPArena.valAt_append _ _ hpr_c5 x (hhs h hh)
          · simp [hcoeff_val]
        · have hpr_s2' : st.1.gates <+: s2.1.gates := hm1.1.trans hs1.1
          have hhs_s2 : ∀ h ∈ st.2 ++ [s2.2], h < s2.1.gates.length := by
            intro h hh
            rcases List.mem_append.1 hh with hh | hh
            · exact lt_of_lt_of_le (hhs h hh) hpr_s2'.length_le
            · rw [List.mem_singleton.1 hh]; exact hs1.2.1
          have ih_k := ihlk (s2.1, st.2 ++ [s2.2]) (hpr.trans hpr_s2') hhs_s2
          refine ⟨ih_k.1, by rw [ih_k.2.1]; simp; omega, ih_k.2.2.1, ?_⟩
          rw [ih_k.2.2.2, List.map_append, List.map_singleton, List.append_assoc]
          congr 1
          · refine List.map_congr_left fun h hh => SLPArena.valAt_append _ _ hpr_s2' x (hhs h hh)
          · simp [hs2_val, hk]
    have hres := hcoeffLoop (List.finRange (m + 2)) (arZ, []) List.prefix_rfl (by simp)
    refine ⟨hpref_ar_arZ.trans hres.1, by rw [hres.2.1]; simp, hres.2.2.1, ?_⟩
    rw [hres.2.2.2]
    simp only [List.map_nil, List.nil_append]
    have hEqA : SLPArena.valAt ar x a = (M.map (SLPArena.valAt ar x)) 0 0 := rfl
    have hEqR : (fun j => SLPArena.valAt ar x (row0 j)) =
        (fun j => (M.map (SLPArena.valAt ar x)) 0 j.succ) := rfl
    have hEqC : (fun i => SLPArena.valAt ar x (col0 i)) =
        (fun i => (M.map (SLPArena.valAt ar x)) i.succ 0) := rfl
    have hEqM1 : M'.map (SLPArena.valAt ar x) =
        Matrix.of (fun i j => (M.map (SLPArena.valAt ar x)) i.succ j.succ) := by
      apply Matrix.ext; intro c d; rfl
    have hEqM2 : (Matrix.of fun i j => SLPArena.valAt ar x (M' i j)) =
        Matrix.of (fun i j => (M.map (SLPArena.valAt ar x)) i.succ j.succ) := by
      apply Matrix.ext; intro c d; rfl
    rw [berkowitzCoeffs, List.ofFn_eq_map]
    refine List.map_congr_left fun k _ => ?_
    dsimp only
    simp only [hEqA, hEqM1, hEqR, hEqC, hEqM2]

section BerkowitzProof

private theorem det_charmatrix_succ {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    let a : R := M 0 0
    let row0 : Fin m → R := fun j => M 0 j.succ
    let col0 : Fin m → R := fun i => M i.succ 0
    let M' : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => M i.succ j.succ
    let B : Matrix (Fin m) (Fin m) R[X] := charmatrix M'
    M.charpoly = ((X : R[X]) - C a) * B.det -
      ∑ j : Fin m, ∑ i : Fin m, C (row0 j) * B.adjugate j i * C (col0 i) := by
  intro a row0 col0 M' B
  change (charmatrix M).det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : (-1 : R[X]) ^ ((0 : Fin (m + 1)) : ℕ) * charmatrix M 0 0 *
      ((charmatrix M).submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det =
      ((X : R[X]) - C a) * B.det := by
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.charmatrix_apply_eq, Fin.succAbove_zero]
    have hX : ((X : R[X]) - C (M 0 0)) = (X : R[X]) - C a := rfl
    rw [hX]
    refine congrArg (((X : R[X]) - C a) * ·) (congrArg Matrix.det ?_)
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.submatrix_apply, B, M', Matrix.charmatrix_apply_eq, Matrix.of_apply]
    · simp only [Matrix.submatrix_apply, B, M']
      rw [Matrix.charmatrix_apply_ne M i.succ j.succ (fun h => hij (Fin.succ_inj.1 h)),
        Matrix.charmatrix_apply_ne _ i j hij]
      rfl
  rw [h0]
  rcases m with _ | m'
  · simp
  · have htail : (∑ j : Fin (m' + 1), (-1 : R[X]) ^ ((j.succ : Fin (m' + 2)) : ℕ) * charmatrix M 0 j.succ *
        ((charmatrix M).submatrix Fin.succ j.succ.succAbove).det) =
        -∑ j : Fin (m' + 1), ∑ i : Fin (m' + 1), C (row0 j) * B.adjugate j i * C (col0 i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdet_sub : ((charmatrix M).submatrix Fin.succ j.succ.succAbove).det =
          ∑ i : Fin (m' + 1), (-1 : R[X]) ^ (i : ℕ) * (-C (col0 i)) * (B.submatrix i.succAbove j.succAbove).det := by
        rw [Matrix.det_succ_column _ 0]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hj0 : j.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
        have hcol_entry : ((charmatrix M).submatrix Fin.succ j.succ.succAbove) i 0 = -C (col0 i) := by
          rw [Matrix.submatrix_apply, hj0]
          exact Matrix.charmatrix_apply_ne M i.succ 0 (Fin.succ_ne_zero i)
        have hsub_eq : (((charmatrix M).submatrix Fin.succ j.succ.succAbove).submatrix i.succAbove
            (0 : Fin (m' + 1)).succAbove) = B.submatrix i.succAbove j.succAbove := by
          apply Matrix.ext
          intro i' j'
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
          have hjs : j.succ.succAbove j'.succ = (j.succAbove j').succ := by
            rcases le_or_gt (j : ℕ) (j' : ℕ) with hle | hlt
            · rw [Fin.succAbove_of_le_castSucc j j' hle,
                Fin.succAbove_of_le_castSucc j.succ j'.succ (Fin.le_def.2 (Nat.succ_le_succ hle))]
            · rw [Fin.succAbove_of_castSucc_lt j j' hlt,
                Fin.succAbove_of_castSucc_lt j.succ j'.succ (Fin.lt_def.2 (Nat.succ_lt_succ hlt))]
              rfl
          rw [hjs]
          by_cases hij' : i.succAbove i' = j.succAbove j'
          · simp only [B, M']
            rw [hij', Matrix.charmatrix_apply_eq M (j.succAbove j').succ,
              Matrix.charmatrix_apply_eq _ (j.succAbove j')]
            rfl
          · simp only [B, M']
            rw [Matrix.charmatrix_apply_ne M (i.succAbove i').succ (j.succAbove j').succ (fun h => hij' (Fin.succ_inj.1 h)),
              Matrix.charmatrix_apply_ne _ (i.succAbove i') (j.succAbove j') hij']
            rfl
        simp only [Fin.val_zero, add_zero, hcol_entry, hsub_eq]
      have hrow_entry : charmatrix M 0 j.succ = -C (row0 j) :=
        Matrix.charmatrix_apply_ne M 0 j.succ (Fin.succ_ne_zero j).symm
      rw [hrow_entry, hdet_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hadj : B.adjugate j i = (-1 : R[X]) ^ ((i : ℕ) + (j : ℕ)) * (B.submatrix i.succAbove j.succAbove).det := by
        rw [Matrix.adjugate_apply]
        rw [Matrix.det_succ_row _ i]
        rw [Finset.sum_eq_single j]
        · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
          refine congrArg (((-1 : R[X]) ^ ((i : ℕ) + (j : ℕ))) * ·) (congrArg Matrix.det ?_)
          apply Matrix.ext
          intro i' j'
          simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne i i')]
        · intro b _ hb
          simp only [Matrix.updateRow_self, Pi.single_eq_of_ne hb, mul_zero, zero_mul]
        · intro hjmem; exact absurd (Finset.mem_univ j) hjmem
      simp only [Fin.val_succ, pow_succ']
      rw [hadj]
      ring
    rw [htail]
    ring

private theorem adjugate_charmatrix_eq {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ}
    (M' : Matrix (Fin m) (Fin m) R) (p : List R)
    (_hp_len : p.length = m + 1)
    (hp_eq : ∑ t : Fin (m + 1), C (p.getD t.1 0) * X ^ t.1 = M'.charpoly) :
    let B : Matrix (Fin m) (Fin m) R[X] := charmatrix M'
    B.adjugate = ∑ k : Fin m, ∑ s : Fin (m - k.1),
      (C (p.getD (k.1 + 1 + s.1) 0) * X ^ k.1) • (M'.map C) ^ s.1 := by
  intro B
  set S : Matrix (Fin m) (Fin m) R[X] :=
    ∑ k : Fin m, ∑ s : Fin (m - k.1), (C (p.getD (k.1 + 1 + s.1) 0) * X ^ k.1) • (M'.map C) ^ s.1
  have hB_eq : B = (X : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) - M'.map C := by
    ext i j
    by_cases h : i = j
    · subst h; simp [B, Matrix.charmatrix_apply_eq]
    · simp [B, Matrix.one_apply_ne h, Matrix.charmatrix_apply_ne M' i j h]
  have hBS : B * S = B.det • (1 : Matrix (Fin m) (Fin m) R[X]) := by
    have hsum_swap : S = ∑ t ∈ Finset.Icc 1 m, C (p.getD t 0) •
        ∑ k ∈ Finset.range t, (X ^ k : R[X]) • (M'.map C) ^ (t - 1 - k) := by
      simp only [S]
      have h_lhs : (∑ k : Fin m, ∑ s : Fin (m - k.1),
          (C (p.getD (k.1 + 1 + s.1) 0) * X ^ k.1) • (M'.map C) ^ s.1) =
          ∑ k ∈ Finset.range m, ∑ s ∈ Finset.range (m - k),
            (C (p.getD (k + 1 + s) 0) * X ^ k) • (M'.map C) ^ s := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ∑ s : Fin (m - k),
          (C (p.getD (k + 1 + s.1) 0) * X ^ k) • (M'.map C) ^ s.1) m]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact Fin.sum_univ_eq_sum_range
          (fun s => (C (p.getD (k + 1 + s) 0) * X ^ k) • (M'.map C) ^ s) (m - k)
      have h_rhs : (∑ t ∈ Finset.Icc 1 m, C (p.getD t 0) •
          ∑ k ∈ Finset.range t, (X ^ k : R[X]) • (M'.map C) ^ (t - 1 - k)) =
          ∑ k ∈ Finset.range m, ∑ s ∈ Finset.range (m - k),
            (C (p.getD (k + 1 + s) 0) * X ^ k) • (M'.map C) ^ s := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij
          (fun ab _ => ⟨ab.2, ab.1 - 1 - ab.2⟩)
          (fun ab hab => by
            simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hab ⊢
            omega)
          (fun ⟨a1, b1⟩ hab₁ ⟨a2, b2⟩ hab₂ h => by
            simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hab₁ hab₂
            have h1 : b1 = b2 := congrArg Sigma.fst h
            have h2 : a1 - 1 - b1 = a2 - 1 - b2 := congrArg Sigma.snd h
            have ha : a1 = a2 := by omega
            have hb : b1 = b2 := h1
            subst ha; subst hb; rfl)
          (fun ⟨c, d⟩ hcd => by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hcd ⊢
            refine ⟨⟨c + 1 + d, c⟩, ?_, ?_⟩
            · simp only
              exact ⟨⟨by omega, by omega⟩, by omega⟩
            · refine Sigma.ext rfl (heq_of_eq (by dsimp only; omega)))
          (fun ab hab => by
            simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hab
            have hpeq : ab.2 + 1 + (ab.1 - 1 - ab.2) = ab.1 := by omega
            rw [hpeq, smul_smul, mul_comm (C (p.getD ab.1 0)) (X ^ ab.2)])
      rw [h_lhs, h_rhs]
    rw [hsum_swap, Finset.mul_sum]
    have htele : ∀ t ∈ Finset.Icc 1 m,
        B * (C (p.getD t 0) • ∑ k ∈ Finset.range t, (X ^ k : R[X]) • (M'.map C) ^ (t - 1 - k)) =
          C (p.getD t 0) • ((X ^ t : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) - (M'.map C) ^ t) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
      rw [Matrix.mul_smul, Finset.mul_sum]
      congr 1
      have hterm : ∀ k ∈ Finset.range t,
          B * ((X ^ k : R[X]) • (M'.map C) ^ (t - 1 - k)) =
            (X ^ (k + 1) : R[X]) • (M'.map C) ^ (t - (k + 1)) -
            (X ^ k : R[X]) • (M'.map C) ^ (t - k) := by
        intro k hk
        have hkt : k < t := Finset.mem_range.1 hk
        rw [hB_eq, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, smul_smul, ← pow_succ, ← pow_succ', show t - 1 - k + 1 = t - k by omega,
          show t - (k + 1) = t - 1 - k by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k => (X ^ k : R[X]) • (M'.map C) ^ (t - k)) t]
      simp only [pow_zero, one_smul, Nat.sub_self, tsub_zero]
    rw [Finset.sum_congr rfl htele]
    have hadd0 : (∑ t ∈ Finset.Icc 1 m, C (p.getD t 0) •
        ((X ^ t : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) - (M'.map C) ^ t)) =
        ∑ t : Fin (m + 1), C (p.getD t.1 0) •
          ((X ^ t.1 : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) - (M'.map C) ^ t.1) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, sub_self, smul_zero, zero_add]
      have h_idx : (∑ t : Fin m, C (p.getD (t.succ : ℕ) 0) •
          ((X ^ (t.succ : ℕ) : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) - (M'.map C) ^ (t.succ : ℕ))) =
          ∑ t ∈ Finset.range m, C (p.getD (t + 1) 0) •
            ((X ^ (t + 1) : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) - (M'.map C) ^ (t + 1)) := by
        simp only [Fin.val_succ]
        exact Fin.sum_univ_eq_sum_range (fun t => C (p.getD (t + 1) 0) •
          ((X ^ (t + 1) : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) - (M'.map C) ^ (t + 1))) m
      rw [h_idx]
      refine Finset.sum_bij (fun t _ => t - 1)
        (fun t ht => by simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega)
        (fun t₁ ht₁ t₂ ht₂ h => by simp only [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun k hk => by refine ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hk; omega⟩, by omega⟩)
        (fun t ht => by
          have ht1 := (Finset.mem_Icc.1 ht).1
          simp [show t - 1 + 1 = t by omega])
    rw [hadd0]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    have h1 : (∑ t : Fin (m + 1), (C (p.getD t.1 0) * X ^ t.1) • (1 : Matrix (Fin m) (Fin m) R[X])) =
        B.det • (1 : Matrix (Fin m) (Fin m) R[X]) := by
      rw [← Finset.sum_smul, hp_eq]; rfl
    have h2 : (∑ t : Fin (m + 1), C (p.getD t.1 0) • (M'.map C) ^ t.1) = 0 := by
      have hch := Matrix.aeval_self_charpoly M'
      have halg : ∀ (c : R) (N : Matrix (Fin m) (Fin m) R),
          algebraMap R (Matrix (Fin m) (Fin m) R) c * N = c • N := fun c N => by
        ext i j
        simp [Matrix.algebraMap_matrix_apply, Matrix.mul_apply]
      apply Matrix.ext
      intro i j
      calc (∑ t : Fin (m + 1), C (p.getD t.1 0) • (M'.map C) ^ t.1) i j
          = ∑ t : Fin (m + 1), C (p.getD t.1 0) * C ((M' ^ t.1) i j) := by
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← Matrix.map_pow M' C t.1, Matrix.map_apply]
        _ = C ((aeval M' (∑ t : Fin (m + 1), C (p.getD t.1 0) * X ^ t.1)) i j) := by
              simp only [map_sum, aeval_C, aeval_X_pow, halg, Matrix.sum_apply,
                Matrix.smul_apply, smul_eq_mul, map_mul]
        _ = 0 := by rw [hp_eq, hch, Matrix.zero_apply, map_zero]
    rw [h1, h2, sub_zero]
  have hreg : IsRegular B.det := (Matrix.charpoly_monic M').isRegular
  have hmul_eq : B.det • S = B.det • B.adjugate := by
    calc B.det • S = (B.adjugate * B) * S := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = B.adjugate * (B * S) := by rw [Matrix.mul_assoc]
      _ = B.adjugate * (B.det • (1 : Matrix (Fin m) (Fin m) R[X])) := by rw [hBS]
      _ = B.det • B.adjugate := by rw [Matrix.mul_smul, Matrix.mul_one]
  apply Matrix.ext
  intro i j
  exact (hreg.left (by simpa using congrArg (fun M : Matrix (Fin m) (Fin m) R[X] => M i j) hmul_eq)).symm

private theorem coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

theorem berkowitzCoeffs_eq_charpoly {R : Type*} [CommRing R] (r : ℕ) (M : Matrix (Fin r) (Fin r) R) :
    ∑ k : Fin (r + 1), C ((berkowitzCoeffs r M).getD k.1 0) * X ^ (k : ℕ) = M.charpoly := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact Subsingleton.elim _ _
  · induction r with
    | zero =>
      simp [berkowitzCoeffs, Matrix.charpoly_isEmpty]
    | succ m ih =>
      set a : R := M 0 0
      set row0 : Fin m → R := fun j => M 0 j.succ
      set col0 : Fin m → R := fun i => M i.succ 0
      set M' : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => M i.succ j.succ
      set p := berkowitzCoeffs m M'
      have ih_p := ih M'
      have hadj := adjugate_charmatrix_eq M' p (berkowitzCoeffs_length m M') ih_p
      have hdet := det_charmatrix_succ M
      have hBdet : (Matrix.of (fun i j : Fin m => M i.succ j.succ)).charmatrix.det = M'.charpoly := rfl
      rw [hdet, hadj, hBdet, ← ih_p]
      ext k
      have hp_oob : ∀ t, m + 1 ≤ t → p.getD t 0 = 0 := fun t ht =>
        List.getD_eq_default _ _ (by rw [berkowitzCoeffs_length]; exact ht)
      have hLHS : (∑ j : Fin (m + 2), C ((berkowitzCoeffs (m + 1) M).getD j.1 0) * X ^ (j : ℕ)).coeff k =
          if hk : k < m + 2 then (berkowitzCoeffs (m + 1) M).getD k 0 else 0 := by
        simp only [coeff_finset_sum, coeff_C_mul_X_pow]
        split_ifs with hk
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro b _ hb
            have hne : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [Finset.sum_eq_zero]
          intro b _
          have hne : k ≠ (b : ℕ) := fun h => hk (by rw [h]; exact b.isLt)
          simp [hne]
      rw [hLHS]
      have hBase_coeff : (((X - C a) * ∑ t : Fin (m + 1), C (p.getD t.1 0) * X ^ (t : ℕ))).coeff k =
          (if 0 < k then p.getD (k - 1) 0 else 0) - a * p.getD k 0 := by
        have hX_mul : ∀ q : R[X], (X * q).coeff k = if k = 0 then 0 else q.coeff (k - 1) := fun q => by
          cases k with
          | zero => simp
          | succ k => simp [coeff_X_mul]
        rw [sub_mul, coeff_sub, hX_mul, coeff_C_mul]
        simp only [coeff_finset_sum, coeff_C_mul_X_pow]
        have h1 : (if k = 0 then (0 : R) else
            ∑ t : Fin (m + 1), if k - 1 = (t : ℕ) then p.getD t.1 0 else 0) =
            if 0 < k then p.getD (k - 1) 0 else 0 := by
          cases k with
          | zero => simp
          | succ k' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, Nat.succ_pos]
            by_cases hlt : k' < m + 1
            · rw [Finset.sum_eq_single ⟨k', hlt⟩]
              · simp
              · intro b _ hb; simp [show k' ≠ b.1 from fun h => hb (Fin.ext h.symm)]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · rw [Finset.sum_eq_zero]
              · exact (hp_oob _ (by omega)).symm
              · intro b _; simp [show k' ≠ b.1 by omega]
        have h2 : (∑ t : Fin (m + 1), if k = (t : ℕ) then p.getD t.1 0 else 0) = p.getD k 0 := by
          by_cases hlt : k < m + 1
          · rw [Finset.sum_eq_single ⟨k, hlt⟩]
            · simp
            · intro b _ hb; simp [show k ≠ b.1 from fun h => hb (Fin.ext h.symm)]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [Finset.sum_eq_zero]
            · exact (hp_oob _ (by omega)).symm
            · intro b _; simp [show k ≠ b.1 by omega]
        rw [h1, h2]
      have hCorr_coeff : (∑ j : Fin m, ∑ i : Fin m, C (row0 j) *
          (∑ k₀ : Fin m, ∑ s : Fin (m - k₀.1),
            (C (p.getD (k₀.1 + 1 + s.1) 0) * X ^ k₀.1) • (M'.map C) ^ s.1) j i * C (col0 i)).coeff k =
          if hk : k < m then ∑ s : Fin (m - k), p.getD (k + 1 + s.1) 0 *
            (berkowitzVecSeq m row0 M' m col0).getD s.1 0 else 0 := by
        have hterm : ∀ j i : Fin m, ∀ (k₀ : Fin m) (s : Fin (m - k₀.1)),
            C (row0 j) * ((C (p.getD (k₀.1 + 1 + s.1) 0) * X ^ k₀.1) * ((M'.map C) ^ s.1) j i) * C (col0 i) =
              C (row0 j * (p.getD (k₀.1 + 1 + s.1) 0 * ((M' ^ s.1) j i * col0 i))) * X ^ k₀.1 := by
          intro j i k₀ s
          have hpow : (M'.map C) ^ s.1 = (M' ^ s.1).map C := (Matrix.map_pow M' C s.1).symm
          rw [hpow, Matrix.map_apply]
          simp only [map_mul]
          ring
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [coeff_finset_sum]
        have hSumC : ∀ j : Fin m, (∑ i : Fin m, ∑ k₀ : Fin m, ∑ s : Fin (m - k₀.1),
            C (row0 j) * ((C (p.getD (k₀.1 + 1 + s.1) 0) * X ^ k₀.1) * ((M'.map C) ^ s.1) j i) * C (col0 i)).coeff k =
            ∑ i : Fin m, ∑ k₀ : Fin m, ∑ s : Fin (m - k₀.1),
              if k = (k₀ : ℕ) then row0 j * (p.getD (k₀.1 + 1 + s.1) 0 * ((M' ^ s.1) j i * col0 i)) else 0 := fun j => by
          rw [coeff_finset_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_finset_sum]
          refine Finset.sum_congr rfl fun k₀ _ => ?_
          rw [coeff_finset_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hterm, coeff_C_mul_X_pow]
        simp_rw [hSumC]
        split_ifs with hk
        · have hswap : (∑ j : Fin m, ∑ i : Fin m, ∑ k₀ : Fin m, ∑ s : Fin (m - k₀.1),
              if k = (k₀ : ℕ) then row0 j * (p.getD (k₀.1 + 1 + s.1) 0 * ((M' ^ s.1) j i * col0 i)) else 0) =
              ∑ s : Fin (m - k), p.getD (k + 1 + s.1) 0 *
                ∑ j : Fin m, row0 j * ((M' ^ s.1) *ᵥ col0) j := by
            rw [Finset.sum_comm]
            have h1 : ∀ i : Fin m, (∑ j : Fin m, ∑ k₀ : Fin m, ∑ s : Fin (m - k₀.1),
                if k = (k₀ : ℕ) then row0 j * (p.getD (k₀.1 + 1 + s.1) 0 * ((M' ^ s.1) j i * col0 i)) else 0) =
                ∑ j : Fin m, ∑ s : Fin (m - k),
                  row0 j * (p.getD (k + 1 + s.1) 0 * ((M' ^ s.1) j i * col0 i)) := fun i => by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single ⟨k, hk⟩]
              · simp
              · intro b _ hb; simp [show k ≠ b.1 from fun h => hb (Fin.ext h.symm)]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            simp_rw [h1]
            rw [Finset.sum_comm]
            have hswap_inner : ∀ j : Fin m, (∑ i : Fin m, ∑ s : Fin (m - k),
                row0 j * (p.getD (k + 1 + s.1) 0 * ((M' ^ s.1) j i * col0 i))) =
                ∑ s : Fin (m - k), ∑ i : Fin m,
                  row0 j * (p.getD (k + 1 + s.1) 0 * ((M' ^ s.1) j i * col0 i)) := fun j =>
              Finset.sum_comm
            simp_rw [hswap_inner]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [hswap]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [berkowitzVecSeq_getD m row0 M' m col0 s.1 (by omega)]
        · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ =>
            Finset.sum_eq_zero fun k₀ _ => Finset.sum_eq_zero fun s _ => ?_
          have hne : k ≠ (k₀ : ℕ) := fun h => hk (by rw [h]; exact k₀.isLt)
          simp [hne]
      rw [coeff_sub, hBase_coeff, hCorr_coeff]
      by_cases hkm2 : k < m + 2
      · simp only [hkm2, ↓reduceDIte]
        rw [List.getD_eq_getElem _ _ (by rw [berkowitzCoeffs_length]; exact hkm2)]
        simp only [berkowitzCoeffs, List.getElem_ofFn]
        rfl
      · simp only [hkm2, ↓reduceDIte]
        have hkm : ¬ k < m := by omega
        have hk0 : 0 < k := by omega
        simp only [hkm, ↓reduceDIte, ↓reduceIte, hk0, hp_oob (k - 1) (by omega), hp_oob k (by omega)]
        ring

end BerkowitzProof

#assert_computable cyclotomicList cyclotomicZ SLPArena.embedSLP SLPArena.emitLinComb SLPArena.emitHorner arenaBerkowitz

end GaloisGroups.E2E.Primitive.ComplexA4Bridge

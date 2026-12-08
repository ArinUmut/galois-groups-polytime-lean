import GaloisGroups.E2E.Primitive.RouteI.VarModel
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Vandermonde
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamQRHFree
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.InvSLP
import GaloisGroups.E2E.Interface.Computable

/-!
# Route I Mellin SLPs (`GaloisGroups.E2E.Primitive.RouteI.MellinSLP`)

Straight-line programs for the Mellin character of order `g = gcd(d, c₀)` of a variable model,
evaluated along the three-parameter Vandermonde curve `v(u) + t·v(w)` of `P1Vandermonde`.

* `mellinLinePoly` is the degree-`< c₀` polynomial of one line `v` of the chart,
  `∑_{r<c₀} Z^r ∑_{d<N} (u^d + t·w^d) y_{v,r}^d`, a list of `c₀` programs.
* `mellinCycPoly` multiplies these polynomials modulo `Z^{c₀} - 1` (`cyclicPolyProdSLP`).
* `mellinFZ` is the norm polynomial `P_1^{(g)}(t₀; F_Z)` (`p1ResSLP`), the product of
  `t₀ - F_Z(ζ)` over the primitive `g`-th roots of unity.
* `routeIThetaAt` is the linear combination `Q + Λ·θ₁` that separates pairs of cosets.

Evaluation: `eval_mellinLinePoly`, `eval_mellinCycPoly` (the value of the cyclic product at a
root of unity of order `c₀` is `MvPolynomial.eval ![u,w,t] (cycMPoly …)`), `eval_mellinFZ`,
`eval_routeIThetaAt`. Size and formal degree: `yPowBase_size_deg_le`,
`mellinLinePoly_size_deg_le`, `mellinCycPoly_size_deg_le`, `mellinFZ_size_le`,
`mellinFZ_deg_le`, `slpMeasure_mellinFZ_le`, `slpMeasure_routeIThetaAt_le`.

The elements of `ℤ[Z]/(Z^{c₀}-1)` are lists of `c₀` programs; the ring `ℤ[ζ_g]` is not formed.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.RouteI

open Polynomial BigOperators Equiv
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.ComplexA4Bridge

/-! ## 1. Definitions -/

/-- The line polynomial of the line `v` at the Vandermonde curve `v(u) + t·v(w)`: the `c₀`
coefficients `(c_0, …, c_{c₀-1})` of `∑_{r<c₀} c_r Z^r` with
`c_r = ∑_{d<N} (u^d + t·w^d) y_{v,r}^d`. -/
def mellinLinePoly {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ : ℕ)
    (u w t : ℤ) (v : Fin vm.N) : List (SLP n) :=
  (List.range c₀).map fun r => vdmCurveAt (yPowBase vm (ptFn v r)) u w t

/-- The cyclic product over the lines `reps`: the `c₀` coefficients of
`∏_{v ∈ reps} (mellinLinePoly v)` modulo `Z^{c₀} - 1`. -/
def mellinCycPoly {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ : ℕ)
    (reps : List (Fin vm.N)) (u w t : ℤ) : List (SLP n) :=
  cyclicPolyProdSLP c₀ (reps.map (mellinLinePoly vm ptFn c₀ u w t))

/-- The norm polynomial `P_1^{(g)}(t₀; F_Z)` of the cyclic product: the product of
`t₀ - F_Z(ζ)` over the primitive `g`-th roots of unity. -/
def mellinFZ {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ g : ℕ)
    (reps : List (Fin vm.N)) (u w t t₀ : ℤ) : SLP n :=
  p1ResSLP g t₀ (mellinCycPoly vm ptFn c₀ reps u w t)

/-- The combined separator `Q + Λ·θ₁`, as `vdmCurveAt [Q, θ₁] Λ 0 0`. -/
def routeIThetaAt {n : ℕ} (θ₁ Q : SLP n) (Λ : ℤ) : SLP n :=
  vdmCurveAt [Q, θ₁] Λ 0 0

/-- Size bound for one line polynomial of `mellinLinePoly`. -/
def mellinLineSZ (SY N M : ℕ) : ℕ := SY + N * (8 + N * (2 * M) + M) + 6

/-- Degree bound for one line polynomial of `mellinLinePoly`. -/
def mellinLineDG (DY N : ℕ) : ℕ := DY + N + 4

/-- Size bound for one coefficient of `mellinCycPoly`. -/
def mellinCycSZ (c₀ S1 len : ℕ) : ℕ := len * (c₀ * (S1 + 4) + c₀ * (2 * c₀ + 3)) + 12

/-- Degree bound for one coefficient of `mellinCycPoly`. -/
def mellinCycDG (c₀ D1 len : ℕ) : ℕ := len * (D1 + c₀ + 3) + 3

/-- Size bound for `mellinFZ`. -/
def mellinFZSize (c₀ g S2 M : ℕ) : ℕ :=
  M + c₀ * S2 + 2 * c₀ + g ^ 2 * (2 + c₀ * (5 + c₀ * (g + (g + 1) * (g + 2)))) +
    8 * (g + 1) ^ 4 + 2 * g + 16

/-- Degree bound for `mellinFZ`. -/
def mellinFZDeg (c₀ g D2 : ℕ) : ℕ := (2 * g ^ 2 + 4) * (D2 + c₀ + g + 5)

/-- Combined size and degree bound for `mellinFZ`. -/
def mellinFZMeasure (c₀ g S2 D2 M : ℕ) : ℕ := mellinFZSize c₀ g S2 M + mellinFZDeg c₀ g D2

#assert_computable mellinLinePoly mellinCycPoly mellinFZ routeIThetaAt
  mellinLineSZ mellinLineDG mellinCycSZ mellinCycDG mellinFZSize mellinFZDeg mellinFZMeasure

/-! ## 2. Evaluation -/

/-- The power base of a variable model, evaluated at `r < c₀`, is the Vandermonde curve of the
point `ptFn v r`. -/
theorem eval_mellinLinePoly {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N)
    (c₀ : ℕ) (u w t : ℤ) (v : Fin vm.N) {r : ℕ} (hr : r < c₀) (x : Fin n → ℂ) :
    ((mellinLinePoly vm ptFn c₀ u w t v).getD r ⟨[.const 0]⟩).eval x =
      ∑ d : Fin vm.N,
        ((u : ℂ) ^ d.1 + (t : ℂ) * (w : ℂ) ^ d.1) * ((vm.yE (ptFn v r)).eval x) ^ d.1 := by
  unfold mellinLinePoly
  rw [List.getD_eq_getElem _ _ (by simpa using hr)]
  simp only [List.getElem_map, List.getElem_range]
  rw [eval_vdmCurveAt]
  have hlen : (yPowBase vm (ptFn v r)).length = vm.N := by simp [yPowBase]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
  simp only [finCongr_apply, Fin.val_cast]
  congr 1
  rw [List.get_eq_getElem]
  simp only [yPowBase, List.getElem_map, List.getElem_range, SExpr.eval_toSLP, SExpr.eval_powE]

/-- The product of a list of values over a nodup list is the product over its `Finset`. -/
private lemma prod_list_toFinset {α β : Type*} [DecidableEq α] [CommMonoid β]
    (l : List α) (hl : l.Nodup) (f : α → β) : (l.map f).prod = ∏ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hl.1), ih hl.2]

/-- Summing over `Fin F.length` is summing the entries of `F` by index. -/
private lemma sum_fin_length_getD {n : ℕ} {F : List (SLP n)} {m : ℕ} (hlen : F.length = m)
    (x : Fin n → ℂ) (ζ : ℂ) :
    (∑ j : Fin F.length, (F.get j).eval x * ζ ^ (j : ℕ)) =
      ∑ r : Fin m, (F.getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1 := by
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
  congr 1
  have hjlt : ((finCongr hlen) j).1 < F.length := j.2
  rw [List.get_eq_getElem, List.getD_eq_getElem _ _ hjlt]
  rfl

/-- Evaluating the cyclic product at a `c₀`-th root of unity `ζ` gives the value of the
multivariate polynomial `cycMPoly` at `(u, w, t)`, for point values `y ∘ π` of the variables. -/
theorem eval_mellinCycPoly {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N)
    (c₀ : ℕ) (reps : List (Fin vm.N)) (hreps : reps.Nodup) (hc₀ : 0 < c₀)
    (u w t : ℤ) (x : Fin n → ℂ) (y : Fin vm.N → ℂ) (π : Perm (Fin vm.N))
    (hxy : ∀ j, (vm.yE j).eval x = y (π j)) {ζ : ℂ} (hζ : ζ ^ c₀ = 1) :
    (∑ r : Fin c₀,
        ((mellinCycPoly vm ptFn c₀ reps u w t).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1) =
      MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ)] (cycMPoly reps c₀ ptFn y ζ π) := by
  have hev := eval_cyclicPolyProdSLP_root (n := n) (m := c₀) hc₀
    (reps.map (mellinLinePoly vm ptFn c₀ u w t)) x hζ
  unfold mellinCycPoly
  rw [hev]
  unfold cycMPoly
  rw [map_prod, List.map_map, prod_list_toFinset _ hreps]
  refine Finset.prod_congr rfl fun v _ => ?_
  dsimp only [Function.comp_def]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, MvPolynomial.eval_C, eval_mellinLinePoly vm ptFn c₀ u w t v r.2 x, map_sum]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [map_mul, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hxy]
  ring

/-- The point model case `π = 1` of `eval_mellinCycPoly`. -/
theorem eval_mellinCycPoly_one {n : ℕ} (vm : VarModel n)
    (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ : ℕ) (reps : List (Fin vm.N))
    (hreps : reps.Nodup) (hc₀ : 0 < c₀) (u w t : ℤ) (x : Fin n → ℂ) (y : Fin vm.N → ℂ)
    (hxy : ∀ j, (vm.yE j).eval x = y j) {ζ : ℂ} (hζ : ζ ^ c₀ = 1) :
    (∑ r : Fin c₀,
        ((mellinCycPoly vm ptFn c₀ reps u w t).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1) =
      MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ)] (cycMPoly reps c₀ ptFn y ζ 1) := by
  refine eval_mellinCycPoly vm ptFn c₀ reps hreps hc₀ u w t x y 1 ?_ hζ
  simpa using hxy

/-- Length of the cyclic product. -/
theorem mellinCycPoly_length {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N)
    (c₀ : ℕ) (reps : List (Fin vm.N)) (u w t : ℤ) (hc₀ : 0 < c₀) :
    (mellinCycPoly vm ptFn c₀ reps u w t).length = c₀ := by
  unfold mellinCycPoly
  exact cyclicPolyProdSLP_length hc₀ _

/-- Evaluating `mellinFZ` at a labelling: the product of `t₀ - F_Z(ζ)` over the primitive `g`-th
roots of unity, with `F_Z(ζ) = eval ![u,w,t] (cycMPoly … ζ π)`. -/
theorem eval_mellinFZ {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N)
    (c₀ g : ℕ) (reps : List (Fin vm.N)) (hreps : reps.Nodup) (hc₀ : 0 < c₀) (hg : 2 ≤ g)
    (hgc : g ∣ c₀) (u w t t₀ : ℤ) (x : Fin n → ℂ) (y : Fin vm.N → ℂ)
    (π : Perm (Fin vm.N)) (hxy : ∀ j, (vm.yE j).eval x = y (π j)) :
    (mellinFZ vm ptFn c₀ g reps u w t t₀).eval x =
      ∏ ζ ∈ (Polynomial.cyclotomic g ℂ).rootSet ℂ,
        ((t₀ : ℂ) - MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ)]
          (cycMPoly reps c₀ ptFn y ζ π)) := by
  have hgpos : 0 < g := by omega
  unfold mellinFZ
  rw [eval_p1ResSLP g hg t₀ (mellinCycPoly vm ptFn c₀ reps u w t) x]
  refine Finset.prod_congr rfl fun ζ hζ => ?_
  have hmem : ζ ∈ (Polynomial.cyclotomic g ℂ).rootSet ℂ := Set.mem_toFinset.1 hζ
  have hprim : IsPrimitiveRoot ζ g :=
    (Polynomial.isRoot_cyclotomic_iff_charZero (R := ℂ) hgpos).1
      (Polynomial.mem_rootSet.1 hmem).2
  obtain ⟨k, hk⟩ := hgc
  have hζc : ζ ^ c₀ = 1 := by rw [hk, pow_mul, hprim.pow_eq_one, one_pow]
  rw [sum_fin_length_getD (mellinCycPoly_length vm ptFn c₀ reps u w t hc₀) x ζ]
  congr 1
  exact eval_mellinCycPoly vm ptFn c₀ reps hreps hc₀ u w t x y π hxy hζc

/-- The combined separator `Q + Λ·θ₁`. -/
theorem eval_routeIThetaAt {n : ℕ} (θ₁ Q : SLP n) (Λ : ℤ) (x : Fin n → ℂ) :
    (routeIThetaAt θ₁ Q Λ).eval x = Q.eval x + (Λ : ℂ) * θ₁.eval x := by
  unfold routeIThetaAt
  rw [eval_vdmCurveAt]
  have hlen2 : ([Q, θ₁] : List (SLP n)).length = 2 := rfl
  rw [Fintype.sum_equiv (finCongr hlen2) _ (fun i : Fin 2 =>
    ((Λ : ℂ) ^ i.1 + ((0 : ℤ) : ℂ) * ((0 : ℤ) : ℂ) ^ i.1) *
      ([Q, θ₁][i.1]'(by omega)).eval x) (fun j => by
    simp [List.get_eq_getElem])]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
    List.getElem_cons_succ, pow_zero, pow_one, Int.cast_zero, zero_mul, add_zero, one_mul]

/-! ## 3. Sizes and formal degrees -/

/-- Size and degree of the power base of a point variable, in terms of the size and the degree
bound of the expression it powers. -/
theorem yPowBase_size_deg_le {n : ℕ} (vm : VarModel n) (j : Fin vm.N) :
    ((yPowBase vm j).map SLP.size).sum ≤
        vm.N * (vm.N * ((vm.yE j).toSLP.size + 1) + 3) ∧
      ((yPowBase vm j).map SLP.deg).foldr max 0 ≤ vm.N * (vm.yE j).tdeg + 1 := by
  have hsize : ∀ d : ℕ,
      ((SExpr.powE (vm.yE j) d).toSLP).size = d * ((vm.yE j).toSLP.size + 1) + 3 := by
    intro d
    simp only [SExpr.size_toSLP, SExpr.nodes_powE, SExpr.cbits_powE]
    ring
  refine ⟨?_, foldr_max_le fun d hd => ?_⟩
  · have hs := List.sum_le_length_nsmul ((yPowBase vm j).map SLP.size)
        (vm.N * ((vm.yE j).toSLP.size + 1) + 3) fun s hs => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hs
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hP
      have hdlt : d < vm.N := List.mem_range.1 hd
      rw [hsize d]
      have := Nat.mul_le_mul_right ((vm.yE j).toSLP.size + 1) (by omega : d ≤ vm.N)
      omega
    simpa [yPowBase, List.length_map, List.length_range, smul_eq_mul] using hs
  · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hd
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hP
    have hdlt : d < vm.N := List.mem_range.1 hd'
    have hdeg : ((SExpr.powE (vm.yE j) d).toSLP).deg ≤ d * (vm.yE j).tdeg + 1 := by
      refine (SExpr.deg_toSLP_le _).trans ?_
      rw [SExpr.tdeg_powE]
    refine hdeg.trans ?_
    have := Nat.mul_le_mul_right (vm.yE j).tdeg (by omega : d ≤ vm.N)
    omega

/-- Length of a line polynomial list. -/
theorem mellinLinePoly_length {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N)
    (c₀ : ℕ) (u w t : ℤ) (v : Fin vm.N) :
    (mellinLinePoly vm ptFn c₀ u w t v).length = c₀ := by
  simp [mellinLinePoly]

/-- Size and degree of every program of a line polynomial, from bounds `SY`, `DY` on the power
bases and a bound `M` on the bit lengths of `u`, `w`, `t`. -/
theorem mellinLinePoly_size_deg_le {n : ℕ} (vm : VarModel n)
    (ptFn : Fin vm.N → ℕ → Fin vm.N) {c₀ SY DY M : ℕ} (u w t : ℤ)
    (hSY : ∀ j : Fin vm.N, ((yPowBase vm j).map SLP.size).sum ≤ SY)
    (hDY : ∀ j : Fin vm.N, ((yPowBase vm j).map SLP.deg).foldr max 0 ≤ DY)
    (hb : ∀ z ∈ ([u, w, t] : List ℤ), bitLen z ≤ M) (v : Fin vm.N) :
    ∀ P ∈ mellinLinePoly vm ptFn c₀ u w t v,
      P.size ≤ mellinLineSZ SY vm.N M ∧ P.deg ≤ mellinLineDG DY vm.N := by
  intro P hP
  unfold mellinLinePoly at hP
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hP
  have hlen : (yPowBase vm (ptFn v r)).length = vm.N := by simp [yPowBase]
  have hbnd := vdmCurveAt_size_deg_le (yPowBase vm (ptFn v r)) u w t
  rw [hlen] at hbnd
  have hbu : bitLen u ≤ M := hb u (by simp)
  have hbw : bitLen w ≤ M := hb w (by simp)
  have hbt : bitLen t ≤ M := hb t (by simp)
  refine ⟨hbnd.1.trans ?_, hbnd.2.trans ?_⟩
  · simp only [mellinLineSZ]
    refine Nat.add_le_add (Nat.add_le_add (hSY (ptFn v r)) ?_) (le_refl 6)
    refine Nat.mul_le_mul_left _ ?_
    have h2 : vm.N * (bitLen u + bitLen w) ≤ vm.N * (2 * M) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · simp only [mellinLineDG]
    have := hDY (ptFn v r)
    omega

/-- Size and degree of every coefficient of the cyclic product, from bounds `S1`, `D1` on the line
polynomials. -/
theorem mellinCycPoly_size_deg_le {n : ℕ} (vm : VarModel n)
    (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ : ℕ) (reps : List (Fin vm.N)) (u w t : ℤ)
    (hc₀ : 0 < c₀) {S1 D1 : ℕ}
    (hline : ∀ v : Fin vm.N, ∀ P ∈ mellinLinePoly vm ptFn c₀ u w t v,
      P.size ≤ S1 ∧ P.deg ≤ D1) :
    (mellinCycPoly vm ptFn c₀ reps u w t).length = c₀ ∧
      ∀ P ∈ mellinCycPoly vm ptFn c₀ reps u w t,
        P.size ≤ mellinCycSZ c₀ S1 reps.length ∧ P.deg ≤ mellinCycDG c₀ D1 reps.length := by
  refine ⟨mellinCycPoly_length vm ptFn c₀ reps u w t hc₀, ?_⟩
  intro P hP
  unfold mellinCycPoly at hP
  have hb := cyclicPolyProdSLP_size_deg_le hc₀ (reps.map (mellinLinePoly vm ptFn c₀ u w t))
    (S := S1) (D := D1)
    (fun F hF => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hF
      exact fun Q hQ => (hline v Q hQ).1)
    (fun F hF => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hF
      exact fun Q hQ => (hline v Q hQ).2)
  simpa [mellinCycSZ, mellinCycDG, List.length_map] using hb P hP

/-- Size and degree of every coefficient of the cyclic product, with the line bounds instantiated. -/
theorem mellinCycPoly_size_deg_le_of_line {n : ℕ} (vm : VarModel n)
    (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ : ℕ) (reps : List (Fin vm.N)) (u w t : ℤ)
    (hc₀ : 0 < c₀) {SY DY M : ℕ}
    (hSY : ∀ j : Fin vm.N, ((yPowBase vm j).map SLP.size).sum ≤ SY)
    (hDY : ∀ j : Fin vm.N, ((yPowBase vm j).map SLP.deg).foldr max 0 ≤ DY)
    (hb : ∀ z ∈ ([u, w, t] : List ℤ), bitLen z ≤ M) :
    (mellinCycPoly vm ptFn c₀ reps u w t).length = c₀ ∧
      ∀ P ∈ mellinCycPoly vm ptFn c₀ reps u w t,
        P.size ≤ mellinCycSZ c₀ (mellinLineSZ SY vm.N M) reps.length ∧
          P.deg ≤ mellinCycDG c₀ (mellinLineDG DY vm.N) reps.length :=
  mellinCycPoly_size_deg_le vm ptFn c₀ reps u w t hc₀
    (mellinLinePoly_size_deg_le (c₀ := c₀) vm ptFn u w t hSY hDY hb)

/-- Size of `mellinFZ`. -/
theorem mellinFZ_size_le {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N)
    (c₀ g : ℕ) (hc₀ : 0 < c₀) (reps : List (Fin vm.N)) (u w t t₀ : ℤ) {S2 M : ℕ}
    (hcyc : ∀ P ∈ mellinCycPoly vm ptFn c₀ reps u w t, P.size ≤ S2) (hM : bitLen t₀ ≤ M) :
    (mellinFZ vm ptFn c₀ g reps u w t t₀).size ≤ mellinFZSize c₀ g S2 M := by
  have hsz := (p1ResSLP_size_deg_le g t₀ (mellinCycPoly vm ptFn c₀ reps u w t)).1
  rw [mellinCycPoly_length vm ptFn c₀ reps u w t hc₀] at hsz
  have hsum : ((mellinCycPoly vm ptFn c₀ reps u w t).map SLP.size).sum ≤ c₀ * S2 := by
    have hs := List.sum_le_length_nsmul ((mellinCycPoly vm ptFn c₀ reps u w t).map SLP.size) S2
      (fun s hs => by
        obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hs
        exact hcyc Q hQ)
    simpa [mellinCycPoly_length vm ptFn c₀ reps u w t hc₀, smul_eq_mul] using hs
  simp only [mellinFZ, mellinFZSize]
  omega

/-- Degree of `mellinFZ`. -/
theorem mellinFZ_deg_le {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N)
    (c₀ g : ℕ) (hc₀ : 0 < c₀) (reps : List (Fin vm.N)) (u w t t₀ : ℤ) {D2 : ℕ}
    (hcyc : ∀ P ∈ mellinCycPoly vm ptFn c₀ reps u w t, P.deg ≤ D2) :
    (mellinFZ vm ptFn c₀ g reps u w t t₀).deg ≤ mellinFZDeg c₀ g D2 := by
  have hdg := (p1ResSLP_size_deg_le g t₀ (mellinCycPoly vm ptFn c₀ reps u w t)).2
  rw [mellinCycPoly_length vm ptFn c₀ reps u w t hc₀] at hdg
  have hmax : ((mellinCycPoly vm ptFn c₀ reps u w t).map SLP.deg).foldr max 0 ≤ D2 :=
    foldr_max_le fun d hd => by
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hd
      exact hcyc Q hQ
  simp only [mellinFZ, mellinFZDeg]
  refine hdg.trans ?_
  exact Nat.mul_le_mul_left _ (by omega)

/-- Size and degree of `mellinFZ` in terms of the power bases (`SY`, `DY`) and the bit length
bound `M` of the parameters `u`, `w`, `t`, `t₀`. -/
theorem slpMeasure_mellinFZ_le {n : ℕ} (vm : VarModel n)
    (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ g : ℕ) (reps : List (Fin vm.N)) (u w t t₀ : ℤ)
    (hc₀ : 0 < c₀) {SY DY M : ℕ}
    (hSY : ∀ j : Fin vm.N, ((yPowBase vm j).map SLP.size).sum ≤ SY)
    (hDY : ∀ j : Fin vm.N, ((yPowBase vm j).map SLP.deg).foldr max 0 ≤ DY)
    (hb : ∀ z ∈ ([u, w, t, t₀] : List ℤ), bitLen z ≤ M) :
    slpMeasure (mellinFZ vm ptFn c₀ g reps u w t t₀) ≤
      mellinFZMeasure c₀ g (mellinCycSZ c₀ (mellinLineSZ SY vm.N M) reps.length)
        (mellinCycDG c₀ (mellinLineDG DY vm.N) reps.length) M := by
  have hb3 : ∀ z ∈ ([u, w, t] : List ℤ), bitLen z ≤ M := by
    intro z hz
    apply hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    tauto
  have hline := mellinLinePoly_size_deg_le (c₀ := c₀) vm ptFn u w t hSY hDY hb3
  have hcyc := mellinCycPoly_size_deg_le vm ptFn c₀ reps u w t hc₀ hline
  obtain ⟨-, hcycP⟩ := hcyc
  have h1 := mellinFZ_size_le vm ptFn c₀ g hc₀ reps u w t t₀
    (S2 := mellinCycSZ c₀ (mellinLineSZ SY vm.N M) reps.length)
    (fun P hP => (hcycP P hP).1) (hb t₀ (by simp))
  have h2 := mellinFZ_deg_le vm ptFn c₀ g hc₀ reps u w t t₀
    (D2 := mellinCycDG c₀ (mellinLineDG DY vm.N) reps.length)
    (fun P hP => (hcycP P hP).2)
  simp only [slpMeasure, mellinFZMeasure]
  exact Nat.add_le_add h1 h2

/-- Size and degree of `mellinFZ` in terms of a bound `SY0` on the sizes of the expressions
`yE j`, a bound `DY0` on their degree bounds, and the bit length bound `M` of `u`, `w`, `t`,
`t₀`. -/
theorem slpMeasure_mellinFZ_le_yE {n : ℕ} (vm : VarModel n)
    (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ g : ℕ) (reps : List (Fin vm.N)) (u w t t₀ : ℤ)
    (hc₀ : 0 < c₀) {SY0 DY0 M : ℕ}
    (hSY : ∀ j : Fin vm.N, (vm.yE j).toSLP.size ≤ SY0)
    (hDY : ∀ j : Fin vm.N, (vm.yE j).tdeg ≤ DY0)
    (hb : ∀ z ∈ ([u, w, t, t₀] : List ℤ), bitLen z ≤ M) :
    slpMeasure (mellinFZ vm ptFn c₀ g reps u w t t₀) ≤
      mellinFZMeasure c₀ g
        (mellinCycSZ c₀ (mellinLineSZ (vm.N * (vm.N * (SY0 + 1) + 3)) vm.N M) reps.length)
        (mellinCycDG c₀ (mellinLineDG (vm.N * DY0 + 1) vm.N) reps.length) M := by
  refine slpMeasure_mellinFZ_le vm ptFn c₀ g reps u w t t₀ hc₀ ?_ ?_ hb
  · intro j
    refine (yPowBase_size_deg_le vm j).1.trans ?_
    have h1 : (vm.yE j).toSLP.size + 1 ≤ SY0 + 1 := by have := hSY j; omega
    have h2 : vm.N * ((vm.yE j).toSLP.size + 1) ≤ vm.N * (SY0 + 1) :=
      Nat.mul_le_mul_left _ h1
    exact Nat.mul_le_mul_left _ (by omega)
  · intro j
    refine (yPowBase_size_deg_le vm j).2.trans ?_
    have := Nat.mul_le_mul_left vm.N (hDY j)
    omega

/-- Size and degree of the combined separator `Q + Λ·θ₁`. -/
theorem slpMeasure_routeIThetaAt_le {n : ℕ} (θ₁ Q : SLP n) (Λ : ℤ) {M : ℕ}
    (hΛ : bitLen Λ ≤ M) :
    slpMeasure (routeIThetaAt θ₁ Q Λ) ≤
      Q.size + θ₁.size + 4 * M + max Q.deg θ₁.deg + 34 := by
  have hb := vdmCurveAt_size_deg_le ([Q, θ₁] : List (SLP n)) Λ 0 0
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero] at hb
  have hb0 : bitLen (0 : ℤ) = 1 := rfl
  rw [hb0] at hb
  simp only [slpMeasure, routeIThetaAt]
  omega

end GaloisGroups.E2E.Primitive.RouteI

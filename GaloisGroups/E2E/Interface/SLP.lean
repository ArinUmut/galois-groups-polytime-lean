import Mathlib
import GaloisGroups.E2E.Interface.Data

/-!
# Straight-line programs over `ℤ` (revised size measure of the expression contracts)

An integral expression in the roots `α_0, …, α_{n-1}` is given by a straight-line program: a list of
gates, each a constant `c ∈ ℤ`, a variable `X_i`, or the sum, difference or product of two earlier
gates (referred to by their positions). The value of the program is the value of its last gate. The
size is the number of gates plus the bit sizes of the constants, so `√D_c = ∏_{x<y}(θ_y - θ_x)` and
`η_c = Σ_x Σ_j c₁^j θ_{c,x}^j` of Algorithm 3.7 have polynomial size, while their expanded
polynomials in `ℤ[X_0, …, X_{n-1}]` have exponentially many monomials.

The semantics is total: a reference to a gate that is not earlier reads `0`.

Main definitions and results:

* `SLPGate`, `SLP`, `SLP.size`, `SLP.depth` (the largest depth of a gate);
* `SLP.values`, `SLP.eval` in any commutative ring; `SLP.eval_map` (evaluation commutes with ring
  homomorphisms), `SLP.toMvPolynomial`, `SLP.aeval_toMvPolynomial`, `SLP.eval_toMvPolynomial`;
  `SLP.relabel` and `SLP.eval_relabel` (renaming the variables along `π`);
* `SLP.evalApprox p y`: computable evaluation at approximations `y_i ∈ ℚ × ℚ` (read as
  `y_i.1 + y_i.2 i`), with complex arithmetic on pairs and every non-constant gate rounded to the grid
  `2^{-p} (ℤ + ℤ i)`; `SLP.den_dvd_of_mem_approxValues` (all approximate values lie on this grid);
* `SLP.norm_evalApprox_sub_eval_le` (error propagation): if every gate value at the exact point `x`
  has norm at most `B ≥ 1` and `|y_i - x_i| ≤ δ`, then
  `|evalApprox p y - eval x| ≤ (4B)^depth (δ + 2^{-p})` provided the right side is at most `1`;
* `SLP.deg` (a bound on the degree: `1` at constants and variables, `max + 1` at sums, the sum at
  products) and `SLP.norm_values_le_deg`: if `|x_i| ≤ R` with `R ≥ 1`, every gate value has norm at
  most `(2^{size+1} R)^deg`, so `log B` may be taken polynomial in size and degree
  (`SLP.norm_evalApprox_sub_eval_le_of_deg`); the size alone bounds the values only doubly
  exponentially in the depth (`SLP.norm_values_le`: `(2^{size+1} R)^{2^depth}`; `n` squarings of
  `2` give `2^{2^n}`).

The bound plays the role of `GaloisGroups.norm_eval_sub_eval_le` (the majorant bound of
`Precision/ErrorProp.lean`) for expressions given by programs; the precision needed is
`p ≈ depth · log(4B) + log(1/ε)`, polynomial in size and degree with `B` from `norm_values_le_deg`.
-/

namespace GaloisGroups.E2E

open Polynomial

/-- A gate of a straight-line program over `ℤ` in the variables `X_0, …, X_{n-1}`; the arguments of
`add`, `sub`, `mul` are positions of earlier gates. -/
inductive SLPGate (n : ℕ) : Type
  | const (c : ℤ)
  | var (i : Fin n)
  | add (j k : ℕ)
  | sub (j k : ℕ)
  | mul (j k : ℕ)
  deriving DecidableEq, Repr

/-- A straight-line program: its gates, in order; the value is that of the last gate. -/
structure SLP (n : ℕ) : Type where
  gates : List (SLPGate n)
  deriving DecidableEq, Repr

namespace SLPGate

variable {n : ℕ}

/-- Bit size of the constant of a gate (`0` for the other gates). -/
def constBits : SLPGate n → ℕ
  | const c => bitLen c
  | _ => 0

/-- The value of a gate, given the values `vs` of the earlier gates. -/
def eval {R : Type*} [CommRing R] (x : Fin n → R) (vs : List R) : SLPGate n → R
  | const c => (c : R)
  | var i => x i
  | add j k => vs.getD j 0 + vs.getD k 0
  | sub j k => vs.getD j 0 - vs.getD k 0
  | mul j k => vs.getD j 0 * vs.getD k 0

/-- The depth of a gate, given the depths `ds` of the earlier gates. -/
def depth (ds : List ℕ) : SLPGate n → ℕ
  | const _ => 0
  | var _ => 0
  | add j k => max (ds.getD j 0) (ds.getD k 0) + 1
  | sub j k => max (ds.getD j 0) (ds.getD k 0) + 1
  | mul j k => max (ds.getD j 0) (ds.getD k 0) + 1

/-- Renaming the variables along `π`. -/
def relabel {m : ℕ} (π : Fin n → Fin m) : SLPGate n → SLPGate m
  | const c => const c
  | var i => var (π i)
  | add j k => add j k
  | sub j k => sub j k
  | mul j k => mul j k

end SLPGate

/-! ### Running a list of gates -/

/-- Run `step` along the gates, appending one entry per gate to the accumulator. -/
def slpScan {n : ℕ} {α : Type*} (step : List α → SLPGate n → α) :
    List (SLPGate n) → List α → List α
  | [], acc => acc
  | g :: gs, acc => slpScan step gs (acc ++ [step acc g])

section Scan

variable {n : ℕ} {α : Type*}

@[simp] theorem slpScan_nil (step : List α → SLPGate n → α) (acc : List α) :
    slpScan step [] acc = acc := rfl

@[simp] theorem slpScan_cons (step : List α → SLPGate n → α) (g : SLPGate n) (gs : List (SLPGate n))
    (acc : List α) : slpScan step (g :: gs) acc = slpScan step gs (acc ++ [step acc g]) := rfl

theorem length_slpScan (step : List α → SLPGate n → α) :
    ∀ (gs : List (SLPGate n)) (acc : List α), (slpScan step gs acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
    rw [slpScan_cons, length_slpScan step gs]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem prefix_slpScan (step : List α → SLPGate n → α) :
    ∀ (gs : List (SLPGate n)) (acc : List α), acc <+: slpScan step gs acc
  | [], acc => List.prefix_refl acc
  | g :: gs, acc => by
    rw [slpScan_cons]
    exact (List.prefix_append acc [step acc g]).trans (prefix_slpScan step gs _)

theorem mem_slpScan_of_mem (step : List α → SLPGate n → α) {gs : List (SLPGate n)} {acc : List α}
    {a : α} (h : a ∈ acc) : a ∈ slpScan step gs acc :=
  (prefix_slpScan step gs acc).subset h

theorem step_mem_slpScan (step : List α → SLPGate n → α) (g : SLPGate n) (gs : List (SLPGate n))
    (acc : List α) : step acc g ∈ slpScan step (g :: gs) acc := by
  rw [slpScan_cons]
  exact mem_slpScan_of_mem step (List.mem_append_right _ (List.mem_singleton_self _))

theorem slpScan_map {β : Type*} (stepα : List α → SLPGate n → α) (stepβ : List β → SLPGate n → β)
    (φ : α → β) (h : ∀ acc g, φ (stepα acc g) = stepβ (acc.map φ) g) :
    ∀ (gs : List (SLPGate n)) (acc : List α),
      (slpScan stepα gs acc).map φ = slpScan stepβ gs (acc.map φ)
  | [], acc => rfl
  | g :: gs, acc => by
    rw [slpScan_cons, slpScan_cons, slpScan_map stepα stepβ φ h gs, List.map_append,
      List.map_singleton, h]

theorem getD_snoc (l : List α) (a d : α) (i : ℕ) :
    (l ++ [a]).getD i d = if i < l.length then l.getD i d else if i = l.length then a else d := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default]
    simp only [List.length_singleton]
    omega

theorem getLastD_eq_getD (l : List α) (d : α) : l.getLastD d = l.getD (l.length - 1) d := by
  rw [List.getLastD_eq_getLast?, List.getD_eq_getElem?_getD]
  rcases l.eq_nil_or_concat with h | ⟨L, b, rfl⟩
  · subst h
    rfl
  · simp

theorem le_foldr_max {l : List ℕ} {d : ℕ} (h : d ∈ l) : d ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem getD_le_foldr_max (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.foldr max 0 := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact le_foldr_max (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

end Scan

namespace SLP

variable {n : ℕ}

/-- The size: the number of gates plus the bit sizes of the constants. -/
def size (P : SLP n) : ℕ := P.gates.length + (P.gates.map SLPGate.constBits).sum

/-- The depths of the gates. -/
def depths (P : SLP n) : List ℕ := slpScan (fun ds g => g.depth ds) P.gates []

/-- The depth: the largest depth of a gate. -/
def depth (P : SLP n) : ℕ := P.depths.foldr max 0

/-- The values of the gates at `x`. -/
def values {R : Type*} [CommRing R] (P : SLP n) (x : Fin n → R) : List R :=
  slpScan (fun vs g => g.eval x vs) P.gates []

/-- The value of `P` at `x`: the value of the last gate (`0` for the empty program). -/
def eval {R : Type*} [CommRing R] (P : SLP n) (x : Fin n → R) : R := (P.values x).getLastD 0

/-- Renaming the variables along `π`. -/
def relabel {m : ℕ} (P : SLP n) (π : Fin n → Fin m) : SLP m := ⟨P.gates.map (SLPGate.relabel π)⟩

/-! ### Evaluation in commutative rings -/

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

theorem _root_.GaloisGroups.E2E.SLPGate.eval_map (φ : R →+* S) (x : Fin n → R) (vs : List R)
    (g : SLPGate n) : φ (g.eval x vs) = g.eval (φ ∘ x) (vs.map φ) := by
  have hget : ∀ j, (vs.map φ).getD j 0 = φ (vs.getD j 0) := fun j => by
    rw [← φ.map_zero, List.getD_map]
  cases g <;> simp only [SLPGate.eval, hget, map_add, map_sub, map_mul, map_intCast,
    Function.comp_apply]

theorem values_map (φ : R →+* S) (P : SLP n) (x : Fin n → R) :
    (P.values x).map φ = P.values (φ ∘ x) :=
  slpScan_map _ _ φ (fun vs g => SLPGate.eval_map φ x vs g) P.gates []

/-- Evaluation commutes with ring homomorphisms. -/
theorem eval_map (φ : R →+* S) (P : SLP n) (x : Fin n → R) : φ (P.eval x) = P.eval (φ ∘ x) := by
  unfold eval
  rw [← values_map, List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_map]
  cases (P.values x).getLast? <;> simp

theorem _root_.GaloisGroups.E2E.SLPGate.eval_relabel {m : ℕ} (π : Fin n → Fin m) (x : Fin m → R)
    (vs : List R) (g : SLPGate n) : (g.relabel π).eval x vs = g.eval (x ∘ π) vs := by
  cases g <;> rfl

theorem values_relabel {m : ℕ} (P : SLP n) (π : Fin n → Fin m) (x : Fin m → R) :
    (P.relabel π).values x = P.values (x ∘ π) := by
  unfold values relabel
  simp only
  generalize ([] : List R) = acc
  induction P.gates generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, slpScan_cons, SLPGate.eval_relabel]
    exact ih _

/-- Renaming the variables of `P` along `π` evaluates `P` at `x ∘ π`. -/
theorem eval_relabel {m : ℕ} (P : SLP n) (π : Fin n → Fin m) (x : Fin m → R) :
    (P.relabel π).eval x = P.eval (x ∘ π) := by
  unfold eval
  rw [values_relabel]

/-- The polynomial computed by `P`. -/
noncomputable def toMvPolynomial (P : SLP n) : MvPolynomial (Fin n) ℤ := P.eval MvPolynomial.X

/-- Evaluating the polynomial of `P` is evaluating `P`. -/
theorem aeval_toMvPolynomial (P : SLP n) (x : Fin n → R) :
    MvPolynomial.aeval x P.toMvPolynomial = P.eval x := by
  have h := eval_map (MvPolynomial.aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] R).toRingHom P
    MvPolynomial.X
  have hx : ((MvPolynomial.aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] R).toRingHom ∘
      MvPolynomial.X) = x := by
    funext i
    simp
  rw [hx] at h
  exact h

/-- Over `ℤ`, `MvPolynomial.eval x` of the polynomial of `P` is `P.eval x`. -/
theorem eval_toMvPolynomial (P : SLP n) (x : Fin n → ℤ) :
    MvPolynomial.eval x P.toMvPolynomial = P.eval x := by
  rw [← aeval_toMvPolynomial P x]
  rfl

theorem toMvPolynomial_relabel {m : ℕ} (P : SLP n) (π : Fin n → Fin m) :
    (P.relabel π).toMvPolynomial = MvPolynomial.rename π P.toMvPolynomial := by
  unfold toMvPolynomial
  rw [eval_relabel]
  have h := eval_map (MvPolynomial.rename π : MvPolynomial (Fin n) ℤ →ₐ[ℤ] _).toRingHom P
    MvPolynomial.X
  have hx : ((MvPolynomial.rename π : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin m) ℤ).toRingHom
      ∘ MvPolynomial.X) = MvPolynomial.X ∘ π := by
    funext i
    simp
  rw [hx] at h
  exact h.symm

end Ring

end SLP

/-! ### Approximate evaluation in `ℚ × ℚ` -/

/-- `q` rounded to the grid `2^{-p} ℤ`. -/
def roundGrid (p : ℕ) (q : ℚ) : ℚ := (round (q * 2 ^ p) : ℚ) / 2 ^ p

/-- Both coordinates rounded to the grid `2^{-p} ℤ`. -/
def roundC (p : ℕ) (z : ℚ × ℚ) : ℚ × ℚ := (roundGrid p z.1, roundGrid p z.2)

/-- Complex addition on pairs. -/
def caddQ (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 + w.1, z.2 + w.2)

/-- Complex subtraction on pairs. -/
def csubQ (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 - w.1, z.2 - w.2)

/-- Complex multiplication on pairs. -/
def cmulQ (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- The approximate value of a gate at precision `p`, given the approximate values `ws` of the
earlier gates: constants exactly, variables and operations rounded to the grid `2^{-p}`. -/
def SLPGate.evalApprox {n : ℕ} (p : ℕ) (y : Fin n → ℚ × ℚ) (ws : List (ℚ × ℚ)) :
    SLPGate n → ℚ × ℚ
  | .const c => ((c : ℚ), 0)
  | .var i => roundC p (y i)
  | .add j k => roundC p (caddQ (ws.getD j (0, 0)) (ws.getD k (0, 0)))
  | .sub j k => roundC p (csubQ (ws.getD j (0, 0)) (ws.getD k (0, 0)))
  | .mul j k => roundC p (cmulQ (ws.getD j (0, 0)) (ws.getD k (0, 0)))

namespace SLP

variable {n : ℕ}

/-- The approximate values of the gates at precision `p`. -/
def approxValues (P : SLP n) (p : ℕ) (y : Fin n → ℚ × ℚ) : List (ℚ × ℚ) :=
  slpScan (fun ws g => g.evalApprox p y ws) P.gates []

/-- **Approximate evaluation** of `P` at `y ∈ (ℚ × ℚ)^n` with precision `p`. -/
def evalApprox (P : SLP n) (p : ℕ) (y : Fin n → ℚ × ℚ) : ℚ × ℚ :=
  (P.approxValues p y).getLastD (0, 0)

end SLP

section ApproxLemmas

theorem toC_caddQ (z w : ℚ × ℚ) : toC (caddQ z w) = toC z + toC w := by
  apply Complex.ext <;> simp [toC, caddQ]

theorem toC_csubQ (z w : ℚ × ℚ) : toC (csubQ z w) = toC z - toC w := by
  apply Complex.ext <;> simp [toC, csubQ]

theorem toC_cmulQ (z w : ℚ × ℚ) : toC (cmulQ z w) = toC z * toC w := by
  apply Complex.ext <;> simp [toC, cmulQ, Complex.mul_re, Complex.mul_im]

theorem toC_intCast (c : ℤ) : toC ((c : ℚ), 0) = (c : ℂ) := by
  apply Complex.ext <;> simp [toC]

theorem toC_zero : toC (0, 0) = 0 := by
  apply Complex.ext <;> simp [toC]

theorem abs_roundGrid_sub (p : ℕ) (q : ℚ) : |roundGrid p q - q| ≤ 1 / 2 / 2 ^ p := by
  have h2 : (0 : ℚ) < 2 ^ p := by positivity
  have h : roundGrid p q - q = ((round (q * 2 ^ p) : ℚ) - q * 2 ^ p) / 2 ^ p := by
    unfold roundGrid
    field_simp
  rw [h, abs_div, abs_of_pos h2]
  gcongr
  rw [abs_sub_comm]
  exact abs_sub_round _

theorem abs_roundGrid_sub_real (p : ℕ) (q : ℚ) :
    |((roundGrid p q : ℚ) : ℝ) - (q : ℝ)| ≤ 1 / 2 * (2 : ℝ) ^ (-(p : ℤ)) := by
  have h := abs_roundGrid_sub p q
  have h' : ((|roundGrid p q - q| : ℚ) : ℝ) ≤ ((1 / 2 / 2 ^ p : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [zpow_neg, zpow_natCast]
  calc |((roundGrid p q : ℚ) : ℝ) - (q : ℝ)| ≤ 1 / 2 / 2 ^ p := h'
    _ = 1 / 2 * (2 ^ p)⁻¹ := by ring

/-- Rounding moves a pair by at most `2^{-p}` in `ℂ`. -/
theorem norm_toC_roundC_sub (p : ℕ) (z : ℚ × ℚ) :
    ‖toC (roundC p z) - toC z‖ ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_roundGrid_sub_real p z.1
  have h2 := abs_roundGrid_sub_real p z.2
  simp only [toC, roundC, Complex.sub_re, Complex.sub_im]
  linarith

/-- Perturbation of a product. -/
theorem norm_mul_sub_mul_le {a b a' b' : ℂ} {B E : ℝ} (hB : 1 ≤ B) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B)
    (hea : ‖a' - a‖ ≤ E) (heb : ‖b' - b‖ ≤ E) (hE : E ≤ 1) : ‖a' * b' - a * b‖ ≤ 3 * B * E := by
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hea
  have ha' : ‖a'‖ ≤ 2 * B := by
    have := norm_sub_norm_le a' a
    linarith
  calc ‖a' * b' - a * b‖ = ‖a' * (b' - b) + (a' - a) * b‖ := by ring_nf
    _ ≤ ‖a'‖ * ‖b' - b‖ + ‖a' - a‖ * ‖b‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
    _ ≤ (2 * B) * E + E * B := by gcongr
    _ = 3 * B * E := by ring

end ApproxLemmas

namespace SLP

variable {n : ℕ}

/-- One gate of the error analysis. -/
theorem gate_err (x : Fin n → ℂ) (y : Fin n → ℚ × ℚ) (p : ℕ) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hxy : ∀ i, ‖toC (y i) - x i‖ ≤ δ) (vs : List ℂ) (ws : List (ℚ × ℚ)) (ds : List ℕ)
    (hinv : ∀ i, ‖toC (ws.getD i (0, 0)) - vs.getD i 0‖ ≤ (4 * B) ^ (ds.getD i 0) *
      (δ + 2 ^ (-(p : ℤ))))
    (hvB : ∀ i, ‖vs.getD i 0‖ ≤ B) (g : SLPGate n)
    (hsmall : (4 * B) ^ (g.depth ds) * (δ + 2 ^ (-(p : ℤ))) ≤ 1) :
    ‖toC (g.evalApprox p y ws) - g.eval x vs‖ ≤ (4 * B) ^ (g.depth ds) * (δ + 2 ^ (-(p : ℤ))) := by
  set r : ℝ := (2 : ℝ) ^ (-(p : ℤ)) with hr
  have hr0 : 0 < r := by positivity
  set ε := δ + r with hε
  have hε0 : 0 ≤ ε := by positivity
  have h4B : 1 ≤ 4 * B := by linarith
  -- errors of the arguments, bounded by the common `E = (4B)^m ε`
  have harg : ∀ j m, ds.getD j 0 ≤ m →
      ‖toC (ws.getD j (0, 0)) - vs.getD j 0‖ ≤ (4 * B) ^ m * ε := fun j m hj =>
    (hinv j).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h4B hj) hε0)
  have hbin : ∀ j k, ∀ (op : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ) (opC : ℂ → ℂ → ℂ),
      (∀ z w, toC (op z w) = opC (toC z) (toC w)) →
      (∀ (a b a' b' : ℂ) (E : ℝ), ‖a‖ ≤ B → ‖b‖ ≤ B → ‖a' - a‖ ≤ E → ‖b' - b‖ ≤ E → E ≤ 1 →
        ‖opC a' b' - opC a b‖ ≤ 3 * B * E) →
      (4 * B) ^ (max (ds.getD j 0) (ds.getD k 0) + 1) * ε ≤ 1 →
      ‖toC (roundC p (op (ws.getD j (0, 0)) (ws.getD k (0, 0)))) -
          opC (vs.getD j 0) (vs.getD k 0)‖ ≤
        (4 * B) ^ (max (ds.getD j 0) (ds.getD k 0) + 1) * ε := by
    intro j k op opC hop hopC hs
    set m := max (ds.getD j 0) (ds.getD k 0)
    set E := (4 * B) ^ m * ε
    have hE1 : (1 : ℝ) ≤ (4 * B) ^ m := one_le_pow₀ h4B
    have hEle : E ≤ 1 := by
      have : E ≤ (4 * B) ^ (m + 1) * ε := by
        rw [pow_succ]
        have : (4 * B) ^ m * ε ≤ (4 * B) ^ m * (4 * B) * ε := by
          have h0 : 0 ≤ (4 * B) ^ m * ε := by positivity
          nlinarith
        linarith
      linarith
    have hrE : r ≤ E := by
      have : ε ≤ E := le_mul_of_one_le_left hε0 hE1
      linarith
    have hround := norm_toC_roundC_sub p (op (ws.getD j (0, 0)) (ws.getD k (0, 0)))
    rw [hop] at hround
    have hmain := hopC _ _ _ _ E (hvB j) (hvB k) (harg j m (le_max_left _ _))
      (harg k m (le_max_right _ _)) hEle
    have hsum : ‖toC (roundC p (op (ws.getD j (0, 0)) (ws.getD k (0, 0)))) -
        opC (vs.getD j 0) (vs.getD k 0)‖ ≤ r + 3 * B * E := by
      calc _ = ‖(toC (roundC p (op (ws.getD j (0, 0)) (ws.getD k (0, 0)))) -
              opC (toC (ws.getD j (0, 0))) (toC (ws.getD k (0, 0)))) +
            (opC (toC (ws.getD j (0, 0))) (toC (ws.getD k (0, 0))) -
              opC (vs.getD j 0) (vs.getD k 0))‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ r + 3 * B * E := add_le_add hround hmain
    have hgoal : r + 3 * B * E ≤ (4 * B) ^ (m + 1) * ε := by
      have : (4 * B) ^ (m + 1) * ε = 4 * B * E := by rw [pow_succ]; ring
      rw [this]
      have hBE : r ≤ B * E := hrE.trans (le_mul_of_one_le_left (hε0.trans
        (le_mul_of_one_le_left hε0 hE1)) hB)
      linarith
    exact hsum.trans hgoal
  have hadd : ∀ (a b a' b' : ℂ) (E : ℝ), ‖a‖ ≤ B → ‖b‖ ≤ B → ‖a' - a‖ ≤ E → ‖b' - b‖ ≤ E →
      E ≤ 1 → ‖(a' + b') - (a + b)‖ ≤ 3 * B * E := by
    intro a b a' b' E _ _ hea heb _
    have hE0 : 0 ≤ E := (norm_nonneg _).trans hea
    calc ‖(a' + b') - (a + b)‖ = ‖(a' - a) + (b' - b)‖ := by ring_nf
      _ ≤ ‖a' - a‖ + ‖b' - b‖ := norm_add_le _ _
      _ ≤ 3 * B * E := by nlinarith
  have hsub : ∀ (a b a' b' : ℂ) (E : ℝ), ‖a‖ ≤ B → ‖b‖ ≤ B → ‖a' - a‖ ≤ E → ‖b' - b‖ ≤ E →
      E ≤ 1 → ‖(a' - b') - (a - b)‖ ≤ 3 * B * E := by
    intro a b a' b' E _ _ hea heb _
    have hE0 : 0 ≤ E := (norm_nonneg _).trans hea
    calc ‖(a' - b') - (a - b)‖ = ‖(a' - a) - (b' - b)‖ := by ring_nf
      _ ≤ ‖a' - a‖ + ‖b' - b‖ := norm_sub_le _ _
      _ ≤ 3 * B * E := by nlinarith
  have hmul : ∀ (a b a' b' : ℂ) (E : ℝ), ‖a‖ ≤ B → ‖b‖ ≤ B → ‖a' - a‖ ≤ E → ‖b' - b‖ ≤ E →
      E ≤ 1 → ‖a' * b' - a * b‖ ≤ 3 * B * E :=
    fun a b a' b' E ha hb hea heb hE => norm_mul_sub_mul_le hB ha hb hea heb hE
  cases g with
  | const c =>
    simp only [SLPGate.evalApprox, SLPGate.eval, SLPGate.depth, toC_intCast, sub_self, norm_zero,
      pow_zero, one_mul]
    exact hε0
  | var i =>
    simp only [SLPGate.evalApprox, SLPGate.eval, SLPGate.depth, pow_zero, one_mul]
    calc ‖toC (roundC p (y i)) - x i‖ = ‖(toC (roundC p (y i)) - toC (y i)) + (toC (y i) - x i)‖ := by
          ring_nf
      _ ≤ ‖toC (roundC p (y i)) - toC (y i)‖ + ‖toC (y i) - x i‖ := norm_add_le _ _
      _ ≤ r + δ := add_le_add (norm_toC_roundC_sub p (y i)) (hxy i)
      _ = ε := by rw [hε]; ring
  | add j k => exact hbin j k caddQ (· + ·) toC_caddQ hadd hsmall
  | sub j k => exact hbin j k csubQ (· - ·) toC_csubQ hsub hsmall
  | mul j k => exact hbin j k cmulQ (· * ·) toC_cmulQ hmul hsmall

/-- The error invariant along the gates. -/
theorem scan_err (x : Fin n → ℂ) (y : Fin n → ℚ × ℚ) (p : ℕ) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hxy : ∀ i, ‖toC (y i) - x i‖ ≤ δ) {D : ℕ}
    (hsmall : (4 * B) ^ D * (δ + 2 ^ (-(p : ℤ))) ≤ 1) :
    ∀ (gs : List (SLPGate n)) (vs : List ℂ) (ws : List (ℚ × ℚ)) (ds : List ℕ),
      ws.length = vs.length → ds.length = vs.length →
      (∀ i, ‖toC (ws.getD i (0, 0)) - vs.getD i 0‖ ≤ (4 * B) ^ (ds.getD i 0) *
        (δ + 2 ^ (-(p : ℤ)))) →
      (∀ v ∈ slpScan (fun vs g => g.eval x vs) gs vs, ‖v‖ ≤ B) →
      (∀ d ∈ slpScan (fun ds g => g.depth ds) gs ds, d ≤ D) →
      ∀ i, ‖toC ((slpScan (fun ws g => g.evalApprox p y ws) gs ws).getD i (0, 0)) -
          (slpScan (fun vs g => g.eval x vs) gs vs).getD i 0‖ ≤
        (4 * B) ^ ((slpScan (fun ds g => g.depth ds) gs ds).getD i 0) * (δ + 2 ^ (-(p : ℤ)))
  | [], vs, ws, ds, _, _, hinv, _, _ => hinv
  | g :: gs, vs, ws, ds, hw, hd, hinv, hvB, hdD => by
    have hε0 : 0 ≤ δ + (2 : ℝ) ^ (-(p : ℤ)) := by positivity
    have h4B : 1 ≤ 4 * B := by linarith
    simp only [slpScan_cons] at hvB hdD ⊢
    refine scan_err x y p hB hδ hxy hsmall gs _ _ _ (by simp [hw]) (by simp [hd]) ?_ hvB hdD
    have hvB' : ∀ i, ‖vs.getD i 0‖ ≤ B := fun i => by
      by_cases hi : i < vs.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact hvB _ (mem_slpScan_of_mem _ (List.mem_append_left _ (List.getElem_mem hi)))
      · rw [List.getD_eq_default _ _ (by omega)]
        simpa using hB.trans' zero_le_one
    have hgd : g.depth ds ≤ D :=
      hdD _ (mem_slpScan_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have hsm : (4 * B) ^ (g.depth ds) * (δ + 2 ^ (-(p : ℤ))) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h4B hgd) hε0).trans hsmall
    intro i
    rw [getD_snoc, getD_snoc, getD_snoc, hw, hd]
    split_ifs with h1 h2
    · exact hinv i
    · exact gate_err x y p hB hδ hxy vs ws ds hinv hvB' g hsm
    · simp only [toC_zero, sub_self, norm_zero]
      positivity

/-- **Error propagation for straight-line programs.** If every gate value of `P` at `x` has norm at
most `B ≥ 1`, `|y_i - x_i| ≤ δ`, and `(4B)^depth (δ + 2^{-p}) ≤ 1`, then the approximate value at
precision `p` is within `(4B)^depth (δ + 2^{-p})` of the value. -/
theorem norm_evalApprox_sub_eval_le (P : SLP n) (x : Fin n → ℂ) (y : Fin n → ℚ × ℚ) (p : ℕ)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hxy : ∀ i, ‖toC (y i) - x i‖ ≤ δ)
    (hval : ∀ v ∈ P.values x, ‖v‖ ≤ B)
    (hsmall : (4 * B) ^ P.depth * (δ + 2 ^ (-(p : ℤ))) ≤ 1) :
    ‖toC (P.evalApprox p y) - P.eval x‖ ≤ (4 * B) ^ P.depth * (δ + 2 ^ (-(p : ℤ))) := by
  have hε0 : 0 ≤ δ + (2 : ℝ) ^ (-(p : ℤ)) := by positivity
  have h4B : 1 ≤ 4 * B := by linarith
  have key := scan_err x y p hB hδ hxy hsmall P.gates [] [] [] rfl rfl
    (fun i => by simp only [List.getD_nil, toC_zero, sub_self, norm_zero]; positivity) hval (fun d hd => le_foldr_max hd)
  have hlen1 := length_slpScan (fun ws g => g.evalApprox p y ws) P.gates []
  have hlen2 := length_slpScan (fun vs g => g.eval x vs) P.gates []
  unfold evalApprox eval approxValues values
  rw [getLastD_eq_getD, getLastD_eq_getD, hlen1, hlen2]
  refine (key _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h4B ?_) hε0)
  exact getD_le_foldr_max _ _

/-! ### A magnitude bound from size and depth -/

theorem abs_le_two_pow_bitLen (c : ℤ) : ‖(c : ℂ)‖ ≤ 2 ^ bitLen c := by
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h' : (c.natAbs : ℝ) ≤ 2 ^ Nat.size c.natAbs := by
    exact_mod_cast (Nat.lt_size_self c.natAbs).le
  exact h'.trans (pow_le_pow_right₀ (by norm_num) (by unfold bitLen; omega))

theorem scan_mag (x : Fin n → ℂ) {C : ℝ} (hC : 2 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C) :
    ∀ (gs : List (SLPGate n)) (vs : List ℂ) (ds : List ℕ), ds.length = vs.length →
      (∀ c, SLPGate.const c ∈ gs → ‖(c : ℂ)‖ ≤ C) →
      (∀ i, ‖vs.getD i 0‖ ≤ C ^ (2 ^ ds.getD i 0)) →
      ∀ i, ‖(slpScan (fun vs g => g.eval x vs) gs vs).getD i 0‖ ≤
        C ^ (2 ^ (slpScan (fun ds g => g.depth ds) gs ds).getD i 0)
  | [], vs, ds, _, _, hinv => hinv
  | g :: gs, vs, ds, hd, hc, hinv => by
    simp only [slpScan_cons]
    refine scan_mag x hC hx gs _ _ (by simp [hd]) (fun c h => hc c (List.mem_cons_of_mem _ h)) ?_
    have hC1 : (1 : ℝ) ≤ C := by linarith
    have harg : ∀ j m, ds.getD j 0 ≤ m → ‖vs.getD j 0‖ ≤ C ^ (2 ^ m) := fun j m hj =>
      (hinv j).trans (pow_le_pow_right₀ hC1 (Nat.pow_le_pow_right (by norm_num) hj))
    have hgate : ‖g.eval x vs‖ ≤ C ^ (2 ^ g.depth ds) := by
      cases g with
      | const c =>
        simp only [SLPGate.eval, SLPGate.depth, pow_zero, pow_one]
        exact hc c List.mem_cons_self
      | var i =>
        simp only [SLPGate.eval, SLPGate.depth, pow_zero, pow_one]
        exact hx i
      | add j k =>
        simp only [SLPGate.eval, SLPGate.depth]
        set m := max (ds.getD j 0) (ds.getD k 0)
        have ha := harg j m (le_max_left _ _)
        have hb := harg k m (le_max_right _ _)
        have h2 : (2 : ℝ) ≤ C ^ (2 ^ m) :=
          hC.trans (le_self_pow₀ hC1 (pow_ne_zero m (by norm_num : (2 : ℕ) ≠ 0)))
        rw [pow_succ, pow_mul, sq]
        calc ‖vs.getD j 0 + vs.getD k 0‖ ≤ ‖vs.getD j 0‖ + ‖vs.getD k 0‖ := norm_add_le _ _
          _ ≤ C ^ (2 ^ m) + C ^ (2 ^ m) := add_le_add ha hb
          _ ≤ C ^ (2 ^ m) * C ^ (2 ^ m) := by nlinarith
      | sub j k =>
        simp only [SLPGate.eval, SLPGate.depth]
        set m := max (ds.getD j 0) (ds.getD k 0)
        have ha := harg j m (le_max_left _ _)
        have hb := harg k m (le_max_right _ _)
        have h2 : (2 : ℝ) ≤ C ^ (2 ^ m) :=
          hC.trans (le_self_pow₀ hC1 (pow_ne_zero m (by norm_num : (2 : ℕ) ≠ 0)))
        rw [pow_succ, pow_mul, sq]
        calc ‖vs.getD j 0 - vs.getD k 0‖ ≤ ‖vs.getD j 0‖ + ‖vs.getD k 0‖ := norm_sub_le _ _
          _ ≤ C ^ (2 ^ m) + C ^ (2 ^ m) := add_le_add ha hb
          _ ≤ C ^ (2 ^ m) * C ^ (2 ^ m) := by nlinarith
      | mul j k =>
        simp only [SLPGate.eval, SLPGate.depth]
        set m := max (ds.getD j 0) (ds.getD k 0)
        have ha := harg j m (le_max_left _ _)
        have hb := harg k m (le_max_right _ _)
        rw [pow_succ, pow_mul, sq, norm_mul]
        exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
    intro i
    rw [getD_snoc, getD_snoc, hd]
    split_ifs with h1 h2
    · exact hinv i
    · exact hgate
    · simp only [norm_zero]
      positivity

/-- **Magnitude bound.** If `|x_i| ≤ R` with `R ≥ 1`, every gate value of `P` at `x` has norm at most
`(2^{size+1} R)^{2^depth}`. -/
theorem norm_values_le (P : SLP n) (x : Fin n → ℂ) {R : ℝ} (hR : 1 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) :
    ∀ v ∈ P.values x, ‖v‖ ≤ (2 ^ (P.size + 1) * R) ^ (2 ^ P.depth) := by
  set C : ℝ := 2 ^ (P.size + 1) * R
  have h2 : (2 : ℝ) ≤ 2 ^ (P.size + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (P.size + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : 2 ≤ C := by nlinarith
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hxC : ∀ i, ‖x i‖ ≤ C := fun i => (hx i).trans (by nlinarith)
  have hcC : ∀ c, SLPGate.const c ∈ P.gates → ‖(c : ℂ)‖ ≤ C := by
    intro c hc
    have hb : bitLen c ≤ P.size := by
      have : bitLen c ≤ (P.gates.map SLPGate.constBits).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨_, hc, rfl⟩)
      unfold size
      omega
    calc ‖(c : ℂ)‖ ≤ 2 ^ bitLen c := abs_le_two_pow_bitLen c
      _ ≤ 2 ^ (P.size + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ C := le_mul_of_one_le_right (by positivity) hR
  have key := scan_mag x hC hxC P.gates [] [] rfl hcC (fun i => by simp; positivity)
  intro v hv
  simp only [values] at hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have := key i
  rw [List.getD_eq_getElem _ _ hi] at this
  refine this.trans (pow_le_pow_right₀ hC1 (Nat.pow_le_pow_right (by norm_num) ?_))
  exact getD_le_foldr_max _ _

/-- Error propagation with the magnitude bound of `norm_values_le`. -/
theorem norm_evalApprox_sub_eval_le_of_size (P : SLP n) (x : Fin n → ℂ) (y : Fin n → ℚ × ℚ)
    (p : ℕ) {R δ : ℝ} (hR : 1 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hδ : 0 ≤ δ)
    (hxy : ∀ i, ‖toC (y i) - x i‖ ≤ δ)
    (hsmall : (4 * (2 ^ (P.size + 1) * R) ^ (2 ^ P.depth)) ^ P.depth * (δ + 2 ^ (-(p : ℤ))) ≤ 1) :
    ‖toC (P.evalApprox p y) - P.eval x‖ ≤
      (4 * (2 ^ (P.size + 1) * R) ^ (2 ^ P.depth)) ^ P.depth * (δ + 2 ^ (-(p : ℤ))) := by
  have hB : (1 : ℝ) ≤ (2 ^ (P.size + 1) * R) ^ (2 ^ P.depth) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR)
  exact norm_evalApprox_sub_eval_le P x y p hB hδ hxy (norm_values_le P x hR hx) hsmall

/-! ### A magnitude bound from size and formal degree -/

end SLP

/-- The degree bound of a gate, given those of the earlier gates: `1` for constants and variables,
`max + 1` for sums and differences, the sum for products. It bounds the total degree of the
polynomial computed (and is at least `1`), and `|value| ≤ C^deg` for `C ≥ 2` bounding the inputs and
the constants. -/
def SLPGate.deg {n : ℕ} (es : List ℕ) : SLPGate n → ℕ
  | .const _ => 1
  | .var _ => 1
  | .add j k => max (es.getD j 0) (es.getD k 0) + 1
  | .sub j k => max (es.getD j 0) (es.getD k 0) + 1
  | .mul j k => es.getD j 0 + es.getD k 0

namespace SLP

variable {n : ℕ}

/-- The degree bounds of the gates. -/
def degs (P : SLP n) : List ℕ := slpScan (fun es g => g.deg es) P.gates []

/-- The degree bound of `P`: the largest degree bound of a gate. -/
def deg (P : SLP n) : ℕ := P.degs.foldr max 0

theorem scan_mag_deg (x : Fin n → ℂ) {C : ℝ} (hC : 2 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C) :
    ∀ (gs : List (SLPGate n)) (vs : List ℂ) (es : List ℕ), es.length = vs.length →
      (∀ c, SLPGate.const c ∈ gs → ‖(c : ℂ)‖ ≤ C) →
      (∀ i, ‖vs.getD i 0‖ ≤ C ^ es.getD i 0) →
      ∀ i, ‖(slpScan (fun vs g => g.eval x vs) gs vs).getD i 0‖ ≤
        C ^ (slpScan (fun es g => g.deg es) gs es).getD i 0
  | [], vs, es, _, _, hinv => hinv
  | g :: gs, vs, es, hd, hc, hinv => by
    simp only [slpScan_cons]
    refine scan_mag_deg x hC hx gs _ _ (by simp [hd])
      (fun c h => hc c (List.mem_cons_of_mem _ h)) ?_
    have hC1 : (1 : ℝ) ≤ C := by linarith
    have harg : ∀ j m, es.getD j 0 ≤ m → ‖vs.getD j 0‖ ≤ C ^ m := fun j m hj =>
      (hinv j).trans (pow_le_pow_right₀ hC1 hj)
    have hgate : ‖g.eval x vs‖ ≤ C ^ g.deg es := by
      cases g with
      | const c =>
        simp only [SLPGate.eval, SLPGate.deg, pow_one]
        exact hc c List.mem_cons_self
      | var i =>
        simp only [SLPGate.eval, SLPGate.deg, pow_one]
        exact hx i
      | add j k =>
        simp only [SLPGate.eval, SLPGate.deg]
        set m := max (es.getD j 0) (es.getD k 0)
        have ha := harg j m (le_max_left _ _)
        have hb := harg k m (le_max_right _ _)
        have h0 : (0 : ℝ) ≤ C ^ m := by positivity
        rw [pow_succ]
        calc ‖vs.getD j 0 + vs.getD k 0‖ ≤ ‖vs.getD j 0‖ + ‖vs.getD k 0‖ := norm_add_le _ _
          _ ≤ C ^ m + C ^ m := add_le_add ha hb
          _ ≤ C ^ m * C := by nlinarith
      | sub j k =>
        simp only [SLPGate.eval, SLPGate.deg]
        set m := max (es.getD j 0) (es.getD k 0)
        have ha := harg j m (le_max_left _ _)
        have hb := harg k m (le_max_right _ _)
        have h0 : (0 : ℝ) ≤ C ^ m := by positivity
        rw [pow_succ]
        calc ‖vs.getD j 0 - vs.getD k 0‖ ≤ ‖vs.getD j 0‖ + ‖vs.getD k 0‖ := norm_sub_le _ _
          _ ≤ C ^ m + C ^ m := add_le_add ha hb
          _ ≤ C ^ m * C := by nlinarith
      | mul j k =>
        simp only [SLPGate.eval, SLPGate.deg]
        rw [pow_add, norm_mul]
        exact mul_le_mul (hinv j) (hinv k) (norm_nonneg _) (by positivity)
    intro i
    rw [getD_snoc, getD_snoc, hd]
    split_ifs with h1 h2
    · exact hinv i
    · exact hgate
    · simp only [norm_zero]
      positivity

/-- **Magnitude bound by the degree.** If `|x_i| ≤ R` with `R ≥ 1`, every gate value of `P` at `x`
has norm at most `(2^{size+1} R)^deg`. -/
theorem norm_values_le_deg (P : SLP n) (x : Fin n → ℂ) {R : ℝ} (hR : 1 ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ R) : ∀ v ∈ P.values x, ‖v‖ ≤ (2 ^ (P.size + 1) * R) ^ P.deg := by
  set C : ℝ := 2 ^ (P.size + 1) * R
  have h2 : (2 : ℝ) ≤ 2 ^ (P.size + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (P.size + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : 2 ≤ C := by nlinarith
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hxC : ∀ i, ‖x i‖ ≤ C := fun i => (hx i).trans (by nlinarith)
  have hcC : ∀ c, SLPGate.const c ∈ P.gates → ‖(c : ℂ)‖ ≤ C := by
    intro c hc
    have hb : bitLen c ≤ P.size := by
      have : bitLen c ≤ (P.gates.map SLPGate.constBits).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨_, hc, rfl⟩)
      unfold size
      omega
    calc ‖(c : ℂ)‖ ≤ 2 ^ bitLen c := abs_le_two_pow_bitLen c
      _ ≤ 2 ^ (P.size + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ C := le_mul_of_one_le_right (by positivity) hR
  have key := scan_mag_deg x hC hxC P.gates [] [] rfl hcC (fun i => by simp)
  intro v hv
  simp only [values] at hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have := key i
  rw [List.getD_eq_getElem _ _ hi] at this
  exact this.trans (pow_le_pow_right₀ hC1 (getD_le_foldr_max _ _))

/-- Error propagation with the magnitude bound of `norm_values_le_deg`: the precision needed is
`depth · log(4 (2^{size+1} R)^deg)`, polynomial in size and degree. -/
theorem norm_evalApprox_sub_eval_le_of_deg (P : SLP n) (x : Fin n → ℂ) (y : Fin n → ℚ × ℚ)
    (p : ℕ) {R δ : ℝ} (hR : 1 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hδ : 0 ≤ δ)
    (hxy : ∀ i, ‖toC (y i) - x i‖ ≤ δ)
    (hsmall : (4 * (2 ^ (P.size + 1) * R) ^ P.deg) ^ P.depth * (δ + 2 ^ (-(p : ℤ))) ≤ 1) :
    ‖toC (P.evalApprox p y) - P.eval x‖ ≤
      (4 * (2 ^ (P.size + 1) * R) ^ P.deg) ^ P.depth * (δ + 2 ^ (-(p : ℤ))) := by
  have hB : (1 : ℝ) ≤ (2 ^ (P.size + 1) * R) ^ P.deg :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR)
  exact norm_evalApprox_sub_eval_le P x y p hB hδ hxy (norm_values_le_deg P x hR hx) hsmall

/-! ### The approximate values lie on the grid -/

theorem den_roundGrid_dvd (p : ℕ) (q : ℚ) : (roundGrid p q).den ∣ 2 ^ p := by
  have h : roundGrid p q = Rat.divInt (round (q * 2 ^ p)) ((2 ^ p : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    unfold roundGrid
    push_cast
    rfl
  have hd := Rat.den_dvd (round (q * 2 ^ p)) ((2 ^ p : ℕ) : ℤ)
  rw [← h] at hd
  exact_mod_cast hd

theorem den_dvd_of_mem_approxValues (P : SLP n) (p : ℕ) (y : Fin n → ℚ × ℚ) :
    ∀ w ∈ P.approxValues p y, w.1.den ∣ 2 ^ p ∧ w.2.den ∣ 2 ^ p := by
  have key : ∀ (gs : List (SLPGate n)) (ws : List (ℚ × ℚ)),
      (∀ w ∈ ws, w.1.den ∣ 2 ^ p ∧ w.2.den ∣ 2 ^ p) →
      ∀ w ∈ slpScan (fun ws g => g.evalApprox p y ws) gs ws, w.1.den ∣ 2 ^ p ∧ w.2.den ∣ 2 ^ p := by
    intro gs
    induction gs with
    | nil => exact fun ws h => h
    | cons g gs ih =>
      intro ws hws
      rw [slpScan_cons]
      refine ih _ fun w hw => ?_
      rcases List.mem_append.1 hw with hw | hw
      · exact hws w hw
      · rw [List.mem_singleton.1 hw]
        cases g <;> simp [SLPGate.evalApprox, roundC, den_roundGrid_dvd]
  exact key P.gates [] (by simp)

end SLP

end GaloisGroups.E2E

import Mathlib
import GaloisGroups.E2E.Interface.Data

/-!
# Computable polynomial arithmetic over `ℤ` on coefficient lists

Design (as in WP-1b's `PolyProd`, `Horner`): a polynomial is a list `l` of integers, constant term
first, with semantics `toPoly l = Σ l_k X^k`; the operations are ordinary computable functions on
lists, each with a correctness lemma against Mathlib's `Polynomial ℤ`. Programs (`GProg`) built
from these operations list them as uncharged local steps.

* `padd`, `pneg`, `psub`, `pscale`, `pmul`, `ppow`, `peval`, `pcomp`: operations;
* `toPoly_padd`, …, `peval_eq`: correctness;
* `maxBits`, `Bnd`: size invariants (`|coeff| < 2^m`) and their propagation.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

/-- The polynomial `Σ l_k X^k` with coefficient list `l`. -/
noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * toPoly l

@[simp] theorem toPoly_nil : toPoly [] = 0 := rfl
@[simp] theorem toPoly_cons (a : ℤ) (l : List ℤ) : toPoly (a :: l) = C a + X * toPoly l := rfl

/-- Coefficientwise sum, with padding. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

theorem toPoly_padd : ∀ p q : List ℤ, toPoly (padd p q) = toPoly p + toPoly q
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by
    simp only [padd, toPoly_cons, toPoly_padd p q, C_add]
    ring

/-- Coefficientwise negation. -/
def pneg (p : List ℤ) : List ℤ := p.map (fun a => -a)

theorem toPoly_pneg : ∀ p : List ℤ, toPoly (pneg p) = -toPoly p
  | [] => by simp [pneg]
  | a :: p => by
    have := toPoly_pneg p
    simp only [pneg, List.map_cons, toPoly_cons, C_neg] at this ⊢
    rw [this]
    ring

/-- Difference. -/
def psub (p q : List ℤ) : List ℤ := padd p (pneg q)

theorem toPoly_psub (p q : List ℤ) : toPoly (psub p q) = toPoly p - toPoly q := by
  rw [psub, toPoly_padd, toPoly_pneg]; ring

/-- Scalar multiple. -/
def pscale (c : ℤ) (p : List ℤ) : List ℤ := p.map (fun a => c * a)

theorem toPoly_pscale (c : ℤ) : ∀ p : List ℤ, toPoly (pscale c p) = C c * toPoly p
  | [] => by simp [pscale]
  | a :: p => by
    have := toPoly_pscale c p
    simp only [pscale, List.map_cons, toPoly_cons, C_mul] at this ⊢
    rw [this]
    ring

/-- Product. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

theorem toPoly_pmul : ∀ p q : List ℤ, toPoly (pmul p q) = toPoly p * toPoly q
  | [], q => by simp [pmul]
  | a :: p, q => by
    simp only [pmul, toPoly_padd, toPoly_pscale, toPoly_cons, toPoly_pmul p q, map_zero, zero_add]
    ring

/-- Power. -/
def ppow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => pmul p (ppow p n)

theorem toPoly_ppow (p : List ℤ) : ∀ n : ℕ, toPoly (ppow p n) = toPoly p ^ n
  | 0 => by simp [ppow]
  | n + 1 => by rw [ppow, toPoly_pmul, toPoly_ppow p n, pow_succ']

/-- Horner evaluation at an integer. -/
def peval (p : List ℤ) (x : ℤ) : ℤ := p.foldr (fun a acc => a + x * acc) 0

theorem peval_eq (p : List ℤ) (x : ℤ) : peval p x = (toPoly p).eval x := by
  induction p with
  | nil => simp [peval]
  | cons a p ih => simp only [peval, List.foldr_cons, toPoly_cons, eval_add, eval_C, eval_mul,
      eval_X] at ih ⊢; rw [ih]

end GaloisGroups.E2E.NumberTheoryProg

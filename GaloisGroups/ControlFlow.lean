import Mathlib

/-!
# Control flow of Theorems A and A4

The Galois group is an abstract element `G` of a type `Grp` of candidate outputs, with its order.
External theorems and subroutines enter only as hypotheses:
* `MarotiTrichotomy`: Maróti 2002 (CFSG), a primitive group is a giant, of Cameron type, of degree
  `≤ 24` (Mathieu cases), or has order `< n ^ (1 + ⌊log₂ n⌋)`;
* `LandauSpec`: Landau's bounded splitting-field algorithm returns `G` iff `|G| ≤ b`;
* the giant test (6-transitivity) and the Cameron branch of Theorem A are correct (hypotheses
  `hgt`, `hgo`, `hco` of `algA_correct`);
* `TwoTransClassification`, `RecognitionSpec`: the CFSG list of 2-transitive groups and the
  geometry-recovery branch of Theorem A4.

Proved: both algorithms output exactly `G` (`algA_correct`, `algA4_correct`), with a single
Landau call of bound `b = n ^ (1 + ⌊log₂ n⌋) ≤ 2 ^ ((⌊log₂ n⌋ + 1) ^ 2)`, i.e. `n ^ {O(log n)}`
(`quasipoly_bound`), resp. `b = n ^ 4`.
-/

namespace GaloisGroups

variable {Grp : Type*}

/-- An instance: degree `n`, the true group `G`, and the order function. -/
structure GalInstance (Grp : Type*) where
  n : ℕ
  G : Grp
  order : Grp → ℕ

/-- Maróti's trichotomy for the instance (hypothesis). -/
def MarotiTrichotomy (I : GalInstance Grp) (IsGiant IsCameron : Prop) : Prop :=
  IsGiant ∨ IsCameron ∨ I.n ≤ 24 ∨ I.order I.G < I.n ^ (1 + Nat.log 2 I.n)

/-- Specification of Landau's algorithm with bound `b`. -/
def LandauSpec (I : GalInstance Grp) (landau : ℕ → Option Grp) : Prop :=
  ∀ b, (I.order I.G ≤ b → landau b = some I.G) ∧ (b < I.order I.G → landau b = none)

/-- The bound used by Theorem A. -/
def boundA (n : ℕ) : ℕ := if n ≤ 24 then Nat.factorial n else n ^ (1 + Nat.log 2 n)

/-- Theorem A's control flow. -/
def algA (I : GalInstance Grp) (landau : ℕ → Option Grp) (giantTest : Bool)
    (giantOut cameronOut : Grp) : Grp :=
  match landau (boundA I.n) with
  | some H => H
  | none => if giantTest then giantOut else cameronOut

theorem landau_some_eq {I : GalInstance Grp} {landau : ℕ → Option Grp} (hL : LandauSpec I landau)
    {b : ℕ} {H : Grp} (h : landau b = some H) : H = I.G := by
  by_cases hb : I.order I.G ≤ b
  · rw [(hL b).1 hb] at h; exact (Option.some.inj h).symm
  · rw [(hL b).2 (by omega)] at h; exact absurd h (by simp)

/-- **Theorem A, control flow**: the output is the Galois group. -/
theorem algA_correct (I : GalInstance Grp) (IsGiant IsCameron : Prop)
    (hMar : MarotiTrichotomy I IsGiant IsCameron)
    (hfact : I.order I.G ≤ Nat.factorial I.n)
    (landau : ℕ → Option Grp) (hL : LandauSpec I landau)
    (giantTest : Bool) (hgt : giantTest = true ↔ IsGiant)
    (giantOut : Grp) (hgo : IsGiant → giantOut = I.G)
    (cameronOut : Grp) (hco : IsCameron → cameronOut = I.G) :
    algA I landau giantTest giantOut cameronOut = I.G := by
  unfold algA
  cases h : landau (boundA I.n) with
  | some H => exact landau_some_eq hL h
  | none =>
    have hbig : boundA I.n < I.order I.G := by
      by_contra hle
      rw [(hL _).1 (by omega)] at h
      exact absurd h (by simp)
    by_cases hg : giantTest = true
    · simp only [hg, if_true]; exact hgo (hgt.1 hg)
    · simp only [Bool.not_eq_true] at hg
      simp only [hg]
      apply hco
      rcases hMar with hG | hC | h24 | hsmall
      · exact absurd (hgt.2 hG) (by simp [hg])
      · exact hC
      · unfold boundA at hbig; rw [if_pos h24] at hbig; omega
      · by_cases h24 : I.n ≤ 24
        · unfold boundA at hbig; rw [if_pos h24] at hbig; omega
        · unfold boundA at hbig; rw [if_neg h24] at hbig; omega

/-- **Quasi-polynomial bound**: `n ^ (1 + ⌊log₂ n⌋) ≤ 2 ^ ((⌊log₂ n⌋ + 1) ^ 2)`. -/
theorem quasipoly_bound (n : ℕ) : n ^ (1 + Nat.log 2 n) ≤ 2 ^ ((Nat.log 2 n + 1) ^ 2) := by
  have h1 : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  calc n ^ (1 + Nat.log 2 n) ≤ (2 ^ (Nat.log 2 n + 1)) ^ (1 + Nat.log 2 n) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((Nat.log 2 n + 1) ^ 2) := by rw [← pow_mul]; ring_nf

/-- The bound parameter of Theorem A is `n ^ {O(log n)}` for `n > 24`. -/
theorem boundA_quasipoly (n : ℕ) (hn : 24 < n) : boundA n ≤ 2 ^ ((Nat.log 2 n + 1) ^ 2) := by
  unfold boundA
  rw [if_neg (by omega)]
  exact quasipoly_bound n

/-- CFSG list of 2-transitive groups, for the instance (hypothesis): order `≤ n ^ 4` (Landau
handles it) or one of the four unbounded families (P), (L), (Y), (Q), or a giant. -/
def TwoTransClassification (I : GalInstance Grp) (InFamily : Prop) : Prop :=
  I.order I.G ≤ I.n ^ 4 ∨ InFamily

/-- Specification of the recognition branch (geometry recovery, coordinatisation, Theorem K):
complete on the families and sound (verified output). -/
def RecognitionSpec (I : GalInstance Grp) (InFamily : Prop) (recognize : Option Grp) : Prop :=
  (InFamily → recognize = some I.G) ∧ ∀ H, recognize = some H → H = I.G

/-- A4's control flow (with a default value for the unreachable branch). -/
def algA4 (I : GalInstance Grp) (landau : ℕ → Option Grp) (recognize : Option Grp)
    (default : Grp) : Grp :=
  match landau (I.n ^ 4) with
  | some H => H
  | none =>
    match recognize with
    | some H => H
    | none => default

/-- **Theorem A4, control flow**: the output is the Galois group. -/
theorem algA4_correct (I : GalInstance Grp) (InFamily : Prop)
    (hClass : TwoTransClassification I InFamily)
    (landau : ℕ → Option Grp) (hL : LandauSpec I landau)
    (recognize : Option Grp) (hR : RecognitionSpec I InFamily recognize) (default : Grp) :
    algA4 I landau recognize default = I.G := by
  unfold algA4
  cases h : landau (I.n ^ 4) with
  | some H => exact landau_some_eq hL h
  | none =>
    have hbig : I.n ^ 4 < I.order I.G := by
      by_contra hle
      rw [(hL _).1 (by omega)] at h
      exact absurd h (by simp)
    cases hr : recognize with
    | some H => exact hR.2 H hr
    | none =>
      rcases hClass with hsmall | hfam
      · omega
      · rw [hR.1 hfam] at hr; exact absurd hr (by simp)

end GaloisGroups

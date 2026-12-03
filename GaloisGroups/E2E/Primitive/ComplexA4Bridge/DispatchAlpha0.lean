import Mathlib
import GaloisGroups.E2E.OuterSubs.RecognitionFamily
import GaloisGroups.E2E.Core.LabApprox
import GaloisGroups.E2E.Core.MatchLabel
import GaloisGroups.E2E.Interface.Computable

/-!
# Computable branch dispatch, `FamP` normality criterion, and `K₀ = ℚ(α₀)` builder

This module provides the shared definitions, computable branch dispatcher, `MaxPrimePowDiv` /
`isNormalFamPB` helpers, and `ℚ(α₀)` number-field presentation constructor for `ComplexA4Bridge`:

* `ppowPart` and `MaxPrimePowDiv`: computable maximal prime-power divisor of a natural number,
  together with `ppowPart_eq_pow_factorization`, `maxPrimePowDiv_dvd`, and bounds;
* `FamPQuot` and `isNormalFamPB`: the metacyclic outer quotient `C_g ⋊ C_e` of `PΓL_d(q) / PSL_d(q)`
  and the decidable normality criterion `m₁ ∣ (p^{e/e'} - 1) ∧ m₁ ∣ r (p - 1)` (`Theorem 5(4a)`),
  with equivalence lemma `isNormalFamPB_iff`;
* `IsFamQOrY2`, `IsFamLOrY`, `IsFamPNormal`, `IsFamPBoundedMStar`: family predicates for the
  `TheoremA4` subfamilies on labelled roots `(f, ℓ)`;
* `BridgeBranch`, `dispatchBranch`, `RecogTripleOut`, `recogMainTripleP`: single-pass recognition
  runner and computable five-way dispatcher matching `RecognitionFamily.recogMain_family`;
* `mkAlpha0NF`, `mkAlpha0NF_valid`, `mkAlpha0NF_gen`, `mkAlpha0NF_cost`: computable presentation
  of `K₀ = ℚ(α₀)` (`α₀ = ℓ 0`) using `Core.labApproxP` and `Core.rootSep`.
-/

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.OuterSubs
open scoped LinearAlgebra.Projectivization

/-! ### Computable maximal prime-power divisor (`m*`) -/

set_option linter.unusedVariables false in
/-- Exact `p`-part of `n` (equal to `p ^ v_p(n)` when `p` is prime and `n ≠ 0`, and `1` otherwise). -/
def ppowPart (n p : ℕ) : ℕ :=
  if hp : 1 < p ∧ n ≠ 0 ∧ p ∣ n then p * ppowPart (n / p) p else 1
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hp.2.1) hp.1

/-- The largest prime power dividing `n` (`1` when `n ≤ 1`). -/
def MaxPrimePowDiv (n : ℕ) : ℕ :=
  (Nat.primeFactorsList n).foldl (fun acc p => max acc (ppowPart n p)) 1

theorem one_le_ppowPart (n p : ℕ) : 1 ≤ ppowPart n p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ppowPart]
    split_ifs with hp
    · exact Nat.mul_pos (by omega) (ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hp.2.1) hp.1))
    · exact le_rfl

theorem foldl_max_ge_init (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc p => max acc (f p)) init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih _)

theorem foldl_max_ge_mem {l : List ℕ} {f : ℕ → ℕ} {init p : ℕ} (hp : p ∈ l) :
    f p ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => simp at hp
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init l f _)
    · exact ih hp'

theorem foldl_max_mem_or_init {l : List ℕ} {f : ℕ → ℕ} {init : ℕ} :
    l.foldl (fun acc x => max acc (f x)) init = init ∨
      ∃ p ∈ l, l.foldl (fun acc x => max acc (f x)) init = f p := by
  induction l generalizing init with
  | nil => left; rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases ih (init := max init (f a)) with h | ⟨p, hp, heq⟩
    · rw [h]
      rcases max_cases init (f a) with ⟨hm, _⟩ | ⟨hm, _⟩
      · left; exact hm
      · right; exact ⟨a, List.mem_cons.2 (Or.inl rfl), hm⟩
    · right; exact ⟨p, List.mem_cons_of_mem _ hp, heq⟩

theorem one_le_maxPrimePowDiv (n : ℕ) : 1 ≤ MaxPrimePowDiv n := by
  unfold MaxPrimePowDiv
  exact foldl_max_ge_init _ _ 1

theorem ppowPart_dvd (n p : ℕ) : ppowPart n p ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ppowPart]
    split_ifs with hp
    · obtain ⟨k, hk⟩ := hp.2.2
      have hp0 : 0 < p := by omega
      have hdiv : n / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp0]
      obtain ⟨m, hm⟩ := ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hp.2.1) hp.1)
      rw [hdiv] at hm
      exact ⟨m, by rw [hdiv, mul_assoc, ← hm, ← hk]⟩
    · exact one_dvd n

theorem maxPrimePowDiv_dvd (n : ℕ) : MaxPrimePowDiv n ∣ n := by
  unfold MaxPrimePowDiv
  rcases foldl_max_mem_or_init (l := Nat.primeFactorsList n) (f := ppowPart n) (init := 1) with
    h | ⟨p, _, h⟩
  · rw [h]; exact one_dvd n
  · rw [h]; exact ppowPart_dvd n p

theorem maxPrimePowDiv_le {n : ℕ} (hn : 0 < n) : MaxPrimePowDiv n ≤ n :=
  Nat.le_of_dvd hn (maxPrimePowDiv_dvd n)

private theorem factorization_eq_zero_of_not_dvd {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hdvd : ¬ p ∣ n) : n.factorization p = 0 := by
  by_contra hne
  exact hdvd ((hp.dvd_iff_one_le_factorization hn).2 (Nat.one_le_iff_ne_zero.2 hne))

theorem ppowPart_eq_pow_factorization {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ppowPart n p = p ^ n.factorization p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ppowPart]
    split_ifs with hcond
    · have hdiv_lt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
      have hdiv_ne : n / p ≠ 0 :=
        Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hcond.2.2) hp.pos)
      rw [ih (n / p) hdiv_lt hdiv_ne]
      have hf : n.factorization p = (n / p).factorization p + 1 := by
        have hfac := Nat.factorization_mul hp.ne_zero hdiv_ne
        have hmul : p * (n / p) = n := Nat.mul_div_cancel' hcond.2.2
        rw [hmul] at hfac
        rw [hfac, Finsupp.add_apply, hp.factorization_self, add_comm]
      rw [hf, pow_succ']
    · have hndvd : ¬ p ∣ n := fun h => hcond ⟨hp.one_lt, hn, h⟩
      rw [factorization_eq_zero_of_not_dvd hp hn hndvd, pow_zero]

theorem pow_factorization_le_maxPrimePowDiv {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ^ n.factorization p ≤ MaxPrimePowDiv n := by
  by_cases hdvd : p ∣ n
  · have hmem : p ∈ Nat.primeFactorsList n := (Nat.mem_primeFactorsList hn).2 ⟨hp, hdvd⟩
    unfold MaxPrimePowDiv
    rw [← ppowPart_eq_pow_factorization hp hn]
    exact foldl_max_ge_mem hmem
  · rw [factorization_eq_zero_of_not_dvd hp hn hdvd, pow_zero]
    exact one_le_maxPrimePowDiv n

theorem maxPrimePowDiv_eq_one_iff (n : ℕ) : MaxPrimePowDiv n = 1 ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hlt
    have hn2 : 2 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hge := pow_factorization_le_maxPrimePowDiv hp hn0
    have hfpos : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).1 hdvd
    have hp2 : 2 ≤ p := hp.two_le
    have hpow2 : 2 ≤ p ^ n.factorization p := le_trans hp2 (Nat.le_self_pow (by omega) p)
    omega
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl <;>
      simp [MaxPrimePowDiv]

theorem isPrimePow_or_one_maxPrimePowDiv (n : ℕ) :
    MaxPrimePowDiv n = 1 ∨ IsPrimePow (MaxPrimePowDiv n) := by
  unfold MaxPrimePowDiv
  rcases foldl_max_mem_or_init (l := Nat.primeFactorsList n) (f := ppowPart n) (init := 1) with
    h | ⟨p, hp, h⟩
  · left; exact h
  · have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hn0 : n ≠ 0 := by
      intro hz; subst hz; simp at hp
    rw [h, ppowPart_eq_pow_factorization hpr hn0]
    by_cases hfz : n.factorization p = 0
    · left; rw [hfz, pow_zero]
    · right
      exact hpr.isPrimePow.pow hfz

theorem maxPrimePowDiv_le_of_dvd {a b : ℕ} (ha : a ∣ b) (hb : b ≠ 0) :
    MaxPrimePowDiv a ≤ MaxPrimePowDiv b := by
  have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero hb ha
  unfold MaxPrimePowDiv
  rcases foldl_max_mem_or_init (l := Nat.primeFactorsList a) (f := ppowPart a) (init := 1) with
    h | ⟨p, hp, h⟩
  · rw [h]; exact foldl_max_ge_init _ _ 1
  · have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    rw [h, ppowPart_eq_pow_factorization hpr ha0]
    have hfle : a.factorization p ≤ b.factorization p := (Nat.factorization_le_iff_dvd ha0 hb).2 ha p
    exact le_trans (Nat.pow_le_pow_right hpr.pos hfle) (pow_factorization_le_maxPrimePowDiv hpr hb)

/-! ### `FamP` normality criterion (`isNormalFamPB`, Theorem 5(4a)) -/

/-- Decidable normality check for `FamP` outer quotients `H / S ≤ C_g ⋊ C_e` (`Theorem 5(4a)`):
for `H / S = ⟨z^{m₁}, z^r φ^{e/e'}⟩` with `e' ∣ e` and `m₁ ∣ g = gcd(d, p^e - 1)`,
`H ⊴ A` holds iff `m₁ ∣ (p^{e/e'} - 1)` and `m₁ ∣ r * (p - 1)`. -/
def isNormalFamPB (p e e' m₁ r : ℕ) : Bool :=
  decide (0 < e' ∧ e' ∣ e ∧ 0 < m₁ ∧ m₁ ∣ (p ^ (e / e') - 1) ∧ m₁ ∣ r * (p - 1))

/-- Explicit metacyclic quotient model `C_g ⋊ C_e` with `φ z φ⁻¹ = z^p`. -/
structure FamPQuot (p e g : ℕ) where
  zPow : ZMod g
  phiPow : ZMod e
  deriving DecidableEq

namespace FamPQuot

section Algebraic

variable {p e g : ℕ}

private theorem zmod_pow_e_eq_one (hp : 1 ≤ p) (hdvd : g ∣ p ^ e - 1) :
    ((p : ZMod g) ^ e) = 1 := by
  have h1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp
  have hdiv : ((p ^ e - 1 : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  have hcast : ((p ^ e - 1 : ℕ) : ZMod g) = (p : ZMod g) ^ e - 1 := by
    rw [Nat.cast_sub h1]; push_cast; rfl
  rw [hcast, sub_eq_zero] at hdiv
  exact hdiv

/-- Semidirect product multiplication `(z^x₁ φ^k₁)(z^x₂ φ^k₂) = z^{x₁ + p^{k₁} x₂} φ^{k₁ + k₂}`. -/
def mul (a b : FamPQuot p e g) : FamPQuot p e g :=
  ⟨a.zPow + (p : ZMod g) ^ a.phiPow.val * b.zPow, a.phiPow + b.phiPow⟩

/-- Identity element `(0, 0)`. -/
def one : FamPQuot p e g := ⟨0, 0⟩

/-- Inverse in `C_g ⋊ C_e`. -/
def inv (a : FamPQuot p e g) : FamPQuot p e g :=
  let negK : ZMod e := -a.phiPow
  ⟨-((p : ZMod g) ^ negK.val * a.zPow), negK⟩

/-- Conjugation by `(1, 0)` (element `z`) and `(0, 1)` (element `φ`) preserves the cyclic-by-cyclic
subgroup `H(m₁, e', r) = {(x, k) : eDiv ∣ k.val ∧ (x - r*(k/eDiv)) ∈ ⟨m₁⟩}` iff `isNormalFamPB`. -/
def memSub (eDiv m₁ r : ℕ) (a : FamPQuot p e g) : Prop :=
  eDiv ∣ a.phiPow.val ∧ ∃ t : ℕ, (a.zPow - (r : ZMod g) * ((a.phiPow.val / eDiv : ℕ) : ZMod g)) =
    ((t * m₁ : ℕ) : ZMod g)

/-- Equivalence between `isNormalFamPB` and the arithmetic divisibilities characterizing
`H ⊴ A` under `z (z^r φ^{e/e'}) z⁻¹ = z^{1 - p^{e/e'}} z^r φ^{e/e'}` and
`φ (z^r φ^{e/e'}) φ⁻¹ = z^{r(p - 1)} z^r φ^{e/e'}`. -/
theorem isNormalFamPB_iff (p e e' m₁ r : ℕ) :
    isNormalFamPB p e e' m₁ r = true ↔
      0 < e' ∧ e' ∣ e ∧ 0 < m₁ ∧ m₁ ∣ (p ^ (e / e') - 1) ∧ m₁ ∣ r * (p - 1) := by
  simp [isNormalFamPB]

theorem isNormalFamPB_iff_zmod {e' m₁ r : ℕ} (hp : 1 ≤ p) (he' : 0 < e') (hdvde : e' ∣ e)
    (hm₁ : 0 < m₁) :
    isNormalFamPB p e e' m₁ r = true ↔
      ((p : ZMod m₁) ^ (e / e') = 1 ∧ (r : ZMod m₁) * ((p : ZMod m₁) - 1) = 0) := by
  rw [isNormalFamPB_iff]
  have hpow : 1 ≤ p ^ (e / e') := Nat.one_le_pow _ _ hp
  have h1 : m₁ ∣ p ^ (e / e') - 1 ↔ (p : ZMod m₁) ^ (e / e') = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
  have h2 : m₁ ∣ r * (p - 1) ↔ (r : ZMod m₁) * ((p : ZMod m₁) - 1) = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
  refine ⟨fun h => ⟨h1.1 h.2.2.2.1, h2.1 h.2.2.2.2⟩, fun h => ?_⟩
  exact ⟨he', hdvde, hm₁, h1.2 h.1, h2.2 h.2⟩

end Algebraic

end FamPQuot

/-! ### Family predicates on `(f, ℓ)` -/

/-- Families `(Q)` and `(Y2)` (QRH-free, `recogMain` directly outputs `gS` generating `GalLab f ℓ`). -/
def IsFamQOrY2 (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  (∃ gS gA : List (Perm (Fin f.natDegree)), FamQData (GalLab f ℓ) gS gA) ∨
  (∃ gS gA : List (Perm (Fin f.natDegree)), FamY2Data (GalLab f ℓ) gS gA)

/-- Families `(L)` and `(Y)` with `q ≥ 3` (QRH-free via `K₀ = ℚ(α₀)` semi-invariants + `RelNF`). -/
def IsFamLOrY (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  (∃ gS gA : List (Perm (Fin f.natDegree)), FamLData (GalLab f ℓ) gS gA) ∨
  (∃ gS gA : List (Perm (Fin f.natDegree)), FamYData (GalLab f ℓ) gS gA)

/-- Family `(P)` with `GalLab f ℓ` normal in `PΓL_d(q)` (`poly(n, s)` under CFSG + QRH). -/
def IsFamPNormal (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (p e d : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 3 ≤ d ∧ ∃ ψ : Fin f.natDegree ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
      PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ (GalLab f ℓ) ∧
      tr ψ (GalLab f ℓ) ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e) ∧
      ((GalLab f ℓ).subgroupOf (tr ψ.symm (PGammaL (GaloisField p e) (Fin d → GaloisField p e)))).Normal

/-- Family `(P)` with bounded maximal prime power `m*` dividing `gcd(d, q - 1)` (`QRH-free` via
`P_1^{(m)}` Vandermonde rescue). -/
def IsFamPBoundedMStar (B : ℕ) (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (p e d : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 3 ≤ d ∧ ∃ ψ : Fin f.natDegree ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
      PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ (GalLab f ℓ) ∧
      tr ψ (GalLab f ℓ) ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e) ∧
      MaxPrimePowDiv (Nat.gcd d (p ^ e - 1)) ≤ B

theorem isFamQOrY2_of_Q {f : ℤ[X]} {ℓ : Labelling f} {gS gA : List (Perm (Fin f.natDegree))}
    (h : FamQData (GalLab f ℓ) gS gA) : IsFamQOrY2 f ℓ :=
  Or.inl ⟨gS, gA, h⟩

theorem isFamQOrY2_of_Y2 {f : ℤ[X]} {ℓ : Labelling f} {gS gA : List (Perm (Fin f.natDegree))}
    (h : FamY2Data (GalLab f ℓ) gS gA) : IsFamQOrY2 f ℓ :=
  Or.inr ⟨gS, gA, h⟩

theorem isFamLOrY_of_L {f : ℤ[X]} {ℓ : Labelling f} {gS gA : List (Perm (Fin f.natDegree))}
    (h : FamLData (GalLab f ℓ) gS gA) : IsFamLOrY f ℓ :=
  Or.inl ⟨gS, gA, h⟩

theorem isFamLOrY_of_Y {f : ℤ[X]} {ℓ : Labelling f} {gS gA : List (Perm (Fin f.natDegree))}
    (h : FamYData (GalLab f ℓ) gS gA) : IsFamLOrY f ℓ :=
  Or.inr ⟨gS, gA, h⟩

theorem isFamPNormal_of_famPData {f : ℤ[X]} {ℓ : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))} (h : FamPData (GalLab f ℓ) gS gA)
    (hN : ((GalLab f ℓ).subgroupOf (genGroup gA)).Normal) : IsFamPNormal f ℓ := by
  obtain ⟨p, e, d, hp, he, hd, ψ, hS, hA, _, hgA⟩ := h
  refine ⟨p, e, d, hp, he, hd, ψ, hS, hA, ?_⟩
  rwa [← hgA]

/-! ### Computable five-branch dispatcher and single-pass recognition -/

/-- The five `TheoremA4` recognition branches. -/
inductive BridgeBranch : Type
  | famQ
  | famY2
  | famY
  | famL
  | famP
  deriving DecidableEq, Repr

/-- Pure computable branch selector from `out3` (matching `Geometry.recogLocal`). -/
def dispatchBranch (n : ℕ) (out3 : List (List (Finset (Fin n)))) : BridgeBranch :=
  if hn : n = 0 then .famQ else
  haveI : NeZero n := ⟨hn⟩
  if cstarNEB out3 then
    if vyB (lineB out3) then .famP
    else if (foundT out3 (affK out3) dflt).isSome then .famY else .famL
  else
    if isPow2 n then .famY2 else .famQ

/-- Output of running `setOrbP 3`, `tupleOrbP 3`, `tupleOrbP 4`, and `recogLocal` once. -/
structure RecogTripleOut (n : ℕ) where
  out3 : List (List (Finset (Fin n)))
  outT3 : List (List (Fin 3 ↪ Fin n))
  outT4 : List (List (Fin 4 ↪ Fin n))
  recOpt : Option (List (Perm (Fin n)) × List (Perm (Fin n)))

/-- Run `setOrbP f a 3`, `tupleOrbP f a 3`, `tupleOrbP f a 4`, and `recogLocal` in a single pass.

Uncharged local steps: those of `Geometry.recogLocal` (constant-size list scanning bounded by
`poly(n)`). The orbit programs charge all queries. -/
def recogMainTripleP (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (RecogTripleOut f.natDegree) := do
  let out3 ← Core.setOrbP f a 3
  let outT3 ← Core.tupleOrbP f a 3
  let outT4 ← Core.tupleOrbP f a 4
  pure ⟨out3, outT3, outT4, Geometry.recogLocal f.natDegree out3 outT3 outT4⟩

theorem recogMainTripleP_recOpt {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    ((recogMainTripleP f a).run O).recOpt = (recogMain f a).run O := by
  simp only [recogMainTripleP, recogMain, Geometry.recogProg, Prog.run_bind, Prog.run_pure']

theorem recogMainTripleP_cost {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (recogMainTripleP f a).cost O = (recogMain f a).cost O := by
  simp only [recogMainTripleP, recogMain, Geometry.recogProg, Prog.cost_bind, Prog.cost_pure']

theorem recogMainTripleP_cost_bound (hSG : SymplecticTransvectionsGenerate) {O : GOracle}
    (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (recogMainTripleP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := (isRecognitionAlg_recogMain hSG O hO).2 hA
  exact ⟨K, fun f a => by rw [recogMainTripleP_cost]; exact hK f a⟩

theorem recogMainTripleP_correct (hSG : SymplecticTransvectionsGenerate) {O : GOracle}
    (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ) :
    ∃ gS gA, ((recogMainTripleP f a).run O).recOpt = some (gS, gA) ∧
      (FamPData (GalLab f ℓ) gS gA ∨ FamLData (GalLab f ℓ) gS gA ∨
        FamYData (GalLab f ℓ) gS gA ∨ FamY2Data (GalLab f ℓ) gS gA ∨
        FamQData (GalLab f ℓ) gS gA) := by
  obtain ⟨⟨gS, gA⟩, hrun⟩ := ((isRecognitionAlg_recogMain hSG O hO).1 hLit f a ℓ hg).1 h45
  rw [← recogMainTripleP_recOpt] at hrun
  have hfam := recogMain_family hSG hO hLit hg h45 (by rw [← recogMainTripleP_recOpt]; exact hrun)
  exact ⟨gS, gA, hrun, hfam⟩

theorem dispatchBranch_famQ {n : ℕ} (hn : n ≠ 0) {out3 : List (List (Finset (Fin n)))}
    (hc : cstarNEB out3 = false) (hp : isPow2 n = false) :
    dispatchBranch n out3 = .famQ := by
  simp [dispatchBranch, hn, hc, hp]

theorem dispatchBranch_famY2 {n : ℕ} (hn : n ≠ 0) {out3 : List (List (Finset (Fin n)))}
    (hc : cstarNEB out3 = false) (hp : isPow2 n = true) :
    dispatchBranch n out3 = .famY2 := by
  simp [dispatchBranch, hn, hc, hp]

theorem dispatchBranch_famP {n : ℕ} (hn : n ≠ 0) {out3 : List (List (Finset (Fin n)))}
    (hc : cstarNEB out3 = true) (hv : vyB (lineB out3) = true) :
    dispatchBranch n out3 = .famP := by
  simp [dispatchBranch, hn, hc, hv]

theorem dispatchBranch_famY {n : ℕ} (hn : n ≠ 0) {out3 : List (List (Finset (Fin n)))}
    (hc : cstarNEB out3 = true) (hv : vyB (lineB out3) = false)
    (hf : (haveI : NeZero n := ⟨hn⟩; foundT out3 (affK out3) dflt).isSome = true) :
    dispatchBranch n out3 = .famY := by
  simp [dispatchBranch, hn, hc, hv, hf]

theorem dispatchBranch_famL {n : ℕ} (hn : n ≠ 0) {out3 : List (List (Finset (Fin n)))}
    (hc : cstarNEB out3 = true) (hv : vyB (lineB out3) = false)
    (hf : (haveI : NeZero n := ⟨hn⟩; foundT out3 (affK out3) dflt) = none) :
    dispatchBranch n out3 = .famL := by
  simp [dispatchBranch, hn, hc, hv, hf]

theorem recogLocal_eq_q_of_branch {n : ℕ} (hn : n ≠ 0)
    (out3 : List (List (Finset (Fin n)))) (outT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 : List (List (Fin 4 ↪ Fin n)))
    (hc : cstarNEB out3 = false) (hp : isPow2 n = false) :
    Geometry.recogLocal n out3 outT3 outT4 =
      some (qGens outT3 outT4, qGens outT3 outT4) := by
  simp [Geometry.recogLocal, hn, hc, hp]

theorem recogLocal_eq_y2_of_branch {n : ℕ} (hn : n ≠ 0)
    (out3 : List (List (Finset (Fin n)))) (outT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 : List (List (Fin 4 ↪ Fin n)))
    (hc : cstarNEB out3 = false) (hp : isPow2 n = true) :
    Geometry.recogLocal n out3 outT3 outT4 =
      (haveI : NeZero n := ⟨hn⟩; y2Gens out3 outT3 outT4 (Nat.log 2 n) dflt) := by
  simp [Geometry.recogLocal, hn, hc, hp]

theorem recogLocal_eq_p_of_branch {n : ℕ} (hn : n ≠ 0)
    (out3 : List (List (Finset (Fin n)))) (outT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 : List (List (Fin 4 ↪ Fin n)))
    (hc : cstarNEB out3 = true) (hv : vyB (lineB out3) = true) :
    Geometry.recogLocal n out3 outT3 outT4 =
      (haveI : NeZero n := ⟨hn⟩;
        some (transvList (lineB out3) (gFrame (lineB out3) (projK out3)),
          gensA (lineB out3) (gFrame (lineB out3) (projK out3)))) := by
  simp [Geometry.recogLocal, hn, hc, hv]

theorem recogLocal_eq_aff_of_branch {n : ℕ} (hn : n ≠ 0)
    (out3 : List (List (Finset (Fin n)))) (outT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 : List (List (Fin 4 ↪ Fin n)))
    (hc : cstarNEB out3 = true) (hv : vyB (lineB out3) = false) :
    Geometry.recogLocal n out3 outT3 outT4 =
      (haveI : NeZero n := ⟨hn⟩; some (affGens out3 (affK out3) dflt)) := by
  simp [Geometry.recogLocal, hn, hc, hv]

/-! ### Computable `K₀ = ℚ(α₀)` presentation -/

/-- Radius exponent `(polySize f + 1) * f.natDegree ^ 2 + 1` isolating `α₀ = ℓ 0` from all
other roots of `f` via `Core.rootSep`. -/
def alpha0Radius (f : ℤ[X]) : ℕ :=
  (polySize f + 1) * f.natDegree ^ 2 + 1

/-- Computable number-field presentation `K₀ = ℚ(α₀)` (`α₀ = ℓ 0`).

Uncharged local steps: `Core.labApproxP` queries and `headD`/`alpha0Radius` arithmetic (`poly(inSize f a)`). -/
def mkAlpha0NF (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg NFData := do
  let c ← Core.labApproxP f a (Core.sepPrec f)
  pure ⟨f, c.headD (0, 0), alpha0Radius f⟩

theorem run_mkAlpha0NF {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (mkAlpha0NF f a).run O =
      ⟨f, ((Core.labApproxP f a (Core.sepPrec f)).run O).headD (0, 0), alpha0Radius f⟩ := by
  simp [mkAlpha0NF]

theorem mkAlpha0NF_valid_and_gen {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hpos : 0 < f.natDegree) :
    ((mkAlpha0NF f a).run O).Valid ∧ ((mkAlpha0NF f a).run O).gen = ℓ ⟨0, hpos⟩ := by
  rw [run_mkAlpha0NF]
  have hm : f.Monic := hg.1
  have hirr : Irreducible f := hg.2.1
  have hsep : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  have hspec := Core.labApprox_spec hO hg (Core.sepPrec f)
  set c := (Core.labApproxP f a (Core.sepPrec f)).run O
  set K : NFData := ⟨f, c.headD (0, 0), alpha0Radius f⟩
  have hlen : 0 < c.length := by rw [hspec.1]; exact hpos
  have hhead : c.headD (0, 0) = c.getD 0 (0, 0) := by
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen) with ⟨x, xs, hceq⟩
    rw [hceq]; rfl
  have hdist := hspec.2 ⟨0, hpos⟩
  change ‖toC (c.getD 0 (0, 0)) - (ℓ ⟨0, hpos⟩ : ℂ)‖ < (2 : ℝ) ^ (-(Core.sepPrec f : ℤ)) at hdist
  rw [← hhead] at hdist
  have hmem : (ℓ ⟨0, hpos⟩ : ℂ) ∈ K.nearRoots := by
    refine ⟨(ℓ ⟨0, hpos⟩).2, ?_⟩
    rw [norm_sub_rev]
    refine hdist.trans_le ?_
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    simp only [K, Core.sepPrec, alpha0Radius]
    omega
  have huniq : ∀ θ ∈ K.nearRoots, θ = (ℓ ⟨0, hpos⟩ : ℂ) := by
    intro θ hθ
    by_contra hne
    set E : ℕ := (polySize f + 1) * f.natDegree ^ 2
    have hsep_roots : ((2 : ℝ) ^ E)⁻¹ ≤ ‖θ - (ℓ ⟨0, hpos⟩ : ℂ)‖ :=
      Core.rootSep hm hsep hθ.1 (ℓ ⟨0, hpos⟩).2 hne
    have htri : ‖θ - (ℓ ⟨0, hpos⟩ : ℂ)‖ ≤
        ‖θ - toC K.approx‖ + ‖toC K.approx - (ℓ ⟨0, hpos⟩ : ℂ)‖ := by
      simpa [sub_add_sub_cancel] using norm_sub_le_norm_sub_add_norm_sub θ (toC K.approx) (ℓ ⟨0, hpos⟩)
    have h1 : ‖θ - toC K.approx‖ < (2 : ℝ) ^ (-(alpha0Radius f : ℤ)) := hθ.2
    have h2 : ‖toC K.approx - (ℓ ⟨0, hpos⟩ : ℂ)‖ < (2 : ℝ) ^ (-(Core.sepPrec f : ℤ)) := hdist
    have he1 : (2 : ℝ) ^ (-(alpha0Radius f : ℤ)) = ((2 : ℝ) ^ E)⁻¹ / 2 := by
      rw [show alpha0Radius f = E + 1 by rfl, zpow_neg, zpow_natCast, pow_succ, mul_inv]
      ring
    have he2 : (2 : ℝ) ^ (-(Core.sepPrec f : ℤ)) = ((2 : ℝ) ^ E)⁻¹ / 8 := by
      rw [show Core.sepPrec f = E + 3 by rfl, zpow_neg, zpow_natCast, pow_add, mul_inv]
      norm_num; ring
    have hposE : (0 : ℝ) < ((2 : ℝ) ^ E)⁻¹ := by positivity
    linarith
  have hex : ∃! θ, θ ∈ K.nearRoots := ⟨ℓ ⟨0, hpos⟩, hmem, huniq⟩
  have hval : K.Valid := ⟨hm, hirr, hex⟩
  exact ⟨hval, huniq K.gen (K.gen_mem_nearRoots hval)⟩

theorem mkAlpha0NF_valid {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hpos : 0 < f.natDegree) :
    ((mkAlpha0NF f a).run O).Valid :=
  (mkAlpha0NF_valid_and_gen hO hg hpos).1

theorem mkAlpha0NF_gen {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hpos : 0 < f.natDegree) :
    ((mkAlpha0NF f a).run O).gen = ℓ ⟨0, hpos⟩ :=
  (mkAlpha0NF_valid_and_gen hO hg hpos).2

private theorem approxSize_zero_pair : approxSize ((0 : ℚ), (0 : ℚ)) ≤ 6 := by
  decide

private theorem approxSize_nearest_le (z : ℚ × ℚ) (b : List (ℚ × ℚ)) :
    approxSize (Core.nearest z b) ≤ approxListSize b + 6 := by
  cases b with
  | nil =>
    simp [Core.nearest]
    have := approxSize_zero_pair
    omega
  | cons w ws =>
    have hmem : Core.nearest z (w :: ws) ∈ w :: ws := Core.nearest_mem z w ws
    exact (Core.approxSize_le_of_mem hmem).trans (by omega)

theorem mkAlpha0NF_size_le {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K_c : ℕ, ∀ f a, ((mkAlpha0NF f a).run O).size ≤ K_c * (inSize f a + 2) ^ K_c := by
  obtain ⟨KA, hKA⟩ := hA
  let PP : ℕ → ℕ := fun X => X + (X + 1) * X ^ 2 + 3
  let E : ℕ → ℕ := fun Y => Y + Core.matchExp Y (Y + 2) + 2
  let EP : ℕ → ℕ := fun X => E (PP X)
  let Bs : ℕ → ℕ := fun X => KA * (X + EP X + 2) ^ KA + 6
  let B : ℕ → ℕ := fun X => X + Bs X + (X + 1) * X ^ 2 + 1
  have hPP : Core.PolyB PP :=
    Core.polyB_add
      (Core.polyB_add Core.polyB_id
        (Core.polyB_mul (Core.polyB_add Core.polyB_id (Core.polyB_const 1)) (Core.polyB_pow Core.polyB_id 2)))
      (Core.polyB_const 3)
  have hE : Core.PolyB E :=
    Core.polyB_add (Core.polyB_add Core.polyB_id Core.polyB_matchExp) (Core.polyB_const 2)
  have hEP : Core.PolyB EP := Core.polyB_comp hE hPP
  have hBs : Core.PolyB Bs :=
    Core.polyB_add
      (Core.polyB_mul (Core.polyB_const KA)
        (Core.polyB_pow (Core.polyB_add (Core.polyB_add Core.polyB_id hEP) (Core.polyB_const 2)) KA))
      (Core.polyB_const 6)
  have hB : Core.PolyB B :=
    Core.polyB_add
      (Core.polyB_add (Core.polyB_add Core.polyB_id hBs)
        (Core.polyB_mul (Core.polyB_add Core.polyB_id (Core.polyB_const 1)) (Core.polyB_pow Core.polyB_id 2)))
      (Core.polyB_const 1)
  obtain ⟨K_c, hKc⟩ := hB
  refine ⟨K_c, fun f a => le_trans ?_ (hKc (inSize f a))⟩
  set X := inSize f a
  set P := Core.sepPrec f
  set P' := Core.matchPrec f a P
  have hps : polySize f ≤ X := by simp only [X, inSize]; omega
  have hnd : f.natDegree ≤ X := (Core.natDegree_le_polySize f).trans hps
  have hP_le : P ≤ (X + 1) * X ^ 2 + 3 := by
    simp only [P, Core.sepPrec]
    have := Nat.mul_le_mul (by omega : polySize f + 1 ≤ X + 1) (Nat.pow_le_pow_left hnd 2)
    omega
  have hXP : X + P ≤ PP X := by simp only [PP]; omega
  have hmatch_le : P' ≤ EP X := by
    have h1 : P' ≤ E (X + P) := Core.matchPrec_le f a P
    have h2 : Core.matchExp (X + P) (X + P + 2) ≤ Core.matchExp (PP X) (PP X + 2) :=
      Core.matchExp_mono hXP (by omega)
    simp only [EP, E] at h1 ⊢
    omega
  have hbsize : approxListSize (ansRoots O f P') ≤ KA * (X + EP X + 2) ^ KA := by
    have h := hKA (.approxRoots f P')
    change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hhead : approxSize (((Core.labApproxP f a P).run O).headD (0, 0)) ≤ Bs X := by
    rw [Core.run_labApproxP hO]
    cases a with
    | nil =>
      simp only [List.map_nil, List.headD_nil]
      exact approxSize_zero_pair.trans (by simp [Bs])
    | cons z zs =>
      simp only [List.map_cons, List.headD_cons]
      exact (approxSize_nearest_le z (ansRoots O f P')).trans (by simp only [Bs]; omega)
  have hrad : alpha0Radius f ≤ (X + 1) * X ^ 2 + 1 := by
    simp only [alpha0Radius]
    have := Nat.mul_le_mul (by omega : polySize f + 1 ≤ X + 1) (Nat.pow_le_pow_left hnd 2)
    omega
  rw [run_mkAlpha0NF]
  change polySize f + approxSize (((Core.labApproxP f a P).run O).headD (0, 0)) + alpha0Radius f ≤ B X
  simp only [B]
  omega

theorem mkAlpha0NF_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K_c : ℕ, ∀ f a, (mkAlpha0NF f a).cost O ≤ K_c * (inSize f a + 2) ^ K_c := by
  obtain ⟨K₁, hK₁⟩ := Core.labApprox_cost hO hA
  let PP : ℕ → ℕ := fun X => X + (X + 1) * X ^ 2 + 3
  have hPP : Core.PolyB PP :=
    Core.polyB_add
      (Core.polyB_add Core.polyB_id
        (Core.polyB_mul (Core.polyB_add Core.polyB_id (Core.polyB_const 1)) (Core.polyB_pow Core.polyB_id 2)))
      (Core.polyB_const 3)
  have hB : Core.PolyB fun X => K₁ * (PP X + 2) ^ K₁ :=
    Core.polyB_mul (Core.polyB_const K₁) (Core.polyB_pow (Core.polyB_add hPP (Core.polyB_const 2)) K₁)
  obtain ⟨K_c, hKc⟩ := hB
  refine ⟨K_c, fun f a => ?_⟩
  simp only [mkAlpha0NF, Prog.cost_bind, Prog.cost_pure', add_zero]
  have hps : polySize f ≤ inSize f a := by simp only [inSize]; omega
  have hnd : f.natDegree ≤ inSize f a := (Core.natDegree_le_polySize f).trans hps
  have hP : inSize f a + Core.sepPrec f ≤ PP (inSize f a) := by
    simp only [PP, Core.sepPrec]
    have := Nat.mul_le_mul (by omega : polySize f + 1 ≤ inSize f a + 1) (Nat.pow_le_pow_left hnd 2)
    omega
  calc (Core.labApproxP f a (Core.sepPrec f)).cost O
      ≤ K₁ * (inSize f a + Core.sepPrec f + 2) ^ K₁ := hK₁ f a (Core.sepPrec f)
    _ ≤ K₁ * (PP (inSize f a) + 2) ^ K₁ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ K_c * (inSize f a + 2) ^ K_c := hKc (inSize f a)

/-! ### Computability verification -/

#assert_computable ppowPart MaxPrimePowDiv isNormalFamPB dispatchBranch recogMainTripleP mkAlpha0NF

end GaloisGroups.E2E.Primitive.ComplexA4Bridge
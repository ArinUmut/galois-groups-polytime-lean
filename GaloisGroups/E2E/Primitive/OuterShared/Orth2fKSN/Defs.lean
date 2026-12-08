import GaloisGroups.E2E.Primitive.OuterShared.TschirnhausKSN

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Data and Computable Builders
(`OuterShared.Orth2fKSN.Defs`)

This module is the minimal core of the shared bridge between the even-characteristic orthogonal
`PΩ^ε_{2m₀}(2^f)` setting and the `K_{SN}`-coupled Tschirnhaus engine of
`OuterShared.mProjKSNTschirnhausP`.

It provides

1. the data types `F2qOps`, `Orth2fInput`, `Orth2fKSNData`;
2. the computable builders of the shared bridge: the cyclotomic modulus (`smallestOddPrimeDiv`,
   `cycPsi`, `cycPowVec`), the quadratic extension `𝔽_{q²}` of `𝔽_q` (`findIrredC0`, `f2q2Mul`,
   `f2q2Norm`, `f2q2Pow`, `findMuGenerator`, `buildThetaTable`), the quadratic and polar forms on
   `𝔽_q^{2m₀}` (`dotF2q`, `evalQuadF2q`, `evalPolarF2q`, `transvF2q`), the enumeration
   (`allVecs`, `enumN1Vecs`, `buildAdjS`, `buildTransvAct`), and the `K_{SN}` assembly
   (`orth2fKSNPrecBound`, `orth2fKSNDataOf`, `orth2fKSNBuildP`, `orth2fKSNDicksonSLPP`);
3. `#assert_computable` checks on every computable definition and `#eval` smoke tests for
   `O^+(4,2)` and `O^-(6,2)`.

The arithmetic of `𝔽_q` enters only through `F2qOps`, a finite set of field axioms, so the bridge
works uniformly in `q = 2^f`. The quadratic extension uses the Artin–Schreier model
`𝔽_{q²} = 𝔽_q[t]/(t² + t + c₀)`, with multiplication
`(a + bt)(a' + b't) = (aa' + c₀bb') + (ab' + ba' + bb')t` and norm `N(a + bt) = a² + ab + c₀b²`.

Not part of this minimal core: the Bose–Mesner spectral data `B₁, W_θ, V_S` (built by the
`Induction`/`Bridge` layers from the association scheme), so `orth2fKSNDataOf` validates and
stores caller-supplied `B₁, W_θ, V_S` instead of reconstructing them; the rational row selection
`selectIndepRows` (specified and proved in `Orth2fKSN.BoseMesner`); and the explicit SLP measure
bounds of the assembled engine, which are delegated in the `Bridge` layer.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

/-! ## 1. Data Types -/

/-- Arithmetic of the field `𝔽_q` (`q = 2^f`) packaged as operations on `Fin q`, together with
the field axioms used by the bridge. Only the laws needed by the exported lemmas are required. -/
structure F2qOps (q : ℕ) where
  zero : Fin q
  one : Fin q
  add : Fin q → Fin q → Fin q
  mul : Fin q → Fin q → Fin q
  inv : Fin q → Fin q
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_self : ∀ x, add x x = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one : ∀ x, mul x one = x
  mul_zero : ∀ x, mul x zero = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  zero_ne_one : zero ≠ one

/-- Safe multiplicative inverse over `F2qOps`: returns `ops.zero` on `ops.zero`, uses `ops.inv`
when valid, and otherwise searches `Fin q`. -/
def invSafe {q : ℕ} (ops : F2qOps q) (x : Fin q) : Fin q :=
  if x = ops.zero then ops.zero
  else if ops.mul x (ops.inv x) = ops.one then ops.inv x
  else ((List.finRange q).find? fun y => decide (ops.mul x y = ops.one)).getD ops.zero

/-- Boolean check that `ops.inv` satisfies `x = 0 ∨ x * x⁻¹ = 1` on `Fin q`. -/
def checkF2qOps {q : ℕ} (ops : F2qOps q) : Bool :=
  (List.finRange q).all fun x => decide (x = ops.zero) || decide (ops.mul x (ops.inv x) = ops.one)

/-- Carrier wrapper for `Fin q` equipped with `F2qOps` field operations. -/
@[ext]
structure F2qCarrier {q : ℕ} (ops : F2qOps q) where
  val : Fin q
deriving DecidableEq

instance {q : ℕ} {ops : F2qOps q} : Fintype (F2qCarrier ops) :=
  Fintype.ofEquiv (Fin q) ⟨F2qCarrier.mk, F2qCarrier.val, fun _ => rfl, fun _ => rfl⟩

/-- Construct a `Field` instance on `F2qCarrier ops` from `checkF2qOps ops = true`. -/
@[instance_reducible]
def F2qOps.toField {q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true) :
    Field (F2qCarrier ops) :=
  have hinv : ∀ x : Fin q, x = ops.zero ∨ ops.mul x (ops.inv x) = ops.one := fun x => by
    unfold checkF2qOps at h
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h x (List.mem_finRange x)
  let _instAdd : Add (F2qCarrier ops) := ⟨fun a b => ⟨ops.add a.val b.val⟩⟩
  let _instZero : Zero (F2qCarrier ops) := ⟨⟨ops.zero⟩⟩
  let _instNeg : Neg (F2qCarrier ops) := ⟨fun a => a⟩
  let _instSub : Sub (F2qCarrier ops) := ⟨fun a b => ⟨ops.add a.val b.val⟩⟩
  let _instMul : Mul (F2qCarrier ops) := ⟨fun a b => ⟨ops.mul a.val b.val⟩⟩
  let _instOne : One (F2qCarrier ops) := ⟨⟨ops.one⟩⟩
  let _instInv : Inv (F2qCarrier ops) :=
    ⟨fun a => ⟨if a.val = ops.zero then ops.zero else ops.inv a.val⟩⟩
  let instCR : CommRing (F2qCarrier ops) :=
    { add := (· + ·),
      add_assoc := fun a b c => F2qCarrier.ext (ops.add_assoc a.val b.val c.val),
      zero := 0,
      zero_add := fun a => F2qCarrier.ext (by
        show ops.add ops.zero a.val = a.val
        rw [ops.add_comm, ops.add_zero]),
      add_zero := fun a => F2qCarrier.ext (ops.add_zero a.val),
      nsmul := nsmulRec,
      neg := (-·),
      sub := (· - ·),
      sub_eq_add_neg := fun _ _ => rfl,
      zsmul := zsmulRec,
      neg_add_cancel := fun a => F2qCarrier.ext (ops.add_self a.val),
      add_comm := fun a b => F2qCarrier.ext (ops.add_comm a.val b.val),
      mul := (· * ·),
      mul_assoc := fun a b c => F2qCarrier.ext (ops.mul_assoc a.val b.val c.val),
      one := 1,
      one_mul := fun a => F2qCarrier.ext (by
        show ops.mul ops.one a.val = a.val
        rw [ops.mul_comm, ops.mul_one]),
      mul_one := fun a => F2qCarrier.ext (ops.mul_one a.val),
      left_distrib := fun a b c => F2qCarrier.ext (ops.left_distrib a.val b.val c.val),
      right_distrib := fun a b c => F2qCarrier.ext (by
        show ops.mul (ops.add a.val b.val) c.val = ops.add (ops.mul a.val c.val) (ops.mul b.val c.val)
        rw [ops.mul_comm, ops.left_distrib, ops.mul_comm c.val a.val, ops.mul_comm c.val b.val]),
      zero_mul := fun a => F2qCarrier.ext (by
        show ops.mul ops.zero a.val = ops.zero
        rw [ops.mul_comm, ops.mul_zero]),
      mul_zero := fun a => F2qCarrier.ext (ops.mul_zero a.val),
      mul_comm := fun a b => F2qCarrier.ext (ops.mul_comm a.val b.val) }
  { toCommRing := instCR,
    inv := (·⁻¹),
    exists_pair_ne := ⟨0, 1, fun heq => ops.zero_ne_one (congrArg F2qCarrier.val heq)⟩,
    mul_inv_cancel := fun a ha => F2qCarrier.ext (by
      have hav : a.val ≠ ops.zero := fun hv => ha (F2qCarrier.ext hv)
      show ops.mul a.val (if a.val = ops.zero then ops.zero else ops.inv a.val) = ops.one
      simp only [hav, ↓reduceIte]
      exact (hinv a.val).resolve_left hav),
    inv_zero := F2qCarrier.ext (by
      change (if ops.zero = ops.zero then ops.zero else ops.inv ops.zero) = ops.zero
      simp),
    nnqsmul := _, nnqsmul_def := fun _ _ => rfl,
    qsmul := _, qsmul_def := fun _ _ => rfl }

/-- Minimal geometric input for constructing `K_{SN}` data from scratch: dimension `m₀`, field size
`q = 2^f`, sign `ε ∈ {1, -1}`, `𝔽_q` operations, upper-triangular quadratic-form Gram matrix, and
normalized projective singular representatives `sReps`. -/
structure Orth2fGeomInput where
  m₀ : ℕ
  q : ℕ
  ε : ℤ
  ops : F2qOps q
  qMat : Fin (2 * m₀) → Fin (2 * m₀) → Fin q
  sReps : List (Fin (2 * m₀) → Fin q)

/-- Input of the shared even-characteristic orthogonal `K_{SN}` bridge: the field operations, the
Gram matrix of the polar form on `𝔽_q^{2m₀}`, the singular point set `S_c` through one
representative per class (`sReps`), and the Bose–Mesner basis data `B₁, W_θ, V_S` supplied by the
association-scheme layer. -/
structure Orth2fInput where
  m₀ : ℕ
  q : ℕ
  ε : ℤ
  ops : F2qOps q
  /-- Gram matrix of the polar form on Fin (2 * m₀) → Fin q, upper triangular so that
   ↦ vᵀ M v is the quadratic form. -/
  qMat : Fin (2 * m₀) → Fin (2 * m₀) → Fin q
  ψ : List ℤ
  sReps : List (Fin (2 * m₀) → Fin q)
  B₁ : List (List ℤ)
  Wθ : List (List (List ℤ))
  VS : List (List ℤ)
  z₀ : List ℤ

/-- Validated `K_{SN}` data for `PΩ^ε_{2m₀}(2^f)`: the Bose–Mesner dimensions, the enumerated
norm-one/singular vectors `N₁` with their transversal action `transvAct` on `S_c`, the
cyclotomic modulus `ψ`, the `M_proj` blocks, and the Tschirnhaus point `z₀`. -/
structure Orth2fKSNData where
  m₀ : ℕ
  q : ℕ
  ε : ℤ
  d₀ : ℕ
  dS : ℕ
  S : ℕ
  N₁ : ℕ
  n1Vecs : List (Fin (2 * m₀) → Fin q)
  transvAct : Fin N₁ → Fin S → Fin S
  ψ : List ℤ
  B₁ : List (List ℤ)
  Wθ : List (List (List ℤ))
  VS : List (List ℤ)
  z₀ : List ℤ

/-! ## 2. The Cyclotomic Modulus `ψ` -/

/-- `smallestOddPrimeDivFrom n fuel k` searches the candidates `k, k + 1, ..., k + fuel - 1` and
returns the first odd prime divisor of `n`, or `1` when there is none. -/
def smallestOddPrimeDivFrom (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, k =>
    if 2 < k ∧ k ∣ n ∧ k.Prime then k else smallestOddPrimeDivFrom n fuel (k + 1)

theorem smallestOddPrimeDivFrom_zero (n k : ℕ) : smallestOddPrimeDivFrom n 0 k = 1 := rfl

theorem smallestOddPrimeDivFrom_succ (n fuel k : ℕ) :
    smallestOddPrimeDivFrom n (fuel + 1) k =
      (if 2 < k ∧ k ∣ n ∧ k.Prime then k else smallestOddPrimeDivFrom n fuel (k + 1)) := rfl

/-- The smallest odd prime divisor of `n`, or `1` when `n` has none. The search covers the
candidates `1, ..., n + 1`, which contain every divisor of `n`. -/
def smallestOddPrimeDiv (n : ℕ) : ℕ := smallestOddPrimeDivFrom n (n + 1) 1

/-- Every value of `smallestOddPrimeDivFrom` larger than `2` is an odd prime divisor of `n`, and it
lies in the searched window. -/
theorem smallestOddPrimeDivFrom_spec (n fuel : ℕ) :
    ∀ k : ℕ, 2 < smallestOddPrimeDivFrom n fuel k →
      2 < smallestOddPrimeDivFrom n fuel k ∧ smallestOddPrimeDivFrom n fuel k ∣ n ∧
        (smallestOddPrimeDivFrom n fuel k).Prime ∧ k ≤ smallestOddPrimeDivFrom n fuel k ∧
        smallestOddPrimeDivFrom n fuel k < k + fuel := by
  induction fuel with
  | zero => intro k h; rw [smallestOddPrimeDivFrom_zero] at h; omega
  | succ fuel ih =>
    intro k h
    rw [smallestOddPrimeDivFrom_succ] at h ⊢
    split_ifs at h ⊢ with hc
    · exact ⟨hc.1, hc.2.1, hc.2.2, le_refl _, by omega⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih (k + 1) h
      exact ⟨h1, h2, h3, by omega, by omega⟩

theorem smallestOddPrimeDivFrom_dichotomy (n fuel : ℕ) :
    ∀ k : ℕ, smallestOddPrimeDivFrom n fuel k = 1 ∨ 2 < smallestOddPrimeDivFrom n fuel k := by
  induction fuel with
  | zero => intro k; exact Or.inl (smallestOddPrimeDivFrom_zero n k)
  | succ fuel ih =>
    intro k
    rw [smallestOddPrimeDivFrom_succ]
    split_ifs with hc
    · exact Or.inr hc.1
    · exact ih (k + 1)

/-- Minimality: `smallestOddPrimeDivFrom n fuel k` is at most every odd prime divisor of `n` in the
searched window. -/
theorem smallestOddPrimeDivFrom_le_of {n p : ℕ} (hp2 : 2 < p) (hdiv : p ∣ n) (hpp : p.Prime)
    (fuel : ℕ) :
    ∀ k : ℕ, k ≤ p → p < k + fuel → smallestOddPrimeDivFrom n fuel k ≤ p := by
  induction fuel with
  | zero => intro k hpk hpn; omega
  | succ fuel ih =>
    intro k hpk hpn
    rw [smallestOddPrimeDivFrom_succ]
    split_ifs with hc
    · exact hpk
    · have hk1 : k + 1 ≤ p := by
        by_contra h
        push Not at h
        have hpk' : p = k := by omega
        exact hc ⟨by omega, hpk' ▸ hdiv, hpk' ▸ hpp⟩
      have hstep : p < (k + 1) + fuel := by omega
      exact ih (k + 1) hk1 hstep

theorem smallestOddPrimeDivFrom_ne_one_of {n p : ℕ} (hp2 : 2 < p) (hdiv : p ∣ n) (hpp : p.Prime)
    (fuel : ℕ) :
    ∀ k : ℕ, k ≤ p → p < k + fuel → smallestOddPrimeDivFrom n fuel k ≠ 1 := by
  induction fuel with
  | zero => intro k hpk hpn; omega
  | succ fuel ih =>
    intro k hpk hpn
    rw [smallestOddPrimeDivFrom_succ]
    split_ifs with hc
    · omega
    · have hk1 : k + 1 ≤ p := by
        by_contra h
        push Not at h
        have hpk' : p = k := by omega
        exact hc ⟨by omega, hpk' ▸ hdiv, hpk' ▸ hpp⟩
      have hstep : p < (k + 1) + fuel := by omega
      exact ih (k + 1) hk1 hstep

theorem smallestOddPrimeDiv_prime {n : ℕ} (h : 2 < smallestOddPrimeDiv n) :
    (smallestOddPrimeDiv n).Prime :=
  (smallestOddPrimeDivFrom_spec n (n + 1) 1 h).2.2.1

theorem smallestOddPrimeDiv_dvd {n : ℕ} (h : 2 < smallestOddPrimeDiv n) :
    smallestOddPrimeDiv n ∣ n :=
  (smallestOddPrimeDivFrom_spec n (n + 1) 1 h).2.1

theorem smallestOddPrimeDiv_eq_one_or (n : ℕ) :
    smallestOddPrimeDiv n = 1 ∨ 2 < smallestOddPrimeDiv n :=
  smallestOddPrimeDivFrom_dichotomy n (n + 1) 1

/-- The defining universal property of `smallestOddPrimeDiv n`: it is at most every odd prime
divisor of `n`. -/
theorem smallestOddPrimeDiv_le_of {n p : ℕ} (hp2 : 2 < p) (hdiv : p ∣ n) (hpp : p.Prime)
    (hpn : p ≤ n) : smallestOddPrimeDiv n ≤ p :=
  smallestOddPrimeDivFrom_le_of hp2 hdiv hpp (n + 1) 1 (by omega) (by omega)

theorem smallestOddPrimeDiv_ne_one_of {n p : ℕ} (hp2 : 2 < p) (hdiv : p ∣ n) (hpp : p.Prime)
    (hpn : p ≤ n) : smallestOddPrimeDiv n ≠ 1 :=
  smallestOddPrimeDivFrom_ne_one_of hp2 hdiv hpp (n + 1) 1 (by omega) (by omega)

/-- For even `q ≥ 2`, the smallest odd prime divisor of `q + 1` is at least `3`; it is the prime
`p₀` used for the cyclotomic modulus `Φ_{p₀}`. -/
theorem three_le_smallestOddPrimeDiv_add_one {q : ℕ} (hq2 : 2 ≤ q) (hqeven : 2 ∣ q) :
    3 ≤ smallestOddPrimeDiv (q + 1) := by
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : q + 1 ≠ 1)
  have hq1odd : ¬ 2 ∣ q + 1 := by omega
  have hpne : p ≠ 2 := fun hp => hq1odd (hp ▸ hpdvd)
  have hp3 : 2 < p := by have := hpprime.two_le; omega
  have hpn : p ≤ q + 1 := Nat.le_of_dvd (by omega) hpdvd
  have hle : smallestOddPrimeDiv (q + 1) ≤ p :=
    smallestOddPrimeDiv_le_of hp3 hpdvd hpprime hpn
  have hne : smallestOddPrimeDiv (q + 1) ≠ 1 :=
    smallestOddPrimeDiv_ne_one_of hp3 hpdvd hpprime hpn
  have h2 : 2 < smallestOddPrimeDiv (q + 1) := by
    rcases smallestOddPrimeDiv_eq_one_or (q + 1) with h1 | h2
    · exact absurd h1 hne
    · exact h2
  have hodd : smallestOddPrimeDiv (q + 1) % 2 = 1 := by
    rcases (smallestOddPrimeDiv_prime h2).eq_two_or_odd with h2' | h2'
    · omega
    · exact h2'
  omega

/-- The cyclotomic coefficient list `ψ = [1, ..., 1]` of length `p₀ - 1`, whose
`monicPolyOfList` is `Φ_{p₀}`. -/
def cycPsi (p₀ : ℕ) : List ℤ := List.replicate (p₀ - 1) 1

@[simp] theorem cycPsi_length (p₀ : ℕ) : (cycPsi p₀).length = p₀ - 1 := by
  simp [cycPsi]

theorem cycPsi_getD {p₀ k : ℕ} (hk : k < p₀ - 1) : (cycPsi p₀).getD k 0 = 1 := by
  rw [cycPsi, List.getD_eq_getElem _ 0 (by simpa using hk)]
  simp

/-- `monicPolyOfList (cycPsi p₀)` is the `p₀`-th cyclotomic polynomial for prime `p₀`. -/
theorem monicPolyOfList_cycPsi {p₀ : ℕ} (hp : p₀.Prime) :
    monicPolyOfList (cycPsi p₀) = Polynomial.cyclotomic p₀ ℤ := by
  haveI : Fact p₀.Prime := ⟨hp⟩
  unfold monicPolyOfList
  rw [cycPsi_length]
  have hmem : ∀ k ∈ Finset.range (p₀ - 1), (cycPsi p₀).getD k 0 = (1 : ℤ) := fun k hk =>
    cycPsi_getD (Finset.mem_range.1 hk)
  have hsum : (∑ k ∈ Finset.range (p₀ - 1),
        (Polynomial.C ((cycPsi p₀).getD k 0) : ℤ[X]) * X ^ k) =
      ∑ k ∈ Finset.range (p₀ - 1), X ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hmem k hk]
    simp
  rw [hsum]
  have hX : (X : ℤ[X]) ^ (p₀ - 1) + ∑ k ∈ Finset.range (p₀ - 1), X ^ k =
      ∑ k ∈ Finset.range p₀, X ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hp.one_le]
    rw [Finset.sum_range_succ, add_comm]
  rw [hX, Polynomial.cyclotomic_prime ℤ p₀]

/-- The cyclotomic modulus `Φ_{p₀}` is irreducible over `ℚ`. -/
theorem irreducible_cycPsi {p₀ : ℕ} (hp : p₀.Prime) :
    Irreducible ((monicPolyOfList (cycPsi p₀)).map (Int.castRingHom ℚ)) := by
  rw [monicPolyOfList_cycPsi hp, Polynomial.map_cyclotomic_int]
  exact Polynomial.cyclotomic.irreducible_rat hp.pos

/-- Coefficients of `X^n` modulo `Φ_{p₀}`, as a list of length `p₀ - 1`: the residue `n % p₀`
gives a unit vector, and the residue `p₀ - 1` gives `[-1, ..., -1]`. -/
def cycPowVec (p₀ n : ℕ) : List ℤ :=
  if p₀ = 0 then []
  else
    let r := n % p₀
    (List.range (p₀ - 1)).map fun k =>
      if r = p₀ - 1 then -1 else if k = r then 1 else 0

theorem cycPowVec_length (p₀ n : ℕ) : (cycPowVec p₀ n).length = p₀ - 1 := by
  unfold cycPowVec
  split_ifs with hp
  · simp [hp]
  · simp

/-! ## 3. The Quadratic Extension `𝔽_{q²}` -/

section QuadExtension

variable {q : ℕ}

/-- Search the candidates `k, k-1, ..., 0` for a `c₀` such that `t² + t + c₀` has no root in
`𝔽_q`, i.e. such that the Artin–Schreier polynomial is irreducible. -/
def findIrredC0From (ops : F2qOps q) : ℕ → Option (Fin q)
  | 0 => none
  | k + 1 =>
    if hk : k < q then
      (if (List.finRange q).all
          (fun x => decide (ops.add (ops.mul x x) (ops.add x ⟨k, hk⟩) ≠ ops.zero))
       then some ⟨k, hk⟩ else findIrredC0From ops k)
    else findIrredC0From ops k

/-- A `c₀` such that `t² + t + c₀` is irreducible over `𝔽_q`, if one exists. -/
def findIrredC0 (ops : F2qOps q) : Option (Fin q) := findIrredC0From ops q

theorem findIrredC0From_succ (ops : F2qOps q) (k : ℕ) :
    findIrredC0From ops (k + 1) =
      (if hk : k < q then
        (if (List.finRange q).all
            (fun x => decide (ops.add (ops.mul x x) (ops.add x ⟨k, hk⟩) ≠ ops.zero))
         then some ⟨k, hk⟩ else findIrredC0From ops k)
      else findIrredC0From ops k) := rfl

/-- Every value returned by `findIrredC0` is a valid Artin–Schreier constant: `t² + t + c₀` has no
root in `𝔽_q`. -/
theorem findIrredC0_spec (ops : F2qOps q) {c : Fin q} (h : findIrredC0 ops = some c) :
    ∀ x : Fin q, ops.add (ops.mul x x) (ops.add x c) ≠ ops.zero := by
  have hall : ∀ k : ℕ, findIrredC0From ops k = some c →
      (List.finRange q).all
        (fun x => decide (ops.add (ops.mul x x) (ops.add x c) ≠ ops.zero)) = true := by
    intro k
    induction k with
    | zero =>
      intro h'
      rw [show findIrredC0From ops 0 = none from rfl] at h'
      simp at h'
    | succ k ih =>
      intro h'
      rw [findIrredC0From_succ] at h'
      split_ifs at h' with hk hall'
      · rw [Option.some.injEq] at h'
        rw [← h']
        exact hall'
      · exact ih h'
      · exact ih h'
  intro x
  exact of_decide_eq_true ((List.all_eq_true.1 (hall q h)) x (List.mem_finRange x))

/-- Multiplication in `𝔽_{q²} = 𝔽_q[t]/(t² + t + c₀)`:
`(a + bt)(a' + b't) = (aa' + c₀bb') + (ab' + ba' + bb')t`. -/
def f2q2Mul (ops : F2qOps q) (c₀ : Fin q) (x y : Fin q × Fin q) : Fin q × Fin q :=
  (ops.add (ops.mul x.1 y.1) (ops.mul (ops.mul x.2 y.2) c₀),
   ops.add (ops.add (ops.mul x.1 y.2) (ops.mul x.2 y.1)) (ops.mul x.2 y.2))

/-- The norm `N(a + bt) = a² + ab + c₀b²` of `𝔽_{q²}` over `𝔽_q`. -/
def f2q2Norm (ops : F2qOps q) (c₀ : Fin q) (x : Fin q × Fin q) : Fin q :=
  ops.add (ops.add (ops.mul x.1 x.1) (ops.mul x.1 x.2)) (ops.mul (ops.mul x.2 x.2) c₀)

/-- The unit of `𝔽_{q²}`. -/
def f2q2One (ops : F2qOps q) : Fin q × Fin q := (ops.one, ops.zero)

/-- Powers in `𝔽_{q²}`. -/
def f2q2Pow (ops : F2qOps q) (c₀ : Fin q) (x : Fin q × Fin q) : ℕ → Fin q × Fin q
  | 0 => f2q2One ops
  | n + 1 => f2q2Mul ops c₀ (f2q2Pow ops c₀ x n) x

theorem f2q2Pow_succ (ops : F2qOps q) (c₀ : Fin q) (x : Fin q × Fin q) (n : ℕ) :
    f2q2Pow ops c₀ x (n + 1) = f2q2Mul ops c₀ (f2q2Pow ops c₀ x n) x := rfl

/-- The order test for an element of the norm-one subgroup `μ_{q+1}`: its `(q+1)`-st power is `1`
and no smaller positive power is. -/
def muTest (ops : F2qOps q) (c₀ : Fin q) (x : Fin q × Fin q) : Bool :=
  decide (f2q2Pow ops c₀ x (q + 1) = f2q2One ops) &&
    ((List.range (q + 1)).all fun m =>
      m == 0 || decide (f2q2Pow ops c₀ x m ≠ f2q2One ops))

/-- Search a list of candidate field elements for the first generator of `μ_{q+1}`. -/
def findMuGeneratorFrom (ops : F2qOps q) (c₀ : Fin q) :
    List (Fin q × Fin q) → Option (Fin q × Fin q)
  | [] => none
  | x :: xs => if muTest ops c₀ x then some x else findMuGeneratorFrom ops c₀ xs

/-- A generator of the norm-one subgroup `μ_{q+1} ⊆ 𝔽_{q²}^*`, if one is found among the `q²`
elements of `𝔽_{q²}`. -/
def findMuGenerator (ops : F2qOps q) (c₀ : Fin q) : Option (Fin q × Fin q) :=
  findMuGeneratorFrom ops c₀ (List.product (List.finRange q) (List.finRange q))

theorem findMuGeneratorFrom_muTest (ops : F2qOps q) (c₀ : Fin q) :
    ∀ {l : List (Fin q × Fin q)} {x : Fin q × Fin q},
      findMuGeneratorFrom ops c₀ l = some x → muTest ops c₀ x = true
  | [], x, h => by simp [findMuGeneratorFrom] at h
  | y :: ys, x, h => by
    simp only [findMuGeneratorFrom] at h
    split_ifs at h with hy
    · rw [Option.some.injEq] at h
      rw [← h]
      exact hy
    · exact findMuGeneratorFrom_muTest ops c₀ h

/-- Specification of `findMuGenerator`: the returned element has order exactly `q + 1` in
`𝔽_{q²}^*`. -/
theorem findMuGenerator_spec (ops : F2qOps q) {c₀ : Fin q} {x : Fin q × Fin q}
    (h : findMuGenerator ops c₀ = some x) :
    f2q2Pow ops c₀ x (q + 1) = f2q2One ops ∧
      ∀ m, 0 < m → m < q + 1 → f2q2Pow ops c₀ x m ≠ f2q2One ops := by
  have htest := findMuGeneratorFrom_muTest ops c₀ h
  rw [muTest, Bool.and_eq_true_iff] at htest
  obtain ⟨hpow, hall⟩ := htest
  refine ⟨of_decide_eq_true hpow, fun m hm0 hmq => ?_⟩
  have hm : m ∈ List.range (q + 1) := List.mem_range.2 hmq
  have hm' := (List.all_eq_true.1 hall) m hm
  rw [Bool.or_eq_true] at hm'
  rcases hm' with hzero | hne
  · simp at hzero; omega
  · exact of_decide_eq_true hne

/-- The table `θ^0, ..., θ^{r-1}` of powers of a chosen generator `θ` of `μ_{q+1}`, used to
evaluate the `W_θ` block of the `M_proj` matrix. -/
def buildThetaTable (ops : F2qOps q) (c₀ : Fin q) (g : Fin q × Fin q) (r : ℕ) :
    List (Fin q × Fin q) :=
  (List.range r).map fun m => f2q2Pow ops c₀ g m

@[simp] theorem buildThetaTable_length (ops : F2qOps q) (c₀ : Fin q) (g : Fin q × Fin q)
    (r : ℕ) : (buildThetaTable ops c₀ g r).length = r := by
  simp [buildThetaTable]

theorem buildThetaTable_getD (ops : F2qOps q) {c₀ : Fin q} {g : Fin q × Fin q} {r m : ℕ}
    (hm : m < r) :
    (buildThetaTable ops c₀ g r).getD m (f2q2One ops) = f2q2Pow ops c₀ g m := by
  rw [buildThetaTable, List.getD_eq_getElem _ _ (by simp [hm])]
  simp

end QuadExtension

/-! ## 4. Quadratic and Polar Forms on `𝔽_q^{2m₀}` -/

section QuadForm

variable {q n : ℕ}

/-- The pairing `uᵀ D v` with `D` the matrix `(j, k) ↦ qMat j k`, computed by a fold so that no
algebraic structure on `Fin q` is required. -/
def dotF2q (ops : F2qOps q) (u v : Fin n → Fin q) : Fin q :=
  (List.finRange n).foldl (fun acc i => ops.add acc (ops.mul (u i) (v i))) ops.zero

/-- The quadratic form `Q(v) = vᵀ M v` on `𝔽_q^{2m₀}` whose polar form has Gram matrix `M`
(upper triangular, so that `M` and its symmetrization give the same quadratic form in
characteristic `2`). -/
def evalQuadF2q (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q) (v : Fin n → Fin q) : Fin q :=
  dotF2q ops v fun i => dotF2q ops (fun j => qMat i j) v

/-- The polar form `B(u, v) = uᵀ M v + vᵀ M u` of `evalQuadF2q`. -/
def evalPolarF2q (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q) (u v : Fin n → Fin q) : Fin q :=
  ops.add (dotF2q ops u fun j => dotF2q ops (fun k => qMat j k) v)
    (dotF2q ops v fun j => dotF2q ops (fun k => qMat j k) u)

/-- The orthogonal transvection `t_w(v) = v + B(v, w) w` attached to a vector `w`. -/
def transvF2q (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q) (w v : Fin n → Fin q) :
    Fin n → Fin q :=
  fun i => ops.add (v i) (ops.mul (evalPolarF2q ops qMat v w) (w i))

theorem evalPolarF2q_comm (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q) (u v : Fin n → Fin q) :
    evalPolarF2q ops qMat u v = evalPolarF2q ops qMat v u := by
  unfold evalPolarF2q
  exact ops.add_comm _ _

theorem evalPolarF2q_self (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q) (v : Fin n → Fin q) :
    evalPolarF2q ops qMat v v = ops.zero := by
  unfold evalPolarF2q
  exact ops.add_self _

theorem dotF2q_foldl_zero_left {α : Type*} (ops : F2qOps q) (l : List α)
    (v : α → Fin q) (acc : Fin q) :
    l.foldl (fun a i => ops.add a (ops.mul ops.zero (v i))) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hz : ops.mul ops.zero (v x) = ops.zero := by
      rw [ops.mul_comm, ops.mul_zero]
    rw [hz, ops.add_zero]
    exact ih acc

theorem dotF2q_zero_left (ops : F2qOps q) (v : Fin n → Fin q) :
    dotF2q ops (fun _ => ops.zero) v = ops.zero :=
  dotF2q_foldl_zero_left ops (List.finRange n) v ops.zero

theorem evalQuadF2q_zero (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q) :
    evalQuadF2q ops qMat (fun _ => ops.zero) = ops.zero := by
  unfold evalQuadF2q
  exact dotF2q_zero_left ops _

end QuadForm

/-! ## 5. Enumeration of `𝔽_q^n`, the Norm-One Vectors, and the Transversal Action -/

section Enumeration

variable {q n : ℕ}

/-- The full lexicographic enumeration of `𝔽_q^n` by recursion on `n`. -/
def allVecs (q : ℕ) : (n : ℕ) → List (Fin n → Fin q)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (List.finRange q).flatMap fun a => (allVecs q n).map fun v => Fin.cons a v

theorem allVecs_succ (q n : ℕ) :
    allVecs q (n + 1) =
      (List.finRange q).flatMap fun a => (allVecs q n).map fun v => Fin.cons a v := rfl

/-- Every vector of `𝔽_q^n` occurs in `allVecs q n`. -/
theorem mem_allVecs {q n : ℕ} (hq : 0 < q) (v : Fin n → Fin q) : v ∈ allVecs q n := by
  induction n with
  | zero =>
    have hv : v = fun i => Fin.elim0 i := funext fun i => i.elim0
    rw [hv]
    simp [allVecs]
  | succ n ih =>
    have hv : v = Fin.cons (v 0) (fun i => v i.succ) := (Fin.cons_self_tail v).symm
    rw [hv, allVecs_succ]
    refine List.mem_flatMap.2 ⟨v 0, List.mem_finRange (v 0), ?_⟩
    exact List.mem_map.2 ⟨fun i => v i.succ, ih _, rfl⟩

/-- The norm-one vectors of `𝔽_q^{2m₀}` (`N₁ = { v : Q(v) = 1 }`). -/
def enumN1Vecs (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q) : List (Fin n → Fin q) :=
  (allVecs q n).filter fun v => decide (evalQuadF2q ops qMat v = ops.one)

theorem mem_enumN1Vecs (ops : F2qOps q) {qMat : Fin n → Fin n → Fin q} {v : Fin n → Fin q}
    (h : v ∈ enumN1Vecs ops qMat) :
    evalQuadF2q ops qMat v = ops.one ∧ v ≠ fun _ => ops.zero := by
  simp only [enumN1Vecs, List.mem_filter] at h
  have hq1 : evalQuadF2q ops qMat v = ops.one := of_decide_eq_true h.2
  refine ⟨hq1, ?_⟩
  intro hv0
  subst hv0
  rw [evalQuadF2q_zero] at hq1
  exact ops.zero_ne_one hq1

theorem mem_enumN1Vecs_iff (ops : F2qOps q) (hq : 0 < q) {qMat : Fin n → Fin n → Fin q}
    {v : Fin n → Fin q} :
    v ∈ enumN1Vecs ops qMat ↔ evalQuadF2q ops qMat v = ops.one := by
  simp only [enumN1Vecs, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_allVecs hq v, h⟩⟩

/-- Canonical projective normalization of a vector over `𝔽_q`: scales by the inverse of its first
nonzero coordinate. -/
def projNormVec (ops : F2qOps q) (v : Fin n → Fin q) : Fin n → Fin q :=
  match (List.finRange n).find? fun i => decide (v i ≠ ops.zero) with
  | none => v
  | some i => fun j => ops.mul (invSafe ops (v i)) (v j)

/-- Projective equality test between two vectors over `𝔽_q`. -/
def projEqB (ops : F2qOps q) (u v : Fin n → Fin q) : Bool :=
  decide (projNormVec ops u = projNormVec ops v)

theorem projEqB_refl (ops : F2qOps q) (u : Fin n → Fin q) : projEqB ops u u = true := by
  simp [projEqB]

/-- Test whether `v` is the canonical projective representative of a nonzero line (first nonzero
coordinate equals `ops.one`). -/
def isProjCanon (ops : F2qOps q) (v : Fin n → Fin q) : Bool :=
  match (List.finRange n).find? fun i => decide (v i ≠ ops.zero) with
  | none => false
  | some i => decide (v i = ops.one)

/-- Enumerate canonical projective representatives of all singular points `S = { [v] : Q(v) = 0 }`. -/
def enumSVecs (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q) : List (Fin n → Fin q) :=
  (allVecs q n).filter fun v =>
    isProjCanon ops v && decide (evalQuadF2q ops qMat v = ops.zero)

theorem mem_enumSVecs_iff (ops : F2qOps q) (hq : 0 < q) {qMat : Fin n → Fin n → Fin q}
    {v : Fin n → Fin q} :
    v ∈ enumSVecs ops qMat ↔
      isProjCanon ops v = true ∧ evalQuadF2q ops qMat v = ops.zero := by
  simp only [enumSVecs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_allVecs hq v, h⟩⟩

/-- The adjacency matrix of the orthogonality relation on the singular point set `S_c` (irreflexive
`i ≠ j ∧ B(s_i, s_j) = 0`), as a Boolean matrix of size `S × S`. -/
def buildAdjS (ops : F2qOps q) {S : ℕ} (qMat : Fin n → Fin n → Fin q)
    (sReps : Fin S → Fin n → Fin q) : List (List Bool) :=
  (List.finRange S).map fun i => (List.finRange S).map fun j =>
    decide (i ≠ j) && decide (evalPolarF2q ops qMat (sReps i) (sReps j) = ops.zero)

theorem buildAdjS_length (ops : F2qOps q) {qMat : Fin n → Fin n → Fin q}
    {S : ℕ} (sReps : Fin S → Fin n → Fin q) : (buildAdjS ops qMat sReps).length = S := by
  simp [buildAdjS]

/-- The test used by `buildTransvAct`: is the representative `t` projectively equivalent to
`t_w(s)`? -/
def transvRepTest (ops : F2qOps q) {N₁ S n : ℕ} (qMat : Fin n → Fin n → Fin q)
    (n1Vecs : List (Fin n → Fin q)) (sReps : Fin S → Fin n → Fin q) (w : Fin N₁) (s : Fin S) :
    Fin S → Bool :=
  fun t => projEqB ops (sReps t)
    (transvF2q ops qMat (n1Vecs.getD w.1 (fun _ => ops.zero)) (sReps s))

/-- The transversal action of the norm-one vectors on the singular points: `w ∈ N₁` sends the
class of `s` to the class of `t_w(s) = s + B(s, w) w`, located by a search through the
representatives. If the transvected point is not represented, the class is left fixed. -/
def buildTransvAct (ops : F2qOps q) {N₁ S n : ℕ} (qMat : Fin n → Fin n → Fin q)
    (n1Vecs : List (Fin n → Fin q)) (sReps : Fin S → Fin n → Fin q) : Fin N₁ → Fin S → Fin S :=
  fun w s => ((List.finRange S).find? (transvRepTest ops qMat n1Vecs sReps w s)).getD s

/-- Specification of the transversal action up to projective equivalence. -/
theorem buildTransvAct_proj_spec (ops : F2qOps q) {N₁ S n : ℕ} {qMat : Fin n → Fin n → Fin q}
    {n1Vecs : List (Fin n → Fin q)} {sReps : Fin S → Fin n → Fin q} {w : Fin N₁} {s : Fin S}
    (h : ∃ t : Fin S, projEqB ops (sReps t)
      (transvF2q ops qMat (n1Vecs.getD w.1 (fun _ => ops.zero)) (sReps s)) = true) :
    projEqB ops (sReps (buildTransvAct ops qMat n1Vecs sReps w s))
      (transvF2q ops qMat (n1Vecs.getD w.1 (fun _ => ops.zero)) (sReps s)) = true := by
  obtain ⟨t, ht⟩ := h
  have hsome : ((List.finRange S).find? (transvRepTest ops qMat n1Vecs sReps w s)).isSome := by
    rw [List.find?_isSome]
    exact ⟨t, List.mem_finRange t, ht⟩
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 hsome
  have hpred : transvRepTest ops qMat n1Vecs sReps w s t' = true := List.find?_some ht'
  have hval : buildTransvAct ops qMat n1Vecs sReps w s = t' := by
    unfold buildTransvAct
    rw [ht']
    rfl
  rw [hval]
  exact hpred

/-- Specification of the transversal action when the transvected vector equals a representative
on the nose. -/
theorem buildTransvAct_spec (ops : F2qOps q) {N₁ S n : ℕ} {qMat : Fin n → Fin n → Fin q}
    {n1Vecs : List (Fin n → Fin q)} {sReps : Fin S → Fin n → Fin q} {w : Fin N₁} {s : Fin S}
    (h : ∃ t : Fin S, sReps t =
      transvF2q ops qMat (n1Vecs.getD w.1 (fun _ => ops.zero)) (sReps s)) :
    projEqB ops (sReps (buildTransvAct ops qMat n1Vecs sReps w s))
      (transvF2q ops qMat (n1Vecs.getD w.1 (fun _ => ops.zero)) (sReps s)) = true := by
  obtain ⟨t, ht⟩ := h
  exact buildTransvAct_proj_spec ops ⟨t, by simp [projEqB, ht]⟩

end Enumeration

/-! ## 6. The `K_{SN}` Assembly -/

section KSNAssembly

/-- Closed-form sufficient working precision for `orth2fKSNDicksonSLPP`, from
`mProjTschirnhausPrecBound` and the measure bounds on the Berkowitz determinant SLPs of
`mProjKSNRingEntries`. -/
def orth2fKSNPrecBound (d : Orth2fKSNData) (M_bits : ℕ) : ℕ :=
  let D := d.d₀ + d.dS
  let rr := d.ψ.length
  let Bψ := (d.ψ.map bitLen).foldr max 2
  let cb := ringEntryConstBits (mProjKSNRingEntries rr d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS)
  let Gbase := D ^ 2 * rr + 4 * D ^ 2 * rr * d.S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4
  let P_depth_ub := 1 + d.S * (d.S * (2 * d.S + 3) + 1) + Gbase + 1
  let P_size_ub := 3 + d.S * (d.S * (2 * d.S + 3) + 1) + d.S * (2 * d.S + 1) +
    (Gbase + cb + Bψ * Gbase) + 2
  let P_deg_ub := max (2 * d.S + 3) (((D + 1) ^ 2 * (2 + d.S + 3 * rr + D + 6) + 2) * (2 * d.S + 4))
  mProjTschirnhausPrecBound D d.S M_bits P_size_ub P_deg_ub P_depth_ub

/-- The `K_{SN}` data assembled from an `Orth2fInput`: the Bose–Mesner dimensions
`d₀, d_S, |S|` computed from `orthD0/orthDS/orthSCard`, the enumerated norm-one vectors `N₁` and
the transversal action on `S_c`, and the caller's `M_proj` blocks and Tschirnhaus point. -/
def orth2fKSNDataOf (inp : Orth2fInput) : Orth2fKSNData where
  m₀ := inp.m₀
  q := inp.q
  ε := inp.ε
  d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  S := (orthSCard inp.m₀ inp.q inp.ε).toNat
  N₁ := (enumN1Vecs inp.ops inp.qMat).length
  n1Vecs := enumN1Vecs inp.ops inp.qMat
  transvAct := buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
    (fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero))
  ψ := inp.ψ
  B₁ := inp.B₁
  Wθ := inp.Wθ
  VS := inp.VS
  z₀ := inp.z₀

/-- Validate an `Orth2fInput` for `PΩ^ε_{2m₀}(2^f)` (`3 ≤ m₀`, even `q ≥ 2`, `ε ∈ {1, -1}`, a
non-empty cyclotomic modulus, and matching `M_proj` block dimensions) and return the assembled
data. -/
def orth2fKSNBuildP (inp : Orth2fInput) : GProg (Option Orth2fKSNData) := do
  stepsP ((enumN1Vecs inp.ops inp.qMat).length + inp.B₁.length + inp.Wθ.length + inp.VS.length +
    (orthSCard inp.m₀ inp.q inp.ε).toNat + 1)
  if decide (3 ≤ inp.m₀) && decide (2 ≤ inp.q) && (inp.q % 2 == 0) &&
      (inp.ε == 1 || inp.ε == -1) && decide (1 ≤ inp.ψ.length) &&
      (inp.B₁.length == (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) &&
      (inp.Wθ.length == (orthD0 inp.m₀ inp.q inp.ε).toNat) &&
      (inp.VS.length == (orthDS inp.m₀ inp.q inp.ε).toNat) then
    pure (some (orth2fKSNDataOf inp))
  else
    pure none

/-- Soundness of `orth2fKSNBuildP`: a successful run returns exactly the assembled data and
certifies the validated structural conditions. -/
theorem orth2fKSNBuildP_sound {O : GOracle} {inp : Orth2fInput} {data : Orth2fKSNData}
    (hrun : (orth2fKSNBuildP inp).run O = some data) :
    data = orth2fKSNDataOf inp ∧ 3 ≤ inp.m₀ ∧ 2 ≤ inp.q ∧ 2 ∣ inp.q ∧
      (inp.ε = 1 ∨ inp.ε = -1) ∧ 1 ≤ inp.ψ.length ∧
      inp.B₁.length = (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat ∧
      inp.Wθ.length = (orthD0 inp.m₀ inp.q inp.ε).toNat ∧
      inp.VS.length = (orthDS inp.m₀ inp.q inp.ε).toNat := by
  unfold orth2fKSNBuildP at hrun
  rw [Prog.run_bind] at hrun
  split_ifs at hrun with hcond
  · have hdata : orth2fKSNDataOf inp = data := by
      simpa only [Prog.run_pure', Option.some.injEq] using hrun
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨hm, hq⟩, hqeven⟩, hε⟩, hψ⟩, hB₁⟩, hWθ⟩, hVS⟩ := hcond
    exact ⟨hdata.symm, hm, hq, Nat.dvd_of_mod_eq_zero hqeven, hε, hψ, hB₁, hWθ, hVS⟩
  · exact absurd hrun (by simp)

/-- Completeness of `orth2fKSNBuildP`: valid input data produces some assembled data. -/
theorem orth2fKSNBuildP_complete {O : GOracle} (inp : Orth2fInput) (hm : 3 ≤ inp.m₀)
    (hq : 2 ≤ inp.q) (hqeven : 2 ∣ inp.q) (hε : inp.ε = 1 ∨ inp.ε = -1)
    (hψ : 1 ≤ inp.ψ.length)
    (hB₁ : inp.B₁.length = (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
    (hWθ : inp.Wθ.length = (orthD0 inp.m₀ inp.q inp.ε).toNat)
    (hVS : inp.VS.length = (orthDS inp.m₀ inp.q inp.ε).toNat) :
    ∃ data, (orth2fKSNBuildP inp).run O = some data := by
  unfold orth2fKSNBuildP
  rw [Prog.run_bind]
  have hcond : (decide (3 ≤ inp.m₀) && decide (2 ≤ inp.q) && (inp.q % 2 == 0) &&
      (inp.ε == 1 || inp.ε == -1) && decide (1 ≤ inp.ψ.length) &&
      (inp.B₁.length == (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) &&
      (inp.Wθ.length == (orthD0 inp.m₀ inp.q inp.ε).toNat) &&
      (inp.VS.length == (orthDS inp.m₀ inp.q inp.ε).toNat)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hm, hq⟩, Nat.mod_eq_zero_of_dvd hqeven⟩, hε⟩, hψ⟩, hB₁⟩, hWθ⟩, hVS⟩
  rw [if_pos hcond]
  exact ⟨_, rfl⟩

/-- The `K_{SN}`-coupled `M_proj` Dickson-SLP family of the bridge: delegates to
`mProjKSNTschirnhausP` with the precision bound `orth2fKSNPrecBound`. -/
def orth2fKSNDicksonSLPP {n : ℕ} (d : Orth2fKSNData) (pts : List (SLP n))
    (yApprox : List (ℚ × ℚ)) (M_bits : ℕ) : GProg (List ℤ × List (SLP n)) :=
  mProjKSNTschirnhausP d.d₀ d.dS d.S d.N₁ d.transvAct d.ψ d.B₁ d.Wθ d.VS pts d.z₀ yApprox
    (orth2fKSNPrecBound d M_bits)

/-- Evaluation of the bridge: the `j`-th returned SLP evaluates the `j`-th coefficient of
`det M_proj` composed with the Tschirnhaus transform, at the algebraic point `α` of `ψ`. -/
theorem orth2fKSNDicksonSLPP_eval {n : ℕ} (O : GOracle) (d : Orth2fKSNData)
    (hψ : 1 ≤ d.ψ.length) (hB₁ : d.B₁.length = d.d₀ + d.dS) (hWθ : d.Wθ.length = d.d₀)
    (hVS : d.VS.length = d.dS) (hinv : ∀ w s, d.transvAct w (d.transvAct w s) = s)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ) (α : ℂ)
    (hα : Polynomial.aeval α (monicPolyOfList d.ψ) = 0) :
    let res := (orth2fKSNDicksonSLPP d pts yApprox M_bits).run O
    res.1.length = d.S ∧ res.2.length = d.ψ.length ∧
      ∀ x : Fin n → ℂ, ∑ j : Fin d.ψ.length, ((res.2.getD j.1 ⟨[]⟩).eval x) * α ^ j.1 =
        (mProjKSNMatrix d.transvAct (mProjB1Mat (d.d₀ + d.dS) d.S d.B₁)
          (mProjKSNWθMat d.ψ.length d.d₀ d.N₁ d.Wθ α) (mProjVSMat d.dS d.S d.VS)
          (fun s => ∑ k : Fin d.S, (res.1.getD k.1 0 : ℂ) * ((pts.getD s.1 ⟨[]⟩).eval x) ^ k.1)).det :=
  mProjKSNTschirnhausP_eval O d.transvAct hinv d.ψ hψ d.B₁ d.Wθ d.VS hB₁ hWθ hVS pts d.z₀ yApprox
    (orth2fKSNPrecBound d M_bits) α hα

end KSNAssembly

/-! ## 7. Computability Audit and Smoke Tests -/

section ComputabilityChecks

/-- `𝔽₂` with its field operations. -/
def f2qOps2 : F2qOps 2 where
  zero := 0
  one := 1
  add := fun x y => x + y
  mul := fun x y => x * y
  inv := fun x => x
  add_comm := by decide
  add_assoc := by decide
  add_zero := by decide
  add_self := by decide
  mul_comm := by decide
  mul_assoc := by decide
  mul_one := by decide
  mul_zero := by decide
  left_distrib := by decide
  zero_ne_one := by decide

/-- The Gram matrix of the hyperbolic form `x₀x₁ + x₂x₃` on `𝔽₂⁴` (`O^+(4,2)`). -/
def quadPlus42 : Fin 4 → Fin 4 → Fin 2 :=
  fun i j => if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0

/-- The Gram matrix of the form `x₀x₁ + x₂x₃ + (x₄² + x₄x₅ + x₅²)` on `𝔽₂⁶` (`O^-(6,2)`). -/
def quadMinus62 : Fin 6 → Fin 6 → Fin 2 :=
  fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨
      (i = 5 ∧ j = 5) then 1 else 0

/-- Smoke-test input for `O^+(4,2)`. -/
def testInputPlus42 : Orth2fInput where
  m₀ := 2
  q := 2
  ε := 1
  ops := f2qOps2
  qMat := quadPlus42
  ψ := cycPsi 3
  sReps := enumSVecs f2qOps2 quadPlus42
  B₁ := []
  Wθ := []
  VS := []
  z₀ := []

/-- Smoke-test input for `O^-(6,2)`. -/
def testInputMinus62 : Orth2fInput where
  m₀ := 3
  q := 2
  ε := -1
  ops := f2qOps2
  qMat := quadMinus62
  ψ := cycPsi 3
  sReps := enumSVecs f2qOps2 quadMinus62
  B₁ := []
  Wθ := []
  VS := []
  z₀ := []

#assert_computable smallestOddPrimeDivFrom smallestOddPrimeDiv cycPsi cycPowVec findIrredC0From
  findIrredC0 f2q2Mul f2q2Norm f2q2One f2q2Pow muTest findMuGeneratorFrom findMuGenerator
  buildThetaTable dotF2q evalQuadF2q evalPolarF2q transvF2q allVecs invSafe checkF2qOps
  projNormVec projEqB isProjCanon enumSVecs enumN1Vecs buildAdjS buildTransvAct
  orth2fKSNPrecBound orth2fKSNDataOf orth2fKSNBuildP orth2fKSNDicksonSLPP f2qOps2
  quadPlus42 quadMinus62 testInputPlus42 testInputMinus62

end ComputabilityChecks

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

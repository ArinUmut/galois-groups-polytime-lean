import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Geometry.Dispatch
import GaloisGroups.E2E.Geometry.CompAff7
import GaloisGroups.E2E.Geometry.Y2
import GaloisGroups.E2E.Three.Checks
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.FieldForms

/-!
# `F3.cl b = 1` Recognition Program, Model, and Subfamily Predicate (`F3ClB1Recog/Prog.lean`)

Computable `V1–V3` recognizer `f3ClB1RecogP` together with:
* `F3ClB1Kind`, `F3ClB1Model`, `AffCoords`, `extractAffGeom3?`, `extractAffGeom2?`,
  `g0OrbitOf`, `candidateOrbits`, `tryAllCands?`, `f3ClB1RecogP`;
* `VTrans`, `IsF3ClB1Gal`, `F3ClB1Model.Valid`, `F3ClB1Model.valid_implies_isF3ClB1Gal`,
  `valid_implies_isF3ClB1Gal`;
* `factorPrimePow?_sound`, `factorPrimePow?_complete`, `divisorsOf_mem`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive Equiv

/-! ### 1. Subfamily tag and recognition output model -/

/-- Classical `F3.cl b = 1` subfamily tag. -/
inductive F3ClB1Kind where
  | orth
  | unitary
  deriving DecidableEq, Repr

/-- Verified computable model returned by `f3ClB1RecogP`. -/
structure F3ClB1Model (n : ℕ) where
  kind : F3ClB1Kind
  p : ℕ
  fDeg : ℕ
  a0 : ℕ
  q : ℕ
  q0 : ℕ
  ops : FFOps q
  frob : Fin q → Fin q
  origin : Fin n
  coord : Fin n → Fin a0 → Fin q
  uncoord : (Fin a0 → Fin q) → Fin n
  gensV : List (Equiv.Perm (Fin n))
  qMat : Fin a0 → Fin a0 → Fin q
  hMat : Fin a0 → Fin a0 → Fin q
  singOrb : List (Fin n)

/-! ### 2. Prime-power decomposition and divisors -/

/-- Bounded search for the smallest divisor `≥ 2` of `n`. -/
def smallestDivAux (n k : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if n % k == 0 then k else smallestDivAux n (k + 1) fuel

/-- Strip powers of `p` from `n`, returning `(exponent, cofactor)`. -/
def stripPowAux (p : ℕ) (n acc : ℕ) : ℕ → ℕ × ℕ
  | 0 => (acc, n)
  | fuel + 1 =>
    if 2 ≤ p ∧ n % p == 0 then stripPowAux p (n / p) (acc + 1) fuel
    else (acc, n)

/-- Factor `n ≥ 2` as `some (p, d)` with `p` prime and `n = p ^ d`, or `none`. -/
def factorPrimePow? (n : ℕ) : Option (ℕ × ℕ) :=
  if n < 2 then none
  else
    let p := smallestDivAux n 2 n
    let (d, rem) := stripPowAux p n 0 n
    if rem == 1 && 1 ≤ d then some (p, d) else none

/-- Positive divisors of `d`. -/
def divisorsOf (d : ℕ) : List ℕ :=
  ((List.range d).map (· + 1)).filter fun f => d % f == 0

/-! ### 3. Coordinate utilities (`uncoord`, `gensV`, `affOnLineB`) -/

/-- Mixed-radix integer encoding of `v : Fin a0 → Fin q` in `[0, q^a0)`. -/
def vecToNat (q a0 : ℕ) (v : Fin a0 → Fin q) : ℕ :=
  (List.finRange a0).foldl (fun acc i => acc * q + (v i).1) 0

/-- Mixed-radix integer decoding of `m` in `[0, q^a0)` to `Fin a0 → Fin q`. -/
def natToVec {q : ℕ} (hq : 0 < q) (a0 : ℕ) (m : ℕ) : Fin a0 → Fin q :=
  fun i => ⟨(m / q ^ (a0 - 1 - i.1)) % q, Nat.mod_lt _ hq⟩

/-- Build inverse coordinate map on `Fin n` (`0 < n`), verifying surjectivity of `vecToNat ∘ coord`. -/
def buildUncoord? (n : ℕ) (hn : 0 < n) (q a0 : ℕ) (coord : Fin n → Fin a0 → Fin q) :
    Option ((Fin a0 → Fin q) → Fin n) :=
  let init : Array (Option (Fin n)) := Array.replicate n none
  let filled := (List.finRange n).foldl (fun (arr : Array (Option (Fin n))) x =>
    let idx := vecToNat q a0 (coord x)
    if idx < n then arr.set! idx (some x) else arr) init
  if (List.finRange n).all (fun i =>
      match filled.getD i.1 none with
      | some x => vecToNat q a0 (coord x) == i.1
      | none => false) then
    let tbl : Array (Fin n) := Array.ofFn fun i : Fin n =>
      (filled.getD i.1 none).getD i
    some fun v => tbl.getD (vecToNat q a0 v) ⟨0, hn⟩
  else none

/-- Translation permutations `x ↦ coord⁻¹(coord x + c • e_i)` for `i : Fin a0, c : Fin q`. -/
def mkGensV {n q a0 : ℕ} (ops : FFOps q) (coord : Fin n → Fin a0 → Fin q)
    (uncoord : (Fin a0 → Fin q) → Fin n) : List (Equiv.Perm (Fin n)) :=
  (List.finRange a0).flatMap fun i =>
    (List.finRange q).map fun c =>
      Geometry.permOfFun (fun x => uncoord (fun j => if j == i then ops.add (coord x j) c else coord x j))

/-- Computable `AffOnLine` check on `Fin a0 → Fin q` over `ops : FFOps q`. -/
def affOnLineB (q a0 : ℕ) (ops : FFOps q) (u v w : Fin a0 → Fin q) : Bool :=
  match (List.finRange a0).find? fun i => u i != v i with
  | none => (List.finRange a0).all fun j => w j == u j
  | some i =>
    let c := ops.div (ops.sub (w i) (u i)) (ops.sub (v i) (u i))
    (List.finRange a0).all fun j =>
      w j == ops.add (u j) (ops.mul c (ops.sub (v j) (u j)))

/-! ### 4. Affine coordinate extraction (`q ≥ 3` via `Geometry`, `q = 2` via `Three.Checks`) -/

/-- Coordinatization bundle extracted before solving for `Q` or `h`. -/
structure AffCoords (n q a0 : ℕ) where
  ops : FFOps q
  origin : Fin n
  coord : Fin n → Fin a0 → Fin q
  uncoord : (Fin a0 → Fin q) → Fin n

/-- Extract `FFOps q` and affine coordinates for `q ≥ 3` from `3`-set orbit data `out3`. -/
def extractAffGeom3? {n : ℕ} (hn : 0 < n) (q a0 : ℕ)
    (out3 : List (List (Finset (Fin n)))) : Option (AffCoords n q a0) :=
  if _hq : q < 3 then none
  else if _ha : a0 < 3 then none
  else
    let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    let Lb := Geometry.lineB out3
    let k := a0 - 2
    let bs := Geometry.gseq Lb
    let o := Geometry.affO bs
    let LbHat := Geometry.LHatB Lb o
    let F := Geometry.affFrame Lb bs k
    let bList := Geometry.baseList LbHat F
    if _hlen : bList.length ≠ q then none
    else
      let idxOf : Fin (Geometry.hatN Lb o) → Option (Fin q) := fun z =>
        let idx := bList.findIdx (· == z)
        if h : idx < q then some ⟨idx, h⟩ else none
      let getB : Fin q → Fin (Geometry.hatN Lb o) := fun i =>
        bList[i.1]'(by omega)
      match idxOf (Geometry.zeroP F), idxOf (Geometry.oneP F) with
      | some z0, some z1 =>
        let closedAdd := (List.finRange q).all fun i => (List.finRange q).all fun j =>
          (idxOf (Geometry.addP LbHat F (getB i) (getB j))).isSome
        let closedMul := (List.finRange q).all fun i => (List.finRange q).all fun j =>
          (idxOf (Geometry.mulP LbHat F (getB i) (getB j))).isSome
        if !(closedAdd && closedMul) then none
        else
          let addFn : Fin q → Fin q → Fin q := fun i j =>
            (idxOf (Geometry.addP LbHat F (getB i) (getB j))).getD z0
          let mulFn : Fin q → Fin q → Fin q := fun i j =>
            (idxOf (Geometry.mulP LbHat F (getB i) (getB j))).getD z0
          let negFn : Fin q → Fin q := fun i =>
            ((List.finRange q).find? fun j => addFn i j == z0).getD z0
          let invFn : Fin q → Fin q := fun i =>
            ((List.finRange q).find? fun j => mulFn i j == z1).getD z0
          let ops : FFOps q := ⟨z0, z1, addFn, negFn, mulFn, invFn⟩
          if !checkFieldOps q ops then none
          else
            let allInB := (List.finRange n).all fun x => (List.finRange a0).all fun j =>
              (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).isSome
            if !allInB then none
            else
              let coord : Fin n → Fin a0 → Fin q := fun x j =>
                (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).getD z0
              if !(List.finRange a0).all (fun j => coord o j == ops.zero) then none
              else
                match buildUncoord? n hn q a0 coord with
                | none => none
                | some uncoord =>
                  let lineMatch := (List.finRange n).all fun x =>
                    (List.finRange n).all fun y =>
                      (List.finRange n).all fun z =>
                        Lb x y z == affOnLineB q a0 ops (coord x) (coord y) (coord z)
                  if !lineMatch then none
                  else some ⟨ops, o, coord, uncoord⟩
      | _, _ => none

/-- Collect unique `(x, y, z) ↦ w` completions within a single sorted `4`-tuple orbit. -/
def singlesInSortedOrb {n : ℕ} (key : (Fin 4 ↪ Fin n) → ℕ) :
    List (Fin 4 ↪ Fin n) → List (ℕ × Fin n)
  | [] => []
  | t :: rest =>
    let rec go (curK : ℕ) (curW : Fin n) (ok : Bool)
        (acc : List (ℕ × Fin n)) : List (Fin 4 ↪ Fin n) → List (ℕ × Fin n)
      | [] => if ok then (curK, curW) :: acc else acc
      | s :: ts =>
        let ks := key s
        if ks == curK then go curK curW (ok && s 3 == curW) acc ts
        else
          let acc' := if ok then (curK, curW) :: acc else acc
          go ks (s 3) true acc' ts
    go (key t) (t 3) true [] rest

/-- Construct completion table `W : Fin n → Fin n → Fin n → Fin n` from `4`-tuple orbits `o4`. -/
def mkWFromO4 {n : ℕ} (hn : 0 < n) (o4 : List (List (Fin 4 ↪ Fin n))) :
    Fin n → Fin n → Fin n → Fin n :=
  let key : (Fin 4 ↪ Fin n) → ℕ := fun t => (t 0).1 * n * n + (t 1).1 * n + (t 2).1
  let dflt : Fin n := ⟨0, hn⟩
  let init : Array (Nat × Fin n) := Array.replicate (n * n * n) (0, dflt)
  let cand := o4.foldl (fun (arr : Array (Nat × Fin n)) orb =>
    let sorted := orb.mergeSort (fun a b => key a ≤ key b)
    let singles := singlesInSortedOrb key sorted
    singles.foldl (fun (arr2 : Array (Nat × Fin n)) (k, w) =>
      if k < arr2.size then
        let st := arr2.getD k (0, dflt)
        if st.1 == 0 then arr2.set! k (1, w)
        else if st.1 == 1 && st.2 != w then arr2.set! k (2, w)
        else arr2
      else arr2) arr) init
  let tbl : Array (Fin n) := cand.map Prod.snd
  fun x y z => tbl.getD (x.1 * n * n + y.1 * n + z.1) dflt

/-- Check `Three.Checks o W` exhaustively on `Fin n`. -/
def checksBool {n : ℕ} (o : Fin n) (W : Fin n → Fin n → Fin n → Fin n) : Bool :=
  (List.finRange n).all fun x =>
    (List.finRange n).all fun y =>
      (List.finRange n).all fun z => decide (CheckAt o W x y z)

/-- Check that every `o4`-orbit containing one affine plane consists solely of affine planes. -/
def allOrb4Preserved {n : ℕ} (o4 : List (List (Fin 4 ↪ Fin n)))
    (W : Fin n → Fin n → Fin n → Fin n) : Bool :=
  o4.all fun orb =>
    !(orb.any fun t => W (t 0) (t 1) (t 2) == t 3) ||
      orb.all fun t => W (t 0) (t 1) (t 2) == t 3

/-- Extract `𝔽₂` affine coordinates for `q = 2, a0 ≥ 15` using `C_* = ∅` and `o4`. -/
def extractAffGeom2? {n : ℕ} (hn : 0 < n) (a0 : ℕ)
    (out3 : List (List (Finset (Fin n)))) (o4 : List (List (Fin 4 ↪ Fin n))) :
    Option (AffCoords n 2 a0) :=
  if a0 < 15 then none
  else if Geometry.cstarNEB out3 then none
  else
    let o : Fin n := ⟨0, hn⟩
    let W := mkWFromO4 hn o4
    if !checksBool o W then none
    else if !allOrb4Preserved o4 W then none
    else
      let B := greedyBasis o W
      if _hLen : B.length ≠ a0 then none
      else
        let uncoord0 : (Fin a0 → Fin 2) → Fin n := fun v =>
          encode o W B (fun i => if (v ⟨i.1, by omega⟩).1 == 0 then 0 else 1)
        let init : Array (Fin a0 → Fin 2) := Array.replicate n (fun _ => 0)
        let coordArr := (List.finRange n).foldl (fun (arr : Array (Fin a0 → Fin 2)) idx =>
          let v := natToVec (q := 2) (by omega) a0 idx.1
          let x := uncoord0 v
          arr.set! x.1 v) init
        let coord : Fin n → Fin a0 → Fin 2 := fun x => coordArr.getD x.1 (fun _ => 0)
        if !(List.finRange n).all (fun x => uncoord0 (coord x) == x) then none
        else if !(List.finRange a0).all (fun j => coord o j == zmod2Ops.zero) then none
        else some ⟨zmod2Ops, o, coord, uncoord0⟩

/-! ### 5. Main `GProg` recognizer `f3ClB1RecogP` -/

/-- Exact `G₀`-orbit of `z0 ≠ origin` reconstructed from `2`-tuple orbits `o2`. -/
def g0OrbitOf {n : ℕ} (origin z0 : Fin n) (o2 : List (List (Fin 2 ↪ Fin n))) : List (Fin n) :=
  (o2.flatMap fun orb =>
    if orb.any fun t => t 0 == origin && t 1 == z0 then
      (orb.filter fun t => t 0 == origin).map fun t => t 1
    else []).dedup

/-- Extract `G₀`-orbits `Z ⊂ V \ {origin}` when every `G₀`-orbit on `V \ {origin}` has
`n ≤ 4 * q * q * |Z|`. -/
def candidateOrbits {n : ℕ} (n_val q : ℕ) (origin : Fin n)
    (o2 : List (List (Fin 2 ↪ Fin n))) : List (List (Fin n)) :=
  let orbsZ := ((List.finRange n).filter (· != origin)).map fun z0 => g0OrbitOf origin z0 o2
  if orbsZ.all fun Z => decide (n_val ≤ 4 * q * q * Z.length) then orbsZ else []

/-- Try all `(kind, fDeg)` candidates on precomputed orbit tables. -/
def tryAllCands? {n : ℕ} (hn : 0 < n) (p d : ℕ)
    (out3 : List (List (Finset (Fin n))))
    (o2 : List (List (Fin 2 ↪ Fin n)))
    (o4? : Option (List (List (Fin 4 ↪ Fin n)))) : Option (F3ClB1Model n) :=
  let cands := divisorsOf d
  cands.findSome? fun fDeg =>
    let a0 := d / fDeg
    let q := p ^ fDeg
    let orthRes : Option (F3ClB1Model n) :=
      if 15 ≤ a0 then
        let coords? : Option (AffCoords n q a0) :=
          if hq2 : q == 2 then
            match o4? with
            | none => none
            | some o4 =>
              let res2 := extractAffGeom2? hn a0 out3 o4
              res2.map fun c => ⟨cast (by simp_all) c.ops, c.origin,
                cast (by simp_all) c.coord, cast (by simp_all) c.uncoord⟩
          else extractAffGeom3? hn q a0 out3
        match coords? with
        | none => none
        | some ac =>
          let zs := candidateOrbits n q ac.origin o2
          zs.findSome? fun Z =>
            match solveOrthForm? ac.ops a0 ac.coord Z with
            | none => none
            | some qMat =>
              some
                { kind := .orth, p := p, fDeg := fDeg, a0 := a0, q := q, q0 := q,
                  ops := ac.ops, frob := id, origin := ac.origin,
                  coord := ac.coord, uncoord := ac.uncoord,
                  gensV := mkGensV ac.ops ac.coord ac.uncoord,
                  qMat := qMat, hMat := fun _ _ => ac.ops.zero, singOrb := Z }
      else none
    match orthRes with
    | some m => some m
    | none =>
      if 14 ≤ a0 ∧ fDeg % 2 == 0 then
        let f0 := fDeg / 2
        let q0 := p ^ f0
        match extractAffGeom3? hn q a0 out3 with
        | none => none
        | some ac =>
          let frob : Fin q → Fin q := fun x => ac.ops.pow x q0
          if !checkFrobAut q ac.ops frob then none
          else
            let zs := candidateOrbits n q ac.origin o2
            zs.findSome? fun Z =>
              match solveUnitaryForm? ac.ops frob a0 ac.coord Z with
              | none => none
              | some hMat =>
                some
                  { kind := .unitary, p := p, fDeg := fDeg, a0 := a0, q := q, q0 := q0,
                    ops := ac.ops, frob := frob, origin := ac.origin,
                    coord := ac.coord, uncoord := ac.uncoord,
                    gensV := mkGensV ac.ops ac.coord ac.uncoord,
                    qMat := fun _ _ => ac.ops.zero, hMat := hMat, singOrb := Z }
      else none

/-- Upper bound for local work inside `f3ClB1RecogP` (polynomial in `n` and orbit sizes). -/
def recogLocalWork (n lenOut3 lenO2 lenO4 : ℕ) : ℕ :=
  (n + 2) ^ 7 + lenOut3 + lenO2 + lenO4

/-- Computable `V1–V3` recognizer for `F3.cl b = 1` (`SU` and `Ω`, `|G| > n^8`).

Uncharged local steps:
* prime-power factorization `factorPrimePow? f.natDegree` and divisor enumeration;
* `extractAffGeom3?` / `extractAffGeom2?` finite-field extraction, coordinate lookup, and
  line/plane verification;
* `candidateOrbits` filtering `o2` and incremental `FFOps`-RREF solvers `solveOrthForm?` /
  `solveUnitaryForm?`;
* `mkGensV` translation permutation list;
all charged by `stepsLinP (recogLocalWork ...)`. -/
def f3ClB1RecogP (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Option (F3ClB1Model f.natDegree)) := do
  let n := f.natDegree
  if _hn : 2 ≤ n then
    match factorPrimePow? n with
    | none => pure none
    | some (p, d) =>
      if d < 14 then pure none
      else do
        let o8 ← Core.landauLabP f a (n ^ 8)
        match o8 with
        | some _ => pure none
        | none => do
          let out3 ← Core.setOrbP f a 3
          let o2 ← tupleOrbFastP f a 2
          let o4? ← if p == 2 ∧ 15 ≤ d then do
              let o4 ← tupleOrbFastP f a 4
              pure (some o4)
            else pure none
          let len4 := match o4? with | none => 0 | some o4 => (o4.map List.length).sum
          stepsLinP (recogLocalWork n (out3.map List.length).sum (o2.map List.length).sum len4)
          pure (tryAllCands? (by omega) p d out3 o2 o4?)
  else pure none

#assert_computable factorPrimePow? divisorsOf buildUncoord? mkGensV affOnLineB
#assert_computable extractAffGeom3? extractAffGeom2? g0OrbitOf candidateOrbits
#assert_computable tryAllCands? f3ClB1RecogP

noncomputable section

/-! ### 6. Public subfamily predicate `IsF3ClB1Gal` and model validity -/

/-- Translation subgroup `{Equiv.addRight v | v : Fin a0 → K}` of `Perm (Fin a0 → K)`. -/
def VTrans (K : Type*) [Field K] (a0 : ℕ) : Subgroup (Perm (Fin a0 → K)) where
  carrier := {π | ∃ v : Fin a0 → K, π = Equiv.addRight v}
  one_mem' := ⟨0, Equiv.ext fun x => (add_zero x).symm⟩
  mul_mem' := by
    rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    exact ⟨v₂ + v₁, Equiv.ext fun x => by simp [add_assoc]⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    exact ⟨-v, Equiv.ext fun x => by simp⟩

/-- Clean subfamily predicate for `F3.cl b = 1` primitive affine Galois groups
(`SU_{a₀}(q₀)` with `a₀ ≥ 14`, and `Ω_{a₀}^ε(q)` with `a₀ ≥ 15`, `|G| > n^8`). -/
def IsF3ClB1Gal (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  let n := f.natDegree
  let G := GalLab f ℓ
  n ^ 8 < Nat.card G ∧
  ((∃ (p f0 a0 : ℕ) (_ : Fact p.Prime), 1 ≤ f0 ∧ 14 ≤ a0 ∧ n = (p ^ (2 * f0)) ^ a0 ∧
      ∃ (σ : GaloisField p (2 * f0) ≃+* GaloisField p (2 * f0))
        (B : (Fin a0 → GaloisField p (2 * f0)) → (Fin a0 → GaloisField p (2 * f0)) →
          GaloisField p (2 * f0)),
        σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧ IsHermitianForm σ B ∧
        ∃ ι : Fin n ≃ (Fin a0 → GaloisField p (2 * f0)),
          let G' := Geometry.tr ι G
          VTrans (GaloisField p (2 * f0)) a0 ≤ G' ∧
          G' ≤ AGammaL (GaloisField p (2 * f0)) (Fin a0 → GaloisField p (2 * f0)) ∧
          SUV (GaloisField p (2 * f0)) (Fin a0 → GaloisField p (2 * f0)) B ≤ G' ∧
          (G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p (2 * f0)))
            (0 : Fin a0 → GaloisField p (2 * f0))) ≤
            GammaUV (GaloisField p (2 * f0)) (Fin a0 → GaloisField p (2 * f0)) B) ∨
   (∃ (p fDeg a0 : ℕ) (_ : Fact p.Prime), 1 ≤ fDeg ∧ 15 ≤ a0 ∧ n = (p ^ fDeg) ^ a0 ∧
      ∃ (Q : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg)),
        (QuadraticMap.polarBilin Q).Nondegenerate ∧
        ∃ ι : Fin n ≃ (Fin a0 → GaloisField p fDeg),
          let G' := Geometry.tr ι G
          VTrans (GaloisField p fDeg) a0 ≤ G' ∧
          G' ≤ AGammaL (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) ∧
          OmegaV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) Q ≤ G' ∧
          (G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p fDeg))
            (0 : Fin a0 → GaloisField p fDeg)) ≤
            GammaOV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) Q))

/-- Full mathematical validity certificate for an `F3ClB1Model f.natDegree` output. -/
def F3ClB1Model.Valid (f : ℤ[X]) (ℓ : Labelling f) (M : F3ClB1Model f.natDegree) : Prop :=
  M.p.Prime ∧ 1 ≤ M.fDeg ∧ M.q = M.p ^ M.fDeg ∧ f.natDegree = M.q ^ M.a0 ∧
  f.natDegree ^ 8 < Nat.card (GalLab f ℓ) ∧
  ∃ (_ : Fact M.p.Prime),
    ∃ (ρ : Equiv (Fin M.q) (GaloisField M.p M.fDeg)),
      ρ M.ops.zero = 0 ∧ ρ M.ops.one = 1 ∧
      (∀ x y, ρ (M.ops.add x y) = ρ x + ρ y) ∧
      (∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y) ∧
      ∃ (ι : Fin f.natDegree ≃ (Fin M.a0 → GaloisField M.p M.fDeg)),
        (∀ x j, ι x j = ρ (M.coord x j)) ∧
        (∀ v, M.uncoord v = ι.symm (fun j => ρ (v j))) ∧
        M.coord M.origin = (fun _ => M.ops.zero) ∧
        genGroup M.gensV = Geometry.tr ι.symm (VTrans (GaloisField M.p M.fDeg) M.a0) ∧
        let G' := Geometry.tr ι (GalLab f ℓ)
        let G₀ := G' ⊓ MulAction.stabilizer (Perm (Fin M.a0 → GaloisField M.p M.fDeg))
          (0 : Fin M.a0 → GaloisField M.p M.fDeg)
        VTrans (GaloisField M.p M.fDeg) M.a0 ≤ G' ∧
        G' ≤ AGammaL (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) ∧
        match M.kind with
        | .orth =>
          15 ≤ M.a0 ∧
          let Q := quadFormOfMat ρ M.qMat
          (QuadraticMap.polarBilin Q).Nondegenerate ∧
          OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) Q ≤ G₀ ∧
          ((OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) Q).subgroupOf G₀).Normal ∧
          G₀ ≤ GammaOV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) Q
        | .unitary =>
          14 ≤ M.a0 ∧ ∃ f0 : ℕ, 1 ≤ f0 ∧ M.fDeg = 2 * f0 ∧ M.q0 = M.p ^ f0 ∧
          ∃ (σ : GaloisField M.p M.fDeg ≃+* GaloisField M.p M.fDeg),
            σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧
            (∀ x, σ (ρ x) = ρ (M.frob x)) ∧
            let B := hermFormOfMat σ ρ M.hMat
            IsHermitianForm σ B ∧
            SUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) B ≤ G₀ ∧
            ((SUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) B).subgroupOf G₀).Normal ∧
            G₀ ≤ GammaUV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg) B

theorem F3ClB1Model.valid_implies_isF3ClB1Gal {f : ℤ[X]} {ℓ : Labelling f}
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) : IsF3ClB1Gal f ℓ := by
  rcases M with ⟨kind, p, fDeg, a0, q, q0, ops, frob, origin, coord, uncoord, gensV, qMat, hMat, singOrb⟩
  obtain ⟨hp, hfDeg, hq, hn, hLarge, hFact, ρ, _, _, _, _, ι, _, _, _, _, hVT, hAGL, hKind⟩ := hV
  dsimp only at *
  refine ⟨hLarge, ?_⟩
  cases kind with
  | orth =>
    dsimp only at hKind
    obtain ⟨ha0, hN, hOm, _, hGam⟩ := hKind
    exact Or.inr ⟨p, fDeg, a0, hFact, hfDeg, ha0, hn.trans (hq ▸ rfl),
      _, hN, ι, hVT, hAGL, hOm.trans inf_le_left, hGam⟩
  | unitary =>
    dsimp only at hKind
    obtain ⟨ha0, f0, hf0, hf2, _, σ, hσσ, hσne, _, hHerm, hSU, _, hGam⟩ := hKind
    subst hf2
    exact Or.inl ⟨p, f0, a0, hFact, hf0, ha0, hn.trans (hq ▸ rfl),
      σ, _, hσσ, hσne, hHerm, ι, hVT, hAGL, hSU.trans inf_le_left, hGam⟩

/-- Unqualified alias for `F3ClB1Model.valid_implies_isF3ClB1Gal`. -/
theorem valid_implies_isF3ClB1Gal {f : ℤ[X]} {ℓ : Labelling f}
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) : IsF3ClB1Gal f ℓ :=
  F3ClB1Model.valid_implies_isF3ClB1Gal hV

/-! ### 7. Arithmetic helpers (`factorPrimePow?`, `divisorsOf`) -/

private theorem smallestDivAux_spec (n k fuel : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hdiv : ∀ j, 2 ≤ j → j < k → ¬ j ∣ n) (hf : n - k < fuel) :
    (smallestDivAux n k fuel).Prime ∧ smallestDivAux n k fuel ∣ n := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    unfold smallestDivAux
    by_cases hnk : n % k == 0
    · rw [ite_eq_left hnk]
      have hdvd : k ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hnk)
      refine ⟨Nat.prime_def_lt'.2 ⟨hk, fun m hm2 hmk => hdiv m hm2 hmk ∘ (·.trans hdvd)⟩, hdvd⟩
    · rw [ite_eq_right hnk]
      have hndvd : ¬ k ∣ n := fun h => hnk (by simp [Nat.dvd_iff_mod_eq_zero.1 h])
      have hk1 : k + 1 ≤ n := by
        by_contra h
        have hkeq : k = n := by omega
        rw [hkeq] at hndvd
        exact hndvd dvd_rfl
      exact ih (k + 1) (by omega) hk1
        (fun j hj2 hjk => if hj : j = k then hj ▸ hndvd else hdiv j hj2 (by omega)) (by omega)

private theorem stripPowAux_spec (p n acc fuel : ℕ) (hp : 2 ≤ p) (hn : 0 < n) (hf : n ≤ fuel) :
    let res := stripPowAux p n acc fuel
    n * p ^ acc = res.2 * p ^ res.1 ∧ ¬ p ∣ res.2 := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ fuel ih =>
    unfold stripPowAux
    by_cases h : 2 ≤ p ∧ n % p == 0
    · rw [ite_eq_left h]
      have hd : p ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h.2)
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      have hlt : n / p < n := Nat.div_lt_self hn (by omega)
      have hih := ih (n / p) (acc + 1) hdiv_pos (by omega)
      refine ⟨?_, hih.2⟩
      rw [← hih.1, pow_succ', ← mul_assoc, Nat.div_mul_cancel hd]
    · rw [ite_eq_right h]
      exact ⟨rfl, fun hd => h ⟨hp, by simp [Nat.dvd_iff_mod_eq_zero.1 hd]⟩⟩

theorem factorPrimePow?_sound {n p d : ℕ} (h : factorPrimePow? n = some (p, d)) :
    p.Prime ∧ 1 ≤ d ∧ p ^ d = n := by
  unfold factorPrimePow? at h
  split_ifs at h with hn
  dsimp only at h
  have h2n : 2 ≤ n := by omega
  set p0 := smallestDivAux n 2 n
  obtain ⟨hp0, _⟩ := smallestDivAux_spec n 2 n (by omega) h2n (fun _ _ _ => by omega) (by omega)
  have hsp := stripPowAux_spec p0 n 0 n hp0.two_le (by omega) le_rfl
  cases hs : stripPowAux p0 n 0 n with
  | mk d' rem =>
    rw [hs] at hsp
    change (if (stripPowAux p0 n 0 n).2 == 1 && decide (1 ≤ (stripPowAux p0 n 0 n).1)
        then some (p0, (stripPowAux p0 n 0 n).1) else none) = some (p, d) at h
    rw [hs] at h; dsimp only at h; split_ifs at h with hr
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
      dsimp only at hsp
      rw [hr.1, one_mul, pow_zero, mul_one] at hsp
      exact ⟨hp0, hr.2, hsp.1.symm⟩

theorem factorPrimePow?_complete {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    factorPrimePow? (p ^ d) = some (p, d) := by
  have hn2 : 2 ≤ p ^ d := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right hp.pos hd
  unfold factorPrimePow?
  rw [ite_eq_right (by omega : ¬ p ^ d < 2)]; dsimp only
  obtain ⟨hp0, hdvd⟩ := smallestDivAux_spec (p ^ d) 2 (p ^ d) le_rfl hn2 (fun _ _ _ => by omega) (by omega)
  have hp0_eq : smallestDivAux (p ^ d) 2 (p ^ d) = p :=
    (Nat.prime_dvd_prime_iff_eq hp0 hp).1 (hp0.dvd_of_dvd_pow hdvd)
  rw [hp0_eq]
  have hsp := stripPowAux_spec p (p ^ d) 0 (p ^ d) hp.two_le (by omega) le_rfl
  cases hs : stripPowAux p (p ^ d) 0 (p ^ d) with
  | mk d' rem =>
    rw [hs] at hsp; dsimp only at hsp
    rw [pow_zero, mul_one] at hsp
    have hrem_dvd : rem ∣ p ^ d := ⟨p ^ d', by rw [hsp.1]⟩
    have hrem1 : rem = 1 := by
      by_contra hne
      obtain ⟨q, hq, hqrem⟩ := Nat.exists_prime_and_dvd hne
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (hqrem.trans hrem_dvd))
      exact hsp.2 (hqp ▸ hqrem)
    have hd'_eq : d' = d := by
      rw [hrem1, one_mul] at hsp
      exact (Nat.pow_right_injective hp.two_le hsp.1).symm
    subst hrem1; subst hd'_eq
    simp [hd]

theorem divisorsOf_mem {d f : ℕ} (hf : 1 ≤ f) (hd : 1 ≤ d) :
    f ∈ divisorsOf d ↔ f ∣ d := by
  simp only [divisorsOf, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨k, _, rfl⟩, hmod⟩; exact Nat.dvd_of_mod_eq_zero hmod
  · intro hdvd
    have hle : f ≤ d := Nat.le_of_dvd (by omega) hdvd
    exact ⟨⟨f - 1, by omega, by omega⟩, Nat.mod_eq_zero_of_dvd hdvd⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

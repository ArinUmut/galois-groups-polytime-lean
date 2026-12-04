import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Preds
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog
import GaloisGroups.E2E.Geometry.CompP6
import GaloisGroups.E2E.Geometry.Dispatch

/-!
# Projective Polar Coordinatizer, Form Solvers, and Verifier Soundness
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ProjCoord`)

Provides:
1. Computable projective coordinatization via `Geometry.{gFrame, baseList, addP, mulP, zeroP, oneP,
   cvec}` into `PhaseC_HA.FFOps q` + `coord : Fin N → Fin d → Fin q`, verified by `verifyProjCoordsB`.
2. Computable alternating-form RREF solver `solveAltForm?` (odd-`q` / `q = 2` `Sp`), delegation
   to `PhaseD_AS.G5.{buildSympSpaceData?, verifySympSpaceB}` for char-2 `q ≥ 4` `Sp`, and
   ambient projective-space reconstruction `buildAmbientPG_OU?` (Theorems O/U steps (1)–(3)) paired
   with `PhaseC_HA.{solveOrthForm?, solveUnitaryForm?}`.
3. Unified `ProjPolarData`, `verifyProjPolarB`, `buildProjPolarData?` (all computable and verified
   `#assert_computable`).
4. Soundness: `VerifiedProjPolarGeom` and `verifyProjPolarB_geom` (extracting the exact field
   isomorphism `eF`, projective bijection `ιPG`, singular-point bijection `ιS`, and nondegenerate
   classical form `B_sp` / `(σ, B_u)` / `Q_o` with uniqueness for `O` and `U`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable Projective Space Coordinatizer & Form Solvers -/

/-- Double-perp line relation on `Fin M`: for `x ≠ y`, `z ∈ {x, y}^{⊥⊥}`. -/
def buildLineRelM {M : ℕ} (perp : Fin M → Fin M → Bool) (x y z : Fin M) : Bool :=
  if x == y then z == x
  else (List.finRange M).all fun u => !(perp x u && perp y u) || perp z u

/-- Find `d ≥ 9` such that `N * (q - 1) = q ^ d - 1` (`2 ≤ q`), bounded by `N`. -/
def findDimFromPG? (q N : ℕ) : Option ℕ :=
  if q < 2 || N < 4 then none
  else
    let rec go (d qPow fuel : ℕ) : Option ℕ :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if qPow - 1 == N * (q - 1) then
          if 9 ≤ d then some d else none
        else if N * (q - 1) < qPow - 1 then none
        else go (d + 1) (qPow * q) fuel'
    go 1 q (N + 2)

/-- Test whether two vectors over `FFOps q` are nonzero scalar multiples (`u ≠ 0`). -/
def collinOps {q d : ℕ} (ops : PhaseC_HA.FFOps q) (u v : Fin d → Fin q) : Bool :=
  match (List.finRange d).find? fun i => u i != ops.zero with
  | none => false
  | some i0 =>
    v i0 != ops.zero &&
    (List.finRange d).all fun k =>
      ops.mul (v i0) (u k) == ops.mul (u i0) (v k)

/-- Test whether `coord z` lies in the `FFOps q`-span of `coord x` and `coord y`. -/
def onLineOps {q d N : ℕ} (ops : PhaseC_HA.FFOps q) (coord : Fin N → Fin d → Fin q)
    (x y z : Fin N) : Bool :=
  collinOps ops (coord z) (coord x) ||
  collinOps ops (coord z) (coord y) ||
  (List.finRange q).any fun t =>
    collinOps ops (coord z) (fun k => ops.add (coord x k) (ops.mul t (coord y k)))

/-- Exhaustive computable verifier that `(ops, coord)` is a valid coordinatization of
`(Fin N, linePG)` as `PG(d - 1, q)` (`q ≥ 2`, `d ≥ 3`). -/
def verifyProjCoordsB {q d N : ℕ} (ops : PhaseC_HA.FFOps q)
    (linePG : Fin N → Fin N → Fin N → Bool) (coord : Fin N → Fin d → Fin q) : Bool :=
  decide (2 ≤ q) &&
  decide (3 ≤ d) &&
  decide (N * (q - 1) = q ^ d - 1) &&
  PhaseC_HA.checkFieldOps q ops &&
  (List.finRange N).all (fun x => (List.finRange d).any fun k => coord x k != ops.zero) &&
  (List.finRange N).all (fun x => (List.finRange N).all fun y =>
    collinOps ops (coord x) (coord y) == (x == y)) &&
  (List.finRange N).all (fun x => (List.finRange N).all fun y => (List.finRange N).all fun z =>
    linePG x y z == onLineOps ops coord x y z)

/-- Coordinatize `(Fin N, linePG)` as `PG(d - 1, q)` via `Geometry.gFrame` and von Staudt ops,
returning `(ops : FFOps q, coord : Fin N → Fin d → Fin q)` when verified. -/
def coordinatizePG? {N : ℕ} (q d : ℕ) (linePG : Fin N → Fin N → Fin N → Bool) :
    Option (PhaseC_HA.FFOps q × (Fin N → Fin d → Fin q)) :=
  if hN : N = 0 then none
  else if hq : q < 2 then none
  else if hd : d < 3 then none
  else
    haveI : NeZero N := ⟨hN⟩
    let kd := d - 3
    let F := Geometry.gFrame linePG kd
    let base := Geometry.baseList linePG F
    if hlen : base.length = q then
      let toQ : Fin N → Fin q := fun z =>
        let idx := base.idxOf z
        if h : idx < q then ⟨idx, h⟩ else ⟨0, by omega⟩
      let fromQ : Fin q → Fin N := fun a => base[a.1]'(hlen ▸ a.2)
      let zeroQ := toQ (Geometry.zeroP F)
      let oneQ := toQ (Geometry.oneP F)
      let addQ : Fin q → Fin q → Fin q := fun a b =>
        toQ (Geometry.addP linePG F (fromQ a) (fromQ b))
      let mulQ : Fin q → Fin q → Fin q := fun a b =>
        toQ (Geometry.mulP linePG F (fromQ a) (fromQ b))
      let negQ : Fin q → Fin q := fun a =>
        ((List.finRange q).find? fun b => addQ a b == zeroQ).getD zeroQ
      let invQ : Fin q → Fin q := fun a =>
        if a == zeroQ then zeroQ
        else ((List.finRange q).find? fun b => mulQ a b == oneQ).getD zeroQ
      let ops : PhaseC_HA.FFOps q := ⟨zeroQ, oneQ, addQ, negQ, mulQ, invQ⟩
      let coord : Fin N → Fin d → Fin q := fun x k =>
        toQ (Geometry.cvec linePG F x ⟨k.1, by omega⟩)
      if verifyProjCoordsB ops linePG coord then some (ops, coord) else none
    else none

/-- Row of coefficients for `B(u, v) = 0` in the `d * (d - 1) / 2` strictly upper-triangular
unknowns of an alternating bilinear form. -/
def altRow {q d : ℕ} (ops : PhaseC_HA.FFOps q) (sp : List (Fin d × Fin d))
    (u v : Fin d → Fin q) : Array (Fin q) :=
  (sp.map fun (i, j) => ops.sub (ops.mul (u i) (v j)) (ops.mul (u j) (v i))).toArray

/-- Skew-symmetric matrix `aMat` reconstructed from nullspace vector `cVec` indexed by `sp`. -/
def aMatOfVec {q d : ℕ} (ops : PhaseC_HA.FFOps q) (sp : List (Fin d × Fin d))
    (cVec : Array (Fin q)) : Fin d → Fin d → Fin q := fun i j =>
  if i == j then ops.zero
  else if i.1 < j.1 then
    let idx := sp.findIdx fun p => p.1 == i && p.2 == j
    cVec.getD idx ops.zero
  else
    let idx := sp.findIdx fun p => p.1 == j && p.2 == i
    ops.neg (cVec.getD idx ops.zero)

/-- Evaluate bilinear matrix `aMat` at `(u, v)` over `FFOps q`. -/
def evalAltMat {q d : ℕ} (ops : PhaseC_HA.FFOps q)
    (aMat : Fin d → Fin d → Fin q) (u v : Fin d → Fin q) : Fin q :=
  (List.finRange d).foldl (fun acc i =>
    (List.finRange d).foldl (fun acc2 j =>
      ops.add acc2 (ops.mul (aMat i j) (ops.mul (u i) (v j)))) acc) ops.zero

/-- Rows of `aMat` for rank verification. -/
def altRows {q : ℕ} (d : ℕ) (aMat : Fin d → Fin d → Fin q) : List (Array (Fin q)) :=
  (List.finRange d).map fun i => Array.ofFn fun j : Fin d => aMat i j

/-- Check that `aMat` is alternating (`aMat i i = 0`, `aMat i j + aMat j i = 0`). -/
def isAltMatB {q d : ℕ} (ops : PhaseC_HA.FFOps q) (aMat : Fin d → Fin d → Fin q) : Bool :=
  (List.finRange d).all (fun i => aMat i i == ops.zero) &&
  (List.finRange d).all (fun i => (List.finRange d).all fun j =>
    ops.add (aMat i j) (aMat j i) == ops.zero)

/-- Solve for a unique 1-D nondegenerate alternating bilinear form matching `perpS` on `Fin M`. -/
def solveAltForm? {M q d : ℕ} (ops : PhaseC_HA.FFOps q)
    (coord : Fin M → Fin d → Fin q) (perpS : Fin M → Fin M → Bool) :
    Option (Fin d → Fin d → Fin q) :=
  let sp := PhaseC_HA.strictPairs d
  let V := sp.length
  if V == 0 then none
  else
    let perpPairs := (List.finRange M).flatMap fun x =>
      ((List.finRange M).filter fun y => decide (x.1 < y.1) && perpS x y).map fun y => (x, y)
    let pivs := perpPairs.foldl (fun acc p =>
      PhaseC_HA.insertRREF ops V acc (altRow ops sp (coord p.1) (coord p.2))) []
    if pivs.length != V - 1 then none
    else
      match PhaseC_HA.extractNullVec ops V pivs with
      | none => none
      | some cVec =>
        let aMat := aMatOfVec ops sp cVec
        if !isAltMatB ops aMat then none
        else if PhaseC_HA.matRank ops d (altRows d aMat) != d then none
        else if !(List.finRange M).all (fun x => (List.finRange M).all fun y =>
            perpS x y == (evalAltMat ops aMat (coord x) (coord y) == ops.zero)) then none
        else some aMat

/-- Evaluate polarization `polarBilin Q u v` of upper-triangular quadratic matrix `qMat`. -/
def evalPolarQuadMat {q d : ℕ} (ops : PhaseC_HA.FFOps q)
    (qMat : Fin d → Fin d → Fin q) (u v : Fin d → Fin q) : Fin q :=
  (List.finRange d).foldl (fun acc i =>
    (List.finRange d).foldl (fun acc2 j =>
      if i.1 ≤ j.1 then
        ops.add acc2 (ops.mul (qMat i j)
          (ops.add (ops.mul (u i) (v j)) (ops.mul (v i) (u j))))
      else acc2) acc) ops.zero

/-- Evaluate Hermitian sesquilinear form `B(u, v) = ∑_{i, j} frob (u i) * hMat i j * v j`. -/
def evalHermBilinMat {q d : ℕ} (ops : PhaseC_HA.FFOps q) (frob : Fin q → Fin q)
    (hMat : Fin d → Fin d → Fin q) (u v : Fin d → Fin q) : Fin q :=
  (List.finRange d).foldl (fun acc i =>
    (List.finRange d).foldl (fun acc2 j =>
      ops.add acc2 (ops.mul (frob (u i)) (ops.mul (hMat i j) (v j)))) acc) ops.zero

/-- Convert verified `G5.SympSpaceData M` (char-2 `q ≥ 4`) into `PhaseC_HA.FFOps S.q`. -/
def ffOpsOfSymp {M : ℕ} (S : SympSpaceData M) : PhaseC_HA.FFOps S.q where
  zero := S.zeroQ
  one := S.oneQ
  add := S.addT
  neg := id
  mul := S.mulT
  inv := fun a =>
    if a == S.zeroQ then S.zeroQ
    else ((List.finRange S.q).find? fun b => S.mulT a b == S.oneQ).getD S.zeroQ

/-- Standard char-2 symplectic matrix matching `G5.stdSympEven`. -/
def stdSympChar2Mat {q : ℕ} (zeroQ oneQ : Fin q) (m : ℕ) :
    Fin (2 * m) → Fin (2 * m) → Fin q := fun i j =>
  if (i.1 % 2 == 0 && j.1 == i.1 + 1) || (i.1 % 2 == 1 && i.1 == j.1 + 1) then oneQ
  else zeroQ

/-! ## 2. Ambient `PG(V)` Reconstruction from Singular Points (`buildAmbientPG_OU?`) -/

/-- Totally singular line membership on `(Fin M, perpS)`: `x ≠ y`, `x ⊥ y`, and `s ∈ {x, y}^{⊥⊥}`. -/
def tsLineB {M : ℕ} (perpS : Fin M → Fin M → Bool) (x y s : Fin M) : Bool :=
  (x != y) && perpS x y &&
  (List.finRange M).all fun u => !(perpS x u && perpS y u) || perpS s u

/-- One step of totally-singular-line closure on a Boolean subset `A : Fin M → Bool`. -/
def tsCloseStep {M : ℕ} (perpS : Fin M → Fin M → Bool) (A : Fin M → Bool) : Fin M → Bool :=
  fun s =>
    A s || (List.finRange M).any fun a => A a && (List.finRange M).any fun b =>
      a != b && A b && perpS a b && tsLineB perpS a b s

/-- Exact 3-step totally-singular-line closure (Theorems O/U step (2)). -/
def tsClose3 {M : ℕ} (perpS : Fin M → Fin M → Bool) (A : Fin M → Bool) : Fin M → Bool :=
  tsCloseStep perpS (tsCloseStep perpS (tsCloseStep perpS A))

/-- Reconstruct the ambient projective space `(N_pg, allPerps, linePG)` from `(Fin M, perpS)` for
orthogonal and unitary polar spaces (Theorems O/U steps (1)–(3)), placing the `M` singular points
at indices `0, …, M - 1`. -/
def buildAmbientPG_OU? (M : ℕ) (perpS : Fin M → Fin M → Bool) :
    Option (Σ N_pg : ℕ, (Fin N_pg → List (Fin M)) × (Fin N_pg → Fin N_pg → Fin N_pg → Bool)) :=
  if M < 4 then none
  else
    let sPerps : List (List (Fin M)) := (List.finRange M).map fun x => (List.finRange M).filter (perpS x)
    if !sPerps.Nodup then none
    else
      let extraRaw : List (List (Fin M)) :=
        (List.finRange M).flatMap fun x =>
          ((List.finRange M).filter fun z => !perpS x z).flatMap fun z =>
            ((List.finRange M).filter fun w => !perpS x w && !perpS z w).map fun w =>
              let init : Fin M → Bool := fun s => (perpS x s && perpS z s) || (s == w)
              let cl := tsClose3 perpS init
              (List.finRange M).filter cl
      let extraPerps := (extraRaw.filter fun L => !(L ∈ sPerps)).eraseDups
      let allList := sPerps ++ extraPerps
      if !(decide (M ≤ allList.length) && decide (allList.length ≤ M * M) && allList.Nodup) then none
      else
        let N_pg := allList.length
        let allPerps : Fin N_pg → List (Fin M) := fun P => allList[P.1]'P.2
        let linePG : Fin N_pg → Fin N_pg → Fin N_pg → Bool := fun P P' R =>
          if P == P' then R == P
          else (List.finRange M).all fun s =>
            !(decide (s ∈ allPerps P) && decide (s ∈ allPerps P')) || decide (s ∈ allPerps R)
        some ⟨N_pg, allPerps, linePG⟩

/-! ## 3. Unified `ProjPolarData`, `verifyProjPolarB`, and `buildProjPolarData?` -/

/-- Verified projective polar space data for `PSp`, `PSU`, or `PΩ` on `Fin M` (`|S| = M`). -/
structure ProjPolarData (M : ℕ) : Type where
  kind : G4Kind
  p : ℕ
  e : ℕ
  q : ℕ
  q0 : ℕ
  d : ℕ
  N_pg : ℕ
  ops : PhaseC_HA.FFOps q
  frob : Fin q → Fin q
  coordPG : Fin N_pg → Fin d → Fin q
  linePG : Fin N_pg → Fin N_pg → Fin N_pg → Bool
  allPerps : Fin N_pg → List (Fin M)
  formMat : Fin d → Fin d → Fin q
  sympG5? : Option (SympSpaceData M)

/-- Exhaustive computable verifier for `ProjPolarData M` against `(n, M, perpS)`. -/
def verifyProjPolarB (n M : ℕ) (perpS : Fin M → Fin M → Bool) (D : ProjPolarData M) : Bool :=
  decide (4 ≤ M) &&
  decide (M ≤ 6 * n) &&
  decide (M ≤ D.N_pg) &&
  decide (D.N_pg ≤ M * M) &&
  decide (9 ≤ D.d) &&
  (PhaseC_HA.factorPrimePow? D.q == some (D.p, D.e)) &&
  verifyProjCoordsB D.ops D.linePG D.coordPG &&
  match D.kind with
  | .sp =>
    if hNM : D.N_pg = M then
      decide (D.d % 2 = 0) &&
      decide (D.q0 = D.q) &&
      (List.finRange D.N_pg).all (fun x => (List.finRange D.N_pg).all fun y => (List.finRange D.N_pg).all fun z =>
        D.linePG x y z == buildLineRelM perpS ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ ⟨z.1, by omega⟩) &&
      isAltMatB D.ops D.formMat &&
      (PhaseC_HA.matRank D.ops D.d (altRows D.d D.formMat) == D.d) &&
      (List.finRange M).all (fun x => (List.finRange M).all fun y =>
        perpS x y == (evalAltMat D.ops D.formMat (D.coordPG ⟨x.1, by omega⟩)
          (D.coordPG ⟨y.1, by omega⟩) == D.ops.zero)) &&
      (if D.p == 2 && decide (4 ≤ D.q) then
        match D.sympG5? with
        | none => false
        | some S =>
          verifySympSpaceB (6 * n) M perpS (buildLineRelM perpS) S &&
          decide (S.q = D.q) && decide (2 * S.m = D.d)
       else true)
    else false
  | .orth =>
    match buildAmbientPG_OU? M perpS with
    | none => false
    | some ⟨N', perps', line'⟩ =>
      if hN : D.N_pg = N' then
        if hMle : M ≤ D.N_pg then
          let Z_S : List (Fin D.N_pg) := (List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩
          decide (D.q0 = D.q) &&
          (List.finRange D.N_pg).all (fun P => D.allPerps P == perps' ⟨P.1, hN ▸ P.2⟩) &&
          (List.finRange D.N_pg).all (fun P => (List.finRange D.N_pg).all fun P' =>
            (List.finRange D.N_pg).all fun R =>
              D.linePG P P' R == line' ⟨P.1, hN ▸ P.2⟩ ⟨P'.1, hN ▸ P'.2⟩ ⟨R.1, hN ▸ R.2⟩) &&
          (match PhaseC_HA.solveOrthForm? D.ops D.d D.coordPG Z_S with
           | none => false
           | some qMat =>
             (List.finRange D.d).all fun i => (List.finRange D.d).all fun j =>
               qMat i j == D.formMat i j) &&
          (List.finRange D.N_pg).all (fun P =>
            (PhaseC_HA.evalQuadMat D.ops D.d D.formMat (D.coordPG P) == D.ops.zero) == decide (P.1 < M)) &&
          (List.finRange D.N_pg).all (fun P => (List.finRange M).all fun s =>
            decide (s ∈ D.allPerps P) ==
              (evalPolarQuadMat D.ops D.formMat (D.coordPG P) (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩) ==
                D.ops.zero))
        else false
      else false
  | .su =>
    match buildAmbientPG_OU? M perpS with
    | none => false
    | some ⟨N', perps', line'⟩ =>
      if hN : D.N_pg = N' then
        if hMle : M ≤ D.N_pg then
          let Z_S : List (Fin D.N_pg) := (List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩
          decide (D.e % 2 = 0) &&
          decide (D.q0 = D.p ^ (D.e / 2)) &&
          PhaseC_HA.checkFrobAut D.q D.ops D.frob &&
          (List.finRange D.N_pg).all (fun P => D.allPerps P == perps' ⟨P.1, hN ▸ P.2⟩) &&
          (List.finRange D.N_pg).all (fun P => (List.finRange D.N_pg).all fun P' =>
            (List.finRange D.N_pg).all fun R =>
              D.linePG P P' R == line' ⟨P.1, hN ▸ P.2⟩ ⟨P'.1, hN ▸ P'.2⟩ ⟨R.1, hN ▸ R.2⟩) &&
          (match PhaseC_HA.solveUnitaryForm? D.ops D.frob D.d D.coordPG Z_S with
           | none => false
           | some hMat =>
             (List.finRange D.d).all fun i => (List.finRange D.d).all fun j =>
               hMat i j == D.formMat i j) &&
          (List.finRange D.N_pg).all (fun P =>
            (PhaseC_HA.evalHermMat D.ops D.frob D.d D.formMat (D.coordPG P) == D.ops.zero) == decide (P.1 < M)) &&
          (List.finRange D.N_pg).all (fun P => (List.finRange M).all fun s =>
            decide (s ∈ D.allPerps P) ==
              (evalHermBilinMat D.ops D.frob D.formMat (D.coordPG P)
                (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩) == D.ops.zero))
        else false
      else false

/-- Construct all verified `ProjPolarData M` candidates for `(n, M, perpS)`:
1. Char-2 `q ≥ 4` `Sp` via `G5.buildSympSpaceData?` + `G5.verifySympSpaceB`;
2. Odd-`q` and `q = 2` `Sp` via `buildLineRelM` + `coordinatizePG?` + `solveAltForm?`;
3. `O` and `U` via `buildAmbientPG_OU?` + `coordinatizePG?` + `solveOrthForm?` / `solveUnitaryForm?`. -/
def buildProjPolarData? (n M : ℕ) (perpS : Fin M → Fin M → Bool) : List (ProjPolarData M) :=
  if hM : M < 4 then []
  else
    let lineSp := buildLineRelM perpS
    let sPerps : Fin M → List (Fin M) := fun x => (List.finRange M).filter (perpS x)
    -- Branch A: char-2 `q ≥ 4` `Sp` delegated to `G5`.
    let candsG5 : List (ProjPolarData M) :=
      match buildSympSpaceData? perpS lineSp with
      | none => []
      | some S =>
        if verifySympSpaceB (6 * n) M perpS lineSp S then
          match PhaseC_HA.factorPrimePow? S.q with
          | some (p, e) =>
            let ops := ffOpsOfSymp S
            let aMat := stdSympChar2Mat S.zeroQ S.oneQ S.m
            let D : ProjPolarData M :=
              { kind := .sp, p := p, e := e, q := S.q, q0 := S.q, d := 2 * S.m, N_pg := M,
                ops := ops, frob := id, coordPG := S.cvec, linePG := lineSp,
                allPerps := sPerps, formMat := aMat, sympG5? := some S }
            if verifyProjPolarB n M perpS D then [D] else []
          | none => []
        else []
    -- Branch B: odd-`q` or `q = 2` `Sp` via `Geometry.gFrame` + `solveAltForm?`.
    let candsSpGen : List (ProjPolarData M) :=
      let p0 : Fin M := ⟨0, by omega⟩
      let p1 : Fin M := ⟨1, by omega⟩
      let q := ((List.finRange M).filter (lineSp p0 p1)).length - 1
      match PhaseC_HA.factorPrimePow? q, findDimFromPG? q M with
      | some (p, e), some d =>
        if p == 2 && decide (4 ≤ q) then []
        else
          match coordinatizePG? q d lineSp with
          | none => []
          | some (ops, coord) =>
            match solveAltForm? ops coord perpS with
            | none => []
            | some aMat =>
              let D : ProjPolarData M :=
                { kind := .sp, p := p, e := e, q := q, q0 := q, d := d, N_pg := M,
                  ops := ops, frob := id, coordPG := coord, linePG := lineSp,
                  allPerps := sPerps, formMat := aMat, sympG5? := none }
              if verifyProjPolarB n M perpS D then [D] else []
      | _, _ => []
    -- Branch C: `O` and `U` via `buildAmbientPG_OU?` + `coordinatizePG?` + `solve{Orth,Unitary}Form?`.
    let candsOU : List (ProjPolarData M) :=
      match buildAmbientPG_OU? M perpS with
      | none => []
      | some ⟨N_pg, allPerps, linePG⟩ =>
        if hMle : M ≤ N_pg then
          let p0 : Fin N_pg := ⟨0, by omega⟩
          let p1 : Fin N_pg := ⟨1, by omega⟩
          let q := ((List.finRange N_pg).filter (linePG p0 p1)).length - 1
          match PhaseC_HA.factorPrimePow? q, findDimFromPG? q N_pg with
          | some (p, e), some d =>
            match coordinatizePG? q d linePG with
            | none => []
            | some (ops, coord) =>
              let Z_S : List (Fin N_pg) := (List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩
              let candO : List (ProjPolarData M) :=
                match PhaseC_HA.solveOrthForm? ops d coord Z_S with
                | none => []
                | some qMat =>
                  let D : ProjPolarData M :=
                    { kind := .orth, p := p, e := e, q := q, q0 := q, d := d, N_pg := N_pg,
                      ops := ops, frob := id, coordPG := coord, linePG := linePG,
                      allPerps := allPerps, formMat := qMat, sympG5? := none }
                  if verifyProjPolarB n M perpS D then [D] else []
              let candU : List (ProjPolarData M) :=
                if e % 2 == 0 then
                  let q0 := p ^ (e / 2)
                  let frob : Fin q → Fin q := fun x => ops.pow x q0
                  if PhaseC_HA.checkFrobAut q ops frob then
                    match PhaseC_HA.solveUnitaryForm? ops frob d coord Z_S with
                    | none => []
                    | some hMat =>
                      let D : ProjPolarData M :=
                        { kind := .su, p := p, e := e, q := q, q0 := q0, d := d, N_pg := N_pg,
                          ops := ops, frob := frob, coordPG := coord, linePG := linePG,
                          allPerps := allPerps, formMat := hMat, sympG5? := none }
                      if verifyProjPolarB n M perpS D then [D] else []
                  else []
                else []
              candO ++ candU
          | _, _ => []
        else []
    candsG5 ++ candsSpGen ++ candsOU

#assert_computable buildLineRelM findDimFromPG? collinOps onLineOps verifyProjCoordsB
#assert_computable coordinatizePG? altRow aMatOfVec evalAltMat altRows isAltMatB solveAltForm?
#assert_computable evalPolarQuadMat evalHermBilinMat ffOpsOfSymp stdSympChar2Mat
#assert_computable tsLineB tsCloseStep tsClose3 buildAmbientPG_OU? verifyProjPolarB buildProjPolarData?

/-! ## 4. Soundness of `verifyProjCoordsB`, `solveAltForm?`, and `verifyProjPolarB` -/

noncomputable section ProjCoordSound

/-- Transported bilinear form from `aMat` via `ρ : Fin q → K`. -/
def altFormOfMat {K : Type*} [Field K] {q d : ℕ}
    (ρ : Fin q → K) (aMat : Fin d → Fin d → Fin q) : LinearMap.BilinForm K (Fin d → K) :=
  LinearMap.mk₂ K
    (fun u v => ∑ i : Fin d, ∑ j : Fin d, ρ (aMat i j) * (u i * v j))
    (fun u₁ u₂ v => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun u v₁ v₂ => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

theorem evalAltMat_eq {K : Type*} [Field K] {q d : ℕ} (ops : PhaseC_HA.FFOps q)
    [Field (PhaseC_HA.FFCarrier q ops)]
    (e : PhaseC_HA.FFCarrier q ops →+* K) (he0 : e ⟨ops.zero⟩ = 0)
    (heAdd : ∀ a b, e ⟨ops.add a b⟩ = e ⟨a⟩ + e ⟨b⟩)
    (heMul : ∀ a b, e ⟨ops.mul a b⟩ = e ⟨a⟩ * e ⟨b⟩)
    (aMat : Fin d → Fin d → Fin q) (u v : Fin d → Fin q) :
    e ⟨evalAltMat ops aMat u v⟩ =
      altFormOfMat (fun x => e ⟨x⟩) aMat (fun i => e ⟨u i⟩) (fun j => e ⟨v j⟩) := by
  have hrow : ∀ i : Fin d, ∀ (l : List (Fin d)) (init : Fin q),
      e ⟨l.foldl (fun acc2 j => ops.add acc2 (ops.mul (aMat i j) (ops.mul (u i) (v j)))) init⟩ =
      e ⟨init⟩ + (l.map fun j => e ⟨aMat i j⟩ * (e ⟨u i⟩ * e ⟨v j⟩)).sum := by
    intro i l; induction l with
    | nil => intro init; simp
    | cons j t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, heAdd, heMul, heMul, add_assoc]
  have houter : ∀ (l : List (Fin d)) (init : Fin q),
      e ⟨l.foldl (fun acc i => (List.finRange d).foldl
        (fun acc2 j => ops.add acc2 (ops.mul (aMat i j) (ops.mul (u i) (v j)))) acc) init⟩ =
      e ⟨init⟩ + (l.map fun i => ∑ j : Fin d, e ⟨aMat i j⟩ * (e ⟨u i⟩ * e ⟨v j⟩)).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, hrow i (List.finRange d) init,
        Fin.sum_univ_def, add_assoc]
  rw [evalAltMat, houter (List.finRange d) ops.zero, he0, zero_add, ← Fin.sum_univ_def]
  rfl

theorem evalPolarQuadMat_eq {p fDeg q d : ℕ} [Fact p.Prime] (ops : PhaseC_HA.FFOps q)
    (hOps : PhaseC_HA.checkFieldOps q ops = true)
    (e : let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
      PhaseC_HA.FFCarrier q ops ≃+* GaloisField p fDeg)
    (qMat : Fin d → Fin d → Fin q) (u v : Fin d → Fin q) :
    let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
    e ⟨evalPolarQuadMat ops qMat u v⟩ =
      QuadraticMap.polarBilin (PhaseC_HA.quadFormOfMat (fun x => e ⟨x⟩) qMat)
        (fun i => e ⟨u i⟩) (fun j => e ⟨v j⟩) := by
  let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
  have he0 : e ⟨ops.zero⟩ = 0 := map_zero e
  have heAdd : ∀ a b, e ⟨ops.add a b⟩ = e ⟨a⟩ + e ⟨b⟩ := fun a b => map_add e ⟨a⟩ ⟨b⟩
  have heMul : ∀ a b, e ⟨ops.mul a b⟩ = e ⟨a⟩ * e ⟨b⟩ := fun a b => map_mul e ⟨a⟩ ⟨b⟩
  have hrow : ∀ i : Fin d, ∀ (l : List (Fin d)) (init : Fin q),
      e ⟨l.foldl (fun acc2 j =>
        if i.1 ≤ j.1 then ops.add acc2 (ops.mul (qMat i j) (ops.add (ops.mul (u i) (v j)) (ops.mul (v i) (u j))))
        else acc2) init⟩ =
      e ⟨init⟩ + (l.map fun j =>
        if i.1 ≤ j.1 then e ⟨qMat i j⟩ * (e ⟨u i⟩ * e ⟨v j⟩ + e ⟨v i⟩ * e ⟨u j⟩) else 0).sum := by
    intro i l; induction l with
    | nil => intro init; simp
    | cons j t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs with hij
      · rw [ih, heAdd, heMul, heAdd, heMul, heMul, add_assoc]
      · rw [ih, zero_add]
  have houter : ∀ (l : List (Fin d)) (init : Fin q),
      e ⟨l.foldl (fun acc i => (List.finRange d).foldl (fun acc2 j =>
        if i.1 ≤ j.1 then ops.add acc2 (ops.mul (qMat i j) (ops.add (ops.mul (u i) (v j)) (ops.mul (v i) (u j))))
        else acc2) acc) init⟩ =
      e ⟨init⟩ + (l.map fun i => ∑ j : Fin d,
        if i.1 ≤ j.1 then e ⟨qMat i j⟩ * (e ⟨u i⟩ * e ⟨v j⟩ + e ⟨v i⟩ * e ⟨u j⟩) else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, hrow i (List.finRange d) init,
        Fin.sum_univ_def, add_assoc]
  rw [evalPolarQuadMat, houter (List.finRange d) ops.zero, he0, zero_add, ← Fin.sum_univ_def,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  change _ = (∑ i : Fin d, ∑ j : Fin d, if i.1 ≤ j.1 then e ⟨qMat i j⟩ * ((e ⟨u i⟩ + e ⟨v i⟩) * (e ⟨u j⟩ + e ⟨v j⟩)) else 0) -
    (∑ i : Fin d, ∑ j : Fin d, if i.1 ≤ j.1 then e ⟨qMat i j⟩ * (e ⟨u i⟩ * e ⟨u j⟩) else 0) -
    (∑ i : Fin d, ∑ j : Fin d, if i.1 ≤ j.1 then e ⟨qMat i j⟩ * (e ⟨v i⟩ * e ⟨v j⟩) else 0)
  simp_rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

theorem evalHermBilinMat_eq {p fDeg q d : ℕ} [Fact p.Prime] (ops : PhaseC_HA.FFOps q)
    (hOps : PhaseC_HA.checkFieldOps q ops = true) (frob : Fin q → Fin q)
    (e : let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
      PhaseC_HA.FFCarrier q ops ≃+* GaloisField p fDeg)
    (σ : GaloisField p fDeg ≃+* GaloisField p fDeg)
    (hσρ : ∀ x, σ (e ⟨x⟩) = e ⟨frob x⟩)
    (hMat : Fin d → Fin d → Fin q) (u v : Fin d → Fin q) :
    let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
    e ⟨evalHermBilinMat ops frob hMat u v⟩ =
      PhaseC_HA.hermFormOfMat σ (fun x => e ⟨x⟩) hMat (fun i => e ⟨u i⟩) (fun j => e ⟨v j⟩) := by
  let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
  have he0 : e ⟨ops.zero⟩ = 0 := map_zero e
  have heAdd : ∀ a b, e ⟨ops.add a b⟩ = e ⟨a⟩ + e ⟨b⟩ := fun a b => map_add e ⟨a⟩ ⟨b⟩
  have heMul : ∀ a b, e ⟨ops.mul a b⟩ = e ⟨a⟩ * e ⟨b⟩ := fun a b => map_mul e ⟨a⟩ ⟨b⟩
  have hrow : ∀ i : Fin d, ∀ (l : List (Fin d)) (init : Fin q),
      e ⟨l.foldl (fun acc2 j => ops.add acc2 (ops.mul (frob (u i)) (ops.mul (hMat i j) (v j)))) init⟩ =
      e ⟨init⟩ + (l.map fun j => σ (e ⟨u i⟩) * e ⟨hMat i j⟩ * e ⟨v j⟩).sum := by
    intro i l; induction l with
    | nil => intro init; simp
    | cons j t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, heAdd, heMul, heMul, ← hσρ]; ring
  have houter : ∀ (l : List (Fin d)) (init : Fin q),
      e ⟨l.foldl (fun acc i => (List.finRange d).foldl
        (fun acc2 j => ops.add acc2 (ops.mul (frob (u i)) (ops.mul (hMat i j) (v j)))) acc) init⟩ =
      e ⟨init⟩ + (l.map fun i => ∑ j : Fin d, σ (e ⟨u i⟩) * e ⟨hMat i j⟩ * e ⟨v j⟩).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, hrow i (List.finRange d) init,
        Fin.sum_univ_def, add_assoc]
  rw [evalHermBilinMat, houter (List.finRange d) ops.zero, he0, zero_add, ← Fin.sum_univ_def]
  rfl

/-- From `verifyProjCoordsB ops linePG coord = true` and `q = p ^ e`, extract the ring isomorphism
`eF : FFCarrier q ops ≃+* GaloisField p e` and the line-preserving projective bijection
`ιPG : Fin N ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e)`. -/
theorem verifyProjCoordsB_geom {p e q d N : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hq : p ^ e = q)
    {ops : PhaseC_HA.FFOps q} {linePG : Fin N → Fin N → Fin N → Bool}
    {coord : Fin N → Fin d → Fin q}
    (hv : verifyProjCoordsB ops linePG coord = true) :
    ∃ (hOps : PhaseC_HA.checkFieldOps q ops = true),
      let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
      ∃ (eF : PhaseC_HA.FFCarrier q ops ≃+* GaloisField p e)
        (ιPG : Fin N ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e)),
        (∀ x : Fin N, ∃ c : (GaloisField p e)ˣ,
          (c : GaloisField p e) • (fun k => eF ⟨coord x k⟩) = (ιPG x).rep) ∧
        (∀ x y z : Fin N, linePG x y z = true ↔ OnLine (ιPG x) (ιPG y) (ιPG z)) := by
  classical
  have hv0 := hv
  simp only [verifyProjCoordsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, beq_iff_eq, bne_iff_ne, ne_eq] at hv0
  obtain ⟨⟨⟨⟨⟨⟨hq2, hd3⟩, hN_card⟩, hOps⟩, hnz⟩, hcollin⟩, hlineB⟩ := hv0
  let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
  obtain ⟨eF⟩ := PhaseC_HA.exists_ringEquiv_galoisField (p := p) (fDeg := e) he hq.symm ops hOps
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  let V := Fin d → K
  let vecOf : Fin N → V := fun x k => eF ⟨coord x k⟩
  have hvec_nz : ∀ x : Fin N, vecOf x ≠ 0 := fun x h0 => by
    obtain ⟨k, -, hk⟩ := hnz x
    apply hk
    have h1 := congrArg eF.symm (congrFun h0 k)
    change eF.symm (eF ⟨coord x k⟩) = eF.symm 0 at h1
    rw [map_zero, RingEquiv.symm_apply_apply] at h1
    exact congrArg PhaseC_HA.FFCarrier.val h1
  let ι₀ : Fin N → ℙ K V := fun x => Projectivization.mk K (vecOf x) (hvec_nz x)
  have hcollin_iff : ∀ u v : Fin d → Fin q, (∃ k, u k ≠ ops.zero) →
      (collinOps ops u v = true ↔
        ∃ c : K, c ≠ 0 ∧ (fun k => eF ⟨v k⟩) = c • (fun k => eF ⟨u k⟩)) := by
    intro u v hu_nz
    unfold collinOps
    rcases hfind : (List.finRange d).find? (fun i => u i != ops.zero) with _ | i0
    · exfalso; obtain ⟨k, hk⟩ := hu_nz
      have := List.find?_eq_none.1 hfind k (List.mem_finRange k); simp [hk] at this
    · have hi0_ne : u i0 ≠ ops.zero := by simpa [bne_iff_ne] using List.find?_some hfind
      have hui0 : (eF ⟨u i0⟩ : K) ≠ 0 := fun h0 => hi0_ne (by
        have h1 := congrArg (fun z => (eF.symm z).val) h0
        rw [map_zero, RingEquiv.symm_apply_apply] at h1; exact h1)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
        true_implies, beq_iff_eq]
      constructor
      · rintro ⟨hvi0, hall⟩
        have hv_nz : (eF ⟨v i0⟩ : K) ≠ 0 := fun h0 => hvi0 (by
          have h1 := congrArg (fun z => (eF.symm z).val) h0
          rw [map_zero, RingEquiv.symm_apply_apply] at h1; exact h1)
        refine ⟨eF ⟨v i0⟩ / eF ⟨u i0⟩, div_ne_zero hv_nz hui0, funext fun k => ?_⟩
        have hk := congrArg (fun z : Fin q => (eF ⟨z⟩ : K)) (hall k)
        change eF (⟨v i0⟩ * ⟨u k⟩) = eF (⟨u i0⟩ * ⟨v k⟩) at hk
        rw [map_mul, map_mul] at hk
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hui0]; rw [mul_comm (eF ⟨v k⟩) _, ← hk, mul_comm]
      · rintro ⟨c, hc, hvec⟩
        have hi0_eq := congrFun hvec i0
        simp only [Pi.smul_apply, smul_eq_mul] at hi0_eq
        have hvi0 : v i0 ≠ ops.zero := fun h0 => by
          have : eF ⟨v i0⟩ = 0 := by rw [h0]; exact map_zero eF
          rw [this] at hi0_eq; exact (mul_ne_zero hc hui0) hi0_eq.symm
        refine ⟨hvi0, fun k => ?_⟩
        have hk_eq := congrFun hvec k
        simp only [Pi.smul_apply, smul_eq_mul] at hk_eq
        have hmul' : eF (⟨v i0⟩ * ⟨u k⟩) = eF (⟨u i0⟩ * ⟨v k⟩) := by
          rw [map_mul, map_mul, hi0_eq, hk_eq]; ring
        exact congrArg PhaseC_HA.FFCarrier.val (eF.injective hmul')
  have hinj_ι0 : Function.Injective ι₀ := fun x y hxy => by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (vecOf y) (vecOf x) (hvec_nz y) (hvec_nz x)).1 hxy.symm
    obtain ⟨i0, -, hi0⟩ := hnz x
    exact beq_iff_eq.1 ((hcollin x y).symm.trans
      ((hcollin_iff (coord x) (coord y) ⟨i0, hi0⟩).2 ⟨c.1, c.ne_zero, hc.symm⟩))
  have hcard_PG : Nat.card (ℙ K V) = N := by
    have hcardK : Fintype.card K = q := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega), hq]
    have hmul := card_projectivization_mul K d
    rw [hcardK, ← hN_card] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hmul
  let _ : Finite (ℙ K V) := Finite.of_injective (fun P : ℙ K V => P.rep) fun P₁ P₂ h => by
    rw [← Projectivization.mk_rep P₁, ← Projectivization.mk_rep P₂]; congr 1
  let _ : Fintype (ℙ K V) := Fintype.ofFinite _
  let ιPG : Fin N ≃ ℙ K V := Equiv.ofBijective ι₀ ((Fintype.bijective_iff_injective_and_card ι₀).2
    ⟨hinj_ι0, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard_PG]⟩)
  refine ⟨hOps, eF, ιPG, fun x => (Projectivization.mk_eq_mk_iff K (ιPG x).rep (vecOf x)
      (Projectivization.rep_ne_zero _) (hvec_nz x)).1 (Projectivization.mk_rep (ιPG x)), fun x y z => ?_⟩
  rw [hlineB x y z]
  obtain ⟨ix, -, hix⟩ := hnz z
  have hc1 := hcollin_iff (coord z) (coord x) ⟨ix, hix⟩
  have hc2 := hcollin_iff (coord z) (coord y) ⟨ix, hix⟩
  simp only [onLineOps, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ((hx | hy) | ⟨t, ht⟩)
    · rw [hc1] at hx; obtain ⟨c, hc, hvec⟩ := hx
      have : ιPG z = ιPG x := (Projectivization.mk_eq_mk_iff K (vecOf z) (vecOf x) (hvec_nz z) (hvec_nz x)).2
        ⟨(Units.mk0 c hc)⁻¹, by
          have := congrArg (c⁻¹ • ·) hvec
          simpa [vecOf, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
            smul_smul, inv_mul_cancel₀ hc] using this⟩
      rw [this]; exact le_sup_left
    · rw [hc2] at hy; obtain ⟨c, hc, hvec⟩ := hy
      have : ιPG z = ιPG y := (Projectivization.mk_eq_mk_iff K (vecOf z) (vecOf y) (hvec_nz z) (hvec_nz y)).2
        ⟨(Units.mk0 c hc)⁻¹, by
          have := congrArg (c⁻¹ • ·) hvec
          simpa [vecOf, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
            smul_smul, inv_mul_cancel₀ hc] using this⟩
      rw [this]; exact le_sup_right
    · obtain ⟨c, hc, hct⟩ := (hcollin_iff (coord z) _ ⟨ix, hix⟩).1 ht
      have hsum : vecOf x + eF ⟨t⟩ • vecOf y = c • vecOf z := by
        ext k
        have hctk := congrFun hct k
        change vecOf x k + (eF ⟨t⟩ : K) * vecOf y k = c * vecOf z k
        rw [show vecOf x k + (eF ⟨t⟩ : K) * vecOf y k =
            eF ⟨ops.add (coord x k) (ops.mul t (coord y k))⟩ by
          change eF ⟨coord x k⟩ + eF ⟨t⟩ * eF ⟨coord y k⟩ = eF (⟨coord x k⟩ + ⟨t⟩ * ⟨coord y k⟩)
          rw [map_add, map_mul]]
        exact hctk
      change (ιPG z).submodule ≤ (ιPG x).submodule ⊔ (ιPG y).submodule
      simp only [ιPG, Equiv.ofBijective_apply, ι₀, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact mem_span_sup_iff.2 ⟨c⁻¹ * 1, c⁻¹ * eF ⟨t⟩, by
        rw [← smul_smul, ← smul_smul, ← smul_add, one_smul]
        change c⁻¹ • (vecOf x + (eF ⟨t⟩ : K) • vecOf y) = vecOf z
        rw [hsum, inv_smul_smul₀ hc]⟩
  · intro hon
    change (ιPG z).submodule ≤ (ιPG x).submodule ⊔ (ιPG y).submodule at hon
    simp only [ιPG, Equiv.ofBijective_apply, ι₀, Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem] at hon
    obtain ⟨sx, sy, hlin⟩ := mem_span_sup_iff.1 hon
    by_cases hsx : sx = 0
    · subst hsx; rw [zero_smul, zero_add] at hlin
      have hsy : sy ≠ 0 := fun h => hvec_nz z (by rw [← hlin, h, zero_smul])
      left; right; rw [hc2]; exact ⟨sy⁻¹, inv_ne_zero hsy, by
        rw [show (fun k => (eF ⟨coord z k⟩ : K)) = vecOf z from rfl, ← hlin, inv_smul_smul₀ hsy]⟩
    · by_cases hsy : sy = 0
      · subst hsy; rw [zero_smul, add_zero] at hlin
        left; left; rw [hc1]; exact ⟨sx⁻¹, inv_ne_zero hsx, by
          rw [show (fun k => (eF ⟨coord z k⟩ : K)) = vecOf z from rfl, ← hlin, inv_smul_smul₀ hsx]⟩
      · right
        let t : Fin q := (eF.symm (sy / sx)).val
        refine ⟨t, (hcollin_iff (coord z) _ ⟨ix, hix⟩).2 ⟨sx⁻¹, inv_ne_zero hsx, ?_⟩⟩
        have het : (eF ⟨t⟩ : K) = sy / sx := eF.apply_symm_apply _
        ext k
        have hk : sx * vecOf x k + sy * vecOf y k = vecOf z k := congrFun hlin k
        change eF ⟨ops.add (coord x k) (ops.mul t (coord y k))⟩ = sx⁻¹ * vecOf z k
        have h1 : (eF ⟨ops.add (coord x k) (ops.mul t (coord y k))⟩ : K) =
            vecOf x k + (sy / sx) * vecOf y k := by
          change eF (⟨coord x k⟩ + ⟨t⟩ * ⟨coord y k⟩) = _; rw [map_add, map_mul, het]
        rw [h1, ← hk]; field_simp [hsx]

/-- Packaged verified projective polar geometry extracted from `verifyProjPolarB = true`. -/
structure VerifiedProjPolarGeom (n M : ℕ) (perpS : Fin M → Fin M → Bool) (D : ProjPolarData M) where
  hp : Fact D.p.Prime
  he : 1 ≤ D.e
  hq : D.p ^ D.e = D.q
  hd9 : 9 ≤ D.d
  hM4 : 4 ≤ M
  hM6n : M ≤ 6 * n
  hMleN : M ≤ D.N_pg
  hNleM2 : D.N_pg ≤ M * M
  hOps : PhaseC_HA.checkFieldOps D.q D.ops = true
  eF : let _ : Field (PhaseC_HA.FFCarrier D.q D.ops) := D.ops.toField hOps
    PhaseC_HA.FFCarrier D.q D.ops ≃+* GaloisField D.p D.e
  ιPG : Fin D.N_pg ≃ ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)
  hcvec : ∀ P : Fin D.N_pg, ∃ c : (GaloisField D.p D.e)ˣ,
    (c : GaloisField D.p D.e) • (fun k => eF ⟨D.coordPG P k⟩) = (ιPG P).rep
  hline : ∀ P P' R : Fin D.N_pg, D.linePG P P' R = true ↔ OnLine (ιPG P) (ιPG P') (ιPG R)
  hKindSpec :
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let ρ : Fin D.q → K := fun x => eF ⟨x⟩
    match D.kind with
    | .sp =>
      ∃ hNM : D.N_pg = M, Even D.d ∧ D.q0 = D.q ∧
        let B := altFormOfMat ρ D.formMat
        B.IsAlt ∧ B.Nondegenerate ∧
        (∀ x y : Fin M, perpS x y = true ↔
          B (ιPG ⟨x.1, hNM.symm ▸ x.2⟩).rep (ιPG ⟨y.1, hNM.symm ▸ y.2⟩).rep = 0) ∧
        (∀ x y z : Fin M, D.linePG ⟨x.1, hNM.symm ▸ x.2⟩ ⟨y.1, hNM.symm ▸ y.2⟩ ⟨z.1, hNM.symm ▸ z.2⟩ =
          buildLineRelM perpS x y z)
    | .orth =>
      D.q0 = D.q ∧
      (∃ N' perps' line', buildAmbientPG_OU? M perpS = some ⟨N', perps', line'⟩ ∧
        ∃ hN : D.N_pg = N',
          (∀ P : Fin D.N_pg, D.allPerps P = perps' ⟨P.1, hN ▸ P.2⟩) ∧
          (∀ P P' R : Fin D.N_pg, D.linePG P P' R = line' ⟨P.1, hN ▸ P.2⟩ ⟨P'.1, hN ▸ P'.2⟩ ⟨R.1, hN ▸ R.2⟩)) ∧
      let Q := PhaseC_HA.quadFormOfMat ρ D.formMat
      (QuadraticMap.polarBilin Q).Nondegenerate ∧
      (∀ P : Fin D.N_pg, Q (ιPG P).rep = 0 ↔ P.1 < M) ∧
      (∀ (P : Fin D.N_pg) (s : Fin M), s ∈ D.allPerps P ↔
        QuadraticMap.polarBilin Q (ιPG P).rep (ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩).rep = 0) ∧
      (∀ Q' : QuadraticForm K V,
        (∀ s : Fin M, Q' (ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩).rep = 0) →
        ∃ c : K, ∀ v, Q' v = c * Q v)
    | .su =>
      ∃ (f : ℕ) (_hf : D.e = 2 * f), 1 ≤ f ∧ D.q0 = D.p ^ f ∧
      (∃ N' perps' line', buildAmbientPG_OU? M perpS = some ⟨N', perps', line'⟩ ∧
        ∃ hN : D.N_pg = N',
          (∀ P : Fin D.N_pg, D.allPerps P = perps' ⟨P.1, hN ▸ P.2⟩) ∧
          (∀ P P' R : Fin D.N_pg, D.linePG P P' R = line' ⟨P.1, hN ▸ P.2⟩ ⟨P'.1, hN ▸ P'.2⟩ ⟨R.1, hN ▸ R.2⟩)) ∧
      ∃ σ : K ≃+* K, σ.symm = σ ∧ σ ≠ RingEquiv.refl K ∧ (∀ x, σ (ρ x) = ρ (D.frob x)) ∧
        let B := PhaseC_HA.hermFormOfMat σ ρ D.formMat
        IsHermitianForm σ B ∧
        (∀ P : Fin D.N_pg, B (ιPG P).rep (ιPG P).rep = 0 ↔ P.1 < M) ∧
        (∀ (P : Fin D.N_pg) (s : Fin M), s ∈ D.allPerps P ↔
          B (ιPG P).rep (ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩).rep = 0) ∧
        (∀ B' : V → V → K, IsHermitianForm σ B' →
          (∀ s : Fin M, B' (ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩).rep
            (ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩).rep = 0) →
          ∃ c : K, σ c = c ∧ ∀ u v, B' u v = c * B u v)

/-- Extract `VerifiedProjPolarGeom` from `verifyProjPolarB n M perpS D = true`. -/
theorem verifyProjPolarB_geom {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (hv : verifyProjPolarB n M perpS D = true) :
    Nonempty (VerifiedProjPolarGeom n M perpS D) := by
  classical
  unfold verifyProjPolarB at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hM4, hM2n⟩, hMleN⟩, hNleM2⟩, hd9⟩, hfac⟩, hcoords⟩, hrest⟩ := hv
  obtain ⟨hp_prime, he1, hq_eq⟩ := PhaseC_HA.factorPrimePow?_sound hfac
  have : Fact D.p.Prime := ⟨hp_prime⟩
  obtain ⟨hOps, eF, ιPG, hcvec, hline⟩ := verifyProjCoordsB_geom he1 hq_eq hcoords
  let _ : Field (PhaseC_HA.FFCarrier D.q D.ops) := D.ops.toField hOps
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let ρ : Fin D.q → K := fun x => eF ⟨x⟩
  have hρ0 : ρ D.ops.zero = 0 := map_zero eF
  have hρ_inj : Function.Injective ρ := fun a b h => congrArg PhaseC_HA.FFCarrier.val (eF.injective h)
  cases hkind : D.kind with
  | sp =>
    rw [hkind] at hrest
    dsimp only at hrest
    by_cases hNM : D.N_pg = M
    · simp only [hNM, ↓reduceDIte] at hrest
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
        true_implies, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨⟨⟨heven, hq0⟩, hline_sp⟩, halt⟩, hrk⟩, hperp_sp⟩, _⟩ := hrest
      have hEven : Even D.d := Nat.even_iff.2 heven
      have hBalt : (altFormOfMat ρ D.formMat).IsAlt := by
        unfold isAltMatB at halt
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at halt
        intro u
        change ∑ i : Fin D.d, ∑ j : Fin D.d, ρ (D.formMat i j) * (u i * u j) = 0
        have hdiag : ∀ i : Fin D.d, ρ (D.formMat i i) = 0 := fun i => by rw [halt.1 i, hρ0]
        have hskew : ∀ i j : Fin D.d, ρ (D.formMat i j) + ρ (D.formMat j i) = 0 := fun i j => by
          have := congrArg ρ (halt.2 i j)
          change eF (⟨D.formMat i j⟩ + ⟨D.formMat j i⟩) = ρ D.ops.zero at this
          rwa [map_add, hρ0] at this
        have hsum_split : (∑ i : Fin D.d, ∑ j : Fin D.d, ρ (D.formMat i j) * (u i * u j)) =
            (∑ i : Fin D.d, ∑ j : Fin D.d, if i.1 < j.1 then
              (ρ (D.formMat i j) + ρ (D.formMat j i)) * (u i * u j) else 0) := by
          have hdiag0 : (∑ i : Fin D.d, ∑ j : Fin D.d, if i = j then ρ (D.formMat i j) * (u i * u j) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [hdiag i]
          have hlt_gt : (∑ i : Fin D.d, ∑ j : Fin D.d, if j.1 < i.1 then ρ (D.formMat i j) * (u i * u j) else 0) =
              (∑ i : Fin D.d, ∑ j : Fin D.d, if i.1 < j.1 then ρ (D.formMat j i) * (u i * u j) else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          have hdecomp : (∑ i : Fin D.d, ∑ j : Fin D.d, ρ (D.formMat i j) * (u i * u j)) =
              (∑ i : Fin D.d, ∑ j : Fin D.d, if i = j then ρ (D.formMat i j) * (u i * u j) else 0) +
              (∑ i : Fin D.d, ∑ j : Fin D.d, if i.1 < j.1 then ρ (D.formMat i j) * (u i * u j) else 0) +
              (∑ i : Fin D.d, ∑ j : Fin D.d, if j.1 < i.1 then ρ (D.formMat i j) * (u i * u j) else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
            · have hne : i ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
              simp [hne, hlt, show ¬ j.1 < i.1 by omega]
            · obtain rfl := Fin.ext heq; simp
            · have hne : i ≠ j := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
              simp [hne, hgt, show ¬ i.1 < j.1 by omega]
          rw [hdecomp, hdiag0, zero_add, hlt_gt]
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hsum_split]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          split_ifs
          · rw [hskew i j, zero_mul]
          · rfl
      have hBnd : (altFormOfMat ρ D.formMat).Nondegenerate := by
        have hsep : ∀ u : V, (∀ v : V, altFormOfMat ρ D.formMat v u = 0) → u = 0 := fun u hu => by
          have hw : ∀ r ∈ altRows D.d D.formMat,
              ∑ j : Fin D.d, (⟨r.getD j.1 D.ops.zero⟩ : PhaseC_HA.FFCarrier D.q D.ops) * (eF.symm (u j)) = 0 := by
            rintro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
            apply eF.injective; rw [map_zero, map_sum]
            have hi := hu (Pi.single i 1)
            have hsum : altFormOfMat ρ D.formMat (Pi.single i 1) u = ∑ j : Fin D.d, ρ (D.formMat i j) * u j := by
              simp only [altFormOfMat, LinearMap.mk₂_apply]
              rw [Finset.sum_eq_single i (fun a _ hai => Finset.sum_eq_zero fun b _ => by simp [hai])
                (fun h => absurd (Finset.mem_univ _) h)]
              exact Finset.sum_congr rfl fun j _ => by simp
            rw [hsum] at hi; rw [← hi]
            exact Finset.sum_congr rfl fun j _ => by
              have hg : (Array.ofFn fun j : Fin D.d => D.formMat i j).getD j.1 D.ops.zero = D.formMat i j := by
                rw [Array.getD]; simp [j.2]
              rw [hg, map_mul, eF.apply_symm_apply]
          have hu_ff := (PhaseC_HA.matRank_full_iff D.ops hOps (altRows D.d D.formMat)).1 hrk
            (fun j => eF.symm (u j)) hw
          funext j
          have hj : eF.symm (u j) = 0 := congrFun hu_ff j
          exact eF.symm.injective (hj.trans (map_zero eF.symm).symm)
        exact ⟨fun u hu => hsep u fun v => by
          rw [← LinearMap.BilinForm.IsAlt.neg_eq hBalt u v, hu v, neg_zero], hsep⟩
      refine ⟨⟨⟨hp_prime⟩, he1, hq_eq, hd9, hM4, hM2n, hMleN, hNleM2, hOps, eF, ιPG, hcvec, hline, ?_⟩⟩
      rw [hkind]
      refine ⟨hNM, hEven, hq0, hBalt, hBnd, fun x y => ?_, fun x y z => ?_⟩
      · rw [hperp_sp x y]
        obtain ⟨cx, hcx⟩ := hcvec ⟨x.1, hNM.symm ▸ x.2⟩
        obtain ⟨cy, hcy⟩ := hcvec ⟨y.1, hNM.symm ▸ y.2⟩
        have hev : eF ⟨evalAltMat D.ops D.formMat (D.coordPG ⟨x.1, hNM.symm ▸ x.2⟩)
            (D.coordPG ⟨y.1, hNM.symm ▸ y.2⟩)⟩ =
            altFormOfMat ρ D.formMat (fun k => ρ (D.coordPG ⟨x.1, hNM.symm ▸ x.2⟩ k))
              (fun k => ρ (D.coordPG ⟨y.1, hNM.symm ▸ y.2⟩ k)) :=
          evalAltMat_eq D.ops eF.toRingHom (map_zero eF)
            (fun a b => map_add eF ⟨a⟩ ⟨b⟩) (fun a b => map_mul eF ⟨a⟩ ⟨b⟩)
            D.formMat (D.coordPG ⟨x.1, hNM.symm ▸ x.2⟩) (D.coordPG ⟨y.1, hNM.symm ▸ y.2⟩)
        have hzeq : (evalAltMat D.ops D.formMat (D.coordPG ⟨x.1, hNM.symm ▸ x.2⟩)
            (D.coordPG ⟨y.1, hNM.symm ▸ y.2⟩) = D.ops.zero) ↔
            altFormOfMat ρ D.formMat (fun k => ρ (D.coordPG ⟨x.1, hNM.symm ▸ x.2⟩ k))
              (fun k => ρ (D.coordPG ⟨y.1, hNM.symm ▸ y.2⟩ k)) = 0 := by
          rw [← hev]; constructor
          · intro h; rw [h]; exact map_zero eF
          · intro h; exact hρ_inj (h.trans hρ0.symm)
        rw [beq_iff_eq, hzeq, ← hcx, ← hcy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
        simp only [mul_eq_zero, cx.ne_zero, cy.ne_zero, false_or]
        rfl
      · exact hline_sp ⟨x.1, hNM.symm ▸ x.2⟩ ⟨y.1, hNM.symm ▸ y.2⟩ ⟨z.1, hNM.symm ▸ z.2⟩
    · simp only [hNM, ↓reduceDIte] at hrest; simp at hrest
  | orth =>
    rw [hkind] at hrest
    dsimp only at hrest
    cases hamb : buildAmbientPG_OU? M perpS with
    | none => rw [hamb] at hrest; simp at hrest
    | some pg =>
      rcases pg with ⟨N', perps', line'⟩
      rw [hamb] at hrest; dsimp only at hrest
      by_cases hN : D.N_pg = N'
      · have hMle' : M ≤ N' := hN ▸ hMleN
        simp only [hN, hMle', ↓reduceDIte] at hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
          true_implies, beq_iff_eq] at hrest
        obtain ⟨⟨⟨⟨⟨hq0, hperps_eq⟩, hline_eq⟩, hsolve⟩, hsing_eq⟩, hpol_eq⟩ := hrest
        cases hqM : PhaseC_HA.solveOrthForm? D.ops D.d D.coordPG
            ((List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMleN⟩) with
        | none =>
          have hqM' : PhaseC_HA.solveOrthForm? D.ops D.d D.coordPG
              ((List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 (hN.symm ▸ hMle')⟩) = none := hqM
          rw [hqM'] at hsolve; simp at hsolve
        | some qMat =>
          have hqM' : PhaseC_HA.solveOrthForm? D.ops D.d D.coordPG
              ((List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 (hN.symm ▸ hMle')⟩) = some qMat := hqM
          rw [hqM'] at hsolve
          simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hsolve
          have hqMat_eq : qMat = D.formMat := funext fun i => funext fun j => hsolve i j
          subst hqMat_eq
          obtain ⟨hQnd, _, hQuniq⟩ := PhaseC_HA.solveOrthForm?_sound he1 hq_eq.symm (by omega)
            D.ops hOps D.coordPG _ D.formMat hqM eF
          refine ⟨⟨⟨hp_prime⟩, he1, hq_eq, hd9, hM4, hM2n, hMleN, hNleM2, hOps, eF, ιPG, hcvec, hline, ?_⟩⟩
          rw [hkind]
          refine ⟨hq0, ⟨N', perps', line', hamb, hN, hperps_eq, hline_eq⟩, hQnd, fun P => ?_, fun P s => ?_, fun Q' hQ' => ?_⟩
          · have hsP := hsing_eq P
            obtain ⟨cP, hcP⟩ := hcvec P
            have hev : eF ⟨PhaseC_HA.evalQuadMat D.ops D.d D.formMat (D.coordPG P)⟩ =
                PhaseC_HA.quadFormOfMat ρ D.formMat (fun k => ρ (D.coordPG P k)) := by
              have hrow : ∀ i : Fin D.d, ∀ (l : List (Fin D.d)) (init : Fin D.q),
                  eF ⟨l.foldl (fun acc2 j =>
                    if i.1 ≤ j.1 then D.ops.add acc2 (D.ops.mul (D.formMat i j) (D.ops.mul (D.coordPG P i) (D.coordPG P j)))
                    else acc2) init⟩ =
                  eF ⟨init⟩ + (l.map fun j =>
                    if i.1 ≤ j.1 then ρ (D.formMat i j) * (ρ (D.coordPG P i) * ρ (D.coordPG P j)) else 0).sum := by
                intro i l; induction l with
                | nil => intro init; simp
                | cons j t ih =>
                  intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons]
                  split_ifs
                  · rw [ih]; change _ = eF ⟨init⟩ + _
                    have h1 : eF ⟨D.ops.add init (D.ops.mul (D.formMat i j) (D.ops.mul (D.coordPG P i) (D.coordPG P j)))⟩ =
                        eF ⟨init⟩ + ρ (D.formMat i j) * (ρ (D.coordPG P i) * ρ (D.coordPG P j)) := by
                      change eF (⟨init⟩ + ⟨D.formMat i j⟩ * (⟨D.coordPG P i⟩ * ⟨D.coordPG P j⟩)) = _
                      rw [map_add, map_mul, map_mul]
                    rw [h1, add_assoc]
                  · rw [ih, zero_add]
              have houter : ∀ (l : List (Fin D.d)) (init : Fin D.q),
                  eF ⟨l.foldl (fun acc i => (List.finRange D.d).foldl (fun acc2 j =>
                    if i.1 ≤ j.1 then D.ops.add acc2 (D.ops.mul (D.formMat i j) (D.ops.mul (D.coordPG P i) (D.coordPG P j)))
                    else acc2) acc) init⟩ =
                  eF ⟨init⟩ + (l.map fun i => ∑ j : Fin D.d,
                    if i.1 ≤ j.1 then ρ (D.formMat i j) * (ρ (D.coordPG P i) * ρ (D.coordPG P j)) else 0).sum := by
                intro l; induction l with
                | nil => intro init; simp
                | cons i t ih =>
                  intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, hrow i (List.finRange D.d) init,
                    Fin.sum_univ_def, add_assoc]
              rw [PhaseC_HA.evalQuadMat, houter (List.finRange D.d) D.ops.zero]
              change ρ D.ops.zero + _ = _
              rw [hρ0, zero_add, ← Fin.sum_univ_def]; rfl
            have h0_iff : (PhaseC_HA.evalQuadMat D.ops D.d D.formMat (D.coordPG P) == D.ops.zero) = true ↔
                PhaseC_HA.quadFormOfMat ρ D.formMat (ιPG P).rep = 0 := by
              rw [beq_iff_eq, ← hcP, QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero,
                or_iff_right (mul_ne_zero cP.ne_zero cP.ne_zero), ← hev]
              exact ⟨fun h => by rw [h]; exact map_zero eF, fun h => hρ_inj (h.trans hρ0.symm)⟩
            rw [← h0_iff, hsP, decide_eq_true_eq]
          · have hpPs := hpol_eq P s
            obtain ⟨cP, hcP⟩ := hcvec P
            obtain ⟨cs, hcs⟩ := hcvec ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩
            have hev := evalPolarQuadMat_eq D.ops hOps eF D.formMat (D.coordPG P)
              (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩)
            have h0_iff : (evalPolarQuadMat D.ops D.formMat (D.coordPG P)
                (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩) == D.ops.zero) = true ↔
                QuadraticMap.polarBilin (PhaseC_HA.quadFormOfMat ρ D.formMat) (ιPG P).rep
                  (ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩).rep = 0 := by
              rw [beq_iff_eq, ← hcP, ← hcs, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
              simp only [mul_eq_zero, cP.ne_zero, cs.ne_zero, false_or]
              rw [← hev]
              exact ⟨fun h => by rw [h]; exact map_zero eF, fun h => hρ_inj (h.trans hρ0.symm)⟩
            rw [← h0_iff, ← hpPs, decide_eq_true_eq]
          · refine hQuniq Q' fun z hz => ?_
            obtain ⟨s, -, rfl⟩ := List.mem_map.1 hz
            obtain ⟨cs, hcs⟩ := hcvec ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩
            have h1 := hQ' s
            rw [← hcs, QuadraticMap.map_smul, smul_eq_mul] at h1
            exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero cs.ne_zero cs.ne_zero)
      · simp only [hN, ↓reduceDIte] at hrest; simp at hrest
  | su =>
    rw [hkind] at hrest
    dsimp only at hrest
    cases hamb : buildAmbientPG_OU? M perpS with
    | none => rw [hamb] at hrest; simp at hrest
    | some pg =>
      rcases pg with ⟨N', perps', line'⟩
      rw [hamb] at hrest; dsimp only at hrest
      by_cases hN : D.N_pg = N'
      · have hMle' : M ≤ N' := hN ▸ hMleN
        simp only [hN, hMle', ↓reduceDIte] at hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
          true_implies, beq_iff_eq] at hrest
        obtain ⟨⟨⟨⟨⟨⟨⟨heven, hq0⟩, hFrob⟩, hperps_eq⟩, hline_eq⟩, hsolve⟩, hsing_eq⟩, hpol_eq⟩ := hrest
        cases hhM : PhaseC_HA.solveUnitaryForm? D.ops D.frob D.d D.coordPG
            ((List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMleN⟩) with
        | none =>
          have hhM' : PhaseC_HA.solveUnitaryForm? D.ops D.frob D.d D.coordPG
              ((List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 (hN.symm ▸ hMle')⟩) = none := hhM
          rw [hhM'] at hsolve; simp at hsolve
        | some hMat =>
          have hhM' : PhaseC_HA.solveUnitaryForm? D.ops D.frob D.d D.coordPG
              ((List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 (hN.symm ▸ hMle')⟩) = some hMat := hhM
          rw [hhM'] at hsolve
          simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hsolve
          have hhMat_eq : hMat = D.formMat := funext fun i => funext fun j => hsolve i j
          subst hhMat_eq
          obtain ⟨σ, hσσ, hσne, hσρ, hBherm, _, hBuniq⟩ :=
            PhaseC_HA.solveUnitaryForm?_sound he1 hq_eq.symm (by omega)
              D.ops hOps D.frob hFrob D.coordPG _ D.formMat hhM eF
          have hσ_nz : ∀ c : Kˣ, σ c ≠ 0 := fun c h0 => c.ne_zero (σ.injective (h0.trans (map_zero σ).symm))
          refine ⟨⟨⟨hp_prime⟩, he1, hq_eq, hd9, hM4, hM2n, hMleN, hNleM2, hOps, eF, ιPG, hcvec, hline, ?_⟩⟩
          rw [hkind]
          refine ⟨D.e / 2, by omega, by omega, hq0, ⟨N', perps', line', hamb, hN, hperps_eq, hline_eq⟩,
            σ, hσσ, hσne, hσρ, hBherm, fun P => ?_, fun P s => ?_, fun B' hB' hB'S => ?_⟩
          · have hsP := hsing_eq P
            obtain ⟨cP, hcP⟩ := hcvec P
            have hev := evalHermBilinMat_eq D.ops hOps D.frob eF σ hσρ D.formMat (D.coordPG P) (D.coordPG P)
            have h0_iff : (PhaseC_HA.evalHermMat D.ops D.frob D.d D.formMat (D.coordPG P) == D.ops.zero) = true ↔
                PhaseC_HA.hermFormOfMat σ ρ D.formMat (ιPG P).rep (ιPG P).rep = 0 := by
              have heq_ev : PhaseC_HA.evalHermMat D.ops D.frob D.d D.formMat (D.coordPG P) =
                  evalHermBilinMat D.ops D.frob D.formMat (D.coordPG P) (D.coordPG P) := rfl
              rw [heq_ev, beq_iff_eq, ← hcP, hermitian_smul_left hBherm, hBherm.2.1,
                mul_eq_zero, or_iff_right (hσ_nz cP), mul_eq_zero, or_iff_right cP.ne_zero, ← hev]
              exact ⟨fun h => by rw [h]; exact map_zero eF, fun h => hρ_inj (h.trans hρ0.symm)⟩
            rw [← h0_iff, hsP, decide_eq_true_eq]
          · have hpPs := hpol_eq P s
            obtain ⟨cP, hcP⟩ := hcvec P
            obtain ⟨cs, hcs⟩ := hcvec ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩
            have hev := evalHermBilinMat_eq D.ops hOps D.frob eF σ hσρ D.formMat (D.coordPG P)
              (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩)
            have h0_iff : (evalHermBilinMat D.ops D.frob D.formMat (D.coordPG P)
                (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩) == D.ops.zero) = true ↔
                PhaseC_HA.hermFormOfMat σ ρ D.formMat (ιPG P).rep
                  (ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩).rep = 0 := by
              rw [beq_iff_eq, ← hcP, ← hcs, hermitian_smul_left hBherm, hBherm.2.1,
                mul_eq_zero, or_iff_right (hσ_nz cP), mul_eq_zero, or_iff_right cs.ne_zero, ← hev]
              exact ⟨fun h => by rw [h]; exact map_zero eF, fun h => hρ_inj (h.trans hρ0.symm)⟩
            rw [← h0_iff, ← hpPs, decide_eq_true_eq]
          · refine hBuniq B' hB' fun z hz => ?_
            obtain ⟨s, -, rfl⟩ := List.mem_map.1 hz
            obtain ⟨cs, hcs⟩ := hcvec ⟨s.1, Nat.lt_of_lt_of_le s.2 hMleN⟩
            have h1 := hB'S s
            rw [← hcs, hermitian_smul_left hB', hB'.2.1] at h1
            exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hσ_nz cs))).resolve_left cs.ne_zero
      · simp only [hN, ↓reduceDIte] at hrest; simp at hrest

end ProjCoordSound

end GaloisGroups.E2E.Primitive

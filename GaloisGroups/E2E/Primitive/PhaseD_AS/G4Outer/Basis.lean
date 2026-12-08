import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ProjCoord
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarGeomSound
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Eichler
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Nondeg1Bounds
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.FieldOps

/-!
# Canonical Polar Bases & Finite-Field Helpers (`PhaseD_AS.G4Outer.Basis`)

Provides `#assert_computable` `FFOps q` vector/matrix operations, RREF matrix inversion,
projective point lookup, primitive/norm-1/non-square/Artin-Schreier element finders,
and canonical basis constructors (`buildSympBasis?`, `buildUnitaryBasis?`, `buildOrthWitt?`)
with verified soundness and completeness for `VerifiedProjPolarGeom`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA

/-! ## 1. Computable `FFOps` vector, matrix, and field-element helpers -/

def ffVecAdd {q d : ℕ} (ops : FFOps q) (u v : Fin d → Fin q) : Fin d → Fin q :=
  fun i => ops.add (u i) (v i)

def ffVecSub {q d : ℕ} (ops : FFOps q) (u v : Fin d → Fin q) : Fin d → Fin q :=
  fun i => ops.sub (u i) (v i)

def ffVecSmul {q d : ℕ} (ops : FFOps q) (c : Fin q) (v : Fin d → Fin q) : Fin d → Fin q :=
  fun i => ops.mul c (v i)

def ffVecIsZero {q d : ℕ} (ops : FFOps q) (v : Fin d → Fin q) : Bool :=
  (List.finRange d).all fun i => v i == ops.zero

def ffStdVec {q : ℕ} (ops : FFOps q) (d : ℕ) (i : Fin d) : Fin d → Fin q :=
  fun j => if j == i then ops.one else ops.zero

/-- Matrix-vector product `(A * v) i = ∑ j, A i j * v j`. -/
def ffMatMulVec {q d : ℕ} (ops : FFOps q) (A : Fin d → Fin d → Fin q)
    (v : Fin d → Fin q) : Fin d → Fin q :=
  fun i => (List.finRange d).foldl (fun acc j => ops.add acc (ops.mul (A i j) (v j))) ops.zero

/-- Basis matrix with columns `E[0], …, E[d-1]` (`mat i j = (E.getD j.1 0) i`). -/
def ffColsMat {q d : ℕ} (ops : FFOps q) (E : List (Fin d → Fin q)) : Fin d → Fin d → Fin q :=
  fun i j => (E.getD j.1 (fun _ => ops.zero)) i

/-- Check `A * B = I` and `B * A = I` over `FFOps q`. -/
def isMatInverseB {q : ℕ} (ops : FFOps q) (d : ℕ) (A B : Fin d → Fin d → Fin q) : Bool :=
  (List.finRange d).all fun i => (List.finRange d).all fun j =>
    let ab := (List.finRange d).foldl (fun acc k => ops.add acc (ops.mul (A i k) (B k j))) ops.zero
    let ba := (List.finRange d).foldl (fun acc k => ops.add acc (ops.mul (B i k) (A k j))) ops.zero
    (ab == if i == j then ops.one else ops.zero) &&
    (ba == if i == j then ops.one else ops.zero)

/-- Solve `A * x = rhs` via `insertRREF` + `extractNullVec` on `[A | -rhs]`. -/
def ffSolveCol? {q : ℕ} (ops : FFOps q) (d : ℕ) (A : Fin d → Fin d → Fin q)
    (rhs : Fin d → Fin q) : Option (Fin d → Fin q) :=
  let rows : List (Array (Fin q)) := (List.finRange d).map fun r =>
    Array.ofFn fun k : Fin (d + 1) =>
      if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r)
  let pivs := rows.foldl (insertRREF ops (d + 1)) []
  match extractNullVec ops (d + 1) pivs with
  | none => none
  | some cVec =>
    let cd := cVec.getD d ops.zero
    if cd == ops.zero then none
    else
      let invCd := ops.inv cd
      some fun r => ops.mul (cVec.getD r.1 ops.zero) invCd

/-- Invert a `d × d` matrix over `FFOps q` by solving `A * col_j = e_j` via RREF. -/
def ffInvertMat? {q : ℕ} (ops : FFOps q) (d : ℕ) (A : Fin d → Fin d → Fin q) :
    Option (Fin d → Fin d → Fin q) :=
  let cols? := (List.finRange d).mapM fun j => ffSolveCol? ops d A (ffStdVec ops d j)
  match cols? with
  | none => none
  | some cols =>
    let B : Fin d → Fin d → Fin q := fun i j => (cols.getD j.1 (fun _ => ops.zero)) i
    if isMatInverseB ops d A B then some B else none

/-- Check projective equality `[u] = [v]` (`u ≠ 0`, `v ≠ 0`, `∀ i j, u_i v_j = u_j v_i`). -/
def ffProjEq {q d : ℕ} (ops : FFOps q) (u v : Fin d → Fin q) : Bool :=
  !(ffVecIsZero ops u) && !(ffVecIsZero ops v) &&
  (List.finRange d).all fun i => (List.finRange d).all fun j =>
    ops.mul (u i) (v j) == ops.mul (u j) (v i)

/-- Find the point `P : Fin D.N_pg` whose `D.coordPG P` is proportional to `v`. -/
def ffFindPG? {M : ℕ} (D : ProjPolarData M) (v : Fin D.d → Fin D.q) : Option (Fin D.N_pg) :=
  (List.finRange D.N_pg).find? fun P => ffProjEq D.ops v (D.coordPG P)

/-- Find the singular point `s : Fin M` whose `D.coordPG ⟨s.1, _⟩` is proportional to `v`. -/
def ffFindSing? {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (v : Fin D.d → Fin D.q) : Option (Fin M) :=
  (List.finRange M).find? fun s => ffProjEq D.ops v (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hM⟩)

/-- Build a computable `Perm (Fin M)` from `f : Fin M → Fin M` (returns `1` if non-injective). -/
def permOfFinFun (M : ℕ) (f : Fin M → Fin M) : Perm (Fin M) :=
  if ((List.finRange M).map f).Nodup then Geometry.permOfFun f else 1

/-- Find a multiplicative generator of `(Fin q, ops)ˣ`. -/
def ffFindPrim (q : ℕ) (ops : FFOps q) : Fin q :=
  ((List.finRange q).find? fun c =>
    (c != ops.zero) && ((List.range (q - 1)).map (ops.pow c)).Nodup).getD ops.one

/-- Find a non-square in `(Fin q, ops)` (returns `ops.one` when every element is a square). -/
def ffFindNonSquare (q : ℕ) (ops : FFOps q) : Fin q :=
  ((List.finRange q).find? fun c =>
    (c != ops.zero) && !((List.finRange q).any fun y => ops.mul y y == c)).getD ops.one

/-- Generator `λ₀ = prim^(q₀ - 1)` of the norm-1 subgroup `μ_{q₀+1} ⊆ F_{q₀^2}ˣ`. -/
def ffNormOneGen (q q0 : ℕ) (ops : FFOps q) : Fin q :=
  ops.pow (ffFindPrim q ops) (q0 - 1)

def ffSqrt? (q : ℕ) (ops : FFOps q) (c : Fin q) : Option (Fin q) :=
  (List.finRange q).find? fun y => ops.mul y y == c

def ffUnitNormPreimg? (q : ℕ) (ops : FFOps q) (frob : Fin q → Fin q) (c : Fin q) :
    Option (Fin q) :=
  (List.finRange q).find? fun x => ops.mul x (frob x) == c

def ffArtinSchreier? (q : ℕ) (ops : FFOps q) (c : Fin q) : Option (Fin q) :=
  (List.finRange q).find? fun γ => ops.add (ops.mul γ γ) γ == c

/-- Linear independence filter over `FFOps q` keeping up to `d` independent vectors from `vs`. -/
def ffBasisExtract {q d : ℕ} (ops : FFOps q) (vs : List (Fin d → Fin q)) :
    List (Fin d → Fin q) :=
  (vs.foldl (fun (acc : List (Fin d × Array (Fin q)) × List (Fin d → Fin q)) v =>
    let arr : Array (Fin q) := Array.ofFn v
    let nextPivs := insertRREF ops d acc.1 arr
    if nextPivs.length == acc.1.length + 1 then (nextPivs, acc.2 ++ [v]) else acc)
    ([], [])).2

/-- Standard alternating matrix `stdSympMat`: `B(e_{2i}, e_{2i+1}) = 1`, `B(e_{2i+1}, e_{2i}) = -1`. -/
def ffStdSympMat {q : ℕ} (ops : FFOps q) (d : ℕ) : Fin d → Fin d → Fin q := fun i j =>
  if i.1 % 2 == 0 && j.1 == i.1 + 1 then ops.one
  else if j.1 % 2 == 0 && i.1 == j.1 + 1 then ops.neg ops.one
  else ops.zero

/-! ## 2. Canonical basis builders and boolean verifiers -/

def buildSympBasisLoop {q d : ℕ} (ops : FFOps q) (aMat : Fin d → Fin d → Fin q) :
    ℕ → List (Fin d → Fin q) → List (Fin d → Fin q)
  | 0, _ => []
  | fuel + 1, rem =>
    match rem with
    | [] => []
    | e :: rest =>
      match rest.find? fun f => evalAltMat ops aMat e f != ops.zero with
      | none => []
      | some fRaw =>
        let bef := evalAltMat ops aMat e fRaw
        let f := ffVecSmul ops (ops.inv bef) fRaw
        let proj := rest.map fun u =>
          let c1 := evalAltMat ops aMat u f
          let c2 := evalAltMat ops aMat u e
          ffVecAdd ops (ffVecSub ops u (ffVecSmul ops c1 e)) (ffVecSmul ops c2 f)
        let nextRem := ffBasisExtract ops proj
        e :: f :: buildSympBasisLoop ops aMat fuel nextRem

/-- Boolean check that `E` is a `d`-element symplectic basis for `aMat`. -/
def verifySympBasisB {q : ℕ} (ops : FFOps q) (d : ℕ) (aMat : Fin d → Fin d → Fin q)
    (E : List (Fin d → Fin q)) : Bool :=
  (E.length == d) &&
  (matRank ops d (E.map Array.ofFn) == d) &&
  (List.finRange d).all fun i => (List.finRange d).all fun j =>
    evalAltMat ops aMat (E.getD i.1 (fun _ => ops.zero)) (E.getD j.1 (fun _ => ops.zero)) ==
      ffStdSympMat ops d i j

def buildSympBasis? {q : ℕ} (ops : FFOps q) (d : ℕ) (aMat : Fin d → Fin d → Fin q) :
    Option (List (Fin d → Fin q)) :=
  let init := (List.finRange d).map (ffStdVec ops d)
  let E := buildSympBasisLoop ops aMat (d / 2) init
  if verifySympBasisB ops d aMat E then some E else none

/-- Find a non-isotropic vector in `span(rem)` for a nondegenerate Hermitian form `hMat`. -/
def findHermNonIso? {q d : ℕ} (ops : FFOps q) (frob : Fin q → Fin q)
    (hMat : Fin d → Fin d → Fin q) (rem : List (Fin d → Fin q)) : Option (Fin d → Fin q) :=
  match rem.find? fun v => evalHermBilinMat ops frob hMat v v != ops.zero with
  | some v => some v
  | none =>
    match rem with
    | [] => none
    | v₁ :: rest =>
      match rest.find? fun v₂ => evalHermBilinMat ops frob hMat v₁ v₂ != ops.zero with
      | none => none
      | some v₂ =>
        ((List.finRange q).map fun c => ffVecAdd ops v₁ (ffVecSmul ops c v₂)).find? fun w =>
          evalHermBilinMat ops frob hMat w w != ops.zero

def buildUnitaryBasisLoop {q d : ℕ} (ops : FFOps q) (frob : Fin q → Fin q)
    (hMat : Fin d → Fin d → Fin q) : ℕ → List (Fin d → Fin q) → List (Fin d → Fin q)
  | 0, _ => []
  | fuel + 1, rem =>
    match findHermNonIso? ops frob hMat rem with
    | none => []
    | some w =>
      let bww := evalHermBilinMat ops frob hMat w w
      match ffUnitNormPreimg? q ops frob (ops.inv bww) with
      | none => []
      | some α =>
        let e := ffVecSmul ops α w
        let proj := rem.map fun u =>
          let c := evalHermBilinMat ops frob hMat e u
          ffVecSub ops u (ffVecSmul ops c e)
        let nextRem := ffBasisExtract ops proj
        e :: buildUnitaryBasisLoop ops frob hMat fuel nextRem

/-- Boolean check that `E` is an orthonormal basis (`B(e_i, e_j) = δ_{ij}`) for `hMat`. -/
def verifyUnitaryBasisB {q : ℕ} (ops : FFOps q) (frob : Fin q → Fin q) (d : ℕ)
    (hMat : Fin d → Fin d → Fin q) (E : List (Fin d → Fin q)) : Bool :=
  (E.length == d) &&
  (matRank ops d (E.map Array.ofFn) == d) &&
  (List.finRange d).all fun i => (List.finRange d).all fun j =>
    evalHermBilinMat ops frob hMat (E.getD i.1 (fun _ => ops.zero)) (E.getD j.1 (fun _ => ops.zero)) ==
      (if i == j then ops.one else ops.zero)

def buildUnitaryBasis? {q : ℕ} (ops : FFOps q) (frob : Fin q → Fin q) (d : ℕ)
    (hMat : Fin d → Fin d → Fin q) : Option (List (Fin d → Fin q)) :=
  let init := (List.finRange d).map (ffStdVec ops d)
  let E := buildUnitaryBasisLoop ops frob hMat d init
  if verifyUnitaryBasisB ops frob d hMat E then some E else none

/-- Find a nonzero singular vector in the span of at most 3 linearly independent vectors `rem`. -/
def findSingularInSpan3? {q d : ℕ} (ops : FFOps q) (qMat : Fin d → Fin d → Fin q)
    (rem : List (Fin d → Fin q)) : Option (Fin d → Fin q) :=
  match rem with
  | [] => none
  | [u] => if evalQuadMat ops d qMat u == ops.zero then some u else none
  | [u₀, u₁] =>
    if evalQuadMat ops d qMat u₁ == ops.zero then some u₁
    else
      ((List.finRange q).map fun c => ffVecAdd ops u₀ (ffVecSmul ops c u₁)).find? fun v =>
        evalQuadMat ops d qMat v == ops.zero
  | u₀ :: u₁ :: u₂ :: _ =>
    if evalQuadMat ops d qMat u₂ == ops.zero then some u₂
    else
      match ((List.finRange q).map fun c => ffVecAdd ops u₁ (ffVecSmul ops c u₂)).find? fun v =>
          evalQuadMat ops d qMat v == ops.zero with
      | some v => some v
      | none =>
        let cands := (List.finRange q).flatMap fun c₁ =>
          (List.finRange q).map fun c₂ =>
            ffVecAdd ops u₀ (ffVecAdd ops (ffVecSmul ops c₁ u₁) (ffVecSmul ops c₂ u₂))
        cands.find? fun v => evalQuadMat ops d qMat v == ops.zero

/-- Orthogonal Witt basis builder: peels hyperbolic pairs `(e_i, f_i)` (`Q=0, B(e,f)=1`), leaving
an anisotropic remainder `aniso` of length `≤ 2` (`0` for hyperbolic, `1` for odd dim, `2` for elliptic). -/
def buildOrthWittLoop {q d : ℕ} (ops : FFOps q) (qMat : Fin d → Fin d → Fin q) :
    ℕ → List (Fin d → Fin q) → List (Fin d → Fin q) × List (Fin d → Fin q)
  | 0, rem => ([], rem)
  | fuel + 1, rem =>
    if rem.length < 2 then ([], rem)
    else
      match findSingularInSpan3? ops qMat rem with
      | none => ([], rem)
      | some e =>
        match rem.find? fun f => evalPolarQuadMat ops qMat e f != ops.zero with
        | none => ([], rem)
        | some fRaw =>
          let bef := evalPolarQuadMat ops qMat e fRaw
          let f1 := ffVecSmul ops (ops.inv bef) fRaw
          let f := ffVecSub ops f1 (ffVecSmul ops (evalQuadMat ops d qMat f1) e)
          let proj := rem.map fun u =>
            let c1 := evalPolarQuadMat ops qMat u f
            let c2 := evalPolarQuadMat ops qMat u e
            ffVecSub ops (ffVecSub ops u (ffVecSmul ops c1 e)) (ffVecSmul ops c2 f)
          let nextRem := ffBasisExtract ops proj
          let recRes := buildOrthWittLoop ops qMat fuel nextRem
          (e :: f :: recRes.1, recRes.2)

/-- Normalize the 0-, 1-, or 2-vector anisotropic remainder for Witt basis. -/
def normOrthAniso? {q d : ℕ} (ops : FFOps q) (p : ℕ) (qMat : Fin d → Fin d → Fin q) :
    List (Fin d → Fin q) → Option (List (Fin d → Fin q))
  | [] => some []
  | [v₀] => if p == 2 then none else some [v₀]
  | [v₀, v₁] =>
    if p == 2 then
      match ffSqrt? q ops (evalQuadMat ops d qMat v₀) with
      | none => none
      | some s₀ =>
        if s₀ == ops.zero then none
        else
          let w₀ := ffVecSmul ops (ops.inv s₀) v₀
          let bw := evalPolarQuadMat ops qMat w₀ v₁
          if bw == ops.zero then none
          else some [w₀, ffVecSmul ops (ops.inv bw) v₁]
    else
      let qv0 := evalQuadMat ops d qMat v₀
      let twoQv0 := ops.add qv0 qv0
      if twoQv0 == ops.zero then none
      else
        let coeff := ops.mul (evalPolarQuadMat ops qMat v₀ v₁) (ops.inv twoQv0)
        some [v₀, ffVecSub ops v₁ (ffVecSmul ops coeff v₀)]
  | _ => none

/-- Verify a Witt decomposition `(hyp, aniso)` for `(ops, p, d, qMat)`. -/
def verifyOrthWittB {q : ℕ} (ops : FFOps q) (p d : ℕ) (qMat : Fin d → Fin d → Fin q)
    (hyp aniso : List (Fin d → Fin q)) : Bool :=
  let all := hyp ++ aniso
  (hyp.length % 2 == 0) && (aniso.length ≤ 2) && (all.length == d) &&
  (matRank ops d (all.map Array.ofFn) == d) &&
  ((List.range (hyp.length / 2)).all fun k =>
    let e := hyp.getD (2 * k) (fun _ => ops.zero)
    let f := hyp.getD (2 * k + 1) (fun _ => ops.zero)
    (evalQuadMat ops d qMat e == ops.zero) &&
    (evalQuadMat ops d qMat f == ops.zero) &&
    (evalPolarQuadMat ops qMat e f == ops.one)) &&
  (List.finRange hyp.length).all (fun i => (List.finRange hyp.length).all fun j =>
    let vi := hyp.getD i.1 (fun _ => ops.zero)
    let vj := hyp.getD j.1 (fun _ => ops.zero)
    if (i.1 / 2 == j.1 / 2) && (i != j) then evalPolarQuadMat ops qMat vi vj == ops.one
    else evalPolarQuadMat ops qMat vi vj == ops.zero) &&
  (hyp.all fun h => aniso.all fun w => evalPolarQuadMat ops qMat h w == ops.zero) &&
  (match aniso with
   | [] => true
   | [v₀] => (p != 2) && (evalQuadMat ops d qMat v₀ != ops.zero)
   | [v₀, v₁] =>
     if p == 2 then
       (evalQuadMat ops d qMat v₀ == ops.one) &&
       (evalPolarQuadMat ops qMat v₀ v₁ == ops.one) &&
       (evalQuadMat ops d qMat v₁ != ops.zero) &&
       ((List.finRange q).all fun c =>
         evalQuadMat ops d qMat (ffVecAdd ops v₀ (ffVecSmul ops c v₁)) != ops.zero)
     else
       let q0 := evalQuadMat ops d qMat v₀
       let q1 := evalQuadMat ops d qMat v₁
       (q0 != ops.zero) && (q1 != ops.zero) &&
       (evalPolarQuadMat ops qMat v₀ v₁ == ops.zero) &&
       !((List.finRange q).any fun y => ops.mul (ops.mul y y) q0 == ops.neg q1)
   | _ => false)

def buildOrthWitt? {q : ℕ} (ops : FFOps q) (p d : ℕ) (qMat : Fin d → Fin d → Fin q) :
    Option (List (Fin d → Fin q) × List (Fin d → Fin q)) :=
  let init := (List.finRange d).map (ffStdVec ops d)
  let raw := buildOrthWittLoop ops qMat (d / 2) init
  match normOrthAniso? ops p qMat raw.2 with
  | none => none
  | some aniso =>
    if verifyOrthWittB ops p d qMat raw.1 aniso then some (raw.1, aniso) else none

#assert_computable ffVecAdd ffVecSub ffVecSmul ffVecIsZero ffStdVec ffMatMulVec ffColsMat
  isMatInverseB ffSolveCol? ffInvertMat? ffProjEq ffFindPG? ffFindSing? permOfFinFun
  ffFindPrim ffFindNonSquare ffNormOneGen ffSqrt? ffUnitNormPreimg? ffArtinSchreier?
  ffBasisExtract ffStdSympMat buildSympBasisLoop verifySympBasisB buildSympBasis?
  findHermNonIso? buildUnitaryBasisLoop verifyUnitaryBasisB buildUnitaryBasis?
  findSingularInSpan3? buildOrthWittLoop normOrthAniso? verifyOrthWittB buildOrthWitt?

/-! ## 3. Algebraic specifications for `FFOps` helpers & basis builders -/

noncomputable section BasisProofs

theorem evalQuadMat_eq {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (qMat : Fin d → Fin d → Fin q) (v : Fin d → Fin q) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    eF ⟨evalQuadMat ops d qMat v⟩ =
      quadFormOfMat (fun x => eF ⟨x⟩) qMat (fun i => eF ⟨v i⟩) := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  have hrow : ∀ i : Fin d, ∀ (l : List (Fin d)) (init : Fin q),
      eF ⟨l.foldl (fun acc2 j =>
        if i.1 ≤ j.1 then ops.add acc2 (ops.mul (qMat i j) (ops.mul (v i) (v j))) else acc2) init⟩ =
      eF ⟨init⟩ + (l.map fun j =>
        if i.1 ≤ j.1 then eF ⟨qMat i j⟩ * (eF ⟨v i⟩ * eF ⟨v j⟩) else 0).sum := by
    intro i l; induction l with
    | nil => intro init; simp
    | cons j t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs with hij
      · rw [ih]; change eF (⟨init⟩ + ⟨qMat i j⟩ * (⟨v i⟩ * ⟨v j⟩)) + _ = _
        rw [map_add, map_mul, map_mul, add_assoc]
      · rw [ih, zero_add]
  have houter : ∀ (l : List (Fin d)) (init : Fin q),
      eF ⟨l.foldl (fun acc i => (List.finRange d).foldl (fun acc2 j =>
        if i.1 ≤ j.1 then ops.add acc2 (ops.mul (qMat i j) (ops.mul (v i) (v j))) else acc2) acc) init⟩ =
      eF ⟨init⟩ + (l.map fun i => ∑ j : Fin d,
        if i.1 ≤ j.1 then eF ⟨qMat i j⟩ * (eF ⟨v i⟩ * eF ⟨v j⟩) else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, hrow i (List.finRange d) init,
        Fin.sum_univ_def, add_assoc]
  rw [evalQuadMat, houter (List.finRange d) ops.zero]
  change eF (0 : FFCarrier q ops) + _ = _
  rw [map_zero, zero_add, ← Fin.sum_univ_def]
  rfl

theorem ffMatMulVec_eq {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (A : Fin d → Fin d → Fin q) (v : Fin d → Fin q) (i : Fin d) :
    eF ⟨ffMatMulVec ops A v i⟩ = ∑ j : Fin d, eF ⟨A i j⟩ * eF ⟨v j⟩ := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  have hfold : ∀ (l : List (Fin d)) (init : Fin q),
      eF ⟨l.foldl (fun acc j => ops.add acc (ops.mul (A i j) (v j))) init⟩ =
      eF ⟨init⟩ + (l.map fun j => eF ⟨A i j⟩ * eF ⟨v j⟩).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons j t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      change eF (⟨init⟩ + ⟨A i j⟩ * ⟨v j⟩) + _ = _; rw [map_add, map_mul, add_assoc]
  rw [ffMatMulVec, hfold (List.finRange d) ops.zero]
  change eF (0 : FFCarrier q ops) + _ = _
  rw [map_zero, zero_add, Fin.sum_univ_def]

theorem ffVecAdd_eq {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (u v : Fin d → Fin q) (i : Fin d) :
    eF ⟨ffVecAdd ops u v i⟩ = eF ⟨u i⟩ + eF ⟨v i⟩ := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  exact map_add eF ⟨u i⟩ ⟨v i⟩

theorem ffVecSub_eq {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (u v : Fin d → Fin q) (i : Fin d) :
    eF ⟨ffVecSub ops u v i⟩ = eF ⟨u i⟩ - eF ⟨v i⟩ := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  change eF (⟨u i⟩ + ⟨ops.neg (v i)⟩) = eF ⟨u i⟩ - eF ⟨v i⟩
  rw [map_add, checkFieldOps_neg_eq hOps, map_neg, sub_eq_add_neg]

theorem ffVecSmul_eq {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (c : Fin q) (v : Fin d → Fin q) (i : Fin d) :
    eF ⟨ffVecSmul ops c v i⟩ = eF ⟨c⟩ * eF ⟨v i⟩ := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  exact map_mul eF ⟨c⟩ ⟨v i⟩

theorem ffVecIsZero_iff {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (v : Fin d → Fin q) :
    ffVecIsZero ops v = true ↔ (fun i => eF ⟨v i⟩) = 0 := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  simp only [ffVecIsZero, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · intro h; ext i; rw [h i]; exact map_zero eF
  · intro h i
    have hi := congrFun h i
    exact congrArg FFCarrier.val (eF.injective (hi.trans (map_zero eF).symm))

theorem ffProjEq_iff {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (u v : Fin d → Fin q) :
    ffProjEq ops u v = true ↔
      ∃ (hu : (fun i => eF ⟨u i⟩) ≠ 0) (hv : (fun i => eF ⟨v i⟩) ≠ 0),
        Projectivization.mk (GaloisField p fDeg) (fun i => eF ⟨u i⟩) hu =
          Projectivization.mk (GaloisField p fDeg) (fun i => eF ⟨v i⟩) hv := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let uK : Fin d → K := fun i => eF ⟨u i⟩
  let vK : Fin d → K := fun i => eF ⟨v i⟩
  simp only [ffProjEq, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq]
  constructor
  · rintro ⟨⟨hu0, hv0⟩, hcross⟩
    have hu : uK ≠ 0 := mt (ffVecIsZero_iff hOps eF u).2 (by simp [hu0])
    have hv : vK ≠ 0 := mt (ffVecIsZero_iff hOps eF v).2 (by simp [hv0])
    refine ⟨hu, hv, (Projectivization.mk_eq_mk_iff K uK vK hu hv).2 ?_⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, uK j₀ ≠ 0 := by
      by_contra h; apply hu; ext j; push Not at h; exact h j
    have hvk_nz : vK j₀ ≠ 0 := by
      by_contra h0; apply hv; ext i
      have hcr : eF ⟨u i⟩ * eF ⟨v j₀⟩ = eF ⟨u j₀⟩ * eF ⟨v i⟩ := by
        rw [← map_mul, ← map_mul]; exact congrArg (fun x : Fin q => eF ⟨x⟩) (hcross i j₀)
      change uK i * vK j₀ = uK j₀ * vK i at hcr
      rw [h0, mul_zero] at hcr
      exact (mul_eq_zero.1 hcr.symm).resolve_left hj₀
    refine ⟨Units.mk0 (uK j₀ / vK j₀) (div_ne_zero hj₀ hvk_nz), ?_⟩
    ext i
    have hcr : eF ⟨u i⟩ * eF ⟨v j₀⟩ = eF ⟨u j₀⟩ * eF ⟨v i⟩ := by
      rw [← map_mul, ← map_mul]; exact congrArg (fun x : Fin q => eF ⟨x⟩) (hcross i j₀)
    change uK i * vK j₀ = uK j₀ * vK i at hcr
    change (uK j₀ / vK j₀) * vK i = uK i
    field_simp [hvk_nz]; linear_combination -hcr
  · rintro ⟨hu, hv, hmk⟩
    have hu0 : ffVecIsZero ops u = false :=
      Bool.eq_false_iff.2 (mt (ffVecIsZero_iff hOps eF u).1 hu)
    have hv0 : ffVecIsZero ops v = false :=
      Bool.eq_false_iff.2 (mt (ffVecIsZero_iff hOps eF v).1 hv)
    refine ⟨⟨hu0, hv0⟩, fun i j => ?_⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K uK vK hu hv).1 hmk
    have hi := congrFun hc i; have hj := congrFun hc j
    change (c : K) * vK i = uK i at hi; change (c : K) * vK j = uK j at hj
    apply congrArg FFCarrier.val; apply eF.injective
    rw [show (⟨ops.mul (u i) (v j)⟩ : FFCarrier q ops) = ⟨u i⟩ * ⟨v j⟩ from rfl,
      show (⟨ops.mul (u j) (v i)⟩ : FFCarrier q ops) = ⟨u j⟩ * ⟨v i⟩ from rfl,
      map_mul, map_mul]
    change uK i * vK j = uK j * vK i; rw [← hi, ← hj]; ring

theorem ffFindPG?_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (v : Fin D.d → Fin D.q) :
    let _ : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    let _ : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let vK : Fin D.d → K := fun i => G.eF ⟨v i⟩
    (∀ P : Fin D.N_pg, ffFindPG? D v = some P →
      ∃ hv : vK ≠ 0, G.ιPG P = Projectivization.mk K vK hv) ∧
    (vK ≠ 0 → ∃ P : Fin D.N_pg, ffFindPG? D v = some P) := by
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let vK : Fin D.d → K := fun i => G.eF ⟨v i⟩
  constructor
  · intro P hP
    have hpred := List.find?_some hP
    obtain ⟨hv, _, hmk⟩ := (ffProjEq_iff G.hOps G.eF v (D.coordPG P)).1 hpred
    refine ⟨hv, ?_⟩
    rw [← Projectivization.mk_rep (G.ιPG P)]
    exact ((Projectivization.mk_eq_mk_iff K _ _ _ _).2 (G.hcvec P)).trans hmk.symm
  · intro hv
    obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K vK hv)
    have htrue : ffProjEq D.ops v (D.coordPG P) = true := by
      refine (ffProjEq_iff G.hOps G.eF v (D.coordPG P)).2 ⟨hv, ?_, ?_⟩
      · intro h0; obtain ⟨c, hc⟩ := G.hcvec P
        exact (G.ιPG P).rep_ne_zero (by ext i; have := congrFun hc i; simp [h0] at this; exact this.symm)
      · have hv_c : (fun k => G.eF ⟨D.coordPG P k⟩) ≠ 0 := fun h0 => by
          obtain ⟨c, hc⟩ := G.hcvec P
          exact (G.ιPG P).rep_ne_zero (by ext i; have := congrFun hc i; simp [h0] at this; exact this.symm)
        have h1 := ((Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv_c).2 (G.hcvec P))
        rw [Projectivization.mk_rep, hP] at h1
        exact h1
    rcases hres : ffFindPG? D v with _ | P₀
    · exfalso; exact List.find?_eq_none.1 hres P (List.mem_finRange P) htrue
    · exact ⟨P₀, rfl⟩

theorem ffFindSing?_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (v : Fin D.d → Fin D.q) :
    let _ : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    let _ : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let vK : Fin D.d → K := fun i => G.eF ⟨v i⟩
    (∀ s : Fin M, ffFindSing? D G.hMleN v = some s →
      ∃ hv : vK ≠ 0, G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K vK hv) ∧
    (∀ (hv : vK ≠ 0) (s : Fin M),
      G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K vK hv →
      ∃ s' : Fin M, ffFindSing? D G.hMleN v = some s') := by
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let vK : Fin D.d → K := fun i => G.eF ⟨v i⟩
  constructor
  · intro s hs
    have hpred := List.find?_some hs
    obtain ⟨hv, _, hmk⟩ := (ffProjEq_iff G.hOps G.eF v (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)).1 hpred
    refine ⟨hv, ?_⟩
    rw [← Projectivization.mk_rep (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)]
    exact ((Projectivization.mk_eq_mk_iff K _ _ _ _).2 (G.hcvec _)).trans hmk.symm
  · intro hv s hs
    have htrue : ffProjEq D.ops v (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = true := by
      refine (ffProjEq_iff G.hOps G.eF v (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)).2 ⟨hv, ?_, ?_⟩
      · intro h0; obtain ⟨c, hc⟩ := G.hcvec ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
        exact (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep_ne_zero (by
          ext i; have := congrFun hc i; simp [h0] at this; exact this.symm)
      · have hv_c : (fun k => G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k⟩) ≠ 0 := fun h0 => by
          obtain ⟨c, hc⟩ := G.hcvec ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
          exact (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep_ne_zero (by
            ext i; have := congrFun hc i; simp [h0] at this; exact this.symm)
        have hmk := (Projectivization.mk_eq_mk_iff K _ _
          (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep_ne_zero hv_c).2
          (G.hcvec ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)
        rwa [Projectivization.mk_rep, hs] at hmk
    rcases hres : ffFindSing? D G.hMleN v with _ | s₀
    · exfalso; exact List.find?_eq_none.1 hres s (List.mem_finRange s) htrue
    · exact ⟨s₀, rfl⟩

theorem permOfFinFun_apply {M : ℕ} {f : Fin M → Fin M} (hinj : Function.Injective f) (x : Fin M) :
    permOfFinFun M f x = f x := by
  have hnd : ((List.finRange M).map f).Nodup :=
    (List.nodup_map_iff_inj_on (List.nodup_finRange M)).2 fun a _ b _ h => hinj h
  simp only [permOfFinFun, hnd, ↓reduceIte]
  exact Geometry.permOfFun_apply hinj x

/-! ### Field element finders -/

theorem ffFindPrim_spec {p fDeg q : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : p ^ fDeg = q)
    {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p fDeg
    let prim := ffFindPrim q ops
    ∃ hnz : eF ⟨prim⟩ ≠ 0,
      orderOf (Units.mk0 (eF ⟨prim⟩) hnz) = q - 1 ∧
      Subgroup.zpowers (Units.mk0 (eF ⟨prim⟩) hnz) = ⊤ := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p fDeg (by omega), hq]
  have hcardU : Fintype.card Kˣ = q - 1 := by rw [Fintype.card_units, hcardK]
  have hq2 : 2 ≤ q := by
    have hp2 : 2 ≤ p := Fact.out (p := p.Prime) |>.two_le
    rw [← hq]; exact hp2.trans (Nat.le_self_pow (by omega) p)
  have hpow_eq : ∀ (c : Fin q) (k : ℕ), eF ⟨ops.pow c k⟩ = (eF ⟨c⟩) ^ k := fun c k => by
    have h1 : (⟨ops.pow c k⟩ : FFCarrier q ops) = (⟨c⟩ : FFCarrier q ops) ^ k :=
      FFOps.pow_eq ops hOps k c
    rw [h1, map_pow]
  obtain ⟨u₀, hu₀⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_u0 : orderOf u₀ = q - 1 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hu₀
    rwa [Nat.card_eq_fintype_card, hcardU] at h1
  let c₀ : Fin q := (eF.symm (u₀ : K)).val
  have hc0_nz : c₀ ≠ ops.zero := fun h0 => u₀.ne_zero (by
    have := congrArg (fun x : Fin q => eF ⟨x⟩) h0
    change eF (eF.symm (u₀ : K)) = eF (0 : FFCarrier q ops) at this
    rwa [eF.apply_symm_apply, map_zero] at this)
  have hc0_nd : ((List.range (q - 1)).map (ops.pow c₀)).Nodup := by
    refine (List.nodup_map_iff_inj_on (List.nodup_range)).2 fun i hi j hj hij => ?_
    rw [List.mem_range] at hi hj
    have he := congrArg (fun x : Fin q => eF ⟨x⟩) hij
    rw [hpow_eq, hpow_eq] at he
    have hc0_val : eF ⟨c₀⟩ = (u₀ : K) := eF.apply_symm_apply _
    rw [hc0_val] at he
    have hu_eq : u₀ ^ i = u₀ ^ j := Units.ext (by simpa using he)
    exact (pow_injOn_Iio_orderOf (x := u₀)) (by rw [hord_u0]; exact hi) (by rw [hord_u0]; exact hj) hu_eq
  have hc0_ok : ((c₀ != ops.zero) && ((List.range (q - 1)).map (ops.pow c₀)).Nodup) = true := by
    simp [hc0_nz, hc0_nd]
  rcases hfind : (List.finRange q).find? (fun c =>
      (c != ops.zero) && ((List.range (q - 1)).map (ops.pow c)).Nodup) with _ | g
  · exfalso; exact List.find?_eq_none.1 hfind c₀ (List.mem_finRange c₀) hc0_ok
  · have hg_ok := List.find?_some hfind
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hg_ok
    have hprim_eq : ffFindPrim q ops = g := by simp [ffFindPrim, hfind]
    rw [hprim_eq]
    have hgnz : eF ⟨g⟩ ≠ 0 := fun h0 => hg_ok.1 (congrArg FFCarrier.val (eF.injective (h0.trans (map_zero eF).symm)))
    let gU : Kˣ := Units.mk0 (eF ⟨g⟩) hgnz
    have hinj_g : ∀ i ∈ List.range (q - 1), ∀ j ∈ List.range (q - 1), gU ^ i = gU ^ j → i = j := by
      intro i hi j hj hij
      have hval := congrArg Units.val hij
      simp only [gU, Units.val_pow_eq_pow_val, Units.val_mk0] at hval
      rw [← hpow_eq, ← hpow_eq] at hval
      have hfin : ops.pow g i = ops.pow g j := congrArg FFCarrier.val (eF.injective hval)
      exact (List.nodup_map_iff_inj_on List.nodup_range).1 (of_decide_eq_true hg_ok.2) i hi j hj hfin
    have hcard_zp : q - 1 ≤ Fintype.card (Subgroup.zpowers gU) := by
      let f : ℕ → Subgroup.zpowers gU := fun i => ⟨gU ^ i, Subgroup.mem_zpowers_iff.2 ⟨i, by simp⟩⟩
      let img : List (Subgroup.zpowers gU) := (List.range (q - 1)).map f
      have hnd_img : img.Nodup := (List.nodup_map_iff_inj_on List.nodup_range).2 fun i hi j hj h =>
        hinj_g i hi j hj (congrArg Subtype.val h)
      calc q - 1 = img.length := by simp [img]
        _ ≤ Fintype.card (Subgroup.zpowers gU) := hnd_img.length_le_card
    have hord : orderOf gU = q - 1 := by
      have hdvd : orderOf gU ∣ q - 1 := by rw [← hcardU]; exact orderOf_dvd_card
      have hle1 : orderOf gU ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
      have hle2 : q - 1 ≤ orderOf gU := by rwa [← Nat.card_eq_fintype_card, Nat.card_zpowers] at hcard_zp
      omega
    have hzp : Subgroup.zpowers gU = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, hcardU])
    exact ⟨hgnz, hord, hzp⟩

theorem ffFindNonSquare_spec {p fDeg q : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : p ^ fDeg = q)
    (hp2 : p ≠ 2) {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let ns := ffFindNonSquare q ops
    eF ⟨ns⟩ ≠ 0 ∧ ¬ IsSquare (eF ⟨ns⟩) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q := by rw [Fintype.card_eq_nat_card, GaloisField.card p fDeg (by omega), hq]
  have hq_odd : Odd q := by
    rw [← hq]; exact (Fact.out (p := p.Prime) |>.odd_of_ne_two hp2).pow
  obtain ⟨hprim_nz, hprim_ord, hprim_gen⟩ := ffFindPrim_spec hf hq hOps eF
  let pU : Kˣ := Units.mk0 (eF ⟨ffFindPrim q ops⟩) hprim_nz
  have hnsq_pU : ¬ IsSquare (eF ⟨ffFindPrim q ops⟩) := by
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h => hprim_nz (by rw [hy, h, mul_zero])
    let yU : Kˣ := Units.mk0 y hy0
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hprim_gen ▸ Subgroup.mem_top yU)
    have h2k : pU ^ (2 * k) = pU ^ (1 : ℤ) := by
      apply Units.ext
      simp only [zpow_one, pU, Units.val_mk0]
      rw [show (2 * k : ℤ) = k + k by ring, zpow_add, Units.val_mul, congrArg Units.val hk]
      exact hy.symm
    have hdvd : ((q - 1 : ℕ) : ℤ) ∣ 2 * k - 1 := by
      rw [← hprim_ord]; exact orderOf_dvd_iff_zpow_eq_one.2 (by rw [zpow_sub, h2k, mul_inv_cancel])
    have hev : (2 : ℤ) ∣ (q - 1 : ℕ) := by
      obtain ⟨m, hm⟩ := hq_odd; exact ⟨m, by omega⟩
    have h2_1 : (2 : ℤ) ∣ 2 * k - 1 := hev.trans hdvd
    omega
  let c₀ : Fin q := ffFindPrim q ops
  have hc0_ok : ((c₀ != ops.zero) && !((List.finRange q).any fun y => ops.mul y y == c₀)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    refine ⟨fun h0 => hprim_nz (by
      have := congrArg (fun x : Fin q => eF ⟨x⟩) h0
      simpa using this.trans (map_zero eF)), fun y _ hy => hnsq_pU ⟨eF ⟨y⟩, by
        have := congrArg (fun x : Fin q => eF ⟨x⟩) hy
        rw [show (⟨ops.mul y y⟩ : FFCarrier q ops) = ⟨y⟩ * ⟨y⟩ from rfl, map_mul] at this
        exact this.symm⟩⟩
  rcases hfind : (List.finRange q).find? (fun c =>
      (c != ops.zero) && !((List.finRange q).any fun y => ops.mul y y == c)) with _ | g
  · exfalso; exact List.find?_eq_none.1 hfind c₀ (List.mem_finRange c₀) hc0_ok
  · have hg_ok := List.find?_some hfind
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hg_ok
    have hns_eq : ffFindNonSquare q ops = g := by simp [ffFindNonSquare, hfind]
    rw [hns_eq]
    refine ⟨fun h0 => hg_ok.1 (congrArg FFCarrier.val (eF.injective (h0.trans (map_zero eF).symm))), ?_⟩
    rintro ⟨y, hy⟩
    let yFin : Fin q := (eF.symm y).val
    exact hg_ok.2 yFin (List.mem_finRange yFin) (congrArg FFCarrier.val (eF.injective (by
      rw [show (⟨ops.mul yFin yFin⟩ : FFCarrier q ops) = ⟨yFin⟩ * ⟨yFin⟩ from rfl, map_mul]
      have hyf : eF ⟨yFin⟩ = y := eF.apply_symm_apply y
      rw [hyf, ← hy])))

theorem ffNormOneGen_spec {p f q q0 : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hq : p ^ (2 * f) = q)
    (hq0 : p ^ f = q0) {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p (2 * f))
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : ∀ x, σ x = x ^ q0) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p (2 * f)
    let lam0 := ffNormOneGen q q0 ops
    ∃ hnz : eF ⟨lam0⟩ ≠ 0,
      eF ⟨lam0⟩ * σ (eF ⟨lam0⟩) = 1 ∧
      orderOf (Units.mk0 (eF ⟨lam0⟩) hnz) = q0 + 1 ∧
      ∀ μ : Kˣ, (μ : K) * σ (μ : K) = 1 → μ ∈ Subgroup.zpowers (Units.mk0 (eF ⟨lam0⟩) hnz) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  have hq0_ge2 : 2 ≤ q0 := by
    rw [← hq0]; exact (Fact.out (p := p.Prime) |>.two_le).trans (Nat.le_self_pow (by omega) p)
  have hq_sq : q = q0 * q0 := by rw [← hq, ← hq0, two_mul, pow_add]
  obtain ⟨hpnz, hpord, hpgen⟩ := ffFindPrim_spec (by omega : 1 ≤ 2 * f) hq hOps eF
  let pU : Kˣ := Units.mk0 (eF ⟨ffFindPrim q ops⟩) hpnz
  have hpow_eq : eF ⟨ffNormOneGen q q0 ops⟩ = (pU : K) ^ (q0 - 1) := by
    unfold ffNormOneGen
    have h1 : (⟨ops.pow (ffFindPrim q ops) (q0 - 1)⟩ : FFCarrier q ops) =
        (⟨ffFindPrim q ops⟩ : FFCarrier q ops) ^ (q0 - 1) := FFOps.pow_eq ops hOps (q0 - 1) _
    rw [h1, map_pow]; rfl
  have hnz : eF ⟨ffNormOneGen q q0 ops⟩ ≠ 0 := by rw [hpow_eq]; exact pow_ne_zero _ hpnz
  let lU : Kˣ := Units.mk0 (eF ⟨ffNormOneGen q q0 ops⟩) hnz
  have hlamU_eq : lU = pU ^ (q0 - 1) := Units.ext (by simpa [lU] using hpow_eq)
  have hnorm1 : eF ⟨ffNormOneGen q q0 ops⟩ * σ (eF ⟨ffNormOneGen q q0 ops⟩) = 1 := by
    rw [hpow_eq, hσ, ← pow_mul, ← pow_add]
    have hexp : q0 - 1 + (q0 - 1) * q0 = q - 1 := by
      have h1 : (q0 - 1) * (q0 + 1) = q0 * q0 - 1 := by
        have hq0_sq1 : 1 ≤ q0 * q0 := by nlinarith
        zify [show 1 ≤ q0 by omega, hq0_sq1]; ring
      rw [hq_sq]; nlinarith
    rw [hexp, show (pU : K) ^ (q - 1) = ((pU ^ (q - 1) : Kˣ) : K) from rfl, ← hpord, pow_orderOf_eq_one]; rfl
  have hord : orderOf lU = q0 + 1 := by
    rw [hlamU_eq, orderOf_pow, hpord]
    have hgcd : Nat.gcd (q - 1) (q0 - 1) = q0 - 1 := by
      apply Nat.gcd_eq_right
      rw [hq_sq]; refine ⟨q0 + 1, ?_⟩
      have hq0_sq1 : 1 ≤ q0 * q0 := by nlinarith
      zify [show 1 ≤ q0 by omega, hq0_sq1]; ring
    rw [hgcd, hq_sq]
    have hdiv : (q0 * q0 - 1) / (q0 - 1) = q0 + 1 := by
      refine Nat.div_eq_of_eq_mul_left (by omega) ?_
      have hq0_sq1 : 1 ≤ q0 * q0 := by nlinarith
      zify [show 1 ≤ q0 by omega, hq0_sq1]; ring
    exact hdiv
  refine ⟨hnz, hnorm1, hord, fun μ hμ => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hpgen ▸ Subgroup.mem_top μ)
  have hk_pow : μ ^ (q0 + 1) = 1 := Units.ext (by
    change (μ : K) ^ (q0 + 1) = 1
    calc (μ : K) ^ (q0 + 1)
        = (μ : K) * (μ : K) ^ q0 := by rw [pow_succ']
      _ = (μ : K) * σ (μ : K) := by rw [← hσ (μ : K)]
      _ = 1 := hμ)
  rw [← hk, ← zpow_natCast, ← zpow_mul] at hk_pow
  have hq_ge1 : 1 ≤ q := by rw [hq_sq]; nlinarith
  have hdvd : (q - 1 : ℤ) ∣ k * (q0 + 1 : ℕ) := by
    have h1 := orderOf_dvd_iff_zpow_eq_one (x := pU) |>.2 hk_pow
    rw [hpord] at h1
    zify [hq_ge1] at h1
    exact h1
  have hq01_dvd : (q0 - 1 : ℤ) ∣ k := by
    have hfact : (q - 1 : ℤ) = (q0 - 1 : ℤ) * (q0 + 1 : ℤ) := by
      have : (q : ℤ) = (q0 : ℤ) * q0 := by exact_mod_cast hq_sq
      linarith
    rw [hfact] at hdvd
    exact Int.dvd_of_mul_dvd_mul_right (by omega : (q0 + 1 : ℤ) ≠ 0) (by simpa [mul_comm] using hdvd)
  obtain ⟨m, hm⟩ := hq01_dvd
  refine Subgroup.mem_zpowers_iff.2 ⟨m, ?_⟩
  change lU ^ m = μ
  rw [← hk, hlamU_eq, ← zpow_natCast, ← zpow_mul]
  congr 1
  zify [show 1 ≤ q0 by omega]
  rw [hm, mul_comm]

theorem ffSqrt?_spec {p fDeg q : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : p ^ fDeg = q)
    (hp2 : p = 2) {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg) (c : Fin q) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    ∃ y : Fin q, ffSqrt? q ops c = some y ∧ eF ⟨y⟩ * eF ⟨y⟩ = eF ⟨c⟩ := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  have hchar2 : CharP K 2 := by subst hp2; exact inferInstance
  let frobK : K →+* K := frobenius K 2
  have hsurj : Function.Surjective frobK :=
    Finite.injective_iff_surjective.1 frobK.injective
  obtain ⟨yK, hyK⟩ := hsurj (eF ⟨c⟩)
  let y₀ : Fin q := (eF.symm yK).val
  have hy0_ok : (ops.mul y₀ y₀ == c) = true := beq_iff_eq.2 (congrArg FFCarrier.val (eF.injective (by
    rw [show (⟨ops.mul y₀ y₀⟩ : FFCarrier q ops) = ⟨y₀⟩ * ⟨y₀⟩ from rfl, map_mul]
    have hyf : eF ⟨y₀⟩ = yK := eF.apply_symm_apply yK
    rw [hyf, ← sq, ← hyK]; rfl)))
  rcases hfind : ffSqrt? q ops c with _ | y
  · exfalso; exact List.find?_eq_none.1 hfind y₀ (List.mem_finRange y₀) hy0_ok
  · have hy_ok := beq_iff_eq.1 (List.find?_some (p := fun y => ops.mul y y == c) hfind)
    exact ⟨y, rfl, by
      have := congrArg (fun x : Fin q => eF ⟨x⟩) hy_ok
      rwa [show (⟨ops.mul y y⟩ : FFCarrier q ops) = ⟨y⟩ * ⟨y⟩ from rfl, map_mul] at this⟩

theorem ffUnitNormPreimg?_spec {p f q : ℕ} [Fact p.Prime] (_hf : 1 ≤ f) (_hq : p ^ (2 * f) = q)
    {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p (2 * f))
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ_inv : σ.symm = σ) (hσ_ne : σ ≠ RingEquiv.refl _)
    (frob : Fin q → Fin q) (hσ_frob : ∀ x, σ (eF ⟨x⟩) = eF ⟨frob x⟩)
    (c : Fin q) (hcfix : σ (eF ⟨c⟩) = eF ⟨c⟩) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    ∃ x : Fin q, ffUnitNormPreimg? q ops frob c = some x ∧ eF ⟨x⟩ * σ (eF ⟨x⟩) = eF ⟨c⟩ := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨xK, hxK⟩ := (hermitian_norm_trace_surjective σ hσ_inv hσ_ne).1 (eF ⟨c⟩) hcfix
  let x₀ : Fin q := (eF.symm xK).val
  have hx0_ok : (ops.mul x₀ (frob x₀) == c) = true := beq_iff_eq.2 (congrArg FFCarrier.val (eF.injective (by
    rw [show (⟨ops.mul x₀ (frob x₀)⟩ : FFCarrier q ops) = ⟨x₀⟩ * ⟨frob x₀⟩ from rfl, map_mul]
    have h1 : eF ⟨x₀⟩ = xK := eF.apply_symm_apply xK
    rw [← hσ_frob x₀, h1, hxK])))
  rcases hfind : ffUnitNormPreimg? q ops frob c with _ | x
  · exfalso; exact List.find?_eq_none.1 hfind x₀ (List.mem_finRange x₀) hx0_ok
  · have hx_ok := beq_iff_eq.1 (List.find?_some (p := fun x => ops.mul x (frob x) == c) hfind)
    refine ⟨x, rfl, ?_⟩
    have hmul := congrArg (fun z : Fin q => eF ⟨z⟩) hx_ok
    rw [show (⟨ops.mul x (frob x)⟩ : FFCarrier q ops) = ⟨x⟩ * ⟨frob x⟩ from rfl, map_mul] at hmul
    rwa [← hσ_frob x] at hmul

theorem ffArtinSchreier?_spec {p fDeg q : ℕ} [Fact p.Prime] (_hf : 1 ≤ fDeg) (_hq : p ^ fDeg = q)
    {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (c : Fin q) (hex : ∃ γK : GaloisField p fDeg, γK * γK + γK = eF ⟨c⟩) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    ∃ γ : Fin q, ffArtinSchreier? q ops c = some γ ∧ eF ⟨γ⟩ * eF ⟨γ⟩ + eF ⟨γ⟩ = eF ⟨c⟩ := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  obtain ⟨γK, hγK⟩ := hex
  let γ₀ : Fin q := (eF.symm γK).val
  have hγ0_ok : (ops.add (ops.mul γ₀ γ₀) γ₀ == c) = true :=
    beq_iff_eq.2 (congrArg FFCarrier.val (eF.injective (by
      rw [show (⟨ops.add (ops.mul γ₀ γ₀) γ₀⟩ : FFCarrier q ops) = ⟨γ₀⟩ * ⟨γ₀⟩ + ⟨γ₀⟩ from rfl,
        map_add, map_mul]
      have h1 : eF ⟨γ₀⟩ = γK := eF.apply_symm_apply γK
      rw [h1, hγK])))
  rcases hfind : ffArtinSchreier? q ops c with _ | γ
  · exfalso; exact List.find?_eq_none.1 hfind γ₀ (List.mem_finRange γ₀) hγ0_ok
  · have hγ_ok := beq_iff_eq.1 (List.find?_some (p := fun γ => ops.add (ops.mul γ γ) γ == c) hfind)
    refine ⟨γ, rfl, ?_⟩
    have := congrArg (fun z : Fin q => eF ⟨z⟩) hγ_ok
    rwa [show (⟨ops.add (ops.mul γ γ) γ⟩ : FFCarrier q ops) = ⟨γ⟩ * ⟨γ⟩ + ⟨γ⟩ from rfl,
      map_add, map_mul] at this

theorem artinSchreier_index_two {fDeg : ℕ} (_hf : 1 ≤ fDeg) (a b : GaloisField 2 fDeg)
    (ha : ¬ ∃ γ : GaloisField 2 fDeg, γ * γ + γ = a)
    (hb : ¬ ∃ γ : GaloisField 2 fDeg, γ * γ + γ = b) :
    ∃ γ : GaloisField 2 fDeg, γ * γ + γ = a + b := by
  classical
  let K := GaloisField 2 fDeg
  let _ : Fintype K := Fintype.ofFinite K
  have hchar2 : CharP K 2 := inferInstance
  let φ : K →+ K :=
    { toFun := fun x => x * x + x
      map_zero' := by simp
      map_add' := fun x y => by
        have h2xy : (x * y) + (x * y) = 0 := by
          rw [← two_mul]; change ((2 : ℕ) : K) * (x * y) = 0
          rw [(CharP.cast_eq_zero_iff K 2 2).2 (dvd_refl 2), zero_mul]
        calc (x + y) * (x + y) + (x + y)
            = x * x + x + (y * y + y) + (x * y + x * y) := by ring
          _ = (x * x + x) + (y * y + y) := by rw [h2xy, add_zero] }
  have hker_mem : ∀ x : K, x ∈ φ.ker ↔ x ∈ ({0, 1} : Finset K) := by
    intro x
    simp only [AddMonoidHom.mem_ker, Finset.mem_insert, Finset.mem_singleton]
    change x * x + x = 0 ↔ x = 0 ∨ x = 1
    have hfac : x * x + x = x * (x - 1) := by
      have h2x : x + x = 0 := by
        rw [← two_mul]; change ((2 : ℕ) : K) * x = 0
        rw [(CharP.cast_eq_zero_iff K 2 2).2 (dvd_refl 2), zero_mul]
      calc x * x + x = x * x - x + (x + x) := by ring
        _ = x * (x - 1) := by rw [h2x, add_zero]; ring
    rw [hfac, mul_eq_zero, sub_eq_zero]
  have hcard_ker : Fintype.card φ.ker = 2 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hker_mem)]
    rw [Fintype.card_coe ({0, 1} : Finset K)]
    exact Finset.card_pair zero_ne_one
  have hcard_range : Fintype.card φ.range * 2 = Fintype.card K := by
    have hq_ker : Fintype.card (K ⧸ φ.ker) = Fintype.card φ.range :=
      Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    have h1 := AddSubgroup.card_mul_index φ.ker
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, hcard_ker, hq_ker, mul_comm] at h1
    exact h1
  have hcard_quot : Fintype.card (K ⧸ φ.range) = 2 := by
    have h1 := AddSubgroup.card_mul_index φ.range
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at h1
    have hpos : 0 < Fintype.card φ.range := Fintype.card_pos
    nlinarith [h1, hcard_range]
  let qa : K ⧸ φ.range := QuotientAddGroup.mk a
  let qb : K ⧸ φ.range := QuotientAddGroup.mk b
  have hqa0 : qa ≠ 0 := fun h0 => ha ((QuotientAddGroup.eq_zero_iff a).1 h0)
  have hqb0 : qb ≠ 0 := fun h0 => hb ((QuotientAddGroup.eq_zero_iff b).1 h0)
  have hqeq : qa = qb := by
    have hfin : (Finset.univ : Finset (K ⧸ φ.range)).card = 2 := by rw [Finset.card_univ, hcard_quot]
    obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.1 hfin
    have h0mem : (0 : K ⧸ φ.range) ∈ ({u, v} : Finset (K ⧸ φ.range)) := huniv ▸ Finset.mem_univ 0
    have hamem : qa ∈ ({u, v} : Finset (K ⧸ φ.range)) := huniv ▸ Finset.mem_univ qa
    have hbmem : qb ∈ ({u, v} : Finset (K ⧸ φ.range)) := huniv ▸ Finset.mem_univ qb
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem hamem hbmem
    rcases h0mem with h0u | h0v
    · rcases hamem with hau | hav
      · exact absurd (hau.trans h0u.symm) hqa0
      · rcases hbmem with hbu | hbv
        · exact absurd (hbu.trans h0u.symm) hqb0
        · exact hav.trans hbv.symm
    · rcases hamem with hau | hav
      · rcases hbmem with hbu | hbv
        · exact hau.trans hbu.symm
        · exact absurd (hbv.trans h0v.symm) hqb0
      · exact absurd (hav.trans h0v.symm) hqa0
  have hab : QuotientAddGroup.mk (a + b) = (0 : K ⧸ φ.range) := by
    change qa + qb = 0
    rw [← hqeq, ← QuotientAddGroup.mk_add]
    refine (QuotientAddGroup.eq_zero_iff (a + a)).2 ?_
    have haa : a + a = 0 := by
      rw [← two_mul]; change ((2 : ℕ) : K) * a = 0
      rw [(CharP.cast_eq_zero_iff K 2 2).2 (dvd_refl 2), zero_mul]
    rw [haa]; exact φ.range.zero_mem
  exact (QuotientAddGroup.eq_zero_iff (a + b)).1 hab

/-! ### RREF solver and matrix inversion specs -/

theorem ffSolveCol?_sound {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (A : Fin d → Fin d → Fin q) (rhs x : Fin d → Fin q)
    (hsol : ffSolveCol? ops d A rhs = some x) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    ∀ r : Fin d, ∑ k : Fin d, eF ⟨A r k⟩ * eF ⟨x k⟩ = eF ⟨rhs r⟩ := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  dsimp only [ffSolveCol?] at hsol
  set rows : List (Array (Fin q)) := (List.finRange d).map fun r =>
    Array.ofFn fun k : Fin (d + 1) =>
      if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r)
  set pivs := rows.foldl (insertRREF ops (d + 1)) []
  rcases hext : extractNullVec ops (d + 1) pivs with _ | cVec
  · change (match extractNullVec ops (d + 1) pivs with | none => none | some _ => _) = some x at hsol
    rw [hext] at hsol; simp at hsol
  · change (match extractNullVec ops (d + 1) pivs with | none => none | some _ => _) = some x at hsol
    rw [hext] at hsol; dsimp only at hsol
    set cd := cVec.getD d ops.zero
    match hcd : cd == ops.zero with
    | true =>
      change (if cd == ops.zero then none else _) = some x at hsol
      rw [hcd] at hsol; simp at hsol
    | false =>
      change (if cd == ops.zero then none else _) = some x at hsol
      rw [hcd] at hsol
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsol
      have hcd_ne : cd ≠ ops.zero := fun h => by
        rw [beq_iff_eq.2 h] at hcd; contradiction
      have hinv := checkFieldOps_inv_ne hOps hcd_ne
      have hp := rrefState_foldl ops hOps (d + 1) rows
      obtain ⟨⟨fc, hfc_not, hc_free⟩, _⟩ := extractNullVec_spec ops hOps hp hext
      have hnull := (freeColVec_null ops hOps hp hfc_not).2.2
      dsimp only
      intro r
      have hr_mem : Array.ofFn (fun k : Fin (d + 1) =>
          if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r)) ∈ rows :=
        List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩
      have hsum_free := hnull _ hr_mem
      have hsum_cVec : ∑ k : Fin (d + 1),
          (⟨(Array.ofFn (fun k : Fin (d + 1) =>
            if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r))).getD k.1 ops.zero⟩ : FFCarrier q ops) *
          ⟨cVec.getD k.1 ops.zero⟩ = 0 := by
        convert hsum_free using 2 with k
        rw [hc_free k]
      rw [Fin.sum_univ_castSucc] at hsum_cVec
      have hlast : (⟨(Array.ofFn (fun k : Fin (d + 1) =>
          if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r))).getD (Fin.last d).1 ops.zero⟩ :
            FFCarrier q ops) * ⟨cVec.getD (Fin.last d).1 ops.zero⟩ =
          -(⟨rhs r⟩ : FFCarrier q ops) * ⟨cd⟩ := by
        rw [getD_ofFn]; simp [cd, checkFieldOps_neg_eq hOps]
      have hsum_d : (∑ k : Fin d, (⟨A r k⟩ : FFCarrier q ops) * ⟨cVec.getD k.1 ops.zero⟩) -
          (⟨rhs r⟩ : FFCarrier q ops) * ⟨cd⟩ = 0 := by
        rw [← hsum_cVec, hlast, sub_eq_add_neg, neg_mul]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [getD_ofFn]; simp
      have hmul_inv := congrArg (fun z : FFCarrier q ops => eF z * eF ⟨ops.inv cd⟩)
        (eq_of_sub_eq_zero hsum_d)
      simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc] at hmul_inv
      have h1_cd : eF ⟨cd⟩ * eF ⟨ops.inv cd⟩ = 1 := by
        rw [← map_mul]; exact (congrArg (fun z : Fin q => eF ⟨z⟩) hinv).trans (map_one eF)
      rw [h1_cd, mul_one] at hmul_inv
      rw [← hsol]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hmul_inv
      rw [show (⟨ops.mul (cVec.getD k.1 ops.zero) (ops.inv cd)⟩ : FFCarrier q ops) =
        ⟨cVec.getD k.1 ops.zero⟩ * ⟨ops.inv cd⟩ from rfl, map_mul]

theorem isMatInverseB_sound {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (A B : Fin d → Fin d → Fin q) (h : isMatInverseB ops d A B = true) :
    (∀ i j : Fin d, ∑ k : Fin d, eF ⟨A i k⟩ * eF ⟨B k j⟩ = if i = j then 1 else 0) ∧
    (∀ i j : Fin d, ∑ k : Fin d, eF ⟨B i k⟩ * eF ⟨A k j⟩ = if i = j then 1 else 0) := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  have hfold : ∀ (f g : Fin d → Fin q) (l : List (Fin d)) (init : Fin q),
      eF ⟨l.foldl (fun acc k => ops.add acc (ops.mul (f k) (g k))) init⟩ =
      eF ⟨init⟩ + (l.map fun k => eF ⟨f k⟩ * eF ⟨g k⟩).sum := by
    intro f g l; induction l with
    | nil => intro init; simp
    | cons k t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih,
        show (⟨ops.add init (ops.mul (f k) (g k))⟩ : FFCarrier q ops) = ⟨init⟩ + ⟨f k⟩ * ⟨g k⟩ from rfl,
        map_add, map_mul, add_assoc]
  unfold isMatInverseB at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at h
  constructor <;> intro i j <;> have hij := h i j
  · have hsum := congrArg (fun z : Fin q => eF ⟨z⟩) hij.1
    rw [hfold _ _ (List.finRange d) ops.zero, show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl,
      map_zero, zero_add, ← Fin.sum_univ_def] at hsum
    rw [hsum]; by_cases heq : i = j
    · subst heq; simp only [↓reduceIte]
      exact (congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)
    · simp only [heq, ↓reduceIte]
      exact (congrArg eF (show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl)).trans (map_zero eF)
  · have hsum := congrArg (fun z : Fin q => eF ⟨z⟩) hij.2
    rw [hfold _ _ (List.finRange d) ops.zero, show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl,
      map_zero, zero_add, ← Fin.sum_univ_def] at hsum
    rw [hsum]; by_cases heq : i = j
    · subst heq; simp only [↓reduceIte]
      exact (congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)
    · simp only [heq, ↓reduceIte]
      exact (congrArg eF (show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl)).trans (map_zero eF)

theorem ffInvertMat?_sound {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (A B : Fin d → Fin d → Fin q) (hinv : ffInvertMat? ops d A = some B) :
    (∀ i j : Fin d, ∑ k : Fin d, eF ⟨A i k⟩ * eF ⟨B k j⟩ = if i = j then 1 else 0) ∧
    (∀ i j : Fin d, ∑ k : Fin d, eF ⟨B i k⟩ * eF ⟨A k j⟩ = if i = j then 1 else 0) := by
  unfold ffInvertMat? at hinv
  cases hc : (List.finRange d).mapM (fun j => ffSolveCol? ops d A (ffStdVec ops d j)) with
  | none => simp [hc] at hinv
  | some cols =>
    simp only [hc] at hinv
    split_ifs at hinv with hchk
    · injection hinv with hB; rw [← hB]; exact isMatInverseB_sound hOps eF A _ hchk

theorem ffInvertMat?_complete {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (A : Fin d → Fin d → Fin q)
    (hker : ∀ x : Fin d → GaloisField p fDeg,
      (∀ r : Fin d, ∑ k : Fin d, eF ⟨A r k⟩ * x k = 0) → x = 0) :
    ∃ B : Fin d → Fin d → Fin q, ffInvertMat? ops d A = some B := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let AM : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => eF ⟨A i j⟩
  have hAM_inj : Function.Injective AM.mulVec := (LinearMap.ker_eq_bot (f := AM.mulVecLin)).1 (by
    rw [eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker] at hx
    exact hker x fun r => congrFun hx r)
  have hAM_unit : IsUnit AM :=
    (Matrix.mulVec_injective_iff_isUnit (A := AM)).1 hAM_inj
  obtain ⟨BM, hBM_mul⟩ := isUnit_iff_exists_inv.1 hAM_unit
  have hcol_ex : ∀ j : Fin d, ∃ c : Fin d → Fin q, ffSolveCol? ops d A (ffStdVec ops d j) = some c := by
    intro j
    let rhs := ffStdVec ops d j
    let rows : List (Array (Fin q)) := (List.finRange d).map fun r =>
      Array.ofFn fun k : Fin (d + 1) =>
        if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r)
    let w₀ : Fin (d + 1) → FFCarrier q ops := fun k =>
      if hk : k.1 < d then eF.symm (BM ⟨k.1, hk⟩ j) else 1
    have hw0_ne : w₀ ≠ 0 := fun h0 => by
      have hlast := congrFun h0 (Fin.last d)
      change (if hk : (Fin.last d).1 < d then eF.symm (BM ⟨(Fin.last d).1, hk⟩ j) else 1) = 0 at hlast
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hlast
      exact one_ne_zero hlast
    have hw0_null : ∀ r ∈ rows, ∑ k : Fin (d + 1), (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w₀ k = 0 := by
      intro row hrow
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hrow
      rw [Fin.sum_univ_castSucc]
      have hlast : (⟨(Array.ofFn (fun k : Fin (d + 1) =>
          if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r))).getD (Fin.last d).1 ops.zero⟩ :
            FFCarrier q ops) * w₀ (Fin.last d) = -(⟨rhs r⟩ : FFCarrier q ops) := by
        rw [getD_ofFn]; simp [w₀, checkFieldOps_neg_eq hOps]
      have hsum_d : ∑ k : Fin d, (⟨(Array.ofFn (fun k : Fin (d + 1) =>
          if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r))).getD k.castSucc.1 ops.zero⟩ :
            FFCarrier q ops) * w₀ k.castSucc =
          eF.symm (∑ k : Fin d, AM r k * BM k j) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [PhaseC_HA.getD_ofFn (fun k : Fin (d + 1) =>
          if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r)) k.castSucc ops.zero]
        simp [w₀, AM, map_mul]
      have hABrj : (∑ k : Fin d, AM r k * BM k j) = eF ⟨rhs r⟩ := by
        have h1 : (AM * BM) r j = (1 : Matrix (Fin d) (Fin d) K) r j := congrFun (congrFun hBM_mul r) j
        change (∑ k : Fin d, AM r k * BM k j) = if r = j then 1 else 0 at h1
        rw [h1]; by_cases hrj : r = j
        · subst hrj; simp [rhs, ffStdVec, show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl]
        · have hne : (r == j) = false := beq_false_of_ne hrj
          simp [hrj, hne, rhs, ffStdVec, show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl]
      have hsum_d' : ∑ i : Fin d, (⟨(Array.ofFn (fun k : Fin (d + 1) =>
          if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r))).getD i.castSucc.1 ops.zero⟩ :
            FFCarrier q ops) * w₀ i.castSucc = ⟨rhs r⟩ := by
        rw [hsum_d, hABrj, eF.symm_apply_apply]
      rw [hsum_d', hlast, add_neg_cancel]
    have hUniq : ∀ w₁ w₂ : Fin (d + 1) → FFCarrier q ops,
        (∀ _ : Fin (d + 1), True) → (∀ _ : Fin (d + 1), True) →
        (∀ r ∈ rows, ∑ k : Fin (d + 1), (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w₁ k = 0) →
        (∀ r ∈ rows, ∑ k : Fin (d + 1), (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w₂ k = 0) →
        w₂ ≠ 0 → ∃ c : FFCarrier q ops, ∀ k, w₁ k = c * w₂ k := by
      intro w₁ w₂ _ _ hw₁ hw₂ hw₂ne
      have hker0 : ∀ w : Fin (d + 1) → FFCarrier q ops,
          (∀ r ∈ rows, ∑ k : Fin (d + 1), (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0) →
          w (Fin.last d) = 0 → w = 0 := by
        intro w hw hwl
        have h0d : (fun k : Fin d => eF (w k.castSucc)) = 0 := hker _ fun r => by
          have hr := hw _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)
          rw [Fin.sum_univ_castSucc, hwl, mul_zero, add_zero] at hr
          have hr' := congrArg eF hr
          rw [map_zero, map_sum] at hr'
          convert hr' using 2 with k
          rw [getD_ofFn]; simp [map_mul]
        funext k
        by_cases hk : k.1 < d
        · have hk' : k = (⟨k.1, hk⟩ : Fin d).castSucc := Fin.ext rfl
          rw [hk']; exact eF.injective ((congrFun h0d ⟨k.1, hk⟩).trans (map_zero eF).symm)
        · have hk' : k = Fin.last d := Fin.ext ((Nat.le_antisymm (Nat.lt_succ_iff.1 k.2) (Nat.not_lt.1 hk)).trans (Fin.val_last d).symm)
          rw [hk', hwl]; rfl
      have hw2_last : w₂ (Fin.last d) ≠ 0 := fun h0 => hw₂ne (hker0 w₂ hw₂ h0)
      refine ⟨w₁ (Fin.last d) / w₂ (Fin.last d), fun k => ?_⟩
      let c := w₁ (Fin.last d) / w₂ (Fin.last d)
      have hdiff0 : (fun i => w₁ i - c * w₂ i) = 0 := by
        refine hker0 _ (fun r hr => ?_) (by
          change w₁ (Fin.last d) - c * w₂ (Fin.last d) = 0
          dsimp only [c]; rw [div_mul_cancel₀ _ hw2_last, sub_self])
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c, ← Finset.mul_sum,
          hw₁ r hr, hw₂ r hr, mul_zero, sub_zero]
      exact sub_eq_zero.1 (congrFun hdiff0 k)
    obtain ⟨_, cVec, hext, hne, _, hnull⟩ :=
      rref_complete_dim_one ops hOps (by omega) (fun _ => True) trivial trivial (fun _ _ _ _ => trivial)
        (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) rows
        (fun _ _ _ => trivial) ⟨w₀, hw0_ne, hw0_null⟩ hUniq
    have hcd_ne : cVec.getD d ops.zero ≠ ops.zero := by
      intro h0
      obtain ⟨k0, hk0_lt, hk0_ne⟩ := hne
      have hw_zero : (fun k : Fin (d + 1) => (⟨cVec.getD k.1 ops.zero⟩ : FFCarrier q ops)) = 0 := by
        have h0d : (fun k : Fin d => eF ⟨cVec.getD k.1 ops.zero⟩) = 0 := hker _ fun r => by
          have hr := hnull _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)
          rw [Fin.sum_univ_castSucc] at hr
          have hlast : (⟨(Array.ofFn (fun k : Fin (d + 1) =>
              if h : k.1 < d then A r ⟨k.1, h⟩ else ops.neg (rhs r))).getD (Fin.last d).1 ops.zero⟩ :
                FFCarrier q ops) * ⟨cVec.getD (Fin.last d).1 ops.zero⟩ = 0 := by
            change _ * (⟨cVec.getD d ops.zero⟩ : FFCarrier q ops) = 0
            rw [h0]; change _ * (0 : FFCarrier q ops) = 0; exact mul_zero _
          rw [hlast, add_zero] at hr
          have hr' := congrArg eF hr
          rw [map_zero, map_sum] at hr'
          convert hr' using 2 with k
          rw [getD_ofFn]; simp [map_mul]
        funext k; by_cases hk : k.1 < d
        · exact FFCarrier.ext (congrArg FFCarrier.val
            (eF.injective ((congrFun h0d ⟨k.1, hk⟩).trans (map_zero eF).symm)))
        · have hk_eq : k.1 = d := Nat.le_antisymm (Nat.lt_succ_iff.1 k.2) (Nat.not_lt.1 hk)
          exact FFCarrier.ext (by change cVec.getD k.1 ops.zero = ops.zero; rw [hk_eq, h0])
      by_cases hk0_d : k0 = d
      · exact hk0_ne (hk0_d ▸ h0)
      · exact hk0_ne (congrArg FFCarrier.val (congrFun hw_zero ⟨k0, hk0_lt⟩))
    have hcd_beq : (cVec.getD d ops.zero == ops.zero) = false := beq_false_of_ne hcd_ne
    refine ⟨fun r => ops.mul (cVec.getD r.1 ops.zero) (ops.inv (cVec.getD d ops.zero)), ?_⟩
    dsimp only [ffSolveCol?]
    change (match extractNullVec ops (d + 1) (rows.foldl (insertRREF ops (d + 1)) []) with
      | none => none
      | some cVec => if cVec.getD d ops.zero == ops.zero then none else
          some fun r : Fin d => ops.mul (cVec.getD r.1 ops.zero) (ops.inv (cVec.getD d ops.zero))) =
      some fun r : Fin d => ops.mul (cVec.getD r.1 ops.zero) (ops.inv (cVec.getD d ops.zero))
    rw [hext]; dsimp only
    rw [hcd_beq]; rfl
  choose colFn hcolEq using hcol_ex
  have hmapM : (List.finRange d).mapM (fun j => ffSolveCol? ops d A (ffStdVec ops d j)) =
      some ((List.finRange d).map colFn) := by
    have hgen : ∀ l : List (Fin d),
        l.mapM (fun j => ffSolveCol? ops d A (ffStdVec ops d j)) = some (l.map colFn) := by
      intro l; induction l with
      | nil => rfl
      | cons j t ih =>
        rw [List.mapM_cons, hcolEq j, ih, List.map_cons]; rfl
    exact hgen (List.finRange d)
  let B : Fin d → Fin d → Fin q := fun i j => ((List.finRange d).map colFn).getD j.1 (fun _ => ops.zero) i
  have hB_col : ∀ j : Fin d, (fun i => B i j) = colFn j := fun j => by
    ext i
    have hlen : ((List.finRange d).map colFn).length = d := by simp
    dsimp only [B]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact j.2), List.getElem_map, List.getElem_finRange]
    rfl
  have hAB : ∀ i j : Fin d, ∑ k : Fin d, eF ⟨A i k⟩ * eF ⟨B k j⟩ = if i = j then 1 else 0 := by
    intro i j
    have hsol := ffSolveCol?_sound hOps eF A (ffStdVec ops d j) (colFn j) (hcolEq j) i
    simp_rw [fun k => congrFun (hB_col j) k]; rw [hsol]
    dsimp only [ffStdVec]; by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ↓reduceIte]
      exact (congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)
    · have hne : (i == j) = false := beq_false_of_ne hij
      simp only [hij, hne, Bool.false_eq_true, ↓reduceIte]
      exact (congrArg eF (show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl)).trans (map_zero eF)
  have hBA : ∀ i j : Fin d, ∑ k : Fin d, eF ⟨B i k⟩ * eF ⟨A k j⟩ = if i = j then 1 else 0 := by
    let BMat : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => eF ⟨B i j⟩
    have h1 : AM * BMat = 1 := by ext i j; exact hAB i j
    haveI : Invertible AM := hAM_unit.invertible
    have hB_eq : BMat = ⅟AM := by
      calc BMat = 1 * BMat := (one_mul _).symm
        _ = (⅟AM * AM) * BMat := by rw [invOf_mul_self]
        _ = ⅟AM * (AM * BMat) := mul_assoc _ _ _
        _ = ⅟AM := by rw [h1, mul_one]
    have h2 : BMat * AM = 1 := by rw [hB_eq, invOf_mul_self]
    intro i j; exact congrFun (congrFun h2 i) j
  have hchk : isMatInverseB ops d A B = true := by
    have hfold : ∀ (f g : Fin d → Fin q),
        (List.finRange d).foldl (fun acc k => ops.add acc (ops.mul (f k) (g k))) ops.zero =
        (eF.symm (∑ k : Fin d, eF ⟨f k⟩ * eF ⟨g k⟩)).val := by
      intro f g
      have hgen : ∀ (l : List (Fin d)) (init : Fin q),
          eF ⟨l.foldl (fun acc k => ops.add acc (ops.mul (f k) (g k))) init⟩ =
          eF ⟨init⟩ + (l.map fun k => eF ⟨f k⟩ * eF ⟨g k⟩).sum := by
        intro l; induction l with
        | nil => intro init; simp
        | cons k t ih =>
          intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih,
            show (⟨ops.add init (ops.mul (f k) (g k))⟩ : FFCarrier q ops) = ⟨init⟩ + ⟨f k⟩ * ⟨g k⟩ from rfl,
            map_add, map_mul, add_assoc]
      apply congrArg FFCarrier.val (eF.injective ?_)
      rw [hgen, show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl, map_zero, zero_add,
        eF.apply_symm_apply, Fin.sum_univ_def]
    unfold isMatInverseB
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq]
    intro i j
    constructor
    · by_cases hij : i = j
      · subst hij; rw [hfold, hAB i i]; simp only [↓reduceIte]
        exact congrArg FFCarrier.val (eF.symm_apply_eq.2 (map_one eF).symm)
      · rw [hfold, hAB i j]; simp only [hij, ↓reduceIte]
        exact congrArg FFCarrier.val (eF.symm_apply_eq.2 (map_zero eF).symm)
    · by_cases hij : i = j
      · subst hij; rw [hfold, hBA i i]; simp only [↓reduceIte]
        exact congrArg FFCarrier.val (eF.symm_apply_eq.2 (map_one eF).symm)
      · rw [hfold, hBA i j]; simp only [hij, ↓reduceIte]
        exact congrArg FFCarrier.val (eF.symm_apply_eq.2 (map_zero eF).symm)
  refine ⟨B, ?_⟩
  dsimp only [ffInvertMat?]
  rw [hmapM]; dsimp only
  change (if isMatInverseB ops d A B = true then some B else none) = some B
  simp [hchk]

end BasisProofs

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

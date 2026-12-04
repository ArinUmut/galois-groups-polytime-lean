import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog
import GaloisGroups.E2E.Primitive.CyclotomicSLP
import GaloisGroups.E2E.Primitive.CyclotomicSLP.AffineK0

/-!
# `F3.cl b = 1` Affine Outer Solver Base (`PhaseC_HA/F3ClB1OuterBase.lean`)

Computable `FFOps` helpers, `s0Gens` (`SUV` / `OmegaV`) and coset builders, `Orth2fDicksonSpec`,
branch drivers (`unitaryOuterP`, `orthOddOuterP`, `orthEvenOuterP`, `f3ClB1OuterCoreP`), and
`FFOps` ring/form transport lemmas shared across `F3ClB1OuterCore` (and reusable by `F3ClBGe2Outer`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP

open scoped Pointwise commutatorElement

/-! ## Section 1: Computable `FFOps` Helpers, `s0Gens`, Cosets, and Branch Drivers -/

section ComputableCore

def ffNeg {q : ℕ} (ops : FFOps q) (x : Fin q) : Fin q :=
  ((List.finRange q).find? fun y => ops.add x y == ops.zero).getD ops.zero
def ffInv {q : ℕ} (ops : FFOps q) (x : Fin q) : Fin q :=
  ((List.finRange q).find? fun y => ops.mul x y == ops.one).getD ops.zero
def ffSub {q : ℕ} (ops : FFOps q) (x y : Fin q) : Fin q := ops.add x (ffNeg ops y)
def ffDiv {q : ℕ} (ops : FFOps q) (x y : Fin q) : Fin q := ops.mul x (ffInv ops y)
def safeOps {q : ℕ} (ops : FFOps q) : FFOps q := { ops with neg := ffNeg ops, inv := ffInv ops }

def vZero {q : ℕ} (ops : FFOps q) (a0 : ℕ) : Fin a0 → Fin q := fun _ => ops.zero
def vAdd {q a0 : ℕ} (ops : FFOps q) (u v : Fin a0 → Fin q) : Fin a0 → Fin q := fun i => ops.add (u i) (v i)
def vNeg {q a0 : ℕ} (ops : FFOps q) (u : Fin a0 → Fin q) : Fin a0 → Fin q := fun i => ffNeg ops (u i)
def vSub {q a0 : ℕ} (ops : FFOps q) (u v : Fin a0 → Fin q) : Fin a0 → Fin q := fun i => ffSub ops (u i) (v i)
def vScale {q a0 : ℕ} (ops : FFOps q) (c : Fin q) (u : Fin a0 → Fin q) : Fin a0 → Fin q := fun i => ops.mul c (u i)

def ffHermBilin {q a0 : ℕ} (ops : FFOps q) (frob : Fin q → Fin q)
    (hMat : Fin a0 → Fin a0 → Fin q) (u v : Fin a0 → Fin q) : Fin q :=
  (List.finRange a0).foldl (fun acc i => (List.finRange a0).foldl
    (fun acc2 j => ops.add acc2 (ops.mul (frob (u i)) (ops.mul (hMat i j) (v j)))) acc) ops.zero

def ffPolarBilin {q a0 : ℕ} (ops : FFOps q) (qMat : Fin a0 → Fin a0 → Fin q)
    (u v : Fin a0 → Fin q) : Fin q :=
  (List.finRange a0).foldl (fun acc i => (List.finRange a0).foldl
    (fun acc2 j => if i.1 ≤ j.1 then
      ops.add acc2 (ops.mul (qMat i j) (ops.add (ops.mul (u i) (v j)) (ops.mul (v i) (u j))))
      else acc2) acc) ops.zero

def permFromFin? (n : ℕ) (f fInv : Fin n → Fin n) : Option (Perm (Fin n)) :=
  if h : (List.finRange n).all (fun i => fInv (f i) == i && f (fInv i) == i) then
    some ⟨f, fInv,
      fun x => by have := List.all_eq_true.1 h x (List.mem_finRange x); simp_all,
      fun x => by have := List.all_eq_true.1 h x (List.mem_finRange x); simp_all⟩
  else none

def affPerm? {n : ℕ} (M : F3ClB1Model n) (T Tinv : (Fin M.a0 → Fin M.q) → (Fin M.a0 → Fin M.q)) :
    Option (Perm (Fin n)) :=
  permFromFin? n (fun x => M.uncoord (T (M.coord x))) (fun x => M.uncoord (Tinv (M.coord x)))

def ffPrimGen? (q : ℕ) (ops : FFOps q) : Option (Fin q) :=
  (List.finRange q).find? fun g => g != ops.zero &&
    ((List.range (q - 2)).all fun k => ops.pow g (k + 1) != ops.one) && (ops.pow g (q - 1) == ops.one)

def ffNonSq? (q : ℕ) (ops : FFOps q) : Option (Fin q) :=
  (List.finRange q).find? fun d => d != ops.zero && !((List.finRange q).any fun y => ops.mul y y == d)

def ffUnitGen? (q q0 : ℕ) (ops : FFOps q) (frob : Fin q → Fin q) : Option (Fin q) :=
  (List.finRange q).find? fun u => u != ops.zero && ops.mul u (frob u) == ops.one &&
    ((List.range q0).all fun k => ops.pow u (k + 1) != ops.one) && (ops.pow u (q0 + 1) == ops.one)

def ffNormRep? (q : ℕ) (ops : FFOps q) (frob : Fin q → Fin q) (c : Fin q) : Option (Fin q) :=
  (List.finRange q).find? fun x => ops.mul x (frob x) == c

def ffSumSqRep? (q : ℕ) (ops : FFOps q) (a b c : Fin q) : Option (Fin q × Fin q) :=
  (List.finRange q).findSome? fun x => (List.finRange q).findSome? fun y =>
    if ops.add (ops.mul a (ops.mul x x)) (ops.mul b (ops.mul y y)) == c then some (x, y) else none

def ffFpBasis {q : ℕ} (p : ℕ) (ops : FFOps q) (elems : List (Fin q)) : List (Fin q) :=
  let step (acc : List (Fin q) × List (Fin q)) (x : Fin q) :=
    if x ∈ acc.2 then acc
    else
      let newSpan := acc.2.flatMap fun y => (List.range p).map fun c =>
        ops.add y (ops.mul ((List.range c).foldl (fun z _ => ops.add z ops.one) ops.zero) x)
      (acc.1 ++ [x], newSpan.dedup)
  (elems.foldl step ([], [ops.zero])).1

def projLineReps {n : ℕ} (M : F3ClB1Model n) (ζ : Fin M.q) :
    List ((Fin M.a0 → Fin M.q) × List (Fin n)) :=
  let isNorm (v : Fin M.a0 → Fin M.q) :=
    match (List.finRange M.a0).find? (fun i => v i != M.ops.zero) with
    | none => false | some i0 => v i0 == M.ops.one
  (List.finRange n).filterMap fun x =>
    let v := M.coord x
    if isNorm v then
      some (v, (List.range (M.q - 1)).map fun k => M.uncoord (vScale M.ops (M.ops.pow ζ k) v))
    else none

def singLineReps {n : ℕ} (M : F3ClB1Model n) (ζ : Fin M.q) :
    List ((Fin M.a0 → Fin M.q) × List (Fin n)) :=
  let isSing (v : Fin M.a0 → Fin M.q) := match M.kind with
    | .unitary => evalHermMat M.ops M.frob M.a0 M.hMat v == M.ops.zero
    | .orth => evalQuadMat M.ops M.a0 M.qMat v == M.ops.zero
  (projLineReps M ζ).filter fun p => isSing p.1

def unitaryOrthoBasis? {n : ℕ} (M : F3ClB1Model n) : Option (List (Fin M.a0 → Fin M.q)) :=
  let B := ffHermBilin M.ops M.frob M.hMat
  (List.range M.a0).foldlM (fun acc _ =>
    let cand? := (List.finRange n).findSome? fun x =>
      let v := acc.foldl (fun w ei => vSub M.ops w (vScale M.ops (B ei w) ei)) (M.coord x)
      let nrm := B v v
      if nrm != M.ops.zero then
        (ffNormRep? M.q M.ops M.frob nrm).map fun α => vScale M.ops (ffInv M.ops α) v
      else none
    cand?.map fun enew => acc ++ [enew]) []

def orthOddOrthoBasis? {n : ℕ} (M : F3ClB1Model n) (δ₀ : Fin M.q) :
    Option (List (Fin M.a0 → Fin M.q) × Fin M.q) :=
  let B := ffPolarBilin M.ops M.qMat; let Q := evalQuadMat M.ops M.a0 M.qMat
  let two := M.ops.add M.ops.one M.ops.one
  let orthoFold : Option (List (Fin M.a0 → Fin M.q)) :=
    (List.range M.a0).foldlM (fun acc _ =>
      let cand? := (List.finRange n).findSome? fun x =>
        let v := acc.foldl (fun w ei =>
          vSub M.ops w (vScale M.ops (ffDiv M.ops (B ei w) (M.ops.mul two (Q ei))) ei)) (M.coord x)
        if Q v != M.ops.zero then some v else none
      cand?.map fun enew => acc ++ [enew]) []
  orthoFold.bind fun (es : List (Fin M.a0 → Fin M.q)) =>
    let stepNorm (cur : List (Fin M.a0 → Fin M.q)) (idx : ℕ) : Option (List (Fin M.a0 → Fin M.q)) :=
      if h : idx + 1 < cur.length then
        let u := cur[idx]'(Nat.lt_of_succ_lt h); let v := cur[idx + 1]'h
        let qu := Q u; let qv := Q v
        (ffSumSqRep? M.q M.ops qu qv M.ops.one).map fun (a, b) =>
          let u' := vAdd M.ops (vScale M.ops a u) (vScale M.ops b v)
          let v' := vAdd M.ops (vScale M.ops (ffNeg M.ops (M.ops.mul b qv)) u) (vScale M.ops (M.ops.mul a qu) v)
          (cur.set idx u').set (idx + 1) v'
      else none
    ((List.range (M.a0 - 1)).foldlM stepNorm es).bind fun (es1 : List (Fin M.a0 → Fin M.q)) =>
      if hpos : 0 < es1.length then
        let last := es1[es1.length - 1]'(Nat.sub_lt hpos Nat.one_pos); let ql := Q last
        match (List.finRange M.q).find? fun y => M.ops.mul ql (M.ops.mul y y) == M.ops.one with
        | some y => some (es1.set (es1.length - 1) (vScale M.ops y last), M.ops.one)
        | none => ((List.finRange M.q).find? fun y => M.ops.mul ql (M.ops.mul y y) == δ₀).map
            fun y => (es1.set (es1.length - 1) (vScale M.ops y last), δ₀)
      else none

def orthoCoords {q a0 : ℕ} (ops : FFOps q) (B : (Fin a0 → Fin q) → (Fin a0 → Fin q) → Fin q)
    (denoms : List (Fin q)) (es : List (Fin a0 → Fin q)) (v : Fin a0 → Fin q) : List (Fin q) :=
  (es.zip denoms).map fun (ei, di) => ffDiv ops (B ei v) di

def orthoRecon {q a0 : ℕ} (ops : FFOps q) (es : List (Fin a0 → Fin q)) (cs : List (Fin q)) :
    Fin a0 → Fin q :=
  (es.zip cs).foldl (fun acc (ei, ci) => vAdd ops acc (vScale ops ci ei)) (vZero ops a0)

def basisFrobPow {q a0 : ℕ} (ops : FFOps q) (B : (Fin a0 → Fin q) → (Fin a0 → Fin q) → Fin q)
    (denoms : List (Fin q)) (es : List (Fin a0 → Fin q))
    (lastScale : Fin q) (ePow : ℕ) (v : Fin a0 → Fin q) : Fin a0 → Fin q :=
  let cs := (orthoCoords ops B denoms es v).zipIdx.map fun (c, idx) =>
    let cp := ops.pow c ePow; if idx + 1 == es.length then ops.mul lastScale cp else cp
  orthoRecon ops es cs

def unitaryS0Gens? {n : ℕ} (M : F3ClB1Model n) (ζ : Fin M.q) : Option (List (Perm (Fin n))) :=
  let B := ffHermBilin M.ops M.frob M.hMat
  let c0? := (List.finRange M.q).find? fun c => c != M.ops.zero && M.ops.add (M.frob c) c == M.ops.zero
  let fpB := ffFpBasis M.p M.ops ((List.finRange M.q).filter fun x => M.frob x == x)
  c0?.bind fun c0 =>
    ((singLineReps M ζ).map Prod.fst).flatMap (fun s => fpB.map fun μ => (s, M.ops.mul μ c0)) |>.mapM
      fun (s, lam) => affPerm? M
        (fun x => vAdd M.ops x (vScale M.ops (M.ops.mul lam (B s x)) s))
        (fun x => vAdd M.ops x (vScale M.ops (M.ops.mul (ffNeg M.ops lam) (B s x)) s))

def eichlerVec {q a0 : ℕ} (ops : FFOps q) (qMat : Fin a0 → Fin a0 → Fin q)
    (u w x : Fin a0 → Fin q) : Fin a0 → Fin q :=
  let B := ffPolarBilin ops qMat; let bux := B u x
  let coeffU := ffNeg ops (ops.add (B w x) (ops.mul (evalQuadMat ops a0 qMat w) bux))
  vAdd ops x (vAdd ops (vScale ops bux w) (vScale ops coeffU u))

def perpFqBasis {n : ℕ} (M : F3ClB1Model n) (u : Fin M.a0 → Fin M.q) : List (Fin M.a0 → Fin M.q) :=
  let B := ffPolarBilin M.ops M.qMat; let sOps := safeOps M.ops
  ((List.finRange n).foldl (fun (st : List (Fin M.a0 × Array (Fin M.q)) × List (Fin M.a0 → Fin M.q)) x =>
    let w := M.coord x
    if B u w == M.ops.zero then
      let pivs' := insertRREF sOps M.a0 st.1 (Array.ofFn w)
      if pivs'.length != st.1.length then (pivs', st.2 ++ [w]) else st
    else st) ([], [])).2

def orthS0Gens? {n : ℕ} (M : F3ClB1Model n) (ζ : Fin M.q) (addNegI : Bool) : Option (List (Perm (Fin n))) :=
  let fpB := ffFpBasis M.p M.ops (List.finRange M.q)
  let eichler? := ((singLineReps M ζ).map Prod.fst).flatMap (fun u =>
    (perpFqBasis M u).flatMap fun w => fpB.map fun μ => (u, vScale M.ops μ w)) |>.mapM fun (u, w) =>
      affPerm? M (eichlerVec M.ops M.qMat u w) (eichlerVec M.ops M.qMat u (vNeg M.ops w))
  if addNegI then eichler?.bind fun es => (affPerm? M (vNeg M.ops) (vNeg M.ops)).map fun negI => es ++ [negI]
  else eichler?

def formFamAndPairs {n : ℕ} (M : F3ClB1Model n) :
    List (List (Fin 2 → Fin n)) × List (List (Fin 2 → Fin n) × List (Fin 2 → Fin n)) :=
  let isSing (v : Fin M.a0 → Fin M.q) := match M.kind with
    | .unitary => evalHermMat M.ops M.frob M.a0 M.hMat v == M.ops.zero
    | .orth => evalQuadMat M.ops M.a0 M.qMat v == M.ops.zero
  let pairVal (u v : Fin M.a0 → Fin M.q) := match M.kind with
    | .unitary => ffHermBilin M.ops M.frob M.hMat u v | .orth => ffPolarBilin M.ops M.qMat u v
  let bucket (o : Fin n) (c : Fin M.q) :=
    let vo := M.coord o
    let sO := (List.finRange n).filter fun x => isSing (vSub M.ops (M.coord x) vo)
    sO.flatMap fun x => sO.filterMap fun y =>
      if pairVal (vSub M.ops (M.coord x) vo) (vSub M.ops (M.coord y) vo) == c then some ![x, y] else none
  let nzs := (List.finRange M.q).filter fun c => c != M.ops.zero
  let fam0 := nzs.map (bucket M.origin)
  let fam := (List.finRange n).flatMap fun o => nzs.map (bucket o)
  (fam, fam0.flatMap fun A => fam0.filterMap fun B => if A != B then some (A, B) else none)

def vandermondeListSLP {n : ℕ} (pts : List (Fin n)) : SLP n :=
  let rec go (l : List (Fin n)) (acc : SExpr n) : SExpr n := match l with
    | [] => acc | a :: rest => go rest (rest.foldl (fun e b => SExpr.mul e (SExpr.sub (.var a) (.var b))) acc)
  (go pts (.const 1)).toSLP

def lineProdExpr {n : ℕ} (u₀ : ℕ) (P : List (Fin n)) : SExpr n :=
  P.foldl (fun e v => SExpr.mul e (SExpr.add (.const (u₀ : ℤ)) (.var v))) (.const 1)

def deltaProjSLP {n : ℕ} (u₀ : ℕ) (lines : List (List (Fin n))) : SLP n :=
  let rec go (l : List (SExpr n)) (acc : SExpr n) : SExpr n := match l with
    | [] => acc | a :: rest => go rest (rest.foldl (fun e b => SExpr.mul e (SExpr.sub a b)) acc)
  (go (lines.map (lineProdExpr u₀)) (.const 1)).toSLP

def findFThetaU_P (f : ℤ[X]) (a : List (ℚ × ℚ)) (q : ℕ) (linesPV : List (List (Fin f.natDegree)))
    (cosetsA0 : List (Perm (Fin f.natDegree))) (E_base : List (SLP f.natDegree)) (uBound : ℕ) :
    GProg (Option (List (SLP f.natDegree))) :=
  firstSomeM (fun u => do
    let Fu ← fThetaCycSLPP f.natDegree (q - 1) linesPV u
    let ok ← sepTestSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0 (E_base ++ Fu)
    pure (if ok then some (E_base ++ Fu) else none)) (List.range uBound)

def unitaryCosets? {n : ℕ} (M : F3ClB1Model n) (es : List (Fin M.a0 → Fin M.q)) (u0 : Fin M.q) :
    Option (List (Perm (Fin n)) × List (Perm (Fin n))) :=
  let B := ffHermBilin M.ops M.frob M.hMat; let denoms := List.replicate M.a0 M.ops.one
  let fwd := basisFrobPow M.ops B denoms es M.ops.one M.p
  let lamReps? := ((List.finRange M.q).filter fun c => c != M.ops.zero && M.frob c == c).mapM
    fun c => if c == M.ops.one then some M.ops.one else ffNormRep? M.q M.ops M.frob c
  let diagU0 (j : ℕ) (v : Fin M.a0 → Fin M.q) :=
    let cs := orthoCoords M.ops B denoms es v
    orthoRecon M.ops es (M.ops.mul (M.ops.pow u0 j) (cs.headD M.ops.zero) :: cs.tail)
  (affPerm? M fwd (Nat.iterate fwd (M.fDeg - 1))).bind fun φp =>
    lamReps?.bind fun lams =>
      (lams.mapM fun lam => affPerm? M (vScale M.ops lam) (vScale M.ops (ffInv M.ops lam))).bind fun lamP =>
        ((List.range (M.q0 + 1)).mapM fun j => affPerm? M (diagU0 j) (diagU0 (M.q0 + 1 - j % (M.q0 + 1)))).map
          fun dP =>
            let rc := (List.range M.fDeg).flatMap fun r => lamP.map fun s => (φp ^ r) * s
            (rc, rc.flatMap fun g0 => dP.map fun dj => g0 * dj)

def orthOddCosets? {n : ℕ} (M : F3ClB1Model n) (es : List (Fin M.a0 → Fin M.q)) (d δ₀ : Fin M.q) :
    Option (List (Perm (Fin n)) × Perm (Fin n) × List (Perm (Fin n))) :=
  let B := ffPolarBilin M.ops M.qMat; let Q := evalQuadMat M.ops M.a0 M.qMat
  let two := M.ops.add M.ops.one M.ops.one
  let denoms := (List.range M.a0).map fun i => if i + 1 == M.a0 then M.ops.mul two d else two
  let lastGamma? := (List.finRange M.q).find? fun γ => M.ops.mul (M.ops.mul γ γ) d == M.ops.pow d M.p
  let e0 := es.headD (vZero M.ops M.a0); let nz := (List.finRange M.q).filter fun x => x != M.ops.zero
  let refl (v x : Fin M.a0 → Fin M.q) := vSub M.ops x (vScale M.ops (ffDiv M.ops (B v x) (Q v)) v)
  let scaleEven? (lam : Fin M.q) : Option (Perm (Fin n)) :=
    if lam == M.ops.one then affPerm? M id id
    else (ffSumSqRep? M.q M.ops M.ops.one M.ops.one lam).bind fun (a1, b1) =>
      (ffSumSqRep? M.q M.ops M.ops.one d lam).bind fun (a2, b2) =>
        let mapPairs (inv : Bool) (v : Fin M.a0 → Fin M.q) :=
          let cs := orthoCoords M.ops B denoms es v; let il := if inv then ffInv M.ops lam else M.ops.one
          orthoRecon M.ops es <| (List.range (M.a0 / 2)).flatMap fun i =>
            let isL := i + 1 == M.a0 / 2; let d' := if isL then d else M.ops.one
            let (α, β) := if isL then (a2, b2) else (a1, b1)
            let (α', β') := if inv then (M.ops.mul α il, ffNeg M.ops (M.ops.mul β il)) else (α, β)
            let x := cs.getD (2 * i) M.ops.zero; let y := cs.getD (2 * i + 1) M.ops.zero
            [ffSub M.ops (M.ops.mul α' x) (M.ops.mul (M.ops.mul d' β') y),
             M.ops.add (M.ops.mul β' x) (M.ops.mul α' y)]
        affPerm? M (mapPairs false) (mapPairs true)
  lastGamma?.bind fun γ =>
    let fwd := basisFrobPow M.ops B denoms es γ M.p
    (affPerm? M fwd (Nat.iterate fwd (2 * M.fDeg - 1))).bind fun φp =>
      ((List.finRange n).find? fun x => Q (M.coord x) == δ₀).bind fun xw =>
        (affPerm? M (fun x => refl e0 (refl (M.coord xw) x)) (fun x => refl (M.coord xw) (refl e0 x))).bind fun gSO =>
          if M.a0 % 2 == 1 then
            let sqReps := nz.foldl (fun acc x => if x == M.ops.one || ffNeg M.ops x ∈ acc then acc else acc ++ [x]) [M.ops.one]
            (sqReps.mapM fun lam => affPerm? M (vScale M.ops lam) (vScale M.ops (ffInv M.ops lam))).bind fun sP =>
              (affPerm? M (vNeg M.ops) (vNeg M.ops)).map fun negI =>
                let rc := (List.range M.fDeg).flatMap fun r => sP.flatMap fun s => [(φp ^ r) * s, (φp ^ r) * s * negI]
                (rc, gSO, rc.flatMap fun g0 => [g0, g0 * gSO])
          else
            (nz.mapM scaleEven?).bind fun mP => (affPerm? M (refl e0) (refl e0)).map fun r0 =>
              let rc := (List.range M.fDeg).flatMap fun r => mP.flatMap fun m => [(φp ^ r) * m, (φp ^ r) * m * r0]
              (rc, gSO, rc.flatMap fun g0 => [g0, g0 * gSO])

def orthEvenBasis? {n : ℕ} (M : F3ClB1Model n) :
    Option (List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) :=
  let B := ffPolarBilin M.ops M.qMat; let Q := evalQuadMat M.ops M.a0 M.qMat
  let projPerp (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) (v0 : Fin M.a0 → Fin M.q) :=
    ps.foldl (fun w (e, f) => vSub M.ops w (vAdd M.ops (vScale M.ops (B f w) e) (vScale M.ops (B e w) f))) v0
  (List.range (M.a0 / 2)).foldlM (fun ps _ =>
    let pair? := (List.finRange n).findSome? fun x1 =>
      let e0 := projPerp ps (M.coord x1)
      if e0 == vZero M.ops M.a0 then none
      else (List.finRange n).findSome? fun x2 =>
        let f0 := projPerp ps (M.coord x2); let bef := B e0 f0
        if bef == M.ops.zero then none
        else
          let f1 := vScale M.ops (ffInv M.ops bef) f0
          if Q e0 == M.ops.zero then some (e0, vSub M.ops f1 (vScale M.ops (Q f1) e0))
          else match (List.finRange M.q).find? fun t => Q (vAdd M.ops (vScale M.ops t e0) f1) == M.ops.zero with
            | some t => let e' := vAdd M.ops (vScale M.ops t e0) f1; some (e', vSub M.ops e0 (vScale M.ops (Q e0) e'))
            | none => let sr := M.ops.pow (Q e0) (M.q / 2); some (vScale M.ops (ffInv M.ops sr) e0, vScale M.ops sr f1)
    pair?.map fun p => ps ++ [p]) []

def orthEvenCosets? {n : ℕ} (M : F3ClB1Model n) (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q))) :
    Option (List (Perm (Fin n)) × Perm (Fin n) × List (Perm (Fin n))) :=
  let B := ffPolarBilin M.ops M.qMat; let Q := evalQuadMat M.ops M.a0 M.qMat
  let pairShift? (e f : Fin M.a0 → Fin M.q) :=
    if Q e == M.ops.zero && Q f == M.ops.zero then some M.ops.zero
    else (List.finRange M.q).find? fun u => M.ops.add (M.ops.mul u u) u == M.ops.add (M.ops.pow (Q f) M.p) (Q f)
  (ps.mapM fun (e, f) => pairShift? e f).bind fun shifts =>
    let fwd (v : Fin M.a0 → Fin M.q) := (ps.zip shifts).foldl (fun acc ((e, f), u) =>
      let y := M.ops.pow (B e v) M.p; let x' := M.ops.add (M.ops.pow (B f v) M.p) (M.ops.mul u y)
      vAdd M.ops acc (vAdd M.ops (vScale M.ops x' e) (vScale M.ops y f))) (vZero M.ops M.a0)
    (affPerm? M fwd (Nat.iterate fwd (2 * M.fDeg - 1))).bind fun φp =>
      (((List.finRange M.q).filter fun c => c != M.ops.zero).mapM fun μ =>
        affPerm? M (vScale M.ops μ) (vScale M.ops (ffInv M.ops μ))).bind fun scalP =>
        ((List.finRange n).find? fun x => Q (M.coord x) == M.ops.one).bind fun xw0 =>
          let w0 := M.coord xw0; let tv (v : Fin M.a0 → Fin M.q) := vAdd M.ops v (vScale M.ops (B v w0) w0)
          (affPerm? M tv tv).map fun tw0 =>
            let rc := (List.range M.fDeg).flatMap fun r => scalP.map fun s => (φp ^ r) * s
            (rc, tw0, rc.flatMap fun g0 => [g0, g0 * tw0])

abbrev Orth2fDicksonProg := (f : ℤ[X]) → (a : List (ℚ × ℚ)) → (M : F3ClB1Model f.natDegree) →
  List (Perm (Fin f.natDegree)) → Perm (Fin f.natDegree) → GProg (Option (List (SLP f.natDegree)))

def unitaryOuterP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : F3ClB1Model f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let n := f.natDegree
  match ffPrimGen? M.q M.ops, ffUnitGen? M.q M.q0 M.ops M.frob, unitaryOrthoBasis? M with
  | some ζ, some u0, some es =>
    let linesPV := (projLineReps M ζ).map Prod.snd
    match unitaryS0Gens? M ζ, unitaryCosets? M es u0 with
    | some s0Gens, some (rc, cosetsA0) =>
      let (fam, pairs) := formFamAndPairs M
      match ← multilinearSepFamilyP f a 2 fam.length pairs with
      | none => pure none
      | some ws =>
        let E_mult := pairs.map fun p => comboMultilinearSLP n 2 ws p.1
        match ← findFThetaU_P f a M.q linesPV cosetsA0 E_mult (rc.length * linesPV.length * n + 1) with
        | none => pure none
        | some E0 => solveAffineOuterK0P f a M.origin M.gensV s0Gens cosetsA0 E0
    | _, _ => pure none
  | _, _, _ => pure none

def orthOddOuterP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : F3ClB1Model f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let n := f.natDegree
  match ffPrimGen? M.q M.ops, ffNonSq? M.q M.ops with
  | some ζ, some δ₀ =>
    match orthOddOrthoBasis? M δ₀ with
    | some (es, d) =>
      let linesPV := (projLineReps M ζ).map Prod.snd
      match orthS0Gens? M ζ (decide (M.a0 % 2 == 0) && decide (d == M.ops.one)), orthOddCosets? M es d δ₀ with
      | some s0Gens, some (rc, gSO, cosetsA0) =>
        let (fam, pairs) := formFamAndPairs M
        match ← multilinearSepFamilyP f a 2 fam.length pairs with
        | none => pure none
        | some ws =>
          let E_mult := pairs.map fun p => comboMultilinearSLP n 2 ws p.1
          let deltaG? : GProg (Option (SLP n)) :=
            if M.a0 % 2 == 0 then
              pure (some (vandermondeListSLP ((List.finRange n).filter fun x =>
                evalQuadMat M.ops M.a0 M.qMat (M.coord x) == M.ops.one)))
            else
              let sLines := (singLineReps M ζ).map Prod.snd
              firstSomeM (fun u0 => do
                let dS := deltaProjSLP u0 sLines
                let ok ← sepTestSLPsP f a (2 * n) [1, gSO] [dS]
                pure (if ok then some dS else none)) (List.range (sLines.length * sLines.length * M.q + 1))
          match ← deltaG? with
          | none => pure none
          | some dSLP =>
            match ← findFThetaU_P f a M.q linesPV cosetsA0 (E_mult ++ [dSLP])
                (rc.length * linesPV.length * n + 1) with
            | none => pure none
            | some E0 => solveAffineOuterK0P f a M.origin M.gensV s0Gens cosetsA0 E0
      | _, _ => pure none
    | none => pure none
  | _, _ => pure none

def orthEvenOuterP (dicksonP : Orth2fDicksonProg) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (M : F3ClB1Model f.natDegree) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  match ffPrimGen? M.q M.ops, orthEvenBasis? M with
  | some ζ, some ps =>
    match orthS0Gens? M ζ false, orthEvenCosets? M ps with
    | some s0Gens, some (rc, tw0, cosetsA0) =>
      let (fam, pairs) := formFamAndPairs M
      match ← multilinearSepFamilyP f a 2 fam.length pairs with
      | none => pure none
      | some ws =>
        let E_mult := pairs.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1
        match ← dicksonP f a M rc tw0 with
        | none => pure none
        | some E_dick => solveAffineOuterK0P f a M.origin M.gensV s0Gens cosetsA0 (E_mult ++ E_dick)
    | _, _ => pure none
  | _, _ => pure none

def f3ClB1OuterCoreP (dicksonP : Orth2fDicksonProg) : BranchProg := fun f a => do
  match ← f3ClB1RecogP f a with
  | none => pure none
  | some M => match M.kind with
    | .unitary => unitaryOuterP f a M
    | .orth => if M.p == 2 then orthEvenOuterP dicksonP f a M else orthOddOuterP f a M

#assert_computable ffNeg ffInv ffSub ffDiv safeOps vZero vAdd vNeg vSub vScale
  ffHermBilin ffPolarBilin permFromFin? affPerm? ffPrimGen? ffNonSq? ffUnitGen?
  ffNormRep? ffSumSqRep? ffFpBasis projLineReps singLineReps unitaryOrthoBasis?
  orthOddOrthoBasis? orthoCoords orthoRecon basisFrobPow unitaryS0Gens? eichlerVec
  perpFqBasis orthS0Gens? formFamAndPairs vandermondeListSLP lineProdExpr deltaProjSLP
  findFThetaU_P unitaryCosets? orthOddCosets? orthEvenBasis? orthEvenCosets?
  unitaryOuterP orthOddOuterP orthEvenOuterP f3ClB1OuterCoreP

end ComputableCore

/-! ## Section 2: `Orth2fDicksonSpec` and Algebraic/Geometric Proofs -/

noncomputable section Proofs

structure Orth2fDicksonSpec (dicksonP : Orth2fDicksonProg) : Prop where
  sound : ∀ {O : GOracle}, Level0Spec O → ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f),
    GoodInput f a ℓ → ∀ (M : F3ClB1Model f.natDegree), F3ClB1Model.Valid f ℓ M →
    M.kind = .orth → M.p = 2 →
    ∀ (rcCosets : List (Perm (Fin f.natDegree))) (tw0 : Perm (Fin f.natDegree)) (E : List (SLP f.natDegree)),
    (dicksonP f a M rcCosets tw0).run O = some E →
    ∀ Q ∈ E, ∀ (hFact : Fact M.p.Prime), let _ := hFact
      ∀ (ρ : Fin M.q ≃ GaloisField M.p M.fDeg) (ι : Fin f.natDegree ≃ (Fin M.a0 → GaloisField M.p M.fDeg)),
        (∀ x j, ι x j = ρ (M.coord x j)) →
        ∀ s ∈ Geometry.tr ι.symm (OmegaV (GaloisField M.p M.fDeg) (Fin M.a0 → GaloisField M.p M.fDeg)
          (quadFormOfMat ρ M.qMat)),
        ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x
  complete : ∀ {O : GOracle}, Level0Spec O → PrimitiveLiterature →
    ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f), GoodInput f a ℓ →
    ∀ (M : F3ClB1Model f.natDegree), F3ClB1Model.Valid f ℓ M → M.kind = .orth → M.p = 2 →
    ∀ (ps : List ((Fin M.a0 → Fin M.q) × (Fin M.a0 → Fin M.q)))
      (rcCosets : List (Perm (Fin f.natDegree))) (tw0 : Perm (Fin f.natDegree)) (cosetsA0 : List (Perm (Fin f.natDegree))),
    orthEvenBasis? M = some ps → orthEvenCosets? M ps = some (rcCosets, tw0, cosetsA0) →
    ∃ E : List (SLP f.natDegree), (dicksonP f a M rcCosets tw0).run O = some E ∧
      ∀ g0 ∈ rcCosets, ∃ Q ∈ E, slpVal ℓ (Q.relabel ⇑(g0 * tw0)) ≠ slpVal ℓ (Q.relabel ⇑g0)
  cost : ∀ {O : GOracle}, Level0Spec O → AnsSizeBound O →
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : F3ClB1Model f.natDegree)
      (rcCosets : List (Perm (Fin f.natDegree))) (tw0 : Perm (Fin f.natDegree)),
      (dicksonP f a M rcCosets tw0).cost O ≤ K * (inSize f a + rcCosets.length + 2) ^ K ∧
      ∀ E, (dicksonP f a M rcCosets tw0).run O = some E →
        E.length + (E.map slpMeasure).sum ≤ K * (inSize f a + rcCosets.length + 2) ^ K

/-! ### 2A. `FFOps` Ring Transport and Form Correspondence -/

section FFTransport

theorem find?_finRange_some_of_ex {q : ℕ} {p : Fin q → Bool}
    (hex : ∃ y : Fin q, p y = true) : ∃ y : Fin q, (List.finRange q).find? p = some y ∧ p y = true := by
  cases hf : (List.finRange q).find? p with
  | some y => exact ⟨y, rfl, by simpa using List.find?_some hf⟩
  | none => exfalso; obtain ⟨y, hy⟩ := hex; have := List.find?_eq_none.1 hf y (List.mem_finRange y); simp [hy] at this

theorem findSome?_spec {α β : Type*} (l : List α) (f : α → Option β) :
    (l.findSome? f = none → ∀ a ∈ l, f a = none) ∧
    (∀ b, l.findSome? f = some b → ∃ a ∈ l, f a = some b) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      cases hx : f x with
      | none =>
          refine ⟨fun h a ha => ?_, fun b h => ?_⟩
          · rcases List.mem_cons.1 ha with rfl | hmem; exact hx; exact ih.1 (by simpa [List.findSome?, hx] using h) a hmem
          · obtain ⟨a, ha, hfa⟩ := ih.2 b (by simpa [List.findSome?, hx] using h)
            exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
      | some b0 => simp [List.findSome?, hx]

theorem ffNeg_eq {q : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (x : Fin q) :
    ρ (ffNeg ops x) = -ρ x := by
  obtain ⟨y, hy, hp⟩ := find?_finRange_some_of_ex (p := fun y => ops.add x y == ops.zero)
    ⟨ρ.symm (-ρ x), by simp only [beq_iff_eq]; apply ρ.injective; simp [hadd, h0]⟩
  unfold ffNeg; rw [hy]; simp only [Option.getD_some, beq_iff_eq] at hp ⊢
  have h1 := congrArg ρ hp; rw [hadd, h0] at h1; exact eq_neg_of_add_eq_zero_right h1

theorem ffInv_eq {q : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h1 : ρ ops.one = 1) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y) {x : Fin q} (hx : ρ x ≠ 0) :
    ρ (ffInv ops x) = (ρ x)⁻¹ := by
  obtain ⟨y, hy, hp⟩ := find?_finRange_some_of_ex (p := fun y => ops.mul x y == ops.one)
    ⟨ρ.symm (ρ x)⁻¹, by simp only [beq_iff_eq]; apply ρ.injective; simp [hmul, h1, hx]⟩
  unfold ffInv; rw [hy]; simp only [Option.getD_some, beq_iff_eq] at hp ⊢
  have h2 := congrArg ρ hp; rw [hmul, h1] at h2; exact inv_eq_of_mul_eq_one_right h2 |>.symm

theorem ffSub_eq {q : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (x y : Fin q) :
    ρ (ffSub ops x y) = ρ x - ρ y := by
  rw [ffSub, hadd, ffNeg_eq ρ h0 hadd, sub_eq_add_neg]

theorem ffDiv_eq {q : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h1 : ρ ops.one = 1) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y) {x y : Fin q} (hy : ρ y ≠ 0) :
    ρ (ffDiv ops x y) = ρ x / ρ y := by
  rw [ffDiv, hmul, ffInv_eq ρ h1 hmul hy, div_eq_mul_inv]

theorem ffPow_eq {q : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h1 : ρ ops.one = 1) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y) (k : ℕ) (x : Fin q) :
    ρ (ops.pow x k) = (ρ x) ^ k := by
  induction k using Nat.strong_induction_on generalizing x with | ind k ih =>
  rcases k with _ | n
  · simp [FFOps.pow, h1]
  · rw [FFOps.pow]
    have hrec := ih ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by decide)) (ops.mul x x)
    rw [hmul, ← pow_two, ← pow_mul] at hrec
    split_ifs with he <;> simp only [beq_iff_eq] at he
    · rw [hrec, show 2 * ((n + 1) / 2) = n + 1 by omega]
    · rw [hmul, hrec, ← pow_succ', show 2 * ((n + 1) / 2) + 1 = n + 1 by omega]

theorem checkFieldOps_safeOps {q : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1)
    (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y) :
    checkFieldOps q (safeOps ops) = true :=
  checkFieldOps_of_equiv (safeOps ops) ρ ρ.injective h0 h1 hadd (ffNeg_eq ρ h0 hadd) hmul
    fun _ hx => ffInv_eq ρ h1 hmul fun h => hx (ρ.injective (h.trans h0.symm))

theorem foldl_mat_sum {q α : ℕ} {K : Type*} [Field K] {ops : FFOps q} (ρ : Fin q ≃ K)
    (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y)
    (cond : Fin α → Fin α → Bool) (term : Fin α → Fin α → Fin q) :
    ρ ((List.finRange α).foldl (fun acc i => (List.finRange α).foldl
      (fun acc2 j => if cond i j then ops.add acc2 (term i j) else acc2) acc) ops.zero) =
      ∑ i : Fin α, ∑ j : Fin α, if cond i j then ρ (term i j) else 0 := by
  have hi : ∀ i (l : List (Fin α)) z,
      ρ (l.foldl (fun a j => if cond i j then ops.add a (term i j) else a) z) =
        ρ z + (l.map fun j => if cond i j then ρ (term i j) else 0).sum := by
    intro i l; induction l with | nil => intro z; simp | cons x l ih =>
      intro z; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      cases hc : cond i x <;> simp [ih, hadd, add_assoc]
  have ho : ∀ (l : List (Fin α)) z,
      ρ (l.foldl (fun a i => (List.finRange α).foldl (fun a2 j => if cond i j then ops.add a2 (term i j) else a2) a) z) =
        ρ z + (l.map fun i => ∑ j : Fin α, if cond i j then ρ (term i j) else 0).sum := by
    intro l; induction l with | nil => intro z; simp | cons x l ih =>
      intro z; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih, hi, ← Fin.sum_univ_def, add_assoc]
  rw [ho, h0, zero_add, ← Fin.sum_univ_def]

theorem ffHermBilin_eq {p fDeg a0 q : ℕ} [Fact p.Prime] {ops : FFOps q} {ρ : Fin q ≃ GaloisField p fDeg}
    (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    {σ : GaloisField p fDeg ≃+* GaloisField p fDeg} {frob : Fin q → Fin q} (hσ : ∀ x, σ (ρ x) = ρ (frob x))
    (hMat : Fin a0 → Fin a0 → Fin q) (u v : Fin a0 → Fin q) :
    ρ (ffHermBilin ops frob hMat u v) = hermFormOfMat σ ρ hMat (fun i => ρ (u i)) (fun i => ρ (v i)) := by
  simpa [ffHermBilin, hermFormOfMat, hmul, hσ, mul_assoc] using
    foldl_mat_sum ρ h0 hadd (fun _ _ => true) fun i j => ops.mul (frob (u i)) (ops.mul (hMat i j) (v j))

theorem evalHermMat_eq_B {p fDeg a0 q : ℕ} [Fact p.Prime] {ops : FFOps q} {ρ : Fin q ≃ GaloisField p fDeg}
    (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    {σ : GaloisField p fDeg ≃+* GaloisField p fDeg} {frob : Fin q → Fin q} (hσ : ∀ x, σ (ρ x) = ρ (frob x))
    (hMat : Fin a0 → Fin a0 → Fin q) (v : Fin a0 → Fin q) :
    ρ (evalHermMat ops frob a0 hMat v) = hermFormOfMat σ ρ hMat (fun i => ρ (v i)) (fun i => ρ (v i)) :=
  ffHermBilin_eq h0 hadd hmul hσ hMat v v

theorem ffPolarBilin_eq {p fDeg a0 q : ℕ} [Fact p.Prime] {ops : FFOps q} {ρ : Fin q ≃ GaloisField p fDeg}
    (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    (qMat : Fin a0 → Fin a0 → Fin q) (u v : Fin a0 → Fin q) :
    ρ (ffPolarBilin ops qMat u v) = QuadraticMap.polarBilin (quadFormOfMat ρ qMat) (fun i => ρ (u i)) (fun i => ρ (v i)) := by
  have h := foldl_mat_sum ρ h0 hadd (fun i j : Fin a0 => decide (i.1 ≤ j.1))
    fun i j => ops.mul (qMat i j) (ops.add (ops.mul (u i) (v j)) (ops.mul (v i) (u j)))
  simp only [decide_eq_true_eq] at h
  rw [ffPolarBilin, h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  simp only [quadFormOfMat, QuadraticMap.coe_mk, hadd, hmul, Pi.add_apply, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring

theorem evalQuadMat_eq_Q {p fDeg a0 q : ℕ} [Fact p.Prime] {ops : FFOps q} {ρ : Fin q ≃ GaloisField p fDeg}
    (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    (qMat : Fin a0 → Fin a0 → Fin q) (v : Fin a0 → Fin q) :
    ρ (evalQuadMat ops a0 qMat v) = quadFormOfMat ρ qMat (fun i => ρ (v i)) := by
  simpa [evalQuadMat, quadFormOfMat, hmul] using foldl_mat_sum ρ h0 hadd
    (fun i j : Fin a0 => decide (i.1 ≤ j.1)) fun i j => ops.mul (qMat i j) (ops.mul (v i) (v j))

theorem affPerm?_eq_some {n q a0 p fDeg : ℕ} [Fact p.Prime]
    {ρ : Fin q ≃ GaloisField p fDeg} (ι : Fin n ≃ (Fin a0 → GaloisField p fDeg))
    (coord : Fin n → Fin a0 → Fin q) (uncoord : (Fin a0 → Fin q) → Fin n)
    (hC : ∀ x j, ι x j = ρ (coord x j)) (hU : ∀ v, uncoord v = ι.symm (fun j => ρ (v j)))
    {T Tinv : (Fin a0 → Fin q) → (Fin a0 → Fin q)} (L : Perm (Fin a0 → GaloisField p fDeg))
    (hL : ∀ v, L (fun j => ρ (v j)) = fun j => ρ (T v j))
    (hLinv : ∀ v, L⁻¹ (fun j => ρ (v j)) = fun j => ρ (Tinv v j)) :
    permFromFin? n (fun x => uncoord (T (coord x))) (fun x => uncoord (Tinv (coord x))) = some (ι.symm.permCongr L) := by
  have hf : ∀ x, uncoord (T (coord x)) = (ι.symm.permCongr L) x := fun x => by
    rw [hU]; simp only [Equiv.permCongr_apply, Equiv.symm_symm]; congr 1
    rw [← hL (coord x)]; congr 1; funext j; exact (hC x j).symm
  have hi : ∀ x, uncoord (Tinv (coord x)) = (ι.symm.permCongr L)⁻¹ x := fun x => by
    rw [hU]; show ι.symm (fun j => ρ (Tinv (coord x) j)) = ι.symm (L.symm (ι x))
    rw [show L.symm = L⁻¹ from rfl]; congr 1
    exact (hLinv (coord x)).symm.trans (congrArg (fun v => (L⁻¹ : Perm _) v) (funext fun j => (hC x j).symm))
  unfold permFromFin?
  have hall : (List.finRange n).all (fun i =>
      uncoord (Tinv (coord (uncoord (T (coord i))))) == i &&
      uncoord (T (coord (uncoord (Tinv (coord i))))) == i) = true := by
    rw [List.all_eq_true]; intro x _
    rw [hf, hi, show (ι.symm.permCongr L)⁻¹ ((ι.symm.permCongr L) x) = x from (ι.symm.permCongr L).left_inv x,
      hi, hf, show (ι.symm.permCongr L) ((ι.symm.permCongr L)⁻¹ x) = x from (ι.symm.permCongr L).right_inv x,
      beq_self_eq_true, Bool.and_self]
  simp only [hall, ↓reduceDIte, Option.some.injEq]; apply Equiv.ext; intro x; exact hf x

private theorem pow_lt_order_of_zpowers {G : Type*} [Group G] {z y : G} {m : ℕ}
    (hm : 0 < m) (hord : orderOf z = m) (hy : y ∈ Subgroup.zpowers z) : ∃ k < m, z ^ k = y := by
  obtain ⟨k, hk⟩ := hy
  have hlt : k % (m : ℤ) < m := Int.emod_lt_of_pos k (by omega)
  have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by omega)
  refine ⟨(k % (m : ℤ)).toNat, by omega, ?_⟩
  have hzp : z ^ (k % (m : ℤ)) = z ^ k := by
    have hd : k % (m : ℤ) + (m : ℤ) * (k / (m : ℤ)) = k := Int.emod_add_mul_ediv k m
    calc z ^ (k % (m : ℤ)) = z ^ (k % (m : ℤ)) * ((z ^ m) ^ (k / (m : ℤ))) := by rw [← hord, pow_orderOf_eq_one, one_zpow, mul_one]
      _ = z ^ (k % (m : ℤ) + (m : ℤ) * (k / (m : ℤ))) := by rw [← zpow_natCast z m, ← zpow_mul, ← zpow_add]
      _ = z ^ k := by rw [hd]
  rw [← zpow_natCast z, Int.toNat_of_nonneg hnn]; exact hzp.trans hk

theorem ffPrimGen?_exists {q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    {ops : FFOps q} (ρ : Fin q ≃ GaloisField p fDeg)
    (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y) :
    ∃ ζ : Fin q, ffPrimGen? q ops = some ζ ∧
      ∀ (x : GaloisField p fDeg), x ≠ 0 → ∃ k < q - 1, (ρ ζ) ^ k = x := by
  classical
  let _ : Fintype (GaloisField p fDeg) := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField p fDeg)ˣ)
  have hcard : Fintype.card (GaloisField p fDeg)ˣ = q - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), hq]
  have hq2 : 2 ≤ q := by rw [hq]; exact Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  have hord : orderOf u = q - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, hcard]
  obtain ⟨ζ, hζ, hpζ⟩ := find?_finRange_some_of_ex (p := fun g =>
      g != ops.zero && ((List.range (q - 2)).all fun k => ops.pow g (k + 1) != ops.one) && (ops.pow g (q - 1) == ops.one))
    ⟨ρ.symm u, by
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true, List.mem_range]
      refine ⟨⟨fun h => u.ne_zero (by simpa [h0] using congrArg ρ h), fun k hk hpow => ?_⟩, ?_⟩
      · have hpk := congrArg ρ hpow; rw [ffPow_eq ρ h1 hmul, Equiv.apply_symm_apply, h1] at hpk
        have hd := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hpk))
        rw [hord] at hd; exact absurd (Nat.le_of_dvd (Nat.succ_pos k) hd) (by omega)
      · have hup : u ^ (q - 1) = 1 := hord ▸ pow_orderOf_eq_one u
        have hupv : (u : GaloisField p fDeg) ^ (q - 1) = 1 := by rw [← Units.val_pow_eq_pow_val, hup, Units.val_one]
        exact ρ.injective (by rw [ffPow_eq ρ h1 hmul, Equiv.apply_symm_apply, h1, hupv])⟩
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true, List.mem_range] at hpζ
  let z : (GaloisField p fDeg)ˣ := Units.mk0 (ρ ζ) fun h => hpζ.1.1 (ρ.injective (h.trans h0.symm))
  have hz_ord : orderOf z = q - 1 := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [z, ffPow_eq ρ h1 hmul, h1] using congrArg ρ hpζ.2)))
    (by
      by_contra hnd
      have hlt : orderOf z < q - 1 := lt_of_le_of_ne (orderOf_le_card_univ.trans hcard.le) fun h => hnd (h ▸ dvd_refl _)
      have hpos : 0 < orderOf z := orderOf_pos z
      apply hpζ.1.2 (orderOf z - 1) (by omega)
      apply ρ.injective; rw [ffPow_eq ρ h1 hmul, h1, show orderOf z - 1 + 1 = orderOf z by omega]
      exact congrArg Units.val (pow_orderOf_eq_one z))
  have hgen := (Subgroup.eq_top_iff' _).1 (Subgroup.eq_top_of_card_eq (Subgroup.zpowers z)
    (by rw [Nat.card_zpowers, hz_ord, Nat.card_eq_fintype_card, hcard]))
  refine ⟨ζ, hζ, fun x hx => ?_⟩
  obtain ⟨k, hk, hzk⟩ := pow_lt_order_of_zpowers (by omega) hz_ord (hgen (Units.mk0 x hx))
  exact ⟨k, hk, congrArg Units.val hzk⟩

theorem ffNonSq?_exists {q p fDeg : ℕ} [Fact p.Prime] (_hf : 1 ≤ fDeg) (_hq : q = p ^ fDeg)
    (hp2 : p ≠ 2) {ops : FFOps q} (ρ : Fin q ≃ GaloisField p fDeg)
    (h0 : ρ ops.zero = 0) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y) :
    ∃ δ₀ : Fin q, ffNonSq? q ops = some δ₀ ∧ ρ δ₀ ≠ 0 ∧ ¬ IsSquare (ρ δ₀) := by
  classical
  let _ : Fintype (GaloisField p fDeg) := Fintype.ofFinite _
  let sqHom : (GaloisField p fDeg)ˣ →* (GaloisField p fDeg)ˣ :=
    { toFun := fun x => x ^ 2, map_one' := by simp, map_mul' := fun a b => mul_pow a b 2 }
  have hneg1 : (-1 : (GaloisField p fDeg)ˣ) ≠ 1 := fun h => by
    have h2 : (2 : GaloisField p fDeg) = 0 := by rw [← one_add_one_eq_two, add_eq_zero_iff_eq_neg]; exact (congrArg Units.val h).symm
    exact hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) (Fact.out : p.Prime).ne_one).1
      ((CharP.cast_eq_zero_iff (GaloisField p fDeg) p 2).1 h2)).symm
  obtain ⟨u, hu⟩ : ∃ u : (GaloisField p fDeg)ˣ, ∀ y : (GaloisField p fDeg)ˣ, sqHom y ≠ u := by
    by_contra hall; push Not at hall
    exact hneg1 (((Fintype.bijective_iff_surjective_and_card sqHom).2 ⟨fun u => hall u, rfl⟩).1
      (Units.ext (by simp [sqHom])))
  have hnot : ∀ b : Bool, ((!b) = true) ↔ b = false := fun b => by cases b <;> simp
  obtain ⟨δ₀, hδ₀, hpδ⟩ := find?_finRange_some_of_ex
    (p := fun d => d != ops.zero && !((List.finRange q).any fun y => ops.mul y y == d))
    ⟨ρ.symm (u : GaloisField p fDeg), by
      rw [Bool.and_eq_true, bne_iff_ne, hnot, List.any_eq_false]
      refine ⟨fun h => u.ne_zero (by simpa [h0] using congrArg ρ h), fun y _ hy => ?_⟩
      have hy' := congrArg ρ (beq_iff_eq.1 hy); rw [hmul, Equiv.apply_symm_apply] at hy'
      by_cases hy0 : ρ y = 0
      · rw [hy0, mul_zero] at hy'; exact u.ne_zero hy'.symm
      · exact hu (Units.mk0 (ρ y) hy0) (Units.ext (by simpa [sqHom, sq] using hy'))⟩
  rw [Bool.and_eq_true, bne_iff_ne, hnot, List.any_eq_false] at hpδ
  refine ⟨δ₀, hδ₀, fun h => hpδ.1 (ρ.injective (h.trans h0.symm)), fun ⟨y, hy⟩ => ?_⟩
  exact hpδ.2 (ρ.symm y) (List.mem_finRange _) (beq_iff_eq.2 (ρ.injective (by rw [hmul, Equiv.apply_symm_apply, ← hy])))

theorem sigma_eq_pow_q0 {q q0 p f0 : ℕ} [Fact p.Prime] (hf0 : 1 ≤ f0) (_hq : q = p ^ (2 * f0)) (hq0 : q0 = p ^ f0)
    {ops : FFOps q} (ρ : Fin q ≃ GaloisField p (2 * f0))
    (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1)
    (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    {σ : GaloisField p (2 * f0) ≃+* GaloisField p (2 * f0)} (hσ2 : σ.symm = σ) (hσne : σ ≠ RingEquiv.refl _) :
    ∀ y : GaloisField p (2 * f0), σ y = y ^ q0 := by
  have hOps := checkFieldOps_safeOps ρ h0 h1 hadd hmul
  let _ : Field (FFCarrier q (safeOps ops)) := (safeOps ops).toField hOps
  let e : FFCarrier q (safeOps ops) ≃+* GaloisField p (2 * f0) :=
    { toFun := fun x => ρ x.1, invFun := fun y => ⟨ρ.symm y⟩, left_inv := fun ⟨x⟩ => by simp,
      right_inv := fun y => by simp, map_mul' := fun ⟨x⟩ ⟨y⟩ => hmul x y, map_add' := fun ⟨x⟩ ⟨y⟩ => hadd x y }
  have hpow := (checkFrobAut_pow_q0 hf0 (safeOps ops) hOps e).2 σ hσ2 hσne
  intro y; have h1' := hpow (ρ.symm y)
  change σ (ρ (ρ.symm y)) = ρ ((safeOps ops).pow (ρ.symm y) (p ^ f0)) at h1'
  rw [Equiv.apply_symm_apply, ffPow_eq (ops := safeOps ops) ρ h1 hmul, Equiv.apply_symm_apply, ← hq0] at h1'
  exact h1'

theorem unitary_norm_and_ker {q q0 p fDeg f0 : ℕ} [Fact p.Prime] (hf0 : 1 ≤ f0) (hf2 : fDeg = 2 * f0)
    (hq : q = p ^ fDeg) (hq0 : q0 = p ^ f0) {ops : FFOps q} (ρ : Fin q ≃ GaloisField p fDeg)
    (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1)
    (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    {σ : GaloisField p fDeg ≃+* GaloisField p fDeg} {frob : Fin q → Fin q}
    (hσ : ∀ x, σ (ρ x) = ρ (frob x)) (hσ2 : σ.symm = σ) (hσne : σ ≠ RingEquiv.refl _) :
    (∀ c : Fin q, ρ c ≠ 0 → σ (ρ c) = ρ c → ∃ α : Fin q, ffNormRep? q ops frob c = some α ∧ ρ α * σ (ρ α) = ρ c) ∧
    (∃ u0 : Fin q, ffUnitGen? q q0 ops frob = some u0 ∧ ρ u0 * σ (ρ u0) = 1 ∧
      ∀ y : GaloisField p fDeg, y * σ y = 1 → ∃ k < q0 + 1, (ρ u0) ^ k = y) := by
  classical
  subst hf2
  let K := GaloisField p (2 * f0); let _ : Fintype K := Fintype.ofFinite K
  have hsp := sigma_eq_pow_q0 hf0 hq hq0 ρ h0 h1 hadd hmul hσ2 hσne
  have hq0_ge : 2 ≤ q0 := by rw [hq0]; exact Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  have hq_eq : q = q0 * q0 := by rw [hq, hq0, ← pow_add, two_mul]
  have hcardK : Fintype.card Kˣ = q0 * q0 - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p (2 * f0) (by omega), ← hq, hq_eq]
  let fixU : Finset Kˣ := Finset.univ.filter fun u : Kˣ => (u : K) ^ q0 = u
  have hfix_card : fixU.card ≤ q0 - 1 := by
    let P : Polynomial K := Polynomial.X ^ q0 - Polynomial.X
    have hPne : P ≠ 0 := fun h => by have hc := congrArg (fun g : Polynomial K => g.coeff 1) h; simp [P, Polynomial.coeff_X_pow, show (1 : ℕ) ≠ q0 by omega] at hc
    have h0mem : (0 : K) ∈ P.roots.toFinset := by rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]; simp [P, zero_pow (by omega : q0 ≠ 0)]
    have himg : fixU.image (Units.val : Kˣ → K) ⊆ P.roots.toFinset.erase 0 := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
      rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      exact ⟨u.ne_zero, by simp [P, sub_eq_zero.2 (Finset.mem_filter.1 hu).2]⟩
    calc fixU.card = (fixU.image (Units.val : Kˣ → K)).card := (Finset.card_image_of_injective _ Units.val_injective).symm
      _ ≤ (P.roots.toFinset.erase 0).card := Finset.card_le_card himg
      _ = P.roots.toFinset.card - 1 := Finset.card_erase_of_mem h0mem
      _ ≤ q0 - 1 := Nat.sub_le_sub_right ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
          ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans (by omega)))))) 1
  let normH : Kˣ →* Kˣ := { toFun := fun u => u ^ (q0 + 1), map_one' := by simp, map_mul' := fun a b => mul_pow a b _ }
  let _ : Fintype normH.ker := Fintype.ofFinite _
  have hker_card : Nat.card normH.ker ≤ q0 + 1 := by
    let P : Polynomial K := Polynomial.X ^ (q0 + 1) - 1
    have hPne : P ≠ 0 := fun h => by have hc := congrArg (fun g : Polynomial K => g.coeff 0) h; simp [P, Polynomial.coeff_X_pow] at hc
    have himg : (Finset.univ : Finset normH.ker).image (fun u : normH.ker => (u.1 : K)) ⊆ P.roots.toFinset := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨u, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      have hu := congrArg Units.val (MonoidHom.mem_ker.1 u.2)
      simp only [normH, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, Units.val_one] at hu; simp [P, hu]
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card normH.ker = ((Finset.univ : Finset normH.ker).image (fun u => (u.1 : K))).card :=
          (Finset.card_image_of_injective _ fun a b h => Subtype.ext (Units.ext h)).symm
      _ ≤ q0 + 1 := (Finset.card_le_card himg).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
          ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp)))))
  have him_sub : (Finset.univ : Finset Kˣ).image normH ⊆ fixU := fun y hy => by
    rcases Finset.mem_image.1 hy with ⟨u, _, rfl⟩; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hpow1 : u ^ (q0 * q0 - 1) = 1 := hcardK ▸ pow_card_eq_one (x := u)
    have hpow : (u : K) ^ (q0 * q0 - 1) = 1 := by rw [← Units.val_pow_eq_pow_val, hpow1, Units.val_one]
    calc ((normH u : Kˣ) : K) ^ q0 = (u : K) ^ ((q0 + 1) * q0) := by simp [normH, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
      _ = (u : K) ^ (q0 * q0 - 1) * (u : K) ^ (q0 + 1) := by
          rw [← pow_add]; congr 1; have h1q : 1 ≤ q0 * q0 := Nat.mul_pos (by omega) (by omega)
          zify [h1q]; ring
      _ = (normH u : K) := by rw [hpow, one_mul]; rfl
  have him_card_eq : (Finset.univ.image normH).card = Nat.card normH.range := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (Finset.univ.image normH)]; symm
    refine Fintype.card_congr ⟨fun (x : normH.range) => ⟨x.1, Finset.mem_image.2 ⟨x.2.choose, Finset.mem_univ _, x.2.choose_spec⟩⟩,
      fun (y : Finset.univ.image normH) => ⟨y.1, let h := Finset.mem_image.1 y.2; ⟨h.choose, h.choose_spec.2⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  have htot : Nat.card normH.range * Nat.card normH.ker = q0 * q0 - 1 := by
    rw [show Nat.card normH.range = normH.ker.index from by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange normH).toEquiv.symm, Subgroup.index_eq_card],
      mul_comm, Subgroup.card_mul_index, Nat.card_eq_fintype_card, hcardK]
  have hrange_le : Nat.card normH.range ≤ q0 - 1 := him_card_eq ▸ (Finset.card_le_card him_sub).trans hfix_card
  have hprod_eq : (q0 - 1) * (q0 + 1) = q0 * q0 - 1 := by
    have h1q : 1 ≤ q0 := by omega
    have h1q2 : 1 ≤ q0 * q0 := Nat.mul_pos h1q h1q
    zify [h1q, h1q2]; ring
  have hker_eq : Nat.card normH.ker = q0 + 1 := Nat.le_antisymm hker_card (by
    by_contra hlt
    have h1 : Nat.card normH.range * Nat.card normH.ker ≤ (q0 - 1) * q0 := Nat.mul_le_mul hrange_le (by omega)
    have h2 : (q0 - 1) * q0 < (q0 - 1) * (q0 + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hprod := hprod_eq; omega)
  have him_eq_fixU : Finset.univ.image normH = fixU := by
    have hrc : Nat.card normH.range = q0 - 1 := by
      rw [← hprod_eq, ← hker_eq] at htot; exact mul_right_cancel₀ (by omega) htot
    exact Finset.eq_of_subset_of_card_le him_sub (by rw [him_card_eq, hrc]; exact hfix_card)
  constructor
  · intro c hc0 hcfix
    have hmem : Units.mk0 (ρ c) hc0 ∈ Finset.univ.image normH := him_eq_fixU ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [hsp] using hcfix⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hmem
    have ha' := congrArg Units.val ha; simp only [normH, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, Units.val_mk0] at ha'
    have hnorm : ρ (ρ.symm (a : K)) * σ (ρ (ρ.symm (a : K))) = ρ c := by rw [Equiv.apply_symm_apply, hsp, ← pow_succ', ha']
    obtain ⟨α, hα, hpα⟩ := find?_finRange_some_of_ex (p := fun x => ops.mul x (frob x) == c)
      ⟨ρ.symm (a : K), beq_iff_eq.2 (ρ.injective (by rw [hmul, ← hσ, hnorm]))⟩
    exact ⟨α, hα, by rw [hσ, ← hmul, beq_iff_eq.1 hpα]⟩
  · obtain ⟨g, hg⟩ := (Subgroup.isCyclic normH.ker).exists_generator
    have hord_g1 : orderOf (g : Kˣ) = q0 + 1 := by rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg, hker_eq]
    obtain ⟨u0, hu0, hpu0⟩ := find?_finRange_some_of_ex (p := fun u =>
        u != ops.zero && ops.mul u (frob u) == ops.one &&
        ((List.range q0).all fun k => ops.pow u (k + 1) != ops.one) && (ops.pow u (q0 + 1) == ops.one))
      ⟨ρ.symm (g.1 : K), by
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨⟨fun h => g.1.ne_zero (by simpa [h0] using congrArg ρ h), ?_⟩, fun k hk hp => ?_⟩, ?_⟩
        · exact ρ.injective (by rw [hmul, Equiv.apply_symm_apply, ← hσ, Equiv.apply_symm_apply, hsp, ← pow_succ', h1]; simpa [normH, Units.val_pow_eq_pow_val] using congrArg Units.val (MonoidHom.mem_ker.1 g.2))
        · have hpk := congrArg ρ hp; rw [ffPow_eq ρ h1 hmul, Equiv.apply_symm_apply, h1] at hpk
          have hd := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hpk)); rw [hord_g1] at hd; exact absurd (Nat.le_of_dvd (Nat.succ_pos k) hd) (by omega)
        · have hgp1 : (g : Kˣ) ^ (q0 + 1) = 1 := hord_g1 ▸ pow_orderOf_eq_one (g : Kˣ)
          have hgp : ((g : Kˣ) : K) ^ (q0 + 1) = 1 := by rw [← Units.val_pow_eq_pow_val, hgp1, Units.val_one]
          exact ρ.injective (by rw [ffPow_eq ρ h1 hmul, Equiv.apply_symm_apply, h1, hgp])⟩
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true, List.mem_range] at hpu0
    let z : Kˣ := Units.mk0 (ρ u0) fun h => hpu0.1.1.1 (ρ.injective (h.trans h0.symm))
    have hz_ord : orderOf z = q0 + 1 := Nat.dvd_antisymm
      (orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [z, ffPow_eq ρ h1 hmul, h1] using congrArg ρ hpu0.2)))
      (by
        by_contra hnd
        have hlt : orderOf z < q0 + 1 := lt_of_le_of_ne (orderOf_le_of_pow_eq_one (by omega)
          (Units.ext (by simpa [z, ffPow_eq ρ h1 hmul, h1] using congrArg ρ hpu0.2))) fun h => hnd (h ▸ dvd_refl _)
        have hpos : 0 < orderOf z := orderOf_pos z
        apply hpu0.1.2 (orderOf z - 1) (by omega); apply ρ.injective
        rw [ffPow_eq ρ h1 hmul, h1, show orderOf z - 1 + 1 = orderOf z by omega]; exact congrArg Units.val (pow_orderOf_eq_one z))
    have hz_ker : z ∈ normH.ker := MonoidHom.mem_ker.2 (Units.ext (by
      have := congrArg ρ hpu0.1.1.2; rw [hmul, ← hσ, hsp, ← pow_succ', h1] at this; exact this))
    have hzk_gen := (Subgroup.eq_top_iff' _).1 (Subgroup.eq_top_of_card_eq (Subgroup.zpowers (⟨z, hz_ker⟩ : normH.ker)) (by
      rw [Nat.card_zpowers, Subgroup.orderOf_mk, hz_ord, hker_eq]))
    refine ⟨u0, hu0, ?_, fun y hy => ?_⟩
    · have := congrArg ρ hpu0.1.1.2; rw [hmul, ← hσ, h1] at this; exact this
    · have hy0 : y ≠ 0 := fun h => by simp [h] at hy
      have hy' : y ^ (q0 + 1) = 1 := by rw [pow_succ', ← hsp]; exact hy
      obtain ⟨k, hk, hzk⟩ := pow_lt_order_of_zpowers (by omega) (by simp [hz_ord] : orderOf (⟨z, hz_ker⟩ : normH.ker) = q0 + 1)
        (hzk_gen ⟨Units.mk0 y hy0, MonoidHom.mem_ker.2 (Units.ext (by simpa [normH, Units.val_pow_eq_pow_val] using hy'))⟩)
      exact ⟨k, hk, congrArg (fun w : normH.ker => (w.1 : K)) hzk⟩

theorem ffSumSqRep?_exists {q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    (hp2 : p ≠ 2) {ops : FFOps q} (ρ : Fin q ≃ GaloisField p fDeg)
    (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    {a b : Fin q} (ha : ρ a ≠ 0) (hb : ρ b ≠ 0) (c : Fin q) :
    ∃ x y : Fin q, ffSumSqRep? q ops a b c = some (x, y) ∧ ρ a * ρ x ^ 2 + ρ b * ρ y ^ 2 = ρ c := by
  classical
  let K := GaloisField p fDeg; let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q := by rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), hq]
  have htwo : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) (Fact.out : p.Prime).ne_one).1
    ((CharP.cast_eq_zero_iff K p 2).1 h)).symm
  let S1 : Finset K := Finset.univ.image fun x : K => ρ c + (-ρ a) * x ^ 2
  let S2 : Finset K := Finset.univ.image fun y : K => ρ b * y ^ 2
  have card_sq_image : ∀ (u : K), u ≠ 0 → ∀ (shift : K → K), Function.Injective shift →
      q + 1 ≤ 2 * (Finset.univ.image fun x : K => shift (u * x ^ 2)).card := by
    intro u hu shift hsh
    let f : K → K := fun x => shift (u * x ^ 2)
    let img := Finset.univ.image f
    have h0mem : shift 0 ∈ img := Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp [f]⟩
    have hfib0 : (Finset.univ.filter fun x => f x = shift 0) = {0} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
      exact ⟨fun h => sq_eq_zero_iff.1 (mul_left_cancel₀ hu ((hsh h).trans (mul_zero u).symm)), fun h => by simp [h]⟩
    have hfib : ∀ z ∈ img.erase (shift 0), (Finset.univ.filter fun x => f x = z).card ≤ 2 := fun z hz => by
      rcases Finset.mem_image.1 (Finset.mem_of_mem_erase hz) with ⟨x₀, _, rfl⟩
      have hsub : Finset.univ.filter (fun x => f x = f x₀) ⊆ {x₀, -x₀} := fun x hx => by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ hu (hsh (Finset.mem_filter.1 hx).2)) with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := img)
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [← Finset.add_sum_erase img _ h0mem, hfib0, Finset.card_singleton] at hsum
    have hle : ∑ z ∈ img.erase (shift 0), (Finset.univ.filter fun x => f x = z).card ≤ 2 * (img.card - 1) := by
      calc _ ≤ ∑ _ ∈ img.erase (shift 0), 2 := Finset.sum_le_sum hfib
        _ = 2 * (img.card - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_erase_of_mem h0mem]
    have hpos : 1 ≤ img.card := Finset.card_pos.2 ⟨shift 0, h0mem⟩
    have hqcard : q = 1 + ∑ z ∈ img.erase (shift 0), (Finset.univ.filter fun x => f x = z).card := by
      rw [← hsum]; exact hcardK.symm
    change q + 1 ≤ 2 * img.card; omega
  have hS1 : q + 1 ≤ 2 * S1.card := card_sq_image (-ρ a) (neg_ne_zero.2 ha) (fun t => ρ c + t) (add_right_injective _)
  have hS2 : q + 1 ≤ 2 * S2.card := card_sq_image (ρ b) hb id Function.injective_id
  have hnot_disj : ¬ Disjoint S1 S2 := fun hd => by
    have hle : (S1 ∪ S2).card ≤ q := hcardK ▸ Finset.card_le_univ (S1 ∪ S2); rw [Finset.card_union_of_disjoint hd] at hle; omega
  obtain ⟨z, hz⟩ := Finset.not_disjoint_iff.1 hnot_disj
  rcases Finset.mem_image.1 hz.1 with ⟨x0, _, hxz⟩; rcases Finset.mem_image.1 hz.2 with ⟨y0, _, hyz⟩
  have hsol : ρ a * x0 ^ 2 + ρ b * y0 ^ 2 = ρ c := by linear_combination -(hxz.trans hyz.symm)
  let P (x y : Fin q) : Bool := ops.add (ops.mul a (ops.mul x x)) (ops.mul b (ops.mul y y)) == c
  let inner (x : Fin q) : Option (Fin q × Fin q) := (List.finRange q).findSome? fun y => if P x y then some (x, y) else none
  have hPex : P (ρ.symm x0) (ρ.symm y0) = true := by
    simp only [P, beq_iff_eq]; apply ρ.injective; simp only [hadd, hmul, Equiv.apply_symm_apply, ← sq]; exact hsol
  cases hf : ffSumSqRep? q ops a b c with
  | none =>
      exfalso; have h1 := (findSome?_spec (List.finRange q) inner).1 hf (ρ.symm x0) (List.mem_finRange _)
      have h2 := (findSome?_spec (List.finRange q) (fun y => if P (ρ.symm x0) y then some (ρ.symm x0, y) else none)).1 h1 (ρ.symm y0) (List.mem_finRange _)
      simp [hPex] at h2
  | some p =>
      obtain ⟨x, _, hinner⟩ := (findSome?_spec (List.finRange q) inner).2 p hf
      obtain ⟨y, _, hy⟩ := (findSome?_spec (List.finRange q) _).2 p hinner; split_ifs at hy with hPt; cases hy
      exact ⟨x, y, rfl, by simpa [hadd, hmul, ← sq] using congrArg ρ (beq_iff_eq.1 hPt)⟩

theorem ffFpBasis_spec {q p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {ops : FFOps q}
    (ρ : Fin q ≃ K) (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1)
    (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y) (elems : List (Fin q)) :
    (∀ b ∈ ffFpBasis p ops elems, b ∈ elems) ∧ (∀ e ∈ elems, ρ e ∈ AddSubgroup.closure (ρ '' {b : Fin q | b ∈ ffFpBasis p ops elems})) := by
  let step (acc : List (Fin q) × List (Fin q)) (x : Fin q) : List (Fin q) × List (Fin q) :=
    if x ∈ acc.2 then acc else (acc.1 ++ [x], (acc.2.flatMap fun y => (List.range p).map fun c =>
      ops.add y (ops.mul ((List.range c).foldl (fun z _ => ops.add z ops.one) ops.zero) x)).dedup)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcast : ∀ c : ℕ, ρ ((List.range c).foldl (fun z _ => ops.add z ops.one) ops.zero) = (c : K) := fun c => by
    induction c with | zero => simp [h0] | succ c ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hadd, ih, h1, Nat.cast_succ]
  let inv (acc : List (Fin q) × List (Fin q)) : Prop :=
    (∀ b ∈ acc.1, b ∈ elems) ∧ ops.zero ∈ acc.2 ∧ (∀ s ∈ acc.2, ρ s ∈ AddSubgroup.closure (ρ '' {b : Fin q | b ∈ acc.1}))
  have hstep : ∀ acc x, inv acc → x ∈ elems → inv (step acc x) ∧ (∀ y ∈ acc.2, y ∈ (step acc x).2) ∧ x ∈ (step acc x).2 := by
    intro acc x hinv hx; dsimp only [step]; split_ifs with hxS
    · exact ⟨hinv, fun _ hy => hy, hxS⟩
    · have hit : ∀ y ∈ acc.2, ∀ c < p, ∃ z, z ∈ (acc.2.flatMap fun y => (List.range p).map fun c =>
          ops.add y (ops.mul ((List.range c).foldl (fun z _ => ops.add z ops.one) ops.zero) x)).dedup ∧ ρ z = ρ y + (c : K) * ρ x := fun y hy c hc =>
        ⟨_, List.mem_dedup.2 (List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩⟩), by rw [hadd, hmul, hcast]⟩
      refine ⟨⟨fun b hb => (List.mem_append.1 hb).elim (hinv.1 b) fun h => by rcases List.mem_singleton.1 h with rfl; exact hx, ?_, fun s hs => ?_⟩, fun y hy => ?_, ?_⟩
      · obtain ⟨z, hz, hzeq⟩ := hit ops.zero hinv.2.1 0 (by omega); convert hz; apply ρ.injective; simpa [h0] using hzeq.symm
      · rcases List.mem_flatMap.1 (List.mem_dedup.1 hs) with ⟨y, hy, hc⟩; rcases List.mem_map.1 hc with ⟨c, _, rfl⟩
        rw [hadd, hmul, hcast]
        have hxC : ρ x ∈ AddSubgroup.closure (ρ '' {b : Fin q | b ∈ acc.1 ++ [x]}) :=
          AddSubgroup.subset_closure ⟨x, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        exact AddSubgroup.add_mem _ (AddSubgroup.closure_mono (Set.image_mono fun b hb => List.mem_append_left [x] hb) (hinv.2.2 y hy))
          (by simpa [nsmul_eq_mul] using AddSubgroup.nsmul_mem _ hxC c)
      · obtain ⟨z, hz, hzeq⟩ := hit y hy 0 (by omega); convert hz; apply ρ.injective; simpa [h0] using hzeq.symm
      · obtain ⟨z, hz, hzeq⟩ := hit ops.zero hinv.2.1 1 (by omega); convert hz; apply ρ.injective; simpa [h0] using hzeq.symm
  have hfold : ∀ (rest : List (Fin q)) (acc : List (Fin q) × List (Fin q)), inv acc → (∀ x ∈ rest, x ∈ elems) →
      inv (rest.foldl step acc) ∧ (∀ y ∈ acc.2, y ∈ (rest.foldl step acc).2) ∧ (∀ x ∈ rest, x ∈ (rest.foldl step acc).2) := by
    intro rest; induction rest with
    | nil => intro acc hinv _; exact ⟨hinv, fun _ hy => hy, fun _ h => absurd h List.not_mem_nil⟩
    | cons x xs ih =>
        intro acc hinv hsub; have hs := hstep acc x hinv (hsub x List.mem_cons_self)
        obtain ⟨hinv', hsub', hxs'⟩ := ih (step acc x) hs.1 fun z hz => hsub z (List.mem_cons_of_mem _ hz)
        exact ⟨hinv', fun y hy => hsub' y (hs.2.1 y hy), fun z hz => (List.mem_cons.1 hz).elim (fun h => h ▸ hsub' _ hs.2.2) (hxs' z)⟩
  obtain ⟨hinvF, _, hcovF⟩ := hfold elems ([], [ops.zero])
    ⟨fun _ h => absurd h List.not_mem_nil, List.mem_singleton_self _, fun s hs => by rcases List.mem_singleton.1 hs with rfl; rw [h0]; exact AddSubgroup.zero_mem _⟩
    fun _ h => h
  exact ⟨hinvF.1, fun e he => hinvF.2.2 e (hcovF e he)⟩

end FFTransport

end Proofs

end GaloisGroups.E2E.Primitive.PhaseC_HA

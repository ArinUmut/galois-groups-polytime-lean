import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreB
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.POmegaOddInv
import GaloisGroups.E2E.Classical.Transvections
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Geometry.PGen1

/-!
# `F3.cl b ≥ 2` Affine Outer Solver (`PhaseC_HA/F3ClBGe2Outer.lean`)

Completes Steps 3–4 (outer quotient) on top of `f3ClBGe2RecogP`:
* Concrete QRH-free solver `f3ClBGe2QRHFreeP` (`IsHABranchQRHFreeAlg IsF3ClBGe2NoEvenOrthGal`)
  and `f3ClBGe2P` (`IsHABranchAlg IsF3ClBGe2NoEvenOrthGal`) for all `.sl`, `.sp`, `.su`,
  and odd-`p` `.orth` instances (`SymplecticTransvectionsGenerate` unused).
* Parameterized hook `f3ClBGe2OuterOfDicksonP` covering full `IsF3ClBGe2QRHFreeGal`
  conditional on `C2Orth2fDicksonSpec dicksonP` (for `p = 2` `.orth`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

/-! ## Section 1: Predicates, Computable Outer Builders, and `C2Orth2fDicksonSpec` -/

section ComputableOuter

/-- Coordinate index bijection `Fin e ≃ Fin a₀ × Fin b × Fin dQ` for `e = dQ * a₀ * b`. -/
def c2TensorCoordEquiv (dQ a₀ b e : ℕ) (he : e = dQ * a₀ * b) :
    Fin e ≃ Fin a₀ × Fin b × Fin dQ :=
  (finCongr he).trans
    ((finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))).trans
      { toFun := fun ((k, i), m) => (i, m, k)
        invFun := fun (i, m, k) => ((k, i), m)
        left_inv := fun ((_, _), _) => rfl
        right_inv := fun (_, _, _) => rfl })

/-- Flatten `(Fin a₀ → Fin b → Fin dQ → ZMod p)` into `Fin e → ZMod p`. -/
def c2PackTensor {p dQ a₀ b e : ℕ} (he : e = dQ * a₀ * b)
    (t : Fin a₀ → Fin b → Fin dQ → ZMod p) : Fin e → ZMod p :=
  fun r => let (i, m, k) := c2TensorCoordEquiv dQ a₀ b e he r; t i m k

/-- Construct `FFOps (p ^ dQ)` from `C2FQFieldData p dQ` via `zvecEquivFin`. -/
def c2FFOpsOfFieldData {p dQ : ℕ} (hp : 2 ≤ p) (F : C2FQFieldData p dQ) : FFOps (p ^ dQ) :=
  let eZ := zvecEquivFin p dQ hp
  { zero := eZ (fun _ => 0)
    one := eZ F.oneVec
    add := fun x y => eZ (fun k => eZ.symm x k + eZ.symm y k)
    neg := fun x => eZ (fun k => -(eZ.symm x k))
    mul := fun x y => eZ (c2FQMul F (eZ.symm x) (eZ.symm y))
    inv := fun x => eZ (c2FQInv F (eZ.symm x)) }

/-- Bilinear evaluation `∑ i j, u_i * mat_{i, j} * v_j` over `FFOps q`. -/
def ffMatBilin {q a0 : ℕ} (ops : FFOps q) (mat : Fin a0 → Fin a0 → Fin q)
    (u v : Fin a0 → Fin q) : Fin q :=
  (List.finRange a0).foldl (fun acc i => (List.finRange a0).foldl
    (fun acc2 j => ops.add acc2 (ops.mul (u i) (ops.mul (mat i j) (v j)))) acc) ops.zero

def stdBasisVecQ {q : ℕ} (ops : FFOps q) (a0 : ℕ) (i : Fin a0) : Fin a0 → Fin q :=
  fun j => if j == i then ops.one else ops.zero

def idMatQ {q : ℕ} (ops : FFOps q) (b : ℕ) : Fin b → Fin b → Fin q :=
  fun i j => if i == j then ops.one else ops.zero

def allVecsListQ {q : ℕ} (elems : List (Fin q)) : (a : ℕ) → List (Fin a → Fin q)
  | 0 => [Fin.elim0]
  | a + 1 => elems.flatMap fun c => (allVecsListQ elems a).map fun v => Fin.cons c v

def allNormVecsListQ {q : ℕ} (ops : FFOps q) (elems : List (Fin q)) : (a : ℕ) → List (Fin a → Fin q)
  | 0 => []
  | a + 1 => (allVecsListQ elems a).map (Fin.cons ops.one) ++
      (allNormVecsListQ ops elems a).map (Fin.cons ops.zero)

def c2TensorPermTable? {n : ℕ} (M : F3ClBGe2Model n) : Option (Perm (Fin n)) :=
  c2PermOfFun n fun x =>
    Fin.cast M.hn.symm (zvecEquivFin M.p M.e M.hp (c2PackTensor M.he (M.toTensor x)))

def c2ToTensorQ {n : ℕ} (M : F3ClBGe2Model n) (x : Fin n) : Fin M.a₀ → Fin M.b → Fin (M.p ^ M.dQ) :=
  fun i m => zvecEquivFin M.p M.dQ M.hp (M.toTensor x i m)

def c2FromTensorQ {n : ℕ} (M : F3ClBGe2Model n) (eT : Perm (Fin n))
    (t : Fin M.a₀ → Fin M.b → Fin (M.p ^ M.dQ)) : Fin n :=
  let eZ := zvecEquivFin M.p M.dQ M.hp
  eT.symm (Fin.cast M.hn.symm (zvecEquivFin M.p M.e M.hp
    (c2PackTensor M.he fun i m => eZ.symm (t i m))))

def c2ApplyTensorAB {q a₀ b : ℕ} (ops : FFOps q)
    (TA : (Fin a₀ → Fin q) → (Fin a₀ → Fin q))
    (LB : Fin b → Fin b → Fin q)
    (t : Fin a₀ → Fin b → Fin q) : Fin a₀ → Fin b → Fin q :=
  let t1 : Fin a₀ → Fin b → Fin q := fun i m => TA (fun i' => t i' m) i
  fun i m' => (List.finRange b).foldl (fun acc m => ops.add acc (ops.mul (LB m' m) (t1 i m))) ops.zero

def c2TensorPerm? {n : ℕ} (eT : Perm (Fin n)) (M : F3ClBGe2Model n) (ops : FFOps (M.p ^ M.dQ))
    (TA : (Fin M.a₀ → Fin (M.p ^ M.dQ)) → (Fin M.a₀ → Fin (M.p ^ M.dQ)))
    (LB : Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)) : Option (Perm (Fin n)) :=
  c2PermOfFun n fun x => c2FromTensorQ M eT (c2ApplyTensorAB ops TA LB (c2ToTensorQ M x))

def c2SubElemsQ (p dQ f₀ : ℕ) (ops : FFOps (p ^ dQ)) : List (Fin (p ^ dQ)) :=
  (List.finRange (p ^ dQ)).filter fun x => ops.pow x (p ^ f₀) == x

def c2BuildPGLB (p dQ b : ℕ) (hp : 2 ≤ p) (F : C2FQFieldData p dQ)
    (ops : FFOps (p ^ dQ)) (subElems : List (Fin (p ^ dQ))) :
    List (Fin b → Fin b → Fin (p ^ dQ)) :=
  if _hb0 : b = 0 then []
  else
    let eZ := zvecEquivFin p dQ hp
    let allB := allVecsListQ subElems b
    let init : List (List (Fin b → Fin (p ^ dQ))) := (allNormVecsListQ ops subElems b).map fun r => [r]
    let step (acc : List (List (Fin b → Fin (p ^ dQ)))) : List (List (Fin b → Fin (p ^ dQ))) :=
      acc.flatMap fun rows =>
        let k0 := (c2FQNullspace F b (rows.map fun r j => eZ.symm (r j))).length
        allB.filterMap fun v =>
          if (c2FQNullspace F b ((rows ++ [v]).map fun r j => eZ.symm (r j))).length < k0 then
            some (rows ++ [v])
          else none
    ((List.range (b - 1)).foldl (fun acc _ => step acc) init).map fun rows i =>
      rows.getD i.1 (fun _ => ops.zero)

def c2CandVecsA {q : ℕ} (ops : FFOps q) (ζ : Fin q) (a₀ : ℕ) : List (Fin a₀ → Fin q) :=
  (List.finRange a₀).map (stdBasisVecQ ops a₀) ++
  (List.finRange a₀).flatMap fun i =>
    (List.finRange a₀).flatMap fun j =>
      [vAdd ops (stdBasisVecQ ops a₀ i) (stdBasisVecQ ops a₀ j),
       vAdd ops (stdBasisVecQ ops a₀ i) (vScale ops ζ (stdBasisVecQ ops a₀ j))]

def c2SpSympBasis? {q : ℕ} (ops : FFOps q) (a₀ : ℕ) (bMat : Fin a₀ → Fin a₀ → Fin q) :
    Option (List ((Fin a₀ → Fin q) × (Fin a₀ → Fin q))) :=
  let B := ffMatBilin ops bMat
  let proj (ps : List ((Fin a₀ → Fin q) × (Fin a₀ → Fin q))) (v : Fin a₀ → Fin q) :=
    ps.foldl (fun w (e, f) =>
      vSub ops w (vSub ops (vScale ops (B w f) e) (vScale ops (B w e) f))) v
  let es := (List.finRange a₀).map (stdBasisVecQ ops a₀)
  (List.range (a₀ / 2)).foldlM (fun ps _ =>
    (es.findSome? fun x1 =>
      let e := proj ps x1
      es.findSome? fun x2 =>
        let f0 := proj ps x2; let bef := B e f0
        if bef == ops.zero then none else some (e, vScale ops (ffInv ops bef) f0)).map
      fun p => ps ++ [p]) []

def c2SpFrobPow {q a₀ : ℕ} (ops : FFOps q) (bMat : Fin a₀ → Fin a₀ → Fin q)
    (ps : List ((Fin a₀ → Fin q) × (Fin a₀ → Fin q))) (ePow : ℕ) (v : Fin a₀ → Fin q) :
    Fin a₀ → Fin q :=
  let B := ffMatBilin ops bMat
  ps.foldl (fun acc (e, f) =>
    vAdd ops acc (vAdd ops (vScale ops (ops.pow (B v f) ePow) e)
      (vScale ops (ops.pow (ffNeg ops (B v e)) ePow) f))) (vZero ops a₀)

def c2SpSimil {q a₀ : ℕ} (ops : FFOps q) (bMat : Fin a₀ → Fin a₀ → Fin q)
    (ps : List ((Fin a₀ → Fin q) × (Fin a₀ → Fin q))) (μ : Fin q) (v : Fin a₀ → Fin q) :
    Fin a₀ → Fin q :=
  let B := ffMatBilin ops bMat
  ps.foldl (fun acc (e, f) =>
    vAdd ops acc (vAdd ops (vScale ops (ops.mul μ (B v f)) e)
      (vScale ops (ffNeg ops (B v e)) f))) (vZero ops a₀)

def c2SuOrthoBasis? {q : ℕ} (ops : FFOps q) (frobSU : Fin q → Fin q) (a₀ : ℕ) (ζ : Fin q)
    (hMat : Fin a₀ → Fin a₀ → Fin q) : Option (List (Fin a₀ → Fin q)) :=
  let B := ffHermBilin ops frobSU hMat
  let cands := c2CandVecsA ops ζ a₀
  (List.range a₀).foldlM (fun acc _ =>
    (cands.findSome? fun x =>
      let v := acc.foldl (fun w ei => vSub ops w (vScale ops (B ei w) ei)) x
      let nrm := B v v
      if nrm != ops.zero then (ffNormRep? q ops frobSU nrm).map fun α => vScale ops (ffInv ops α) v
      else none).map fun enew => acc ++ [enew]) []

def c2OrthOddBasis? {q : ℕ} (ops : FFOps q) (a₀ : ℕ) (ζ δ₀ : Fin q)
    (qMat : Fin a₀ → Fin a₀ → Fin q) : Option (List (Fin a₀ → Fin q) × Fin q) :=
  let B := ffPolarBilin ops qMat; let Q := evalQuadMat ops a₀ qMat
  let two := ops.add ops.one ops.one; let cands := c2CandVecsA ops ζ a₀
  let orthoFold : Option (List (Fin a₀ → Fin q)) :=
    (List.range a₀).foldlM (fun acc _ =>
      (cands.findSome? fun x =>
        let v := acc.foldl (fun w ei =>
          vSub ops w (vScale ops (ffDiv ops (B ei w) (ops.mul two (Q ei))) ei)) x
        if Q v != ops.zero then some v else none).map fun enew => acc ++ [enew]) []
  orthoFold.bind fun es =>
    let stepNorm (cur : List (Fin a₀ → Fin q)) (idx : ℕ) : Option (List (Fin a₀ → Fin q)) :=
      if h : idx + 1 < cur.length then
        let u := cur[idx]'(Nat.lt_of_succ_lt h); let v := cur[idx + 1]'h
        (ffSumSqRep? q ops (Q u) (Q v) ops.one).map fun (a, b) =>
          (cur.set idx (vAdd ops (vScale ops a u) (vScale ops b v))).set (idx + 1)
            (vAdd ops (vScale ops (ffNeg ops (ops.mul b (Q v))) u) (vScale ops (ops.mul a (Q u)) v))
      else none
    ((List.range (a₀ - 1)).foldlM stepNorm es).bind fun es1 =>
      if hpos : 0 < es1.length then
        let last := es1[es1.length - 1]'(Nat.sub_lt hpos Nat.one_pos); let ql := Q last
        match (List.finRange q).find? fun y => ops.mul ql (ops.mul y y) == ops.one with
        | some y => some (es1.set (es1.length - 1) (vScale ops y last), ops.one)
        | none => ((List.finRange q).find? fun y => ops.mul ql (ops.mul y y) == δ₀).map
            fun y => (es1.set (es1.length - 1) (vScale ops y last), δ₀)
      else none

def c2PerpBasisQ {p dQ a₀ : ℕ} (hp : 2 ≤ p) (F : C2FQFieldData p dQ) (ops : FFOps (p ^ dQ))
    (qMat : Fin a₀ → Fin a₀ → Fin (p ^ dQ)) (u : Fin a₀ → Fin (p ^ dQ)) :
    List (Fin a₀ → Fin (p ^ dQ)) :=
  let eZ := zvecEquivFin p dQ hp
  let B := ffPolarBilin ops qMat
  let row : Fin a₀ → Fin dQ → ZMod p := fun j => eZ.symm (B u (stdBasisVecQ ops a₀ j))
  (c2FQNullspace F a₀ [row]).map fun sol j => eZ (sol j)

def c2S0Gens? {n : ℕ} (eT : Perm (Fin n)) (M : F3ClBGe2Model n)
    (ops : FFOps (M.p ^ M.dQ)) (_ζ : Fin (M.p ^ M.dQ)) (dOrth : Fin (M.p ^ M.dQ)) :
    Option (List (Perm (Fin n))) :=
  let Q := M.p ^ M.dQ; let idB := idMatQ ops M.b; let eZ := zvecEquivFin M.p M.dQ M.hp
  let mkP (TA : (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q)) := c2TensorPerm? eT M ops TA idB
  match M.polar.xType with
  | .sl =>
    ((List.finRange M.a₀).flatMap fun i =>
      (List.finRange M.a₀).filterMap fun j => if i != j then some (i, j) else none).flatMap
      (fun (i, j) => (List.finRange Q).map fun c => (i, j, c)) |>.mapM fun (i, j, c) =>
        mkP (fun v k => if k == i then ops.add (v k) (ops.mul c (v j)) else v k)
  | .sp => M.polar.spB.bind fun bMatRaw =>
    let B := ffMatBilin ops fun i j => eZ (bMatRaw i j)
    let lines := allNormVecsListQ ops (List.finRange Q) M.a₀
    let fpB := ffFpBasis M.p ops (List.finRange Q)
    (lines.flatMap fun v => fpB.map fun μ => (v, μ)).mapM fun (v, μ) =>
      mkP (fun x => vAdd ops x (vScale ops (ops.mul μ (B v x)) v))
  | .su => M.polar.suH.bind fun hMatRaw =>
    let hMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (hMatRaw i j)
    let frobSU : Fin Q → Fin Q := fun x => ops.pow x (M.p ^ (M.dQ / 2))
    let B := ffHermBilin ops frobSU hMat
    let c0? := (List.finRange Q).find? fun c => c != ops.zero && ops.add (frobSU c) c == ops.zero
    let fpB := ffFpBasis M.p ops ((List.finRange Q).filter fun x => frobSU x == x)
    let sLines := (allNormVecsListQ ops (List.finRange Q) M.a₀).filter fun s =>
      evalHermMat ops frobSU M.a₀ hMat s == ops.zero
    c0?.bind fun c0 =>
      (sLines.flatMap fun s => fpB.map fun μ => (s, ops.mul μ c0)).mapM fun (s, lam) =>
        mkP (fun x => vAdd ops x (vScale ops (ops.mul lam (B s x)) s))
  | .orth => M.polar.omegaQ.bind fun qMatRaw =>
    let qMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (qMatRaw i j)
    let fpB := ffFpBasis M.p ops (List.finRange Q)
    let sLines := (allNormVecsListQ ops (List.finRange Q) M.a₀).filter fun u =>
      evalQuadMat ops M.a₀ qMat u == ops.zero
    let eichler? := (sLines.flatMap fun u =>
      (c2PerpBasisQ M.hp M.fqData ops qMat u).flatMap fun w =>
        fpB.map fun μ => (u, vScale ops μ w)).mapM fun (u, w) =>
      mkP (eichlerVec ops qMat u w)
    if M.a₀ % 2 == 0 && dOrth == ops.one then
      eichler?.bind fun es => (mkP (vNeg ops)).map fun negI => es ++ [negI]
    else eichler?

def c2CosetsA0? {n : ℕ} (eT : Perm (Fin n)) (M : F3ClBGe2Model n)
    (ops : FFOps (M.p ^ M.dQ)) (pglB : List (Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)))
    (ζ : Fin (M.p ^ M.dQ)) :
    Option (List (Perm (Fin n)) × Fin (M.p ^ M.dQ) × Option (Perm (Fin n))) :=
  let Q := M.p ^ M.dQ; let nzQ := (List.finRange Q).filter fun c => c != ops.zero
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let combine (aActs : List ((Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q)))
      (aFrob : ℕ → (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q)) :=
    ((List.range M.dQ).flatMap fun r =>
      aActs.flatMap fun ta => pglB.map fun lb => (r, ta, lb)).mapM fun (r, ta, lb) =>
      c2TensorPerm? eT M ops (fun v => aFrob r (ta v)) lb
  match M.polar.xType with
  | .sl =>
    let aFrob (r : ℕ) (v : Fin M.a₀ → Fin Q) : Fin M.a₀ → Fin Q := fun i => ops.pow (v i) (M.p ^ r)
    let diagActs := nzQ.map fun μ => fun (v : Fin M.a₀ → Fin Q) (i : Fin M.a₀) =>
      if i.1 == 0 then ops.mul μ (v i) else v i
    (combine diagActs aFrob).map fun cs => (cs, ops.one, none)
  | .sp => M.polar.spB.bind fun bMatRaw =>
    let bMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (bMatRaw i j)
    (c2SpSympBasis? ops M.a₀ bMat).bind fun ps =>
      (combine (nzQ.map (c2SpSimil ops bMat ps)) (fun r => c2SpFrobPow ops bMat ps (M.p ^ r))).map
        fun cs => (cs, ops.one, none)
  | .su => M.polar.suH.bind fun hMatRaw =>
    let hMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (hMatRaw i j)
    let q_u := M.p ^ (M.dQ / 2); let frobSU : Fin Q → Fin Q := fun x => ops.pow x q_u
    (ffUnitGen? Q q_u ops frobSU).bind fun u0 =>
      (c2SuOrthoBasis? ops frobSU M.a₀ ζ hMat).bind fun es =>
        let B := ffHermBilin ops frobSU hMat; let denoms := List.replicate M.a₀ ops.one
        let suFixed := (List.finRange Q).filter fun c => c != ops.zero && frobSU c == c
        let diagU0 (j : ℕ) (v : Fin M.a₀ → Fin Q) :=
          let cs := orthoCoords ops B denoms es v
          orthoRecon ops es (ops.mul (ops.pow u0 j) (cs.headD ops.zero) :: cs.tail)
        (suFixed.mapM fun c => if c == ops.one then some ops.one else ffNormRep? Q ops frobSU c).bind fun lams =>
          let aActs := lams.flatMap fun lam =>
            (List.range (q_u + 1)).map fun j => fun v => vScale ops lam (diagU0 j v)
          (combine aActs (fun r => basisFrobPow ops B denoms es ops.one (M.p ^ r))).map
            fun cs => (cs, ops.one, none)
  | .orth => M.polar.omegaQ.bind fun qMatRaw =>
    let qMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (qMatRaw i j)
    (ffNonSq? Q ops).bind fun δ₀ =>
      (c2OrthOddBasis? ops M.a₀ ζ δ₀ qMat).bind fun (es, d) =>
        let B := ffPolarBilin ops qMat; let Qfn := evalQuadMat ops M.a₀ qMat
        let two := ops.add ops.one ops.one
        let denoms := (List.range M.a₀).map fun i => if i + 1 == M.a₀ then ops.mul two d else two
        let aFrob (r : ℕ) := basisFrobPow ops B denoms es (ops.pow d ((M.p ^ r - 1) / 2)) (M.p ^ r)
        let refl (v x : Fin M.a₀ → Fin Q) := vSub ops x (vScale ops (ffDiv ops (B v x) (Qfn v)) v)
        let e0 := es.headD (vZero ops M.a₀)
        let scaleEven? (lam : Fin Q) : Option ((Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q)) :=
          if lam == ops.one then some id
          else (ffSumSqRep? Q ops ops.one ops.one lam).bind fun (a1, b1) =>
            (ffSumSqRep? Q ops ops.one d lam).map fun (a2, b2) => fun v =>
              let cs := orthoCoords ops B denoms es v
              orthoRecon ops es <| (List.range (M.a₀ / 2)).flatMap fun i =>
                let isL := i + 1 == M.a₀ / 2; let d' := if isL then d else ops.one
                let (α, β) := if isL then (a2, b2) else (a1, b1)
                let x := cs.getD (2 * i) ops.zero; let y := cs.getD (2 * i + 1) ops.zero
                [ffSub ops (ops.mul α x) (ops.mul (ops.mul d' β) y), ops.add (ops.mul β x) (ops.mul α y)]
        ((allVecsListQ (List.finRange Q) M.a₀).find? fun x => Qfn x == δ₀).bind fun w =>
          let gSO_A (x : Fin M.a₀ → Fin Q) := refl e0 (refl w x)
          (c2TensorPerm? eT M ops gSO_A (idMatQ ops M.b)).bind fun gSO =>
            if M.a₀ % 2 == 1 then
              let sqReps := nzQ.foldl (fun acc x =>
                if x == ops.one || ffNeg ops x ∈ acc then acc else acc ++ [x]) [ops.one]
              let aActs := sqReps.flatMap fun lam =>
                [vScale ops lam, vScale ops (ffNeg ops lam),
                 fun v => gSO_A (vScale ops lam v), fun v => gSO_A (vScale ops (ffNeg ops lam) v)]
              (combine aActs aFrob).map fun cs => (cs, d, some gSO)
            else
              (nzQ.mapM scaleEven?).bind fun mActs =>
                let aActs := mActs.flatMap fun m =>
                  [m, fun v => refl e0 (m v), fun v => gSO_A (m v), fun v => gSO_A (refl e0 (m v))]
                (combine aActs aFrob).map fun cs => (cs, d, some gSO)

def c2FormBucketPairs {n a₀ Q : ℕ} (ops : FFOps Q) (src0 : Fin n)
    (ofA0 : (Fin a₀ → Fin Q) → Fin n) (sing : List (Fin a₀ → Fin Q))
    (bil : (Fin a₀ → Fin Q) → (Fin a₀ → Fin Q) → Fin Q) :
    List (List (Fin 3 → Fin n) × List (Fin 3 → Fin n)) :=
  let buckets := sing.foldl (fun (arr : Array (List (Fin 3 → Fin n))) u =>
    sing.foldl (fun arr2 v =>
      let val := bil u v
      if val == ops.zero then arr2
      else arr2.set! val.1 ((arr2.getD val.1 []) ++ [ ![src0, ofA0 u, ofA0 v] ])) arr)
    (Array.replicate Q [])
  let nzs := (List.finRange Q).filter fun c => c != ops.zero
  nzs.flatMap fun c₁ =>
    (nzs.filter fun c₂ => c₂ != c₁).map fun c₂ =>
      (buckets.getD c₁.1 [], buckets.getD c₂.1 [])

def c2OuterSepPairs {n : ℕ} (eT : Perm (Fin n)) (M : F3ClBGe2Model n)
    (ops : FFOps (M.p ^ M.dQ)) (subElems : List (Fin (M.p ^ M.dQ)))
    (ζ : Fin (M.p ^ M.dQ)) :
    List (List (Fin 3 → Fin n) × List (Fin 3 → Fin n)) :=
  let Q := M.p ^ M.dQ; let eZ := zvecEquivFin M.p M.dQ M.hp
  let src0 : Fin n := ⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩
  let ofA (w : Fin M.b → Fin Q) (u : Fin M.a₀ → Fin Q) : Fin n :=
    c2FromTensorQ M eT fun i m => ops.mul (w m) (u i)
  let nzA := (allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
    (List.finRange M.a₀).any fun i => u i != ops.zero
  let sliceTup (w : Fin M.b → Fin Q) : List (Fin 3 → Fin n) :=
    nzA.map fun u => let x := ofA w u; ![src0, x, x]
  let normVecsB := allNormVecsListQ ops subElems M.b
  let slicePairs := normVecsB.flatMap fun w₁ =>
    normVecsB.filterMap fun w₂ =>
      if w₁ == w₂ then none else some (sliceTup w₁, sliceTup w₂)
  let frobPairs := normVecsB.flatMap fun w =>
    let scaleTup (c : Fin Q) : List (Fin 3 → Fin n) :=
      nzA.map fun u => ![src0, ofA w u, ofA w (vScale ops c u)]
    (List.range M.dQ).flatMap fun r₁ =>
      (List.range M.dQ).filterMap fun r₂ =>
        if r₁ == r₂ then none
        else some (scaleTup (ops.pow ζ (M.p ^ r₁)), scaleTup (ops.pow ζ (M.p ^ r₂)))
  let extraPairs := match M.polar.xType with
    | .sl => []
    | .sp => match M.polar.spB with
      | none => []
      | some bMatRaw => normVecsB.flatMap fun w =>
          c2FormBucketPairs ops src0 (ofA w) nzA (ffMatBilin ops fun i j => eZ (bMatRaw i j))
    | .su => match M.polar.suH with
      | none => []
      | some hMatRaw =>
        let hMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (hMatRaw i j)
        let frobSU : Fin Q → Fin Q := fun x => ops.pow x (M.p ^ (M.dQ / 2))
        let B := ffHermBilin ops frobSU hMat
        let singU := nzA.filter fun u => B u u == ops.zero
        normVecsB.flatMap fun w => c2FormBucketPairs ops src0 (ofA w) singU B
    | .orth => match M.polar.omegaQ with
      | none => []
      | some qMatRaw =>
        let qMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (qMatRaw i j)
        let singO := nzA.filter fun u => evalQuadMat ops M.a₀ qMat u == ops.zero
        normVecsB.flatMap fun w => c2FormBucketPairs ops src0 (ofA w) singO (ffPolarBilin ops qMat)
  slicePairs ++ frobPairs ++ extraPairs

def c2ProjLinesPV {n : ℕ} (eT : Perm (Fin n)) (M : F3ClBGe2Model n)
    (ops : FFOps (M.p ^ M.dQ)) (ζ : Fin (M.p ^ M.dQ)) : List (List (Fin n)) :=
  let Q := M.p ^ M.dQ; let w0 := stdBasisVecQ ops M.b ⟨0, by have := M.hb; omega⟩
  let ofA (u : Fin M.a₀ → Fin Q) : Fin n := c2FromTensorQ M eT fun i m => ops.mul (w0 m) (u i)
  (allNormVecsListQ ops (List.finRange Q) M.a₀).map fun v =>
    (List.range (Q - 1)).map fun k => ofA (vScale ops (ops.pow ζ k) v)

def c2SingLinesPV {n : ℕ} (eT : Perm (Fin n)) (M : F3ClBGe2Model n)
    (ops : FFOps (M.p ^ M.dQ)) (qMat : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ))
    (ζ : Fin (M.p ^ M.dQ)) : List (List (Fin n)) :=
  let Q := M.p ^ M.dQ; let w0 := stdBasisVecQ ops M.b ⟨0, by have := M.hb; omega⟩
  let ofA (u : Fin M.a₀ → Fin Q) : Fin n := c2FromTensorQ M eT fun i m => ops.mul (w0 m) (u i)
  ((allNormVecsListQ ops (List.finRange Q) M.a₀).filter fun v =>
    evalQuadMat ops M.a₀ qMat v == ops.zero).map fun v =>
      (List.range (Q - 1)).map fun k => ofA (vScale ops (ops.pow ζ k) v)

def c2DeltaProjVdmSLP {n : ℕ} (u0 : ℕ) (sLines : List (List (Fin n))) : SLP n :=
  let pSLPs := sLines.map fun L => (lineProdExpr u0 L).toSLP
  vdmSubsetSLP pSLPs ((List.finRange n).take sLines.length)

abbrev C2Orth2fDicksonProg :=
  (f : ℤ[X]) → (a : List (ℚ × ℚ)) → (M : F3ClBGe2Model f.natDegree) →
    List (Perm (Fin f.natDegree)) → Perm (Fin f.natDegree) → GProg (Option (List (SLP f.natDegree)))

def f3ClBGe2OuterCoreP (dicksonP? : Option C2Orth2fDicksonProg) : BranchProg := fun f a => do
  match ← f3ClBGe2RecogP f a with
  | none => pure none
  | some M =>
    let n := f.natDegree
    if _hlen : M.transGens.length ≤ M.e ∧ M.e ≤ n then
      let Q := M.p ^ M.dQ; let ops := c2FFOpsOfFieldData M.hp M.fqData
      let subElems := c2SubElemsQ M.p M.dQ M.f₀ ops
      let src0 : Fin n := ⟨0, by dsimp [n]; rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩
      match c2TensorPermTable? M, ffPrimGen? Q ops with
      | some eT, some ζ =>
        let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData ops subElems
        if M.p == 2 && M.polar.xType == .orth then
          match dicksonP? with
          | none => pure none
          | some _dicksonP => pure none
        else
          match c2CosetsA0? eT M ops pglB ζ with
          | some (cosetsA0, dOrth, gSO?) =>
            if _hcos : cosetsA0.length ≤ n ∧ 0 < cosetsA0.length then
              match c2S0Gens? eT M ops ζ dOrth with
              | some s0Gens =>
                if _hs0 : s0Gens.length ≤ n * n then
                  let allPairs := c2OuterSepPairs eT M ops subElems ζ
                  if _hprs : allPairs.length ≤ n * n ∧ maxPairLen allPairs ≤ n then
                    match ← multilinearSepFamilyP f a 3 (n ^ 3 + n ^ 2) allPairs with
                    | none => pure none
                    | some ws =>
                      let E_mult := allPairs.map fun p => comboMultilinearSLP n 3 ws p.1
                      let extraOpt : GProg (Option (List (SLP n))) := match M.polar.xType, gSO? with
                        | .orth, some gSO =>
                          let eZ := zvecEquivFin M.p M.dQ M.hp
                          match M.polar.omegaQ with
                          | none => pure none
                          | some qMatRaw =>
                            let qMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (qMatRaw i j)
                            if M.a₀ % 2 == 0 then
                              let w0 := stdBasisVecQ ops M.b ⟨0, by have := M.hb; omega⟩
                              let s1Pts := ((allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
                                evalQuadMat ops M.a₀ qMat u == ops.one).map fun u =>
                                  c2FromTensorQ M eT fun i m => ops.mul (w0 m) (u i)
                              if _hs1 : s1Pts.length ≤ n then
                                pure (some [vdmSubsetSLP (s1Pts.map varSLP) ((List.finRange n).take s1Pts.length)])
                              else pure none
                            else
                              let sLines := c2SingLinesPV eT M ops qMat ζ
                              if _hsl : sLines.length ≤ n then
                                firstSomeM (fun u0 => do
                                  let dS := c2DeltaProjVdmSLP u0 sLines
                                  let ok ← cosetsA0.foldlM (fun acc c =>
                                    if !acc then pure false else
                                      sepTestSLPsP f a (n * cosetsA0.length) [c, c * gSO] [dS]) true
                                  pure (if ok then some [dS] else none))
                                  (List.range (cosetsA0.length * sLines.length * sLines.length * Q + 1))
                              else pure none
                        | _, _ => pure (some [])
                      match ← extraOpt with
                      | none => pure none
                      | some E_spin =>
                        let linesPV := c2ProjLinesPV eT M ops ζ
                        if _hl : linesPV.length ≤ n then
                          match ← findFThetaU_P f a Q linesPV cosetsA0 (E_mult ++ E_spin)
                              (cosetsA0.length * linesPV.length * n + 1) with
                          | none => pure none
                          | some E0 => solveAffineOuterK0P f a src0 M.transGens s0Gens cosetsA0 E0
                        else pure none
                  else pure none
                else pure none
              | none => pure none
            else pure none
          | none => pure none
      | _, _ => pure none
    else pure none

def f3ClBGe2QRHFreeP : BranchProg := f3ClBGe2OuterCoreP none
def f3ClBGe2P : ℕ → BranchProg := fun _ => f3ClBGe2QRHFreeP

#assert_computable c2TensorCoordEquiv c2PackTensor c2FFOpsOfFieldData ffMatBilin stdBasisVecQ
  idMatQ allVecsListQ allNormVecsListQ c2TensorPermTable? c2ToTensorQ c2FromTensorQ
  c2ApplyTensorAB c2TensorPerm? c2SubElemsQ c2BuildPGLB c2CandVecsA c2SpSympBasis?
  c2SpFrobPow c2SpSimil c2SuOrthoBasis? c2OrthOddBasis? c2PerpBasisQ c2S0Gens? c2CosetsA0?
  c2FormBucketPairs c2OuterSepPairs c2ProjLinesPV c2SingLinesPV c2DeltaProjVdmSLP
  f3ClBGe2OuterCoreP f3ClBGe2QRHFreeP f3ClBGe2P

/-- `F3.cl b ≥ 2` subfamily excluding `p = 2` orthogonal (`Ω_{a₀}(2^dQ)`). -/
def IsF3ClBGe2NoEvenOrthGal (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  f.Monic ∧ Irreducible f ∧ IsPrimitiveGal f ∧
  IsAffineType (GalLab f ℓ) ∧ f.natDegree ^ 8 < Nat.card (GalLab f ℓ) ∧
  ∃ (p e : ℕ) (_ : Fact p.Prime) (f₀ k a₀ b : ℕ),
    1 ≤ f₀ ∧ 1 ≤ k ∧ 2 ≤ b ∧ b ≤ k * a₀ ∧ f.natDegree = p ^ e ∧ e = (k * f₀) * a₀ * b ∧
    ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module (GaloisField p f₀) A)
      (_ : Module (GaloisField p (k * f₀)) A)
      (_ : Algebra (GaloisField p f₀) (GaloisField p (k * f₀)))
      (_ : IsScalarTower (GaloisField p f₀) (GaloisField p (k * f₀)) A)
      (_ : AddCommGroup B) (_ : Module (GaloisField p f₀) B)
      (φ : Fin f.natDegree ≃ (Fin e → ZMod p))
      (ι : (Fin e → ZMod p) ≃+ TensorProduct (GaloisField p f₀) A B),
      Module.finrank (GaloisField p (k * f₀)) A = a₀ ∧
      Module.finrank (GaloisField p f₀) B = b ∧
      let G' := (GalLab f ℓ).map (permCongrHom φ).toMonoidHom
      let G₀ := MulAction.stabilizer G' (0 : Fin e → ZMod p)
      let G'' := (G₀.map G'.subtype).map (permCongrHom ι.toEquiv).toMonoidHom
      (∀ v : Fin e → ZMod p, Equiv.addLeft v ∈ G') ∧
      G'' ≤ GammaL (GaloisField p f₀) (TensorProduct (GaloisField p f₀) A B) ∧
      (∀ g ∈ G'', ∃ (σ : GaloisField p (k * f₀) ≃+* GaloisField p (k * f₀))
          (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
          (gA : Perm A) (gB : Perm B),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p (k * f₀)) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p (k * f₀)) c)) ∧
        (∀ x y, gA (x + y) = gA x + gA y) ∧ (∀ (c : GaloisField p (k * f₀)) x, gA (c • x) = σ c • gA x) ∧
        (∀ x y, gB (x + y) = gB x + gB y) ∧ (∀ (c : GaloisField p f₀) x, gB (c • x) = σB c • gB x) ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) ∧
      ∃ (Y_B : Subgroup (Perm B)),
        Y_B ≤ GammaL (GaloisField p f₀) B ∧
        (∀ W : Submodule (GaloisField p f₀) B, (∀ y ∈ Y_B, y '' (W : Set B) = (W : Set B)) → W = ⊥ ∨ W = ⊤) ∧
        (∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gB ∈ Y_B ∧
          ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) ∧
      ∃ (X : Subgroup (Perm A)) (eA : A ≃ₗ[GaloisField p (k * f₀)] (Fin a₀ → GaloisField p (k * f₀))),
        IsClassicalMatrixGroup p (k * f₀) a₀ (X.map (permCongrHom eA.toEquiv).toMonoidHom) ∧
        (p ≠ 2 ∨ ¬ ∃ Q : QuadraticForm (GaloisField p (k * f₀)) (Fin a₀ → GaloisField p (k * f₀)),
          (QuadraticMap.polarBilin Q).Nondegenerate ∧
          X.map (permCongrHom eA.toEquiv).toMonoidHom =
            OmegaV (GaloisField p (k * f₀)) (Fin a₀ → GaloisField p (k * f₀)) Q) ∧
        ∃ Xtilde : Subgroup (Perm (TensorProduct (GaloisField p f₀) A B)),
          Xtilde ≤ G'' ∧ (Xtilde.subgroupOf G'').Normal ∧
          ∃ ψ : X →* Xtilde, Function.Bijective ψ ∧
            ∀ (x : X) (u : A) (w : B), (ψ x : Perm _) (u ⊗ₜ[GaloisField p f₀] w) =
              ((x : Perm A) u) ⊗ₜ[GaloisField p f₀] w

theorem isF3ClBGe2Gal_of_noEvenOrth {f : ℤ[X]} {ℓ : Labelling f}
    (h : IsF3ClBGe2NoEvenOrthGal f ℓ) : IsF3ClBGe2Gal f ℓ := by
  rcases h with ⟨h1, h2, h3, h4, h5, p, e, hp, f₀, k, a₀, b, hf0, hk1, hb, hbka, hn, he,
    A, B, i1, i2, i3, i4, i5, i6, i7, φ, ι, hA, hB, hV, hG, hSp, Y_B, hYB, hIr, hGY,
    X, eA, hXcl, -, Xtilde, hXt1, hXt2, ψ, hψb, hψt⟩
  exact ⟨h1, h2, h3, h4, h5, p, e, hp, f₀, k, a₀, b, hf0, hk1, hb, hbka, hn, he,
    A, B, i1, i2, i3, i4, i5, i6, i7, φ, ι, hA, hB, hV, hG, hSp, Y_B, hYB, hIr, hGY,
    X, eA, hXcl, Xtilde, hXt1, hXt2, ψ, hψb, hψt⟩

end ComputableOuter

end GaloisGroups.E2E.Primitive.PhaseC_HA

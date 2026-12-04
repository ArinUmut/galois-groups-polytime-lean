import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Geometry.CompP2

/-!
# Family `G5` Computable Definitions (`GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs`)

Computable recognition, symplectic polar space reconstruction (via `Geometry.CompP2`),
finite-field / alternating-form certification (`verifySympSpaceB`), and the QRH-free
branch program `f2Q_G5BranchP` for `Sp_{2m}(2^f) ≤ G ≤ ΓSp_{2m}(2^f)` on `O^±`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core

/-! ## 1. Orbital graphs, domain classes, orthogonality, and double-perp lines -/

/-- Build a `GraphData` on `Fin E₀.length` linking edges `e₁, e₂ ∈ E₀` along `O₄` parallelograms. -/
def edgeParaGraph {n : ℕ} (E₀ : List (Fin n × Fin n)) (O₄ : List (Fin 4 ↪ Fin n)) : GraphData where
  N := E₀.length
  adj := fun i j =>
    let e₁ := E₀.get i
    let e₂ := E₀.get j
    i != j && O₄.any fun ω =>
      (ω 0 == e₁.1 && ω 1 == e₁.2 && ω 2 == e₂.1 && ω 3 == e₂.2) ||
      (ω 0 == e₂.1 && ω 1 == e₂.2 && ω 2 == e₁.1 && ω 3 == e₁.2)

/-- Build a symmetrized loopless `GraphData` on `Fin M` from a `2`-tuple orbit `O₂`. -/
def pairOrbGraph (M : ℕ) (O₂ : List (Fin 2 ↪ Fin M)) : GraphData where
  N := M
  adj := fun u v =>
    (u != v) && O₂.any fun ω => (ω 0 == u && ω 1 == v) || (ω 0 == v && ω 1 == u)

/-- Check that `E₀` is nonempty, duplicate-free, loopless, and self-paired. -/
def isSelfPairedOrb2 {n : ℕ} (E₀ : List (Fin n × Fin n)) : Bool :=
  !E₀.isEmpty && E₀.Nodup &&
    E₀.all fun p => p.1 != p.2 && decide ((p.2, p.1) ∈ E₀)

/-- Check whether `O₄ : List (Fin 4 ↪ Fin n)` is a `b = 0` `S₃`-parallelogram orbit over `E₀`:
all 6 pairs of each `4`-tuple lie in `E₀`, the `3`-projection of the head has all 6 `S₃`-orders
in `O₄`, and the 4th coordinate is uniquely determined by `{ω 0, ω 1, ω 2}`. -/
def isBaryParaOrb4 {n : ℕ} (E₀ : List (Fin n × Fin n)) (O₄ : List (Fin 4 ↪ Fin n)) : Bool :=
  match O₄ with
  | [] => false
  | ω₀ :: _ =>
    let x₀ := ω₀ 0; let y₀ := ω₀ 1; let z₀ := ω₀ 2; let w₀ := ω₀ 3
    let pairsOK := O₄.all fun ω =>
      decide ((ω 0, ω 1) ∈ E₀) && decide ((ω 0, ω 2) ∈ E₀) && decide ((ω 1, ω 2) ∈ E₀) &&
      decide ((ω 0, ω 3) ∈ E₀) && decide ((ω 1, ω 3) ∈ E₀) && decide ((ω 2, ω 3) ∈ E₀)
    let s3OK := [(x₀, y₀, z₀), (x₀, z₀, y₀), (y₀, x₀, z₀),
      (y₀, z₀, x₀), (z₀, x₀, y₀), (z₀, y₀, x₀)].all fun t =>
        O₄.any fun ω => ω 0 == t.1 && ω 1 == t.2.1 && ω 2 == t.2.2
    let uniqBary := O₄.all fun ω =>
      let sameSet := [x₀, y₀, z₀].all (fun a => a == ω 0 || a == ω 1 || a == ω 2) &&
        [ω 0, ω 1, ω 2].all (fun a => a == x₀ || a == y₀ || a == z₀)
      !sameSet || (ω 3 == w₀)
    pairsOK && s3OK && uniqBary

/-- Group edge components `comps` into distinct sorted domain classes `B_dom` with all edges
of each domain class collected in `rep`, returning `none` if any component is not a partial map. -/
def buildDomClasses {n : ℕ} (E₀ : List (Fin n × Fin n)) (comps : List (List (Fin E₀.length))) :
    Option (Σ M : ℕ, (Fin M → List (Fin n)) × (Fin M → List (Fin n × Fin n))) :=
  let rawComps := comps.map fun blk => blk.map fun idx => E₀.get idx
  let funcOK := rawComps.all fun C => !C.isEmpty && (C.map Prod.fst).Nodup
  if !funcOK then none
  else
    let withDom := rawComps.map fun C => (canonFinList (C.map Prod.fst), C)
    let uniqueDoms := (withDom.map Prod.fst).eraseDups
    let grouped := uniqueDoms.map fun d =>
      (d, (withDom.filter (fun p => p.1 == d)).flatMap Prod.snd)
    let M := grouped.length
    let B : Fin M → List (Fin n) := fun i => (grouped.get i).1
    let rep : Fin M → List (Fin n × Fin n) := fun i => (grouped.get i).2
    some ⟨M, B, rep⟩

/-- Orthogonality relation `perpRel u v` on `Fin M` (`B(u, v) = 0`). -/
def buildPerpRel {n M : ℕ} (B : Fin M → List (Fin n)) (rep : Fin M → List (Fin n × Fin n)) :
    Fin M → Fin M → Bool := fun u v =>
  (rep u).all fun p => !(decide (p.2 ∈ B v)) || decide (p.1 ∈ B v)

/-- Double-perp projective line relation `lineRel_Sp x y z` on `Fin M`. -/
def buildLineRel {M : ℕ} (perp : Fin M → Fin M → Bool) : Fin M → Fin M → Fin M → Bool :=
  fun x y z =>
    (z == x) || (z == y) ||
      (List.finRange M).all fun w => !(perp x w && perp y w) || perp z w

/-! ## 2. Computable finite-field & symplectic polar-space reconstruction and verifier -/

/-- Fuel-bounded greedy loop for `findSympPairs?`. -/
def findSympPairsLoop {M : ℕ} (perp : Fin M → Fin M → Bool) :
    ℕ → List (Fin M × Fin M) → Option (List (Fin M × Fin M))
  | 0, acc => some acc.reverse
  | fuel + 1, acc =>
    let orthAll (w : Fin M) : Bool := acc.all fun pq => perp pq.1 w && perp pq.2 w
    match (List.finRange M).find? orthAll with
    | none =>
      if acc.isEmpty then none else some acc.reverse
    | some pi =>
      match (List.finRange M).find? (fun qi => orthAll qi && !perp pi qi) with
      | none => none
      | some qi => findSympPairsLoop perp fuel ((pi, qi) :: acc)

/-- Greedily find a maximal sequence of mutually orthogonal hyperbolic pairs `(p_i, q_i)`
for `perp : Fin M → Fin M → Bool`. -/
def findSympPairs? {M : ℕ} (perp : Fin M → Fin M → Bool) : Option (List (Fin M × Fin M)) :=
  findSympPairsLoop perp M []

/-- Scalar-multiple check in `(Fin q, addT, mulT, zeroQ)` up to nonzero scaling. -/
def collinFin {q d : ℕ} (addT mulT : Fin q → Fin q → Fin q) (zeroQ : Fin q)
    (u v : Fin d → Fin q) : Bool :=
  let _ := addT
  match (List.finRange d).find? fun i => u i != zeroQ with
  | none => false
  | some i0 =>
    (v i0 != zeroQ) && (List.finRange d).all fun i => mulT (v i0) (u i) == mulT (u i0) (v i)

/-- Standard alternating bilinear form over `(Fin q, addT, mulT, zeroQ)`. -/
def stdSympFin {q : ℕ} (addT mulT : Fin q → Fin q → Fin q) (zeroQ : Fin q) (m : ℕ)
    (u v : Fin (2 * m) → Fin q) : Fin q :=
  (List.finRange m).foldl (fun acc i =>
    let i0 : Fin (2 * m) := ⟨2 * i.1, by omega⟩
    let i1 : Fin (2 * m) := ⟨2 * i.1 + 1, by omega⟩
    addT acc (addT (mulT (u i0) (v i1)) (mulT (u i1) (v i0)))) zeroQ

/-- Vector addition over `(Fin q, addT)`. -/
def addVecFin {q d : ℕ} (addT : Fin q → Fin q → Fin q) (u v : Fin d → Fin q) : Fin d → Fin q :=
  fun i => addT (u i) (v i)

/-- Vector scalar multiplication over `(Fin q, mulT)`. -/
def smulVecFin {q d : ℕ} (mulT : Fin q → Fin q → Fin q) (c : Fin q) (v : Fin d → Fin q) :
    Fin d → Fin q :=
  fun i => mulT c (v i)

/-- Check if `w` lies on the projective line through `u` and `v` over `(Fin q, addT, mulT, zeroQ)`. -/
def onLineFin {q d : ℕ} (addT mulT : Fin q → Fin q → Fin q) (zeroQ : Fin q)
    (u v w : Fin d → Fin q) : Bool :=
  collinFin addT mulT zeroQ w u || collinFin addT mulT zeroQ w v ||
    (List.finRange q).any fun t =>
      collinFin addT mulT zeroQ w (addVecFin addT u (smulVecFin mulT t v))

/-- Check all characteristic-2 finite-field axioms (`q = 2^f ≥ 4`) for `(Fin q, addT, mulT)`. -/
def verifyFieldTableB (q : ℕ) (addT mulT : Fin q → Fin q → Fin q) (zeroQ oneQ : Fin q) : Bool :=
  decide (4 ≤ q) &&
  decide (2 ^ Nat.log 2 q = q) &&
  decide (2 ≤ Nat.log 2 q) &&
  (zeroQ != oneQ) &&
  (List.finRange q).all (fun a =>
    addT a zeroQ == a && addT zeroQ a == a && addT a a == zeroQ &&
    mulT a oneQ == a && mulT oneQ a == a && mulT a zeroQ == zeroQ && mulT zeroQ a == zeroQ &&
    (a == zeroQ || (List.finRange q).any fun b => mulT a b == oneQ && mulT b a == oneQ)) &&
  (List.finRange q).all (fun a => (List.finRange q).all fun b =>
    addT a b == addT b a && mulT a b == mulT b a) &&
  (List.finRange q).all (fun a => (List.finRange q).all fun b => (List.finRange q).all fun c =>
    addT (addT a b) c == addT a (addT b c) &&
    mulT (mulT a b) c == mulT a (mulT b c) &&
    mulT a (addT b c) == addT (mulT a b) (mulT a c))

/-- Reconstructed finite-field and projective symplectic space data on `Fin M`. -/
structure SympSpaceData (M : ℕ) where
  q : ℕ
  m : ℕ
  addT : Fin q → Fin q → Fin q
  mulT : Fin q → Fin q → Fin q
  zeroQ : Fin q
  oneQ : Fin q
  cvec : Fin M → Fin (2 * m) → Fin q
  p0 : Fin M
  q0 : Fin M
  u1 : Fin M

/-- Build the `Geometry.FrameC` associated to a list of `m ≥ 5` symplectic pairs. -/
def sympFrameOfPairs {M : ℕ} [NeZero M] (line : Fin M → Fin M → Fin M → Bool)
    (pairs : List (Fin M × Fin M)) (hm : 5 ≤ pairs.length) :
    Geometry.FrameC M (2 * pairs.length - 3) :=
  let eF : Fin (2 * pairs.length - 3 + 3) → Fin M := fun j =>
    let pq := pairs.get ⟨j.1 / 2, by omega⟩
    if j.1 % 2 = 0 then pq.1 else pq.2
  ⟨eF, Geometry.frameU line eF, Geometry.yfC line eF⟩

/-- Build `SympSpaceData M` from a symplectic frame `F = sympFrameOfPairs line pairs hm`. -/
def buildSympFromPairs {M : ℕ} [NeZero M] (perp : Fin M → Fin M → Bool)
    (line : Fin M → Fin M → Fin M → Bool) (pairs : List (Fin M × Fin M))
    (hm : 5 ≤ pairs.length) : Option (SympSpaceData M) :=
  let m := pairs.length
  let k := 2 * m - 3
  let F := sympFrameOfPairs line pairs hm
  let baseL := Geometry.baseList line F
  let q := baseL.length
  if hq : q < 4 then none
  else
    let idxOfBase (z : Fin M) : Fin q :=
      match baseL.findIdx? (fun w => w == z) with
      | some idx => if h : idx < q then ⟨idx, h⟩ else ⟨0, by omega⟩
      | none => ⟨0, by omega⟩
    let ptOfBase (c : Fin q) : Fin M := baseL.get c
    let zeroQ : Fin q := idxOfBase (Geometry.zeroP F)
    let oneQ : Fin q := idxOfBase (Geometry.oneP F)
    let addT (a b : Fin q) : Fin q :=
      idxOfBase (Geometry.addP line F (ptOfBase a) (ptOfBase b))
    let mulT (a b : Fin q) : Fin q :=
      idxOfBase (Geometry.mulP line F (ptOfBase a) (ptOfBase b))
    let invQ (c : Fin q) : Fin q :=
      ((List.finRange q).find? fun d => mulT c d == oneQ).getD oneQ
    let invC (i : Fin m) : Fin q :=
      if i.1 = 0 then oneQ
      else
        let vEven : Fin (k + 3) → Fin M := fun j =>
          if j.1 = 0 ∨ j.1 = 2 * i.1 then Geometry.oneP F else Geometry.zeroP F
        let ptEven := Geometry.labelOf line F vEven
        match (List.finRange q).find? fun c =>
          c != zeroQ &&
          let vOdd : Fin (k + 3) → Fin M := fun j =>
            if j.1 = 1 then Geometry.oneP F
            else if j.1 = 2 * i.1 + 1 then ptOfBase c
            else Geometry.zeroP F
          perp ptEven (Geometry.labelOf line F vOdd) with
        | some c => invQ c
        | none => oneQ
    let cvec (x : Fin M) (j : Fin (2 * m)) : Fin q :=
      let j' : Fin (k + 3) := ⟨j.1, by omega⟩
      let raw := idxOfBase (Geometry.cvec line F x j')
      if j.1 % 2 = 0 then raw
      else mulT (invC ⟨j.1 / 2, by omega⟩) raw
    some ⟨q, m, addT, mulT, zeroQ, oneQ, cvec,
      F.e ⟨0, by omega⟩, F.e ⟨1, by omega⟩, Geometry.oneP F⟩

/-- Reconstruct finite-field tables and calibrated symplectic coordinates `cvec` on `(Fin M, perp, line)`
using a greedy symplectic frame fed into `Geometry.CompP2` plus Gram diagonal rescaling. -/
def buildSympSpaceData? {M : ℕ} (perp : Fin M → Fin M → Bool)
    (line : Fin M → Fin M → Fin M → Bool) : Option (SympSpaceData M) :=
  if hM0 : M = 0 then none
  else
    haveI : NeZero M := ⟨hM0⟩
    match findSympPairs? perp with
    | none => none
    | some pairs =>
      if hm : 5 ≤ pairs.length then buildSympFromPairs perp line pairs hm
      else none

/-- Verify that `(S : SympSpaceData M)` is a genuine symplectic polar space `(PG(2m-1, q), B)`
matching `perp` and `line`, with `5 ≤ m`, `q = 2^f ≥ 4`, and `M ≤ n`. -/
def verifySympSpaceB (n M : ℕ) (perp : Fin M → Fin M → Bool)
    (line : Fin M → Fin M → Fin M → Bool) (S : SympSpaceData M) : Bool :=
  decide (5 ≤ S.m) &&
  decide (M ≤ n) &&
  decide (M = (S.q ^ (2 * S.m) - 1) / (S.q - 1)) &&
  verifyFieldTableB S.q S.addT S.mulT S.zeroQ S.oneQ &&
  collinFin S.addT S.mulT S.zeroQ (S.cvec S.p0) (fun k => if k.1 = 0 then S.oneQ else S.zeroQ) &&
  collinFin S.addT S.mulT S.zeroQ (S.cvec S.q0) (fun k => if k.1 = 1 then S.oneQ else S.zeroQ) &&
  (List.finRange M).all (fun x => (List.finRange (2 * S.m)).any fun i => S.cvec x i != S.zeroQ) &&
  (List.finRange M).all (fun x => (List.finRange M).all fun y =>
    (x == y) == collinFin S.addT S.mulT S.zeroQ (S.cvec x) (S.cvec y)) &&
  (List.finRange M).all (fun x => (List.finRange M).all fun y =>
    perp x y == (stdSympFin S.addT S.mulT S.zeroQ S.m (S.cvec x) (S.cvec y) == S.zeroQ)) &&
  (List.finRange M).all (fun x => (List.finRange M).all fun y => (List.finRange M).all fun z =>
    line x y z == onLineFin S.addT S.mulT S.zeroQ (S.cvec x) (S.cvec y) (S.cvec z))

/-! ## 3. Symplectic transvections, field automorphisms, incidence lifting, and `f2Q_G5BranchP` -/

/-- Find the point in `Fin M` whose `cvec` is collinear with `v`. -/
def findPointOfVec {M : ℕ} (S : SympSpaceData M) (v : Fin (2 * S.m) → Fin S.q) : Fin M :=
  ((List.finRange M).find? fun z => collinFin S.addT S.mulT S.zeroQ (S.cvec z) v).getD S.p0

/-- Projective symplectic transvection `t_{[y], c}` on `Fin M`: `[x] ↦ [x + (c * B(y, x)) • y]`. -/
def sympTransvOnM {M : ℕ} (S : SympSpaceData M) (y : Fin M) (c : Fin S.q) : Perm (Fin M) :=
  let v := S.cvec y
  let f : Fin M → Fin M := fun x =>
    let u := S.cvec x
    let coeff := S.mulT c (stdSympFin S.addT S.mulT S.zeroQ S.m v u)
    findPointOfVec S (addVecFin S.addT u (smulVecFin S.mulT coeff v))
  if ((List.finRange M).map f).Nodup then Geometry.permOfFun f else 1

/-- Power `a ^ k` in `(Fin q, mulT, oneQ)`. -/
def powFin {q : ℕ} (mulT : Fin q → Fin q → Fin q) (oneQ a : Fin q) : ℕ → Fin q
  | 0 => oneQ
  | k + 1 => mulT a (powFin mulT oneQ a k)

/-- Check if `σ : Fin q → Fin q` is a field automorphism of `(Fin q, addT, mulT, zeroQ, oneQ)`. -/
def isFieldAutTableB (q : ℕ) (addT mulT : Fin q → Fin q → Fin q) (zeroQ oneQ : Fin q)
    (σ : Fin q → Fin q) : Bool :=
  (σ zeroQ == zeroQ) && (σ oneQ == oneQ) &&
  ((List.finRange q).map σ).Nodup &&
  (List.finRange q).all fun a => (List.finRange q).all fun b =>
    (σ (addT a b) == addT (σ a) (σ b)) && (σ (mulT a b) == mulT (σ a) (σ b))

/-- Find a multiplicative generator `g₀` of `(Fin q)ˣ` and enumerate all field automorphisms
of `(Fin q, addT, mulT, zeroQ, oneQ)` by mapping `g₀^k ↦ img^k`. -/
def findFieldAuts {M : ℕ} (S : SympSpaceData M) : Fin S.q × List (Fin S.q → Fin S.q) :=
  let isPrim (c : Fin S.q) : Bool :=
    (c != S.zeroQ) && ((List.range (S.q - 1)).map (powFin S.mulT S.oneQ c)).Nodup
  let g0 := ((List.finRange S.q).find? isPrim).getD S.oneQ
  let maps := (List.finRange S.q).filterMap fun img =>
    let fn : Fin S.q → Fin S.q := fun a =>
      if a == S.zeroQ then S.zeroQ
      else match (List.range (S.q - 1)).find? fun k => powFin S.mulT S.oneQ g0 k == a with
        | some k => powFin S.mulT S.oneQ img k
        | none => S.zeroQ
    if isFieldAutTableB S.q S.addT S.mulT S.zeroQ S.oneQ fn then some fn else none
  (g0, maps)

/-- Projective Frobenius permutation `[v] ↦ [σ(v)]` on `Fin M`. -/
def frobOnM {M : ℕ} (S : SympSpaceData M) (σ : Fin S.q → Fin S.q) : Perm (Fin M) :=
  let f : Fin M → Fin M := fun x => findPointOfVec S (fun k => σ (S.cvec x k))
  if ((List.finRange M).map f).Nodup then Geometry.permOfFun f else 1

/-- Lift a permutation `g : Perm (Fin M)` back to `Perm (Fin n)` along `inc : Fin n → List (Fin M)`. -/
def liftPermViaInc? {n M : ℕ} (inc : Fin n → List (Fin M)) (g : Perm (Fin M)) :
    Option (Perm (Fin n)) :=
  let push (r : Fin n) : Option (Fin n) :=
    let target := canonFinList ((inc r).map g)
    (List.finRange n).find? fun r' => canonFinList (inc r') == target
  let imgs := (List.finRange n).map push
  if imgs.any Option.isNone then none
  else
    let f : Fin n → Fin n := fun r => (push r).getD r
    if ((List.finRange n).map f).Nodup then some (Geometry.permOfFun f) else none

/-- Process one verified `(M, B_dom, S)` symplectic polar space instance on `(h_pts, b_pts)`:
run Higman preprimitivity check via `tupleOrbFastP` + `graphComponentsP`, recover the outer
`C_f` subgroup from the collinear cross-ratio orbit in `tupleOrbFastP h_pts b_pts 4`, and lift
symplectic transvections and active Frobenius automorphisms back to `Fin f.natDegree`.

Uncharged local steps: `graphComponentsP` per orbital, `findFieldAuts`, building `sympTransvOnM`
and `frobOnM`, and `liftPermViaInc?` (`O(M^5 + n^2 · M)` list operations). -/
def tryG5SpaceP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (B_dom : Fin M → List (Fin f.natDegree))
    (S : SympSpaceData M) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let inc : Fin f.natDegree → List (Fin M) := fun r =>
    (List.finRange M).filter fun y => decide (r ∈ B_dom y)
  if !((List.finRange f.natDegree).map fun r => canonFinList (inc r)).Nodup then pure none
  else
    let res ← subsetFamilyResolventP f a M B_dom
    match res with
    | none => pure none
    | some (h_pts, b_pts) =>
      let facs ← Core.factorQP h_pts
      if facs.length != 1 then pure none
      else if hdeg : h_pts.natDegree = M then
        let castOrb {t : ℕ} (B : List (Fin t ↪ Fin h_pts.natDegree)) : List (Fin t ↪ Fin M) :=
          B.map fun ω =>
            ⟨fun i => ⟨(ω i).1, hdeg ▸ (ω i).2⟩, fun _i _j h =>
              ω.injective (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))⟩
        let orbs2_pts := ((← tupleOrbFastP h_pts b_pts 2).filter fun B => !B.isEmpty).map castOrb
        if orbs2_pts.isEmpty then pure none
        else
          let compsList : List (List (List (Fin M))) ← orbs2_pts.mapM fun O₂ =>
            graphComponentsP (pairOrbGraph M O₂)
          if !compsList.all (fun cs => cs.length == 1) then pure none
          else
            let orbs4_pts := (← tupleOrbFastP h_pts b_pts 4).map castOrb
            let (g0, auts) := findFieldAuts S
            let wOf (c : Fin S.q) : Fin M :=
              findPointOfVec S fun k =>
                if k.1 = 0 then S.oneQ else if k.1 = 1 then c else S.zeroQ
            let w1 := wOf S.oneQ
            let wg0 := wOf g0
            let h4_opt := orbs4_pts.find? fun O₄ =>
              O₄.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == w1 && ω 3 == wg0
            match h4_opt with
            | none => pure none
            | some O₄ =>
              let activeAuts := auts.filter fun σ =>
                let wσ := wOf (σ g0)
                O₄.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == w1 && ω 3 == wσ
              let transvM := (List.finRange M).flatMap fun y =>
                ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c =>
                  sympTransvOnM S y c
              let frobM := activeAuts.map fun σ => frobOnM S σ
              let gensM := transvM ++ frobM
              stepsP (gensM.length * (f.natDegree ^ 2 * M + 1) + M ^ 4 + 1)
              let lifted := gensM.map (liftPermViaInc? inc)
              if lifted.any Option.isNone then pure none
              else pure (some (lifted.filterMap id))
      else pure none

/-- Try a candidate `(O₂, O₄)` pair for `G5`: compute `edgeParaGraph` components, build domain
classes `B_dom`, build `perpRel` and `lineRel_Sp`, reconstruct `SympSpaceData`, verify via
`verifySympSpaceB`, and delegate to `tryG5SpaceP`.

Uncharged local steps: `buildDomClasses`, `buildPerpRel`, `buildLineRel`, `buildSympSpaceData?`,
and `verifySympSpaceB` (`O(n^5)` list operations). -/
def tryG5PairP (f : ℤ[X]) (a : List (ℚ × ℚ)) (O₂ : List (Fin 2 ↪ Fin f.natDegree))
    (O₄ : List (Fin 4 ↪ Fin f.natDegree)) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let E₀ := (O₂.map fun ω => (ω 0, ω 1)).eraseDups
  if !isSelfPairedOrb2 E₀ || !isBaryParaOrb4 E₀ O₄ then pure none
  else
    let comps ← graphComponentsP (edgeParaGraph E₀ O₄)
    match buildDomClasses E₀ comps with
    | none => pure none
    | some ⟨M, B_dom, rep⟩ =>
      if !(4 ≤ M && M ≤ f.natDegree) then pure none
      else
        let perp := buildPerpRel B_dom rep
        let line := buildLineRel perp
        stepsP (M ^ 4 * f.natDegree + 1)
        match buildSympSpaceData? perp line with
        | none => pure none
        | some S =>
          if !verifySympSpaceB f.natDegree M perp line S then pure none
          else tryG5SpaceP f a M B_dom S

/-- **QRH-free `G5` primitive symplectic-quadratic branch (`Theorem D.1`)**.

Uncharged local steps:
* `f.natDegree ^ 8` Landau bound;
* scanning `orbs2 × orbs4` via `firstSomeM` and running `tryG5PairP`. -/
def f2Q_G5BranchP : BranchProg := fun f a => do
  let o8 ← Core.landauLabP f a (f.natDegree ^ 8)
  match o8 with
  | some gens => pure (some gens)
  | none =>
    let orbs2 ← tupleOrbFastP f a 2
    let orbs4 ← tupleOrbFastP f a 4
    let pairs := (orbs2.filter fun O₂ => !O₂.isEmpty).flatMap fun O₂ =>
      (orbs4.filter fun O₄ => !O₄.isEmpty).map fun O₄ => (O₂, O₄)
    firstSomeM (fun p => tryG5PairP f a p.1 p.2) pairs

/-! ## 4. Elementary size and list helper lemmas -/

theorem buildSympSpaceData?_q_le {M : ℕ} {perp : Fin M → Fin M → Bool}
    {line : Fin M → Fin M → Fin M → Bool} {S : SympSpaceData M}
    (h : buildSympSpaceData? perp line = some S) : S.q ≤ M := by
  unfold buildSympSpaceData? at h
  by_cases hM0 : M = 0
  · simp only [hM0, ↓reduceDIte] at h; cases h
  · simp only [hM0, ↓reduceDIte] at h
    have : NeZero M := ⟨hM0⟩
    rcases hp : findSympPairs? perp with _ | pairs
    · rw [hp] at h; cases h
    · rw [hp] at h
      dsimp only at h
      by_cases hm : 5 ≤ pairs.length
      · simp only [hm, ↓reduceDIte] at h
        unfold buildSympFromPairs at h
        dsimp only at h
        by_cases hq : (Geometry.baseList line (sympFrameOfPairs line pairs hm)).length < 4
        · simp only [hq, ↓reduceDIte] at h; cases h
        · simp only [hq, ↓reduceDIte] at h
          obtain ⟨rfl⟩ := Option.some.inj h
          simpa [Geometry.baseList] using
            (List.length_filter_le (l := List.finRange M) _)
      · simp only [hm, ↓reduceDIte] at h; cases h

theorem canonFinList_toFinset {m : ℕ} (L : List (Fin m)) :
    (canonFinList L).toFinset = L.toFinset := by
  ext x; simp [canonFinList]

theorem canonFinList_eq_iff {m : ℕ} (L₁ L₂ : List (Fin m)) :
    canonFinList L₁ = canonFinList L₂ ↔ L₁.toFinset = L₂.toFinset := by
  constructor
  · intro h; rw [← canonFinList_toFinset L₁, ← canonFinList_toFinset L₂, h]
  · intro h
    simp only [canonFinList]
    congr 1; funext x
    have := congrArg (x ∈ ·) h
    simpa [List.mem_toFinset] using this

private theorem nodup_eraseDups_g5_aux {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ n : ℕ, ∀ l : List α, l.length ≤ n → l.eraseDups.Nodup
  | 0, [], _ => List.nodup_nil
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => List.nodup_nil
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun ha => ?_, nodup_eraseDups_g5_aux n _
      (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))⟩
    rw [List.mem_eraseDups, List.mem_filter] at ha
    simp at ha

theorem nodup_eraseDups_g5 {α : Type*} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup :=
  nodup_eraseDups_g5_aux l.length l le_rfl

/-! ## 5. Computability audit -/

#assert_computable edgeParaGraph pairOrbGraph isSelfPairedOrb2 isBaryParaOrb4
  buildDomClasses buildPerpRel buildLineRel findSympPairsLoop findSympPairs?
  collinFin stdSympFin addVecFin smulVecFin onLineFin verifyFieldTableB
  sympFrameOfPairs buildSympFromPairs buildSympSpaceData? verifySympSpaceB
  findPointOfVec sympTransvOnM powFin isFieldAutTableB findFieldAuts frobOnM
  liftPermViaInc? tryG5SpaceP tryG5PairP f2Q_G5BranchP

end GaloisGroups.E2E.Primitive

import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.FrontEnd
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Branch
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomCount
import GaloisGroups.E2E.Geometry.CompP6
import GaloisGroups.E2E.OuterSubs.PDataGen
import GaloisGroups.E2E.Primitive.Omega2fSLP.RyserPSL

/-!
# Family `G3` Recognition (`GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Recog`)

Computable recognition pipeline for Family `G3` (`PSL_d(q) ≤ G ≤ PΓL_d(q).⟨γ⟩`, `G ≰ PΓL_d(q)`,
`d ≥ 3`, acting on `(k, d - k)` flags or antiflags):

1. `FlagK_Reduce` (`flagKExtractPure`, `flagKReduceP`) invoking `CoreHelpers.algorithmGP` and
   `Omega2fSLP.flagKCommonNbrP` (aligned with `Omega2fSLP.flagK_flag_common_nbr_and_third_bound`).
2. Self-certifying projective-dual verifier `verifyProjDualB` built directly on `Geometry.gFrame`,
   `Geometry.baseList`, `Geometry.addP`, `Geometry.mulP`, `Geometry.cvec`, and `Geometry.PData`.
3. `g3RecogP`: `FrontEnd.frontEndP` (covering all `3 ≤ d ≤ 8` and `|G| ≤ n^8`) followed by
   `symOrbitalGraphsP` → `flagKReduceP` → `subsetFamilyResolventP` on `PG ⊔ PG^*` →
   `tupleOrbFastP` Higman & incidence-orbit checks → `Geometry.{transvList, diagList, frobList}`
   and `dualSwap2M` lifted via `liftPermViaInc?`.
4. Unconditional QRH-free soundness (`g3RecogP_sound`, NO `SymplecticTransvectionsGenerate`),
   completeness (`g3RecogP_complete`), and `PolyB` oracle cost (`g3RecogP_cost`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr LR IsLineIso OnBase FrameC gFrame baseList addP mulP
  zeroP oneP cvec projEqV sv PData permV opDiag opPow charT i0 transvList diagList frobList gensA
  labelOf permOfFun permOfFun_apply)
open scoped LinearAlgebra.Projectivization Matrix

/-! ## 1. Computable `FlagK_Reduce`, Projective-Dual Verifier, and `g3RecogP` -/

/-- Left injection `Fin M → Fin (2 * M)` (`PG` side). -/
def inl2M (M : ℕ) (x : Fin M) : Fin (2 * M) := ⟨x.1, by omega⟩

/-- Right injection `Fin M → Fin (2 * M)` (`PG^*` side). -/
def inr2M (M : ℕ) (y : Fin M) : Fin (2 * M) := ⟨M + y.1, by omega⟩

/-- Extracted `PG ⊔ PG^*` subset-family and bipartite incidence data from `FlagK_Reduce`. -/
structure FlagKData (n : ℕ) : Type where
  M : ℕ
  hM : 0 < M
  k : ℕ
  B_PG : Fin M → List (Fin n)
  B_PGstar : Fin M → List (Fin n)
  incPG : Fin M → Fin M → Bool
  linePG : Fin M → Fin M → Fin M → Bool
  cMin : ℕ

/-- Combined `2 * M` subset family `PG ⊔ PG^*` of a `FlagKData`. -/
def FlagKData.B_all {n : ℕ} (D : FlagKData n) (j : Fin (2 * D.M)) : List (Fin n) :=
  if h : j.1 < D.M then D.B_PG ⟨j.1, h⟩
  else D.B_PGstar ⟨j.1 - D.M, by omega⟩

/-- Incidence signature of each root `r : Fin n` in `PG ⊔ PG^*`. -/
def FlagKData.inc {n : ℕ} (D : FlagKData n) (r : Fin n) : List (Fin (2 * D.M)) :=
  (List.finRange (2 * D.M)).filter fun j => decide (r ∈ D.B_all j)

/-- Verified `G3` recognition model returned by `g3RecogP`. -/
structure G3Model (n : ℕ) : Type where
  p : ℕ
  e : ℕ
  q : ℕ
  kd : ℕ
  k : ℕ
  M : ℕ
  hM : 0 < M
  B_PG : Fin M → List (Fin n)
  B_PGstar : Fin M → List (Fin n)
  incPG : Fin M → Fin M → Bool
  linePG : Fin M → Fin M → Fin M → Bool
  F : FrameC M kd
  cvecStar : Fin M → Fin (kd + 3) → Fin M
  dualBij : Fin M → Fin M
  gPrim : Fin M
  e1Graph : GraphData
  tGens : List (Perm (Fin n))
  zGens : List (Perm (Fin n))
  aPlusGens : List (Perm (Fin n))
  aGens : List (Perm (Fin n))
  γPerm : Perm (Fin n)
  diagGen : Perm (Fin n)
  frobGen : Perm (Fin n)

/-- Projective dimension `d = kd + 3`. -/
def G3Model.dim {n : ℕ} (m : G3Model n) : ℕ := m.kd + 3

/-- Combined `2 * M` subset family `PG ⊔ PG^*` of a `G3Model`. -/
def G3Model.B_all {n : ℕ} (m : G3Model n) (j : Fin (2 * m.M)) : List (Fin n) :=
  if h : j.1 < m.M then m.B_PG ⟨j.1, h⟩
  else m.B_PGstar ⟨j.1 - m.M, by omega⟩

/-- Incidence signature of each root `r : Fin n` in `m.B_all`. -/
def G3Model.inc {n : ℕ} (m : G3Model n) (r : Fin n) : List (Fin (2 * m.M)) :=
  (List.finRange (2 * m.M)).filter fun j => decide (r ∈ m.B_all j)

/-- Inverse of `dualBij` computed by scanning `Fin M`. -/
def G3Model.dualBijInv {n : ℕ} (m : G3Model n) (Q : Fin m.M) : Fin m.M :=
  ((List.finRange m.M).find? fun P => m.dualBij P == Q).getD Q

/-- Split the `adj`-neighborhood of `v` into its two connected components `(C0, C1)`. -/
def splitNbrTwoB {n : ℕ} (adj : Fin n → Fin n → Bool) (v : Fin n) :
    Option (List (Fin n) × List (Fin n)) :=
  let nbrs := (List.finRange n).filter (adj v)
  let m := nbrs.length
  let Gv : GraphData := ⟨m, fun i j => adj (nbrs[i.1]'i.2) (nbrs[j.1]'j.2)⟩
  match graphComponents Gv with
  | [c0, c1] =>
    some (canonFinList (c0.map fun i => nbrs[i.1]'i.2),
      canonFinList (c1.map fun i => nbrs[i.1]'i.2))
  | _ => none

/-- Check that one step of `grassStep G` takes the strict two-size (`s₁ ≠ s₂`) branch. -/
def isStrictGrassStepB {m : ℕ} (G : CompGraph m) : Bool :=
  let edges := (List.finRange m).flatMap fun u =>
    (List.finRange m).filterMap fun w =>
      if u.1 < w.1 && G.adj u w then some (u, w) else none
  match edges with
  | [] => false
  | _ =>
    let edgeResults := edges.map fun (u, w) =>
      let C := (List.finRange m).filter fun x => x != u && x != w && G.adj u x && G.adj w x
      let L' := C.filter fun x => C.all fun y => x == y || G.adj x y
      let R := C.filter fun x => !(x ∈ L')
      match splitTwoCliquesB G R with
      | none => none
      | some (K₁, K₂) =>
        some (L'.length + 1, canonFinList ([u, w] ++ L' ++ K₁), canonFinList ([u, w] ++ L' ++ K₂))
    if edgeResults.any Option.isNone then false
    else
      let calC := ((edgeResults.filterMap id).flatMap fun p => [p.2.1, p.2.2]).eraseDups
      (calC.map List.length).eraseDups.length == 2

/-- Check that every descent step of `grassDescent G` takes the strict two-size branch. -/
def isStrictGrassB {m : ℕ} (G : CompGraph m) : Bool :=
  if isCompleteGraphB G then false
  else if !isStrictGrassStepB G then false
  else match grassStep G with
    | none => false
    | some (_, ⟨m', _, G'⟩) =>
      if _hm' : m' < m then
        if isCompleteGraphB G' then true else isStrictGrassB G'
      else false
termination_by m

/-- Pure fiber extraction: splits `N_Γ(v)` into 2 components, builds the `2n`-vertex fiber graph,
and extracts the two equal-size bipartite Grassmann sides `(F1, F2, G1, G2)`. -/
def extractFibersPure (n : ℕ) (Γ : GraphData) :
    Option (Σ NK : ℕ, (Fin NK → List (Fin n)) × (Fin NK → List (Fin n)) ×
      CompGraph NK × CompGraph NK) :=
  if hN : Γ.N = n then
    if hn : 0 < n then
      let adj : Fin n → Fin n → Bool := fun u v =>
        u != v && (Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v) ||
          Γ.adj (Fin.cast hN.symm v) (Fin.cast hN.symm u))
      let splits := (List.finRange n).map (splitNbrTwoB adj)
      if splits.any Option.isNone then none
      else
        let getSide (v : Fin n) (s : Bool) : List (Fin n) :=
          match splitNbrTwoB adj v with
          | some (c0, c1) => if s then c1 else c0
          | none => []
        let hFib : GraphData :=
          ⟨2 * n, fun a b =>
            let va : Fin n := ⟨a.1 / 2, by omega⟩
            let sa : Bool := a.1 % 2 == 1
            let vb : Fin n := ⟨b.1 / 2, by omega⟩
            let sb : Bool := b.1 % 2 == 1
            decide (vb ∈ getSide va sa) && decide (va ∈ getSide vb sb)⟩
        let comps := graphComponents hFib
        let fibs := (comps.map fun K =>
          canonFinList (K.map fun idx => ⟨idx.1 / 2, by have hlt : idx.1 < 2 * n := idx.2; omega⟩)).eraseDups
        let NF := fibs.length
        let bAdj : CompGraph NF :=
          ⟨fun i j => i != j && !(interFinList (fibs[i.1]'i.2) (fibs[j.1]'j.2)).isEmpty⟩
        match isConnectedBipartiteB bAdj with
        | none => none
        | some (s1, s2) =>
          if hsEq : s1.length = s2.length then
            let NK := s1.length
            if hNK : 0 < NK then
              let F1 : Fin NK → List (Fin n) := fun i =>
                let idx := s1[i.1]'i.2
                fibs[idx.1]'idx.2
              let F2 : Fin NK → List (Fin n) := fun i =>
                let idx := s2[i.1]'(hsEq ▸ i.2)
                fibs[idx.1]'idx.2
              let G1 : CompGraph NK := ⟨fun i j =>
                i != j && (F1 i).any fun v => (F1 j).any fun w => adj v w⟩
              let G2 : CompGraph NK := ⟨fun i j =>
                i != j && (F2 i).any fun v => (F2 j).any fun w => adj v w⟩
              some ⟨NK, F1, F2, G1, G2⟩
            else none
          else none
    else none
  else none

/-- Pure `FlagK_Reduce` extraction from a single symmetric orbital graph `Γ` on `Fin n`.
Reused both in `g3RecogP` (over `ℂ`) and in `g3CoordP` (at residue primes `p`). -/
def flagKExtractPure (n : ℕ) (Γ : GraphData) : Option (FlagKData n) :=
  match extractFibersPure n Γ with
  | none => none
  | some ⟨NK, F1, F2, G1, G2⟩ =>
    let pts? : Option (Σ M : ℕ, ℕ × (Fin M → List (Fin n)) × (Fin M → List (Fin n))) :=
      if isCompleteGraphB G1 && isCompleteGraphB G2 then
        some ⟨NK, 1, F1, F2⟩
      else if isStrictGrassB G1 && isStrictGrassB G2 then
        match grassDescent G1, grassDescent G2 with
        | some ⟨q1, M1, lines1, psi1⟩, some ⟨q2, M2, lines2, psi2⟩ =>
          match verifyGrassB G1 q1 M1 lines1 psi1, verifyGrassB G2 q2 M2 lines2 psi2 with
          | some (d1, k1), some (d2, k2) =>
            if hEq : q1 = q2 ∧ d1 = d2 ∧ k1 = k2 ∧ M1 = M2 then
              let B1 : Fin M1 → List (Fin n) := fun P =>
                canonFinList ((List.finRange NK).flatMap fun u => if P ∈ psi1 u then F1 u else [])
              let B2 : Fin M1 → List (Fin n) := fun Q =>
                canonFinList ((List.finRange NK).flatMap fun w =>
                  if Fin.cast hEq.2.2.2 Q ∈ psi2 w then F2 w else [])
              some ⟨M1, k1, B1, B2⟩
            else none
          | _, _ => none
        | _, _ => none
      else none
    match pts? with
    | none => none
    | some ⟨M, k, B_PG, B_PGstar⟩ =>
      if hM : 0 < M then
        if 3 * M ≤ n then
          let cnt (P Q : Fin M) : ℕ := (interFinList (B_PG P) (B_PGstar Q)).length
          let allVals := (List.finRange M).flatMap fun P => (List.finRange M).map fun Q => cnt P Q
          let vals := allVals.eraseDups
          match vals with
          | [v1, v2] =>
            let n1 := (allVals.filter (· == v1)).length
            let n2 := (allVals.filter (· == v2)).length
            if 0 < n1 && 0 < n2 && n1 != n2 then
              let cMin := if n1 < n2 then v1 else v2
              let incPG : Fin M → Fin M → Bool := fun P Q => cnt P Q == cMin
              let linePG : Fin M → Fin M → Fin M → Bool := fun x y z =>
                (x != y) && (List.finRange M).all fun Q => !incPG x Q || !incPG y Q || incPG z Q
              let D : FlagKData n := ⟨M, hM, k, B_PG, B_PGstar, incPG, linePG, cMin⟩
              let incNd := ((List.finRange n).map fun r => canonFinList (D.inc r)).Nodup
              if isInjectiveSubsetsB D.B_all && incNd then some D else none
            else none
          | _ => none
        else none
      else none

/-- Charged `GProg` wrapper for `FlagK_Reduce`, explicitly invoking `CoreHelpers.algorithmGP`
and `Omega2fSLP.flagKCommonNbrP`.

Uncharged local steps: `extractFibersPure`, `isStrictGrassB`, and list canonization (`O(n^4)`). -/
def flagKReduceP (n : ℕ) (Γ : GraphData) : GProg (Option (FlagKData n)) := do
  stepsP (n ^ 4 + 1)
  match extractFibersPure n Γ with
  | none => pure none
  | some ⟨NK, _, _, G1, G2⟩ =>
    if !(isCompleteGraphB G1 && isCompleteGraphB G2) then
      let _ ← algorithmGP ⟨NK, G1.adj⟩
      let _ ← algorithmGP ⟨NK, G2.adj⟩
      pure ()
    else pure ()
    match flagKExtractPure n Γ with
    | none => pure none
    | some D =>
      let pairs := (List.finRange D.M).flatMap fun P => (List.finRange D.M).map fun Q => (P, Q)
      let _ ← pairs.mapM fun p =>
        Omega2fSLP.flagKCommonNbrP ((D.B_PG p.1).map Fin.val) ((D.B_PGstar p.2).map Fin.val) D.cMin
      pure (some D)

/-- Dot product of two base-line vectors over `(baseList Lb F, addP, mulP, zeroP)`. -/
def dotBaseB {M kd : ℕ} [NeZero M] (Lb : Fin M → Fin M → Fin M → Bool) (F : FrameC M kd)
    (u v : Fin (kd + 3) → Fin M) : Fin M :=
  (List.finRange (kd + 3)).foldl (fun acc i => addP Lb F acc (mulP Lb F (u i) (v i))) (zeroP F)

/-- Additive inverse on `baseList Lb F`. -/
def negBase {M kd : ℕ} [NeZero M] (Lb : Fin M → Fin M → Fin M → Bool) (F : FrameC M kd)
    (a : Fin M) : Fin M :=
  ((baseList Lb F).find? fun b => addP Lb F a b == zeroP F).getD (zeroP F)

/-- Multiplicative inverse on `baseList Lb F \ {zeroP F}`. -/
def invBase {M kd : ℕ} [NeZero M] (Lb : Fin M → Fin M → Fin M → Bool) (F : FrameC M kd)
    (a : Fin M) : Fin M :=
  ((baseList Lb F).find? fun b => mulP Lb F a b == oneP F).getD (zeroP F)

/-- Standard coordinate basis point `e_j` via `Geometry.labelOf`. -/
def stdBasisPt {M kd : ℕ} [NeZero M] (Lb : Fin M → Fin M → Fin M → Bool) (F : FrameC M kd)
    (j : Fin (kd + 3)) : Fin M :=
  labelOf Lb F (fun i => if i = j then oneP F else zeroP F)

/-- Compute dual hyperplane coordinates `cvecStar Q` in `baseList Lb F` without Gaussian elimination:
pick `r` with `¬ incPG (e_r) Q`, set `c_r = 1`, and for `i ≠ r` intersect line `⟨e_r, e_i⟩` with `Q`. -/
def findDualCoords {M kd : ℕ} [NeZero M] (Lb : Fin M → Fin M → Fin M → Bool)
    (incPG : Fin M → Fin M → Bool) (F : FrameC M kd) (Q : Fin M) : Fin (kd + 3) → Fin M :=
  let ePt := stdBasisPt Lb F
  match (List.finRange (kd + 3)).find? fun r => !incPG (ePt r) Q with
  | none => fun _ => zeroP F
  | some r => fun i =>
    if i = r then oneP F
    else
      match (List.finRange M).find? fun P => Lb (ePt r) (ePt i) P && incPG P Q with
      | none => zeroP F
      | some P =>
        let a := cvec Lb F P r
        let b := cvec Lb F P i
        negBase Lb F (mulP Lb F a (invBase Lb F b))

/-- Match each point `P : Fin M` to the dual hyperplane `Q` with proportional `cvecStar Q`. -/
def findDualBij {M kd : ℕ} [NeZero M] (Lb : Fin M → Fin M → Fin M → Bool) (F : FrameC M kd)
    (cvecStar : Fin M → Fin (kd + 3) → Fin M) (P : Fin M) : Fin M :=
  ((List.finRange M).find? fun Q => projEqV Lb F (cvec Lb F P) (cvecStar Q)).getD P

/-- Find a multiplicative generator of `baseList Lb F \ {zeroP F}`. -/
def findPrimBase {M kd : ℕ} [NeZero M] (Lb : Fin M → Fin M → Fin M → Bool) (F : FrameC M kd) :
    Fin M :=
  let B := baseList Lb F
  let nz := B.filter fun x => x != zeroP F
  ((nz.find? fun g =>
    let pows := (List.range nz.length).map fun i => OuterSubs.tablePow (mulP Lb F) (oneP F) g i
    nz.all fun x => decide (x ∈ pows)).getD (oneP F))

/-- Find `(p, e, q, kd)` directly from line size `q + 1` of `linePG`, eliminating any parameter ambiguity. -/
def findProjParams (M : ℕ) (linePG : Fin M → Fin M → Fin M → Bool) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if hM : 2 ≤ M then
    let lineLen := ((List.finRange M).filter fun z => linePG ⟨0, by omega⟩ ⟨1, by omega⟩ z).length
    let q := lineLen - 1
    if decide (2 ≤ q) then
      let p := q.minFac
      if isPrimeB p then
        (List.range (q + 1)).findSome? fun e =>
          if decide (1 ≤ e ∧ p ^ e == q) then
            (List.range (M + 1)).findSome? fun kd =>
              if decide (6 ≤ kd ∧ qBinom q (kd + 3) 1 == M) then some (p, e, q, kd) else none
          else none
      else none
    else none
  else none

/-- Self-certifying computable verifier for `(M, kd, p, e, q, Lb, incPG, F, cvecStar, dualBij, gPrim)`:
checks finite field axioms on `baseList Lb F`, `PData` coordinates, `Lb ↔ OnLine`,
`incPG ↔ dotInc`, `dualBij` bijection, and multiplicative generator `gPrim`. -/
def verifyProjDualB (M kd p e q : ℕ) [NeZero M] (Lb : Fin M → Fin M → Fin M → Bool)
    (incPG : Fin M → Fin M → Bool) (F : FrameC M kd)
    (cvecStar : Fin M → Fin (kd + 3) → Fin M) (dualBij : Fin M → Fin M) (gPrim : Fin M) : Bool :=
  let B := baseList Lb F
  let z0 := zeroP F
  let o1 := oneP F
  let add := addP Lb F
  let mul := mulP Lb F
  let paramOK := isPrimeB p && decide (1 ≤ e ∧ p ^ e = q ∧ 6 ≤ kd ∧ qBinom q (kd + 3) 1 = M)
  let baseOK := (B.length == q) && B.Nodup && decide (z0 ∈ B) && decide (o1 ∈ B) && (z0 != o1)
  let fieldOK :=
    B.all (fun a =>
      (add a z0 == a) && (add z0 a == a) &&
      (mul a o1 == a) && (mul o1 a == a) &&
      (mul a z0 == z0) && (mul z0 a == z0) &&
      B.any (fun b => add a b == z0) &&
      (a == z0 || B.any (fun b => mul a b == o1)) &&
      B.all (fun b =>
        decide (add a b ∈ B) && decide (mul a b ∈ B) &&
        (add a b == add b a) && (mul a b == mul b a) &&
        B.all (fun c =>
          (add (add a b) c == add a (add b c)) &&
          (mul (mul a b) c == mul a (mul b c)) &&
          (mul a (add b c) == add (mul a b) (mul a c)))))
  let cvecOK :=
    (List.finRange M).all (fun x =>
      (List.finRange (kd + 3)).all (fun i => decide (cvec Lb F x i ∈ B)) &&
      (List.finRange (kd + 3)).any (fun i => cvec Lb F x i != z0)) &&
    (List.finRange M).all (fun x => (List.finRange M).all fun y =>
      x == y || !projEqV Lb F (cvec Lb F x) (cvec Lb F y))
  let lineOK :=
    (List.finRange M).all fun x => (List.finRange M).all fun y => (List.finRange M).all fun z =>
      Lb x y z == (x != y && (z == x || z == y ||
        B.any fun a => B.any fun b => (a != z0 || b != z0) &&
          (List.finRange (kd + 3)).all fun i =>
            cvec Lb F z i == add (mul a (cvec Lb F x i)) (mul b (cvec Lb F y i))))
  let starOK :=
    (List.finRange M).all (fun Q =>
      (List.finRange (kd + 3)).all (fun i => decide (cvecStar Q i ∈ B)) &&
      (List.finRange (kd + 3)).any (fun i => cvecStar Q i != z0)) &&
    (List.finRange M).all (fun Q₁ => (List.finRange M).all fun Q₂ =>
      Q₁ == Q₂ || !projEqV Lb F (cvecStar Q₁) (cvecStar Q₂)) &&
    (List.finRange M).all (fun P => (List.finRange M).all fun Q =>
      incPG P Q == (dotBaseB Lb F (cvec Lb F P) (cvecStar Q) == z0))
  let dualOK :=
    (List.finRange M).all fun P => projEqV Lb F (cvec Lb F P) (cvecStar (dualBij P))
  let primOK :=
    decide (gPrim ∈ B) && (gPrim != z0) &&
    let pows := (List.range q).map fun i => OuterSubs.tablePow mul o1 gPrim i
    B.all fun x => x == z0 || decide (x ∈ pows)
  paramOK && baseOK && fieldOK && cvecOK && lineOK && starOK && dualOK && primOK

/-- Lift a permutation `π` on `PG` (`Fin M`) to `PG ⊔ PG^*` (`Fin (2 * M)`) via `incPG`. -/
def liftPGTo2M? {M : ℕ} (incPG : Fin M → Fin M → Bool) (π : Perm (Fin M)) :
    Option (Perm (Fin (2 * M))) :=
  let pushQ (Q : Fin M) : Option (Fin M) :=
    (List.finRange M).find? fun Q' => (List.finRange M).all fun P => incPG (π P) Q' == incPG P Q
  let imgs := (List.finRange M).map pushQ
  if imgs.any Option.isNone then none
  else
    let qFn (Q : Fin M) : Fin M := (pushQ Q).getD Q
    if ((List.finRange M).map qFn).Nodup then
      let f2M : Fin (2 * M) → Fin (2 * M) := fun j =>
        if h : j.1 < M then inl2M M (π ⟨j.1, h⟩)
        else inr2M M (qFn ⟨j.1 - M, by omega⟩)
      some (permOfFun f2M)
    else none

/-- Duality involution `inl P ↔ inr (dualBij P)` on `Fin (2 * M)`. -/
def dualSwap2M {M : ℕ} (dualBij : Fin M → Fin M) : Perm (Fin (2 * M)) :=
  let invB (Q : Fin M) : Fin M := ((List.finRange M).find? fun P => dualBij P == Q).getD Q
  permOfFun fun j =>
    if h : j.1 < M then inr2M M (dualBij ⟨j.1, h⟩)
    else inl2M M (invB ⟨j.1 - M, by omega⟩)

/-- Lift a list of `Perm (Fin M)` on `PG` through `Fin (2 * M)` to `Fin n`. -/
def liftPGList? {n M : ℕ} (incPG : Fin M → Fin M → Bool) (inc : Fin n → List (Fin (2 * M)))
    (L : List (Perm (Fin M))) : Option (List (Perm (Fin n))) :=
  L.mapM fun π => do
    let π2 ← liftPGTo2M? incPG π
    liftPermViaInc? inc π2

/-- Test one candidate symmetric orbital graph `Γ` for Family `G3` recognition.

Uncharged local steps: `findProjParams`, `gFrame`, `findDualCoords`, `verifyProjDualB`,
and lifting `O(M d^2)` generators (`poly(n)`). -/
def tryG3GraphP (f : ℤ[X]) (a : List (ℚ × ℚ)) (Γ : GraphData) :
    GProg (Option (G3Model f.natDegree)) := do
  let D? ← flagKReduceP f.natDegree Γ
  match D? with
  | none => pure none
  | some D =>
    haveI : NeZero D.M := ⟨Nat.ne_of_gt D.hM⟩
    match findProjParams D.M D.linePG with
    | none => pure none
    | some (p, e, q, kd) =>
      let F := gFrame D.linePG kd
      let cvecStar := findDualCoords D.linePG D.incPG F
      let dualBij := findDualBij D.linePG F cvecStar
      let gPrim := findPrimBase D.linePG F
      if !verifyProjDualB D.M kd p e q D.linePG D.incPG F cvecStar dualBij gPrim then
        pure none
      else
        let tPG := transvList D.linePG F
        let dPG := diagList D.linePG F
        let fPG := permV D.linePG F (opPow D.linePG F (charT D.linePG F))
        let gDiagPG := permV D.linePG F (opDiag D.linePG F (i0 kd) gPrim)
        match liftPGList? D.incPG D.inc tPG,
              liftPGList? D.incPG D.inc dPG,
              (liftPGTo2M? D.incPG fPG).bind (liftPermViaInc? D.inc),
              (liftPGTo2M? D.incPG gDiagPG).bind (liftPermViaInc? D.inc),
              liftPermViaInc? D.inc (dualSwap2M dualBij) with
        | some tGens, some dGens, some frobGen, some diagGen, some γPerm =>
          if γPerm * γPerm != 1 then pure none
          else do
            let res? ← subsetFamilyResolventP f a (2 * D.M) D.B_all
            match res? with
            | none => pure none
            | some (H2M, b2M) =>
              if hdeg : H2M.natDegree = 2 * D.M then
                let facs ← Core.factorQP H2M
                if facs.length != 1 then pure none
                else
                  let orbs2 ← tupleOrbFastP H2M b2M 2
                  let sideOf (x : Fin H2M.natDegree) : Bool := decide (x.1 < D.M)
                  let blockOK := orbs2.all fun B =>
                    let hasSame := B.any fun t => sideOf (t 0) == sideOf (t 1)
                    let hasCross := B.any fun t => sideOf (t 0) != sideOf (t 1)
                    !(hasSame && hasCross)
                  let isIncPair (t : Fin 2 ↪ Fin H2M.natDegree) : Bool :=
                    let x := Fin.cast hdeg (t 0); let y := Fin.cast hdeg (t 1)
                    if hx : x.1 < D.M then
                      if hy : y.1 < D.M then false else D.incPG ⟨x.1, hx⟩ ⟨y.1 - D.M, by omega⟩
                    else
                      if hy : y.1 < D.M then D.incPG ⟨y.1, hy⟩ ⟨x.1 - D.M, by omega⟩ else false
                  let incOrbOK := orbs2.any fun B =>
                    !B.isEmpty && B.all isIncPair &&
                    (List.finRange D.M).all fun P => (List.finRange D.M).all fun Q =>
                      !D.incPG P Q ||
                        B.any fun t => (t 0).1 == P.1 && (t 1).1 == D.M + Q.1
                  let pgOrbs := orbs2.filter fun B =>
                    B.any fun t => (t 0).1 < D.M && (t 1).1 < D.M
                  let connList ← pgOrbs.mapM fun B => do
                    let G_O : GraphData := ⟨D.M, fun u v =>
                      B.any fun t => ((t 0).1 == u.1 && (t 1).1 == v.1) ||
                        ((t 0).1 == v.1 && (t 1).1 == u.1)⟩
                    let cs ← graphComponentsP G_O
                    pure (cs.length == 1)
                  let primOK := !pgOrbs.isEmpty && connList.all id
                  if blockOK && incOrbOK && primOK then
                    let zGens := tGens ++ dGens
                    let aPlusGens := zGens ++ [frobGen]
                    let aGens := aPlusGens ++ [γPerm]
                    pure (some ⟨p, e, q, kd, D.k, D.M, D.hM, D.B_PG, D.B_PGstar, D.incPG,
                      D.linePG, F, cvecStar, dualBij, gPrim, Γ, tGens, zGens, aPlusGens, aGens,
                      γPerm, diagGen, frobGen⟩)
                  else pure none
              else pure none
        | _, _, _, _, _ => pure none

/-- Full computable Family `G3` recognition program: runs `FrontEnd.frontEndP` first
(solving all `3 ≤ d ≤ 8` and `|G| ≤ n^8` QRH-free), then scans `symOrbitalGraphsP`.

Uncharged local steps: `tryG3GraphP` loop control over `O(n)` orbital graphs. -/
def g3RecogP (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (List (Perm (Fin f.natDegree)) ⊕ G3Model f.natDegree)) := do
  let fe ← frontEndP f a
  match fe with
  | some gens => pure (some (Sum.inl gens))
  | none =>
    let graphs ← symOrbitalGraphsP f a
    let rec loop : List GraphData → GProg (Option (G3Model f.natDegree))
      | [] => pure none
      | Γ :: rest => do
        match ← tryG3GraphP f a Γ with
        | some m => pure (some m)
        | none => loop rest
    let m? ← loop graphs
    pure (m?.map Sum.inr)

/-! ## 2. Family `G3` Predicates and Symplectic (`PSp`) Exclusion -/

noncomputable section PredicatesAndSp

/-- Family `G3` group predicate: `PSL_d(q) ≤ G ≤ PΓL_d(q).⟨γ⟩`, `G ≰ PΓL_d(q)`, `d ≥ 3`,
acting on `(k, d - k)` flags (`isAnti = false`) or antiflags (`isAnti = true`) with `1 ≤ k < d / 2`. -/
def IsG3FlagGroup {n : ℕ} (G : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (p e d k : ℕ) (_ : Fact p.Prime) (_ : NeZero d) (isAnti : Bool)
    (ψ : Fin n ≃ FlagGeom (GaloisField p e) d k isAnti)
    (_ : 1 ≤ e) (_ : 3 ≤ d) (_ : 1 ≤ k) (h2k : 2 * k < d),
    FlagPSL (GaloisField p e) d k isAnti ≤ tr ψ G ∧
    tr ψ G ≤ FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti ∧
    ¬ tr ψ G ≤ FlagPGammaL (GaloisField p e) d k isAnti

/-- QRH-free Family `G3` predicate: `|G| ≤ n^8` (automatically covering all `3 ≤ d ≤ 8`) or
`gcd(d, q - 1) ≤ 2`. -/
def IsG3FlagQRHFree (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (p e d k : ℕ) (_ : Fact p.Prime) (_ : NeZero d) (isAnti : Bool)
    (ψ : Fin f.natDegree ≃ FlagGeom (GaloisField p e) d k isAnti)
    (_ : 1 ≤ e) (_ : 3 ≤ d) (_ : 1 ≤ k) (h2k : 2 * k < d),
    FlagPSL (GaloisField p e) d k isAnti ≤ tr ψ (GalLab f ℓ) ∧
    tr ψ (GalLab f ℓ) ≤ FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti ∧
    ¬ tr ψ (GalLab f ℓ) ≤ FlagPGammaL (GaloisField p e) d k isAnti ∧
    (Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 ∨ Nat.gcd d (p ^ e - 1) ≤ 2)

/-- Full Family `G3` predicate (`QRH`-free subfamilies plus normal `G ⊴ PΓL_d(q).⟨γ⟩`). -/
def IsG3Flag (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (p e d k : ℕ) (_ : Fact p.Prime) (_ : NeZero d) (isAnti : Bool)
    (ψ : Fin f.natDegree ≃ FlagGeom (GaloisField p e) d k isAnti)
    (_ : 1 ≤ e) (_ : 3 ≤ d) (_ : 1 ≤ k) (h2k : 2 * k < d),
    FlagPSL (GaloisField p e) d k isAnti ≤ tr ψ (GalLab f ℓ) ∧
    tr ψ (GalLab f ℓ) ≤ FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti ∧
    ¬ tr ψ (GalLab f ℓ) ≤ FlagPGammaL (GaloisField p e) d k isAnti ∧
    (Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 ∨ Nat.gcd d (p ^ e - 1) ≤ 2 ∨
      ∀ a ∈ FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti,
        ∀ g ∈ tr ψ (GalLab f ℓ), a * g * a⁻¹ ∈ tr ψ (GalLab f ℓ))

/-- Complex-polynomial alias for `IsG3Flag`. -/
def IsG3FlagComplexPoly (f : ℤ[X]) (ℓ : Labelling f) : Prop := IsG3Flag f ℓ

theorem isG3Flag_of_qrhFree {f : ℤ[X]} {ℓ : Labelling f} (h : IsG3FlagQRHFree f ℓ) :
    IsG3Flag f ℓ := by
  obtain ⟨p, e, d, k, hp, hd0, isAnti, ψ, he, hd, hk, h2k, hS, hA, hN, hQ⟩ := h
  exact ⟨p, e, d, k, hp, hd0, isAnti, ψ, he, hd, hk, h2k, hS, hA, hN, hQ.elim Or.inl (Or.inr ∘ Or.inl)⟩

theorem isG3FlagGroup_of_isG3Flag {f : ℤ[X]} {ℓ : Labelling f} (h : IsG3Flag f ℓ) :
    IsG3FlagGroup (GalLab f ℓ) := by
  obtain ⟨p, e, d, k, hp, hd0, isAnti, ψ, he, hd, hk, h2k, hS, hA, hN, -⟩ := h
  exact ⟨p, e, d, k, hp, hd0, isAnti, ψ, he, hd, hk, h2k, hS, hA, hN⟩

theorem isG3FlagComplexPoly_iff (f : ℤ[X]) (ℓ : Labelling f) :
    IsG3FlagComplexPoly f ℓ ↔ IsG3Flag f ℓ := Iff.rfl


end PredicatesAndSp

/-! ## 3. `verifyProjDualB` Soundness, `FlagK` Invariance, `G3Model.Valid`, and `g3RecogP_sound` -/

noncomputable section Soundness

theorem isPrimeB_iff {p : ℕ} : isPrimeB p = true ↔ p.Prime := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  rw [Nat.prime_def]
  constructor
  · rintro ⟨hp2, h⟩
    refine ⟨hp2, fun m hm => ?_⟩
    by_cases hlt : m < p
    · by_cases h2 : m < 2
      · rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · left; omega
      · exact absurd (Nat.mod_eq_zero_of_dvd hm) ((h m hlt).resolve_left h2)
    · right; exact le_antisymm (Nat.le_of_dvd (by omega) hm) (not_lt.1 hlt)
  · rintro ⟨hp2, h⟩
    refine ⟨hp2, fun d hd => ?_⟩
    by_cases h2 : d < 2
    · exact Or.inl h2
    · refine Or.inr fun hmod => ?_
      rcases h d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

theorem graphComp_len_eq_one_iff (Γ : GraphData) :
    (graphComponents Γ).length = 1 ↔ Γ.toGraph.Connected := by
  constructor
  · intro hlen
    obtain ⟨B, hB⟩ := List.length_eq_one_iff.1 hlen
    have hBmem : B ∈ graphComponents Γ := by rw [hB]; exact List.mem_cons_self
    obtain ⟨u₀, _⟩ := List.exists_mem_of_ne_nil B (graphComponents_nonempty Γ B hBmem)
    have : Nonempty (Fin Γ.N) := ⟨u₀⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨B₁, hB₁, hu⟩ := graphComponents_cover Γ u
    obtain ⟨B₂, hB₂, hv⟩ := graphComponents_cover Γ v
    rw [hB, List.mem_singleton] at hB₁ hB₂
    exact (graphComponents_same_iff Γ u v).1 ⟨B, hBmem, hB₁ ▸ hu, hB₂ ▸ hv⟩
  · intro hconn
    obtain ⟨u₀⟩ := hconn.nonempty
    let z : Fin Γ.N := ⟨0, Fin.pos u₀⟩
    have hz : z ∈ compReps Γ := (mem_compReps_iff Γ z).2 fun j _ => Nat.zero_le j.1
    have huniq : ∀ i ∈ compReps Γ, i = z := fun i hi =>
      Fin.ext (Nat.le_zero.1 ((mem_compReps_iff Γ i).1 hi z (hconn.preconnected i z)))
    have hnodup : (compReps Γ).Nodup := (List.nodup_finRange Γ.N).filter _
    have hreps : compReps Γ = [z] := by
      cases hcr : compReps Γ with
      | nil => rw [hcr] at hz; cases hz
      | cons a l =>
        have ha : a = z := huniq a (hcr ▸ List.mem_cons_self)
        subst ha
        cases hl : l with
        | nil => rfl
        | cons b l' =>
          have hb : b = z := huniq b (hcr ▸ List.mem_cons_of_mem _ (hl ▸ List.mem_cons_self))
          rw [hcr, hl, hb] at hnodup
          exact absurd List.mem_cons_self (List.nodup_cons.1 hnodup).1
    rw [graphComponents_eq, hreps]; rfl

/-- Soundness of `verifyProjDualB`: constructs `σ`, `ι`, `ιStar`, `PData Lb F σ ι`,
`IsLineIso (LR Lb) OnLine ι`, `incPG ↔ dotInc`, `dualBij = ι.trans ιStar.symm`, and
a multiplicative generator `u` of `(GaloisField p e)ˣ` with `σ gPrim = u`. -/
theorem verifyProjDualB_spec {M kd p e q : ℕ} [NeZero M]
    {Lb : Fin M → Fin M → Fin M → Bool} {incPG : Fin M → Fin M → Bool} {F : FrameC M kd}
    {cvecStar : Fin M → Fin (kd + 3) → Fin M} {dualBij : Fin M → Fin M} {gPrim : Fin M}
    (hv : verifyProjDualB M kd p e q Lb incPG F cvecStar dualBij gPrim = true) :
    p.Prime ∧ 1 ≤ e ∧ p ^ e = q ∧ 6 ≤ kd ∧ qBinom q (kd + 3) 1 = M ∧
    ∃ (_ : Fact p.Prime) (σ : Fin M → GaloisField p e)
      (ι : Fin M ≃ ℙ (GaloisField p e) (Fin (kd + 3) → GaloisField p e))
      (ιStar : Fin M ≃ ℙ (GaloisField p e) (Fin (kd + 3) → GaloisField p e)),
      PData Lb F σ ι ∧
      IsLineIso (LR Lb) OnLine ι ∧
      (∀ P Q : Fin M, incPG P Q = true ↔ dotInc (ι P) (ιStar Q)) ∧
      (∀ P : Fin M, ιStar (dualBij P) = ι P) ∧
      OnBase (LR Lb) F.e gPrim ∧
      (∃ u : (GaloisField p e)ˣ, (u : GaloisField p e) = σ gPrim ∧
        ∀ x : (GaloisField p e)ˣ, x ∈ Subgroup.zpowers u) := by
  classical
  set B := baseList Lb F
  set z0 := zeroP F
  set o1 := oneP F
  set add := addP Lb F
  set mul := mulP Lb F
  simp only [verifyProjDualB, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hparam, hbase⟩, hfield⟩, hcvec⟩, hline⟩, hstar⟩, hdual⟩, hprim⟩ := hv
  simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hparam hbase
  obtain ⟨hpB, he, hq, hkd, hM_eq⟩ := hparam
  have hp : p.Prime := isPrimeB_iff.1 hpB
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨⟨⟨hBlen, hBnd⟩, hz0B⟩, ho1B⟩, hz01⟩ := hbase
  -- Build a `Field` instance on `{x : Fin M // x ∈ B}` directly from `hfield`
  let BSub := { x : Fin M // x ∈ B }
  have hBcard : Fintype.card BSub = q := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun x : Fin M => x ∈ B) = B.toFinset := by ext; simp
    rw [hfilt, List.toFinset_card_of_nodup hBnd, hBlen]
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hfield
  have hadd_z : ∀ x ∈ B, add x z0 = x := fun x hx => (hfield x hx).1.1.1.1.1.1.1.1
  have hz_add : ∀ x ∈ B, add z0 x = x := fun x hx => (hfield x hx).1.1.1.1.1.1.1.2
  have hmul_1 : ∀ x ∈ B, mul x o1 = x := fun x hx => (hfield x hx).1.1.1.1.1.1.2
  have h1_mul : ∀ x ∈ B, mul o1 x = x := fun x hx => (hfield x hx).1.1.1.1.1.2
  have hmul_0 : ∀ x ∈ B, mul x z0 = z0 := fun x hx => (hfield x hx).1.1.1.1.2
  have h0_mul : ∀ x ∈ B, mul z0 x = z0 := fun x hx => (hfield x hx).1.1.1.2
  have hadd_ex : ∀ x ∈ B, ∃ y ∈ B, add x y = z0 := fun x hx => (hfield x hx).1.1.2
  have hmul_ex : ∀ x ∈ B, x = z0 ∨ ∃ y ∈ B, mul x y = o1 := fun x hx => (hfield x hx).1.2
  have hcl : ∀ a ∈ B, ∀ b ∈ B, add a b ∈ B ∧ mul a b ∈ B := fun a ha b hb =>
    ⟨((hfield a ha).2 b hb).1.1.1.1, ((hfield a ha).2 b hb).1.1.1.2⟩
  have hadd_comm : ∀ a ∈ B, ∀ b ∈ B, add a b = add b a := fun a ha b hb =>
    ((hfield a ha).2 b hb).1.1.2
  have hmul_comm : ∀ a ∈ B, ∀ b ∈ B, mul a b = mul b a := fun a ha b hb =>
    ((hfield a ha).2 b hb).1.2
  have hadd_assoc : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, add (add a b) c = add a (add b c) :=
    fun a ha b hb c hc => (((hfield a ha).2 b hb).2 c hc).1.1
  have hmul_assoc : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, mul (mul a b) c = mul a (mul b c) :=
    fun a ha b hb c hc => (((hfield a ha).2 b hb).2 c hc).1.2
  have hleft_distrib : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, mul a (add b c) = add (mul a b) (mul a c) :=
    fun a ha b hb c hc => (((hfield a ha).2 b hb).2 c hc).2
  have hneg_mem : ∀ a : Fin M, negBase Lb F a ∈ B := fun a => by
    unfold negBase
    rcases hf : (baseList Lb F).find? (fun b => addP Lb F a b == zeroP F) with _ | b
    · exact hz0B
    · exact List.mem_of_find?_eq_some hf
  let negF : BSub → BSub := fun a => ⟨negBase Lb F a.1, hneg_mem a.1⟩
  have hneg_spec : ∀ a : BSub, add a.1 (negF a).1 = z0 := fun a => by
    dsimp only [negF, negBase]
    rcases hf : (baseList Lb F).find? (fun b => addP Lb F a.1 b == zeroP F) with _ | b
    · exfalso
      obtain ⟨b, hbB, hab⟩ := hadd_ex a.1 a.2
      have := List.find?_eq_none.1 hf b hbB
      simp only [beq_iff_eq] at this
      exact this hab
    · simpa [beq_iff_eq] using List.find?_some hf
  have hinv_mem : ∀ a : Fin M, invBase Lb F a ∈ B := fun a => by
    unfold invBase
    rcases hf : (baseList Lb F).find? (fun b => mulP Lb F a b == oneP F) with _ | b
    · exact hz0B
    · exact List.mem_of_find?_eq_some hf
  let invF : BSub → BSub := fun a =>
    if a.1 = z0 then ⟨z0, hz0B⟩ else ⟨invBase Lb F a.1, hinv_mem a.1⟩
  have hinv_spec : ∀ a : BSub, a.1 ≠ z0 → mul a.1 (invF a).1 = o1 := fun a ha => by
    dsimp only [invF]; rw [ite_eq_right ha]
    dsimp only [invBase]
    rcases hf : (baseList Lb F).find? (fun b => mulP Lb F a.1 b == oneP F) with _ | b
    · exfalso
      rcases hmul_ex a.1 a.2 with h0 | ⟨b, hbB, hab⟩
      · exact ha h0
      · have := List.find?_eq_none.1 hf b hbB
        simp only [beq_iff_eq] at this
        exact this hab
    · simpa [beq_iff_eq] using List.find?_some hf
  let instZero : Zero BSub := ⟨⟨z0, hz0B⟩⟩
  let instAdd : Add BSub := ⟨fun a b => ⟨add a.1 b.1, (hcl a.1 a.2 b.1 b.2).1⟩⟩
  let instNeg : Neg BSub := ⟨negF⟩
  let _ : Field BSub :=
    { add := instAdd.add
      add_assoc := fun a b c => Subtype.ext (hadd_assoc a.1 a.2 b.1 b.2 c.1 c.2)
      zero := instZero.zero
      zero_add := fun a => Subtype.ext (hz_add a.1 a.2)
      add_zero := fun a => Subtype.ext (hadd_z a.1 a.2)
      neg := instNeg.neg
      neg_add_cancel := fun a => Subtype.ext (by
        change add (negF a).1 a.1 = z0
        rw [hadd_comm (negF a).1 (negF a).2 a.1 a.2, hneg_spec a])
      add_comm := fun a b => Subtype.ext (hadd_comm a.1 a.2 b.1 b.2)
      nsmul := @nsmulRec BSub instZero instAdd
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := @zsmulRec BSub instZero instAdd instNeg (@nsmulRec BSub instZero instAdd)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      mul := fun a b => ⟨mul a.1 b.1, (hcl a.1 a.2 b.1 b.2).2⟩
      left_distrib := fun a b c => Subtype.ext (hleft_distrib a.1 a.2 b.1 b.2 c.1 c.2)
      right_distrib := fun a b c => Subtype.ext (by
        change mul (add a.1 b.1) c.1 = add (mul a.1 c.1) (mul b.1 c.1)
        rw [hmul_comm _ (hcl a.1 a.2 b.1 b.2).1 c.1 c.2,
          hleft_distrib c.1 c.2 a.1 a.2 b.1 b.2,
          hmul_comm c.1 c.2 a.1 a.2, hmul_comm c.1 c.2 b.1 b.2])
      zero_mul := fun a => Subtype.ext (h0_mul a.1 a.2)
      mul_zero := fun a => Subtype.ext (hmul_0 a.1 a.2)
      mul_assoc := fun a b c => Subtype.ext (hmul_assoc a.1 a.2 b.1 b.2 c.1 c.2)
      one := ⟨o1, ho1B⟩
      one_mul := fun a => Subtype.ext (h1_mul a.1 a.2)
      mul_one := fun a => Subtype.ext (hmul_1 a.1 a.2)
      mul_comm := fun a b => Subtype.ext (hmul_comm a.1 a.2 b.1 b.2)
      inv := invF
      exists_pair_ne := ⟨⟨z0, hz0B⟩, ⟨o1, ho1B⟩, fun h => hz01 (congrArg Subtype.val h)⟩
      mul_inv_cancel := fun a ha => Subtype.ext (hinv_spec a fun h => ha (Subtype.ext h))
      inv_zero := Subtype.ext (by
        change (if z0 = z0 then (⟨z0, hz0B⟩ : BSub) else ⟨invBase Lb F z0, hinv_mem z0⟩).1 = z0
        rw [ite_eq_left rfl])
      qsmul := _
      nnqsmul := _ }
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card BSub = Fintype.card K := by
    rw [hBcard, Fintype.card_eq_nat_card, GaloisField.card p e (by omega), hq]
  let eK : BSub ≃+* K := FiniteField.ringEquivOfCardEq hKcard
  let σ : Fin M → K := fun x => if hx : x ∈ B then eK ⟨x, hx⟩ else 0
  have hσ_add : ∀ a b, OnBase (LR Lb) F.e a → OnBase (LR Lb) F.e b → σ (add a b) = σ a + σ b := by
    intro a b ha hb
    have haB : a ∈ B := (Geometry.mem_baseList Lb F).2 ha
    have hbB : b ∈ B := (Geometry.mem_baseList Lb F).2 hb
    simp only [σ, haB, hbB, (hcl a haB b hbB).1, ↓reduceDIte]
    exact eK.map_add ⟨a, haB⟩ ⟨b, hbB⟩
  have hσ_mul : ∀ a b, OnBase (LR Lb) F.e a → OnBase (LR Lb) F.e b → σ (mul a b) = σ a * σ b := by
    intro a b ha hb
    have haB : a ∈ B := (Geometry.mem_baseList Lb F).2 ha
    have hbB : b ∈ B := (Geometry.mem_baseList Lb F).2 hb
    simp only [σ, haB, hbB, (hcl a haB b hbB).2, ↓reduceDIte]
    exact eK.map_mul ⟨a, haB⟩ ⟨b, hbB⟩
  have hσ_zero : σ z0 = 0 := by dsimp only [σ]; rw [dite_eq_left hz0B]; exact eK.map_zero
  have hσ_one : σ o1 = 1 := by dsimp only [σ]; rw [dite_eq_left ho1B]; exact eK.map_one
  have hσ_inj : ∀ s t, OnBase (LR Lb) F.e s → OnBase (LR Lb) F.e t → σ s = σ t → s = t := by
    intro s t hs ht hst
    have hsB : s ∈ B := (Geometry.mem_baseList Lb F).2 hs
    have htB : t ∈ B := (Geometry.mem_baseList Lb F).2 ht
    simp only [σ, hsB, htB, ↓reduceDIte] at hst
    exact congrArg Subtype.val (eK.injective hst)
  have hσ_surj : ∀ c : K, ∃ s, OnBase (LR Lb) F.e s ∧ σ s = c := fun c =>
    ⟨(eK.symm c).1, (Geometry.mem_baseList Lb F).1 (eK.symm c).2, by
      dsimp only [σ]; rw [dite_eq_left (eK.symm c).2]; exact eK.apply_symm_apply c⟩
  -- Helper: `projEqV` equals proportionality on base vectors
  have hproj_iff : ∀ u v : Fin (kd + 3) → Fin M,
      (∀ i, u i ∈ B) → (∀ i, v i ∈ B) →
      (projEqV Lb F u v = true ↔ ∃ c : K, c ≠ 0 ∧ sv σ v = c • sv σ u) := by
    intro u v hu hv
    unfold projEqV
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨s, hsB, hs0, hsw⟩
      refine ⟨σ s, fun h0 => hs0 (hσ_inj s z0 ((Geometry.mem_baseList Lb F).1 hsB)
        ((Geometry.mem_baseList Lb F).1 hz0B) (h0.trans hσ_zero.symm)), ?_⟩
      funext i
      rw [← hsw]
      change σ (mul s (u i)) = σ s * σ (u i)
      exact hσ_mul s (u i) ((Geometry.mem_baseList Lb F).1 hsB) ((Geometry.mem_baseList Lb F).1 (hu i))
    · rintro ⟨c, hc0, hcv⟩
      obtain ⟨s, hs, hsc⟩ := hσ_surj c
      refine ⟨s, (Geometry.mem_baseList Lb F).2 hs, fun h => hc0 (by rw [← hsc, h, hσ_zero]), ?_⟩
      funext i
      apply hσ_inj _ _ ((Geometry.mem_baseList Lb F).1 (hcl s ((Geometry.mem_baseList Lb F).2 hs) (u i) (hu i)).2)
        ((Geometry.mem_baseList Lb F).1 (hv i))
      have hi := congrFun hcv i
      rw [hσ_mul s (u i) hs ((Geometry.mem_baseList Lb F).1 (hu i)), hsc]
      exact hi.symm
  -- Build bijections `ι` and `ιStar` via injectivity + equal cardinalities
  have hPG_card : Nat.card (ℙ K (Fin (kd + 3) → K)) = M := by
    rw [card_PG_eq_qBinom, Fintype.card_eq_nat_card, GaloisField.card p e (by omega), hq, hM_eq]
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.eq_false_iff] at hcvec hstar
  have hcvec_ne : ∀ x : Fin M, sv σ (cvec Lb F x) ≠ 0 := fun x h0 => by
    obtain ⟨i, -, hi⟩ := (hcvec.1 x).2
    exact hi (hσ_inj _ _ ((Geometry.mem_baseList Lb F).1 ((hcvec.1 x).1 i))
      ((Geometry.mem_baseList Lb F).1 hz0B) ((congrFun h0 i).trans hσ_zero.symm))
  let ιFun : Fin M → ℙ K (Fin (kd + 3) → K) := fun x => Projectivization.mk K (sv σ (cvec Lb F x)) (hcvec_ne x)
  have hι_inj : Function.Injective ιFun := fun x y hxy => by
    by_contra hne
    rw [Projectivization.mk_eq_mk_iff] at hxy
    obtain ⟨c, hc⟩ := hxy
    have hpe := (hproj_iff _ _ (hcvec.1 y).1 (hcvec.1 x).1).2 ⟨c.1, c.ne_zero, hc.symm⟩
    exact (hcvec.2 y x).resolve_left (Ne.symm hne) hpe
  let _ : Fintype (ℙ K (Fin (kd + 3) → K)) := Fintype.ofFinite _
  have hι_bij : Function.Bijective ιFun :=
    (Fintype.bijective_iff_injective_and_card ιFun).2 ⟨hι_inj, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hPG_card]⟩
  let ι : Fin M ≃ ℙ K (Fin (kd + 3) → K) := Equiv.ofBijective ιFun hι_bij
  have hstar_ne : ∀ Q : Fin M, sv σ (cvecStar Q) ≠ 0 := fun Q h0 => by
    obtain ⟨i, -, hi⟩ := (hstar.1.1 Q).2
    exact hi (hσ_inj _ _ ((Geometry.mem_baseList Lb F).1 ((hstar.1.1 Q).1 i))
      ((Geometry.mem_baseList Lb F).1 hz0B) ((congrFun h0 i).trans hσ_zero.symm))
  let ιStarFun : Fin M → ℙ K (Fin (kd + 3) → K) := fun Q => Projectivization.mk K (sv σ (cvecStar Q)) (hstar_ne Q)
  have hιStar_inj : Function.Injective ιStarFun := fun Q₁ Q₂ hQ => by
    by_contra hne
    rw [Projectivization.mk_eq_mk_iff] at hQ
    obtain ⟨c, hc⟩ := hQ
    have hpe := (hproj_iff _ _ (hstar.1.1 Q₂).1 (hstar.1.1 Q₁).1).2 ⟨c.1, c.ne_zero, hc.symm⟩
    exact (hstar.1.2 Q₂ Q₁).resolve_left (Ne.symm hne) hpe
  have hιStar_bij : Function.Bijective ιStarFun :=
    (Fintype.bijective_iff_injective_and_card ιStarFun).2 ⟨hιStar_inj, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hPG_card]⟩
  let ιStar : Fin M ≃ ℙ K (Fin (kd + 3) → K) := Equiv.ofBijective ιStarFun hιStar_bij
  have hD : PData Lb F σ ι :=
    { base := fun x i => (Geometry.mem_baseList Lb F).1 ((hcvec.1 x).1 i)
      closed := fun a b ha hb =>
        ⟨(Geometry.mem_baseList Lb F).1 (hcl a ((Geometry.mem_baseList Lb F).2 ha) b
          ((Geometry.mem_baseList Lb F).2 hb)).1,
         (Geometry.mem_baseList Lb F).1 (hcl a ((Geometry.mem_baseList Lb F).2 ha) b
          ((Geometry.mem_baseList Lb F).2 hb)).2⟩
      add := hσ_add
      mul := hσ_mul
      zero := hσ_zero
      zeroB := (Geometry.mem_baseList Lb F).1 hz0B
      one := hσ_one
      oneB := (Geometry.mem_baseList Lb F).1 ho1B
      inj := hσ_inj
      surj := hσ_surj
      coord := fun x => ⟨hcvec_ne x, rfl⟩ }
  -- `IsLineIso (LR Lb) OnLine ι` from `hline`
  have hLineIso : IsLineIso (LR Lb) OnLine ι := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hline
    intro x y z hxy
    have hl := hline x y z
    rw [LR, hl]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
    have hOn_iff : OnLine (ι x) (ι y) (ι z) ↔
        ∃ a b : K, sv σ (cvec Lb F z) = a • sv σ (cvec Lb F x) + b • sv σ (cvec Lb F y) := by
      unfold OnLine
      change (ι z).submodule ≤ (ι x).submodule ⊔ (ι y).submodule ↔ _
      simp only [ι, Equiv.ofBijective_apply, ιFun, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem, Submodule.mem_sup, Submodule.mem_span_singleton]
      exact ⟨fun ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩ => ⟨a, b, h.symm⟩,
        fun ⟨a, b, h⟩ => ⟨a • _, ⟨a, rfl⟩, b • _, ⟨b, rfl⟩, h.symm⟩⟩
    rw [hOn_iff]
    constructor
    · rintro ⟨-, (hzx | hzy) | ⟨a, haB, b, hbB, -, hcomb⟩⟩
      · subst hzx; exact ⟨1, 0, by simp⟩
      · subst hzy; exact ⟨0, 1, by simp⟩
      · refine ⟨σ a, σ b, funext fun i => ?_⟩
        change σ (cvec Lb F z i) = σ a * σ (cvec Lb F x i) + σ b * σ (cvec Lb F y i)
        rw [hcomb i]
        change σ (add (mul a (cvec Lb F x i)) (mul b (cvec Lb F y i))) = _
        rw [hσ_add _ _ ((Geometry.mem_baseList Lb F).1 (hcl a haB _ ((hcvec.1 x).1 i)).2)
            ((Geometry.mem_baseList Lb F).1 (hcl b hbB _ ((hcvec.1 y).1 i)).2),
          hσ_mul a _ ((Geometry.mem_baseList Lb F).1 haB) ((Geometry.mem_baseList Lb F).1 ((hcvec.1 x).1 i)),
          hσ_mul b _ ((Geometry.mem_baseList Lb F).1 hbB) ((Geometry.mem_baseList Lb F).1 ((hcvec.1 y).1 i))]
    · rintro ⟨a, b, hcomb⟩
      refine ⟨hxy, Or.inr ?_⟩
      obtain ⟨sa, hsa, hsae⟩ := hσ_surj a
      obtain ⟨sb, hsb, hsbe⟩ := hσ_surj b
      have hne_ab : sa ≠ z0 ∨ sb ≠ z0 := by
        by_contra h0; push Not at h0
        have ha0 : a = 0 := by rw [← hsae, h0.1, hσ_zero]
        have hb0 : b = 0 := by rw [← hsbe, h0.2, hσ_zero]
        rw [ha0, hb0, zero_smul, zero_smul, add_zero] at hcomb
        exact hcvec_ne z hcomb
      refine ⟨sa, (Geometry.mem_baseList Lb F).2 hsa, sb, (Geometry.mem_baseList Lb F).2 hsb, hne_ab, fun i => ?_⟩
      apply hσ_inj _ _ ((Geometry.mem_baseList Lb F).1 ((hcvec.1 z).1 i))
        ((Geometry.mem_baseList Lb F).1 (hcl _ (hcl sa ((Geometry.mem_baseList Lb F).2 hsa) _ ((hcvec.1 x).1 i)).2
          _ (hcl sb ((Geometry.mem_baseList Lb F).2 hsb) _ ((hcvec.1 y).1 i)).2).1)
      have hi := congrFun hcomb i
      rw [hσ_add _ _ ((Geometry.mem_baseList Lb F).1 (hcl sa ((Geometry.mem_baseList Lb F).2 hsa) _ ((hcvec.1 x).1 i)).2)
          ((Geometry.mem_baseList Lb F).1 (hcl sb ((Geometry.mem_baseList Lb F).2 hsb) _ ((hcvec.1 y).1 i)).2),
        hσ_mul sa _ hsa ((Geometry.mem_baseList Lb F).1 ((hcvec.1 x).1 i)),
        hσ_mul sb _ hsb ((Geometry.mem_baseList Lb F).1 ((hcvec.1 y).1 i)), hsae, hsbe]
      exact hi
  -- `dotBaseB` evaluates `dotBilin`
  have hdot_eval : ∀ (u v : Fin (kd + 3) → Fin M), (∀ i, u i ∈ B) → (∀ i, v i ∈ B) →
      dotBaseB Lb F u v ∈ B ∧ σ (dotBaseB Lb F u v) = dotBilin K (kd + 3) (sv σ u) (sv σ v) := by
    intro u v hu hv
    have hfold : ∀ (l : List (Fin (kd + 3))) (acc : Fin M), acc ∈ B →
        let r := l.foldl (fun a i => add a (mul (u i) (v i))) acc
        r ∈ B ∧ σ r = σ acc + (l.map fun i => σ (u i) * σ (v i)).sum := by
      intro l; induction l with
      | nil => intro acc hacc; exact ⟨hacc, by simp⟩
      | cons i l ih =>
        intro acc hacc
        have hstep := hcl acc hacc _ (hcl (u i) (hu i) (v i) (hv i)).2
        obtain ⟨h1, h2⟩ := ih _ hstep.1
        refine ⟨h1, ?_⟩
        rw [List.foldl_cons, h2, hσ_add _ _ ((Geometry.mem_baseList Lb F).1 hacc)
            ((Geometry.mem_baseList Lb F).1 (hcl (u i) (hu i) (v i) (hv i)).2),
          hσ_mul _ _ ((Geometry.mem_baseList Lb F).1 (hu i)) ((Geometry.mem_baseList Lb F).1 (hv i))]
        simp [add_assoc]
    obtain ⟨h1, h2⟩ := hfold (List.finRange (kd + 3)) z0 hz0B
    refine ⟨h1, ?_⟩
    change σ ((List.finRange (kd + 3)).foldl (fun a i => add a (mul (u i) (v i))) z0) = _
    rw [h2, hσ_zero, zero_add, dotBilin_apply]
    have hsum : ((List.finRange (kd + 3)).map fun i => σ (u i) * σ (v i)).sum =
        ∑ i : Fin (kd + 3), σ (u i) * σ (v i) := by
      rw [← Fin.sum_univ_def]
    exact hsum
  have hIncPG : ∀ P Q : Fin M, incPG P Q = true ↔ dotInc (ι P) (ιStar Q) := fun P Q => by
    rw [hstar.2 P Q, beq_iff_eq]
    change dotBaseB Lb F (cvec Lb F P) (cvecStar Q) = z0 ↔
      dotInc (Projectivization.mk K (sv σ (cvec Lb F P)) _) (Projectivization.mk K (sv σ (cvecStar Q)) _)
    rw [dotInc_mk_iff]
    obtain ⟨hmem, heval⟩ := hdot_eval _ _ (hcvec.1 P).1 (hstar.1.1 Q).1
    exact ⟨fun h => by rw [← heval, h, hσ_zero],
      fun h => hσ_inj _ _ ((Geometry.mem_baseList Lb F).1 hmem) ((Geometry.mem_baseList Lb F).1 hz0B)
        (heval.trans (h.trans hσ_zero.symm))⟩
  have hDualBij : ∀ P : Fin M, ιStar (dualBij P) = ι P := fun P => by
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hdual
    obtain ⟨c, hc0, hcv⟩ := (hproj_iff _ _ (hcvec.1 P).1 (hstar.1.1 (dualBij P)).1).1 (hdual P)
    change Projectivization.mk K (sv σ (cvecStar (dualBij P))) _ = Projectivization.mk K (sv σ (cvec Lb F P)) _
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 c hc0, hcv.symm⟩
  -- Multiplicative generator `u = σ gPrim` of `Kˣ`
  simp only [decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, List.mem_map, List.mem_range] at hprim
  obtain ⟨⟨hgB, hg0⟩, hgen⟩ := hprim
  have hσg_ne : σ gPrim ≠ 0 := fun h => hg0 (hσ_inj _ _ ((Geometry.mem_baseList Lb F).1 hgB)
    ((Geometry.mem_baseList Lb F).1 hz0B) (h.trans hσ_zero.symm))
  have hpow_eval : ∀ k : ℕ, OuterSubs.tablePow mul o1 gPrim k ∈ B ∧
      σ (OuterSubs.tablePow mul o1 gPrim k) = (σ gPrim) ^ k := fun k => by
    induction k with
    | zero => exact ⟨ho1B, by simpa [OuterSubs.tablePow] using hσ_one⟩
    | succ k ih =>
      have hmem := (hcl _ ih.1 gPrim hgB).2
      refine ⟨hmem, ?_⟩
      change σ (mul (OuterSubs.tablePow mul o1 gPrim k) gPrim) = _
      rw [hσ_mul _ _ ((Geometry.mem_baseList Lb F).1 ih.1) ((Geometry.mem_baseList Lb F).1 hgB),
        ih.2, pow_succ]
  refine ⟨hp, he, hq, hkd, hM_eq, ⟨hp⟩, σ, ι, ιStar, hD, hLineIso, hIncPG, hDualBij,
    (Geometry.mem_baseList Lb F).1 hgB, ⟨Units.mk0 (σ gPrim) hσg_ne, rfl, fun x => ?_⟩⟩
  obtain ⟨s, hs, hsx⟩ := hσ_surj (x : K)
  have hs0 : s ≠ z0 := fun h => x.ne_zero (by rw [← hsx, h, hσ_zero])
  rcases hgen s ((Geometry.mem_baseList Lb F).2 hs) with h0 | ⟨i, -, hi⟩
  · exact absurd h0 hs0
  · refine ⟨(i : ℤ), Units.ext ?_⟩
    dsimp only
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    change (σ gPrim) ^ i = (x : K)
    rw [← (hpow_eval i).2, hi, hsx]


/-- Exact soundness & validity contract of a recognized `G3Model`. -/
structure G3Model.ValidCore {f : ℤ[X]} (ℓ : Labelling f) (m : G3Model f.natDegree) [Fact m.p.Prime]
    (σ : Fin m.M → GaloisField m.p m.e)
    (ι : Fin m.M ≃ ℙ (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e))
    (ιStar : Fin m.M ≃ ℙ (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e)) : Prop where
  he : 1 ≤ m.e
  hq : m.p ^ m.e = m.q
  hd9 : 9 ≤ m.kd + 3
  h3M : 3 * m.M ≤ f.natDegree
  hB_sub : IsSubsetFamily (GalLab f ℓ) m.B_all
  hInc_nd : ((List.finRange f.natDegree).map fun r => canonFinList (m.inc r)).Nodup
  hPData : PData m.linePG m.F σ ι
  hLineIso : IsLineIso (LR m.linePG) OnLine ι
  hIncPG : ∀ P Q : Fin m.M, m.incPG P Q = true ↔ dotInc (ι P) (ιStar Q)
  hDualBij : ∀ P : Fin m.M, ιStar (m.dualBij P) = ι P
  hgPrimB : OnBase (LR m.linePG) m.F.e m.gPrim
  hPrim : ∃ u : (GaloisField m.p m.e)ˣ, (u : GaloisField m.p m.e) = σ m.gPrim ∧
    ∀ x : (GaloisField m.p m.e)ˣ, x ∈ Subgroup.zpowers u
  hT_le_Z : genGroup m.tGens ≤ genGroup m.zGens
  hZ_le_Ap : genGroup m.zGens ≤ genGroup m.aPlusGens
  hAp_le_A : genGroup m.aPlusGens ≤ genGroup m.aGens
  hT_le_G : genGroup m.tGens ≤ GalLab f ℓ
  hG_le_A : GalLab f ℓ ≤ genGroup m.aGens
  hG_not_Ap : ¬ GalLab f ℓ ≤ genGroup m.aPlusGens
  hA_sub : IsSubsetFamily (genGroup m.aGens) m.B_all
  hAct_inj : ∀ g₁ ∈ genGroup m.aGens, ∀ g₂ ∈ genGroup m.aGens,
    permOnSubsetFamily m.B_all g₁ = permOnSubsetFamily m.B_all g₂ → g₁ = g₂
  hT_SL : ∀ t ∈ genGroup m.tGens,
    ∃ h : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e),
      (h : Perm (Fin (m.kd + 3) → GaloisField m.p m.e)) ∈
        SLV (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e) ∧
      (∀ P : Fin m.M, permOnSubsetFamily m.B_all t (inl2M m.M P) =
        inl2M m.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q : Fin m.M, permOnSubsetFamily m.B_all t (inr2M m.M Q) =
        inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))
  hZ_GL : ∀ z ∈ genGroup m.zGens,
    ∃ h : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e),
      (h : Perm (Fin (m.kd + 3) → GaloisField m.p m.e)) ∈
        GLV (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e) ∧
      (∀ P : Fin m.M, permOnSubsetFamily m.B_all z (inl2M m.M P) =
        inl2M m.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q : Fin m.M, permOnSubsetFamily m.B_all z (inr2M m.M Q) =
        inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))
  hAp_GammaL : ∀ g ∈ genGroup m.aPlusGens,
    ∃ h : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e),
      (∀ P : Fin m.M, permOnSubsetFamily m.B_all g (inl2M m.M P) =
        inl2M m.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q : Fin m.M, permOnSubsetFamily m.B_all g (inr2M m.M Q) =
        inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))
  hγ_mem : m.γPerm ∈ genGroup m.aGens
  hγ_sq : m.γPerm * m.γPerm = 1
  hγ_act : (∀ P : Fin m.M, permOnSubsetFamily m.B_all m.γPerm (inl2M m.M P) = inr2M m.M (m.dualBij P)) ∧
    (∀ Q : Fin m.M, permOnSubsetFamily m.B_all m.γPerm (inr2M m.M Q) = inl2M m.M (m.dualBijInv Q))
  hdiag_mem : m.diagGen ∈ genGroup m.zGens
  hfrob_mem : m.frobGen ∈ genGroup m.aPlusGens
  hPSL_surj : ∀ h : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e),
    (h : Perm (Fin (m.kd + 3) → GaloisField m.p m.e)) ∈
      SLV (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e) →
    ∃ t ∈ genGroup m.tGens,
      (∀ P : Fin m.M, permOnSubsetFamily m.B_all t (inl2M m.M P) =
        inl2M m.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q : Fin m.M, permOnSubsetFamily m.B_all t (inr2M m.M Q) =
        inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))
  hPGammaL_surj : ∀ h : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e),
    ∃ g ∈ genGroup m.aPlusGens,
      (∀ P : Fin m.M, permOnSubsetFamily m.B_all g (inl2M m.M P) =
        inl2M m.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q : Fin m.M, permOnSubsetFamily m.B_all g (inr2M m.M Q) =
        inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))
  hdiag_act : ∀ (u : (GaloisField m.p m.e)ˣ), (u : GaloisField m.p m.e) = σ m.gPrim →
    let hD : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e) :=
      ⟨Geometry.dgPerm (i0 m.kd) u, Geometry.dgPerm_mem_Gamma (i0 m.kd) u⟩
    (∀ P : Fin m.M, permOnSubsetFamily m.B_all m.diagGen (inl2M m.M P) =
      inl2M m.M (ι.symm (projHom _ _ hD (ι P)))) ∧
    (∀ Q : Fin m.M, permOnSubsetFamily m.B_all m.diagGen (inr2M m.M Q) =
      inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL hD) (ιStar Q))))
  hfrob_act :
    let hF : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e) :=
      ⟨coordAut (m.kd + 3) (Geometry.frobAut (GaloisField m.p m.e) m.p), coordAut_mem _ _⟩
    (∀ P : Fin m.M, permOnSubsetFamily m.B_all m.frobGen (inl2M m.M P) =
      inl2M m.M (ι.symm (projHom _ _ hF (ι P)))) ∧
    (∀ Q : Fin m.M, permOnSubsetFamily m.B_all m.frobGen (inr2M m.M Q) =
      inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL hF) (ιStar Q))))
  hA_eq_join : genGroup m.aGens = genGroup m.aPlusGens ⊔ Subgroup.zpowers m.γPerm
  hΓ_N : m.e1Graph.N = f.natDegree
  hΓ_sym : ∀ u v : Fin f.natDegree,
    m.e1Graph.adj (Fin.cast hΓ_N.symm u) (Fin.cast hΓ_N.symm v) =
      m.e1Graph.adj (Fin.cast hΓ_N.symm v) (Fin.cast hΓ_N.symm u)
  hΓ_irr : ∀ u : Fin f.natDegree,
    m.e1Graph.adj (Fin.cast hΓ_N.symm u) (Fin.cast hΓ_N.symm u) = false
  hΓ_inv : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin f.natDegree,
    m.e1Graph.adj (Fin.cast hΓ_N.symm (g u)) (Fin.cast hΓ_N.symm (g v)) =
      m.e1Graph.adj (Fin.cast hΓ_N.symm u) (Fin.cast hΓ_N.symm v)
  hΓ_extract : ∃ cMin : ℕ,
    flagKExtractPure f.natDegree m.e1Graph =
      some ⟨m.M, m.hM, m.k, m.B_PG, m.B_PGstar, m.incPG, m.linePG, cMin⟩

/-- Existentially packaged validity of a recognized `G3Model`. -/
def G3Model.Valid {f : ℤ[X]} (ℓ : Labelling f) (m : G3Model f.natDegree) : Prop :=
  ∃ (_ : Fact m.p.Prime)
    (σ : Fin m.M → GaloisField m.p m.e)
    (ι : Fin m.M ≃ ℙ (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e))
    (ιStar : Fin m.M ≃ ℙ (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e)),
    G3Model.ValidCore ℓ m σ ι ιStar

end Soundness

end GaloisGroups.E2E.Primitive

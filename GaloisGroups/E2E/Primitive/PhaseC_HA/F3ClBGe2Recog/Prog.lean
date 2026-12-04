import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Interface.Contracts2
import GaloisGroups.E2E.Core.LandauProg
import GaloisGroups.E2E.Core.Primitivity
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs

/-!
# Computable Recognition Program for `F3.cl` Tensor (`b ≥ 2`) Groups

Implements the computable pipeline for `Theorem C.2` Steps 1–2 (`c2CheckC3SubfieldP` and
`f3ClBGe2RecogP`):
1. Row-slice extraction (`c2SliceGraphAt`, `c2CloseSliceBFS`, `c2RowSpacesAt`).
2. Unified parallel-slice foliation (`c2PropagateFoliation`), Cartesian coordinates
   (`c2BuildCartesianCoords`), and diagonal-slice translation recovery (`c2RecoverTransPerms`,
   `c2BuildBasisFromPerms`).
3. `𝔽_Q` recovery (`c2RecoverSliceFQ`), `A'`-basis alignment (`c2AlignFQSpaceA`), tensor-slice
   alignment with `(𝔽_Q^× / 𝔽_q^×)^{b-1}` rescaling (`c2AlignSlicesFQ`, `c2FQCosetReps`),
   and `N₁` / polar form verification (`c2CheckWInN1`, `c2RecoverPolarForm`, `c2CheckPolarInN1`).
4. Higman `G₀`-primitivity verification on `PG_Q(S_{A'})` (`c2CheckG0PrimOnProj`), Lemma B
   resolvents (`c2BuildProjBlocksAux`), and Hering `C₃` subfield check (`c2CheckC3SubfieldP`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Graph slices, parallel-slice foliations, and translation recovery -/

/-- Boolean undirected adjacency in `Γ`. -/
@[inline] def c2Adj (Γ : GraphData) (u v : Fin Γ.N) : Bool :=
  u != v && (Γ.adj u v || Γ.adj v u)

/-- Neighbor list of `u` in `Γ`. -/
def c2Nbrs (Γ : GraphData) (u : Fin Γ.N) : List (Fin Γ.N) :=
  (List.finRange Γ.N).filter fun v => c2Adj Γ u v

/-- Number of common neighbors of `u` and `v` inside `base`. -/
def c2CommonIn (Γ : GraphData) (base : List (Fin Γ.N)) (u v : Fin Γ.N) : ℕ :=
  (base.filter fun z => c2Adj Γ u z && c2Adj Γ v z).length

/-- Slice-component graph on `Fin Γ.N` restricted to `N(x)` (`u ~ u'` iff `u, u' ∈ N(x)`, `u ≠ u'`,
and `|N(x) ∩ N(u) ∩ N(u')| > thresh`). -/
def c2SliceGraphAt (Γ : GraphData) (x : Fin Γ.N) (thresh : ℕ) : GraphData :=
  let nx := c2Nbrs Γ x
  let inNx : Array Bool := Array.ofFn fun u : Fin Γ.N => c2Adj Γ x u
  ⟨Γ.N, fun u v =>
    u != v && inNx.getD u.1 false && inNx.getD v.1 false && (thresh < c2CommonIn Γ nx u v)⟩

/-- Close a slice seed `rx ⊆ N(x)` (anchored at `x`) by BFS to its affine row space `A_w(x)`. -/
def c2CloseSliceBFS (Γ : GraphData) (x : Fin Γ.N) (rx : List (Fin Γ.N)) (thresh : ℕ) :
    List (Fin Γ.N) :=
  let initVis := (x :: rx).foldl (fun (arr : Array Bool) u => arr.set! u.1 true) (Array.replicate Γ.N false)
  let rec loop : ℕ → Array Bool → List (Fin Γ.N × Fin Γ.N) → List (Fin Γ.N) → List (Fin Γ.N)
    | 0, _, _, acc => acc
    | _ + 1, _, [], acc => acc
    | fuel + 1, vis, (u, par) :: qs, acc =>
      let nu := c2Nbrs Γ u
      let sliceU := par :: nu.filter fun z => z != par && thresh < c2CommonIn Γ nu par z
      let (vis', qs', acc') := sliceU.foldl
        (fun (st : Array Bool × List (Fin Γ.N × Fin Γ.N) × List (Fin Γ.N)) z =>
          if st.1.getD z.1 false then st
          else (st.1.set! z.1 true, st.2.1 ++ [(z, u)], z :: st.2.2))
        (vis, qs, acc)
      loop fuel vis' qs' acc'
  (loop Γ.N initVis (rx.map (·, x)) (x :: rx)).reverse

/-- All `Γ`-slices at `x` of size `> 1` from `c2SliceGraphAt`. -/
def c2RootSlicesAt (Γ : GraphData) (x : Fin Γ.N) : List (List (Fin Γ.N)) :=
  let n0 := c2Nbrs Γ x
  let thresh := Nat.sqrt n0.length
  (graphComponents (c2SliceGraphAt Γ x thresh)).filter fun S => 1 < S.length

/-- All affine row spaces at `x` obtained by closing every slice at `x` via `c2CloseSliceBFS`. -/
def c2RowSpacesAt (Γ : GraphData) (x : Fin Γ.N) : List (List (Fin Γ.N)) :=
  let thresh := Nat.sqrt (c2Nbrs Γ x).length
  (c2RootSlicesAt Γ x).map fun rs => c2CloseSliceBFS Γ x rs thresh

/-- Transport one parallel row-space foliation across all of `Fin Γ.N` by BFS along `Γ`.
At an edge `x₁ ~ x₂`, if `x₂ ∈ A(x₁)` then `A(x₂) = A(x₁)`; otherwise `A(x₂)` is the unique
row space at `x₂` disjoint from `A(x₁)` such that every `u ∈ A(x₁)` has a `Γ`-neighbor in `A(x₂)`. -/
def c2PropagateFoliation (Γ : GraphData) (rsArr : Array (List (List (Fin Γ.N))))
    (src0 : Fin Γ.N) (a0 : List (Fin Γ.N)) : Option (Array (List (Fin Γ.N))) :=
  let initFol : Array (Option (List (Fin Γ.N))) := (Array.replicate Γ.N none).set! src0.1 (some a0)
  let rec bfs : ℕ → Array (Option (List (Fin Γ.N))) → List (Fin Γ.N) →
      Option (Array (Option (List (Fin Γ.N))))
    | 0, fol, [] => some fol
    | 0, _, _ :: _ => none
    | _ + 1, fol, [] => some fol
    | fuel + 1, fol, x1 :: qs =>
      match fol.getD x1.1 none with
      | none => none
      | some a1 =>
        let step := (c2Nbrs Γ x1).foldlM
          (fun (st : Array (Option (List (Fin Γ.N))) × List (Fin Γ.N)) x2 =>
            if (st.1.getD x2.1 none).isSome then some st
            else if a1.any (· == x2) then
              some (st.1.set! x2.1 (some a1), st.2 ++ [x2])
            else
              let cands := (rsArr.getD x2.1 []).filter fun S =>
                S.length == a1.length &&
                  !(S.any fun z => a1.any (· == z)) &&
                  a1.all fun u => S.any fun z => c2Adj Γ u z
              match cands with
              | [a2] => some (st.1.set! x2.1 (some a2), st.2 ++ [x2])
              | _ => none)
          (fol, qs)
        match step with
        | none => none
        | some (fol', qs') => bfs fuel fol' qs'
  match bfs Γ.N initFol [src0] with
  | none => none
  | some folArr =>
    if (List.finRange Γ.N).all fun x => (folArr.getD x.1 none).isSome then
      some (Array.ofFn fun x : Fin Γ.N => (folArr.getD x.1 none).getD [])
    else none

/-- Select `b` independent row slices at `src0` and construct Cartesian product coordinates
`Fin Γ.N → List (Fin Γ.N)` (length `b`, entry `t` in `basisSpaces[t]`). -/
def c2BuildCartesianCoords (Γ : GraphData) (rsArr : Array (List (List (Fin Γ.N))))
    (src0 : Fin Γ.N) (b m : ℕ) (aSpaces : List (List (Fin Γ.N))) :
    Option (List (List (Fin Γ.N)) × Array (List (Fin Γ.N))) :=
  let rec pick : List (List (Fin Γ.N)) →
      List (List (Fin Γ.N)) → List (Array (List (Fin Γ.N))) →
      List (Fin Γ.N) → Array Bool → Array (Option (Fin Γ.N × ℕ)) → Array (List (Fin Γ.N)) →
      Option (List (List (Fin Γ.N)) × Array (List (Fin Γ.N)))
    | _, chosen, _, span, _, _, coords =>
      if chosen.length == b then
        if span.length == Γ.N && (List.finRange Γ.N).all fun x => (coords.getD x.1 []).length == b then
          some (chosen, coords)
        else none
      else none
  -- Explicit fuel-bounded greedy loop over `aSpaces`
  let rec greedy : List (List (Fin Γ.N)) →
      List (List (Fin Γ.N)) → List (Array (List (Fin Γ.N))) →
      List (Fin Γ.N) → Array Bool → Array (Option (Fin Γ.N × ℕ)) → Array (List (Fin Γ.N)) →
      Option (List (List (Fin Γ.N)) × Array (List (Fin Γ.N)))
    | [], chosen, _, span, _, _, coords =>
      if chosen.length == b && span.length == Γ.N &&
          (List.finRange Γ.N).all fun x => (coords.getD x.1 []).length == b then
        some (chosen, coords)
      else none
    | aCand :: rest, chosen, fols, span, vis, parArr, coords =>
      if chosen.length == b then
        if span.length == Γ.N && (List.finRange Γ.N).all fun x => (coords.getD x.1 []).length == b then
          some (chosen, coords)
        else none
      else if aCand.length != m || aCand.all fun z => vis.getD z.1 false then
        greedy rest chosen fols span vis parArr coords
      else
        match c2PropagateFoliation Γ rsArr src0 aCand with
        | none => none
        | some folS =>
          let s := chosen.length
          let csArr? : Option (Array (Option (Fin Γ.N))) :=
            span.foldlM (fun csArr x =>
              if x == src0 then
                some (aCand.foldl (fun arr z => arr.set! z.1 (some z)) csArr)
              else
                match parArr.getD x.1 none with
                | none => none
                | some (par, t) =>
                  let folT := fols.getD t (Array.replicate Γ.N [])
                  let fx := folS.getD x.1 []
                  let fp := folS.getD par.1 []
                  fx.foldlM (fun arr z =>
                    let ftz := folT.getD z.1 []
                    match fp.filter fun z' => ftz.any (· == z') with
                    | [z'] =>
                      match arr.getD z'.1 none with
                      | none => none
                      | some cs => some (arr.set! z.1 (some cs))
                    | _ => none) csArr)
              (Array.replicate Γ.N none)
          match csArr? with
          | none => none
          | some csArr =>
            let updated? :=
              span.foldlM
                (fun (st : List (Fin Γ.N) × Array Bool × Array (Option (Fin Γ.N × ℕ)) × Array (List (Fin Γ.N))) x =>
                  let cx := st.2.2.2.getD x.1 []
                  let fx := folS.getD x.1 []
                  fx.foldlM (fun st' z =>
                    match csArr.getD z.1 none with
                    | none => none
                    | some csz =>
                      if z == x then
                        some (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.set! z.1 (cx ++ [src0]))
                      else if st'.2.1.getD z.1 false then none
                      else
                        some (st'.1 ++ [z], st'.2.1.set! z.1 true,
                          st'.2.2.1.set! z.1 (some (x, s)),
                          st'.2.2.2.set! z.1 (cx ++ [csz]))) st)
                (span, vis, parArr, coords)
            match updated? with
            | none => none
            | some (span', vis', par', coords') =>
              greedy rest (chosen ++ [aCand]) (fols ++ [folS]) span' vis' par' coords'
  let _ := pick
  let initVis := (Array.replicate Γ.N false).set! src0.1 true
  let initPar : Array (Option (Fin Γ.N × ℕ)) := Array.replicate Γ.N none
  let initCoords := (Array.replicate Γ.N ([] : List (Fin Γ.N))).set! src0.1 []
  match greedy aSpaces [] [] [src0] initVis initPar initCoords with
  | none => none
  | some (basisSpaces, coords) =>
    -- Verify coordinates are pairwise distinct and lie in `basisSpaces[t]`
    let allIn := (List.finRange Γ.N).all fun x =>
      let cx := coords.getD x.1 []
      cx.length == b && (List.range b).all fun t => (basisSpaces.getD t []).any (· == cx.getD t src0)
    let noDup := (List.finRange Γ.N).all fun x =>
      ((List.finRange Γ.N).filter fun y => coords.getD y.1 [] == coords.getD x.1 []).length == 1
    if allIn && noDup then some (basisSpaces, coords) else none

/-- Recover candidate translations on all `b` Cartesian factors using diagonal slices across `graphs`. -/
def c2RecoverTransPerms (Γ : GraphData) (graphs : List GraphData) (src0 : Fin Γ.N)
    (basisSpaces : List (List (Fin Γ.N))) (coordArr : Array (List (Fin Γ.N))) :
    List (Perm (Fin Γ.N)) :=
  let b := basisSpaces.length
  let m := (basisSpaces.headD []).length
  let getCoord (x : Fin Γ.N) : List (Fin Γ.N) := coordArr.getD x.1 []
  let fromCoord (c : List (Fin Γ.N)) : Option (Fin Γ.N) :=
    (List.finRange Γ.N).find? fun x => getCoord x == c
  let projOn (t : ℕ) (S : List (Fin Γ.N)) : List (Fin Γ.N) :=
    (S.map fun z => (getCoord z).getD t src0).eraseDups
  let okPermInv (π : Perm (Fin Γ.N)) : Bool :=
    graphs.all fun Γ'' =>
      if hN'' : Γ''.N = Γ.N then
        (List.finRange Γ.N).all fun x =>
          (List.finRange Γ.N).all fun y =>
            Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
              Γ''.adj (Fin.cast hN''.symm (π x)) (Fin.cast hN''.symm (π y))
      else false
  let factorPerms (t : ℕ) : List (Perm (Fin Γ.N)) :=
    let atSpace := basisSpaces.getD t []
    let permsFrom (Γ' : GraphData) : List (Perm (Fin Γ.N)) :=
      if hN : Γ'.N = Γ.N then
        let cast21 : Fin Γ'.N → Fin Γ.N := Fin.cast hN
        let cast12 : Fin Γ.N → Fin Γ'.N := Fin.cast hN.symm
        let spaces0 := (c2RowSpacesAt Γ' (cast12 src0)).map (·.map cast21)
        let diags := spaces0.filter fun D0 =>
          D0.length == m && (projOn t D0).length == m &&
            (List.range b).any fun s => s != t && (projOn s D0).length == m
        (diags.findSome? fun D0 =>
          let ps := (atSpace.filter (· != src0)).filterMap fun p =>
            let spacesP := (c2RowSpacesAt Γ' (cast12 p)).map (·.map cast21)
            let cands := spacesP.filter fun Dp =>
              Dp.length == m &&
                !(Dp.any fun z' => D0.any (· == z')) &&
                Dp.all fun z' => D0.any fun z =>
                  (List.range b).all fun k => k == t || (getCoord z').getD k src0 == (getCoord z).getD k src0
            match cands with
            | [Dp] =>
              let pairs := atSpace.filterMap fun u =>
                (D0.find? fun z => (getCoord z).getD t src0 == u).bind fun z =>
                  (Dp.find? fun z' => (List.range b).all fun k =>
                      k == t || (getCoord z').getD k src0 == (getCoord z).getD k src0).map fun z' =>
                    (u, (getCoord z').getD t src0)
              if pairs.length == m then
                let fi (u : Fin Γ.N) : Fin Γ.N :=
                  ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
                let tbl := (List.finRange Γ.N).map fun x =>
                  fromCoord ((getCoord x).mapIdx fun k v => if k == t then fi v else v)
                if tbl.all Option.isSome then
                  (c2PermOfFun Γ.N fun x => (tbl.getD x.1 none).getD x).bind fun π =>
                    if okPermInv π && π src0 == p && (List.finRange Γ.N).all fun x => π x != x then
                      some π
                    else none
                else none
              else none
            | _ => none
          if ps.length == m - 1 then some ps else none).getD []
      else []
    (graphs.findSome? fun Γ' =>
      let ps := permsFrom Γ'
      if ps.isEmpty then none else some ps).getD []
  (List.range b).flatMap factorPerms

/-- Extract a generating basis of `e` commuting order-`p` permutations from `cands`, building
bijective coordinates `vecIdx : Fin n → Fin e → ZMod p` and `idxVec : (Fin e → ZMod p) → Fin n`. -/
def c2BuildBasisFromPerms (n p e : ℕ) (hp : 2 ≤ p) (_hn : n = p ^ e) (src0 : Fin n)
    (cands : List (Perm (Fin n))) :
    Option (List (Perm (Fin n)) × (Fin n → Fin e → ZMod p) × ((Fin e → ZMod p) → Fin n)) :=
  let checkOrdP (t : Perm (Fin n)) : Bool := t != 1 && (t ^ p == 1)
  let rec greedy : List (Perm (Fin n)) → List (Perm (Fin n)) → List (Fin n) → List (Perm (Fin n))
    | [], chosen, _ => chosen.reverse
    | t :: rest, chosen, covered =>
      if chosen.length == e then chosen.reverse
      else if !checkOrdP t || !(chosen.all fun s => s * t == t * s) || covered.any (· == t src0) then
        greedy rest chosen covered
      else
        let newCov := (List.range p).flatMap fun c =>
          let tc := t ^ c
          covered.map fun x => tc x
        greedy rest (t :: chosen) newCov
  let basis := greedy cands [] [src0]
  if basis.length == e then
    let _ : NeZero p := ⟨by omega⟩
    let evalVec (v : Fin e → ZMod p) : Fin n :=
      ((List.finRange e).foldl
        (fun (π : Perm (Fin n)) i => (basis.getD i.1 1 ^ (v i).val) * π) 1) src0
    let invArr : Array (Option (Fin e → ZMod p)) :=
      (List.finRange (p ^ e)).foldl (fun arr idx =>
        let v := (zvecEquivFin p e hp).symm idx
        arr.set! (evalVec v).1 (some v)) (Array.replicate n none)
    if (List.finRange n).all fun x => (invArr.getD x.1 none).isSome then
      let vecIdx : Fin n → Fin e → ZMod p := fun x => (invArr.getD x.1 none).getD (fun _ => 0)
      let idxVec : (Fin e → ZMod p) → Fin n := evalVec
      let okBij1 := (List.finRange n).all fun x => idxVec (vecIdx x) == x
      let okBij2 := (List.finRange (p ^ e)).all fun idx =>
        let v := (zvecEquivFin p e hp).symm idx
        (List.finRange e).all fun j => vecIdx (idxVec v) j == v j
      let okZero := idxVec 0 == src0 && (List.finRange e).all fun j => vecIdx src0 j == 0
      let okAdd := (List.finRange e).all fun i =>
        let ti := basis.getD i.1 1
        (List.finRange n).all fun x =>
          let vx := vecIdx x
          let vti := vecIdx (ti x)
          (List.finRange e).all fun j =>
            vti j == vx j + (if j == i then (1 : ZMod p) else 0)
      if okBij1 && okBij2 && okZero && okAdd then some (basis, vecIdx, idxVec) else none
    else none
  else none

/-- Check `G ≤ AGL_e(p)` via `orb3` (midpoints for `p ≥ 3`) or `orb4` (parallelograms for `p = 2`). -/
def c2CheckAGL (n p e : ℕ) (vecIdx : Fin n → Fin e → ZMod p)
    (orb3 : List (List (Fin 3 ↪ Fin n)))
    (orb4? : Option (List (List (Fin 4 ↪ Fin n)))) : Bool :=
  if 3 ≤ p then
    orb3.all fun B =>
      match B with
      | [] => true
      | t0 :: _ =>
        let isMid (t : Fin 3 ↪ Fin n) : Bool :=
          let vx := vecIdx (t 0); let vy := vecIdx (t 1); let vz := vecIdx (t 2)
          (List.finRange e).all fun i => vx i + vy i == (2 : ZMod p) * vz i
        B.all fun t => isMid t == isMid t0
  else
    match orb4? with
    | none => false
    | some orb4 =>
      orb4.all fun B =>
        match B with
        | [] => true
        | t0 :: _ =>
          let isQuad (t : Fin 4 ↪ Fin n) : Bool :=
            let v0 := vecIdx (t 0); let v1 := vecIdx (t 1)
            let v2 := vecIdx (t 2); let v3 := vecIdx (t 3)
            (List.finRange e).all fun i => v0 i + v1 i + v2 i + v3 i == 0
          B.all fun t => isQuad t == isQuad t0

/-! ### Section 2: `𝔽_Q` field recovery, `A'` alignment, tensor coords, and polar forms -/

/-- Union of all `Stab_{G₀}(s1)`-orbits of size `≤ thresh` (plus `{s1}`), read from `orb3`. -/
def c2SmallOrbitUnion (n : ℕ) (orb3 : List (List (Fin 3 ↪ Fin n))) (src0 s1 : Fin n)
    (thresh : ℕ) : List (Fin n) :=
  let pts := orb3.flatMap fun B =>
    let hits := B.filter fun t => t 0 == src0 && t 1 == s1
    if !(hits.isEmpty) && hits.length ≤ thresh then hits.map fun t => t 2 else []
  (s1 :: pts).eraseDups

/-- Recover the `𝔽_Q` field structure on `W₁ = (SmallUnion(s1) ∩ a0) ∪ {src0}` via Desarguesian spread. -/
def c2RecoverSliceFQ (n p e dQ : ℕ) (_hp : 2 ≤ p) (hdQ : 1 ≤ dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n))) (src0 s1 : Fin n)
    (r0 a0 : List (Fin n)) (thresh : ℕ) :
    Option (C2FQFieldData p dQ × List (Fin n)) :=
  let w1Pts := (src0 :: (c2SmallOrbitUnion n orb3 src0 s1 thresh).filter fun u => a0.any (· == u)).eraseDups
  if w1Pts.length != p ^ dQ then none
  else
    let b0 := s1
    let restVecs := (w1Pts.filter fun u => u != src0 && u != b0).map vecIdx
    let bVecs := c2ExtractBasisZMod p e (vecIdx b0 :: restVecs)
    if bVecs.length == dQ then
      let bPts := bVecs.map idxVec
      let u2? := r0.find? fun u =>
        !(w1Pts.any (· == u)) &&
          w1Pts.all fun b => b == src0 || r0.any (· == idxVec (fun k => vecIdx b k + vecIdx u k))
      match u2? with
      | none => none
      | some u2 =>
        let w2Pts := (src0 :: (c2SmallOrbitUnion n orb3 src0 u2 thresh).filter fun u => a0.any (· == u)).eraseDups
        if w2Pts.length != p ^ dQ then none
        else
          let sumLine (bi : Fin n) : List (Fin n) :=
            let s := idxVec (fun k => vecIdx bi k + vecIdx u2 k)
            (src0 :: (c2SmallOrbitUnion n orb3 src0 s thresh).filter fun u => a0.any (· == u)).eraseDups
          let w0Line := sumLine b0
          let phiMap : List (Fin n × Fin n) := w1Pts.filterMap fun x =>
            match w2Pts.filter fun y => w0Line.any (· == idxVec (fun k => vecIdx x k + vecIdx y k)) with
            | [y] => some (x, y)
            | _ => none
          if phiMap.length != w1Pts.length then none
          else
            let phi (x : Fin n) : Fin n :=
              ((phiMap.find? fun pr => pr.1 == x).map Prod.snd).getD src0
            let lineI := bPts.map sumLine
            let mulRows? : Option (List (List (Fin dQ → ZMod p))) :=
              (List.finRange dQ).mapM fun i =>
                let li := lineI.getD i.1 []
                (List.finRange dQ).mapM fun j =>
                  let phij := phi (bPts.getD j.1 src0)
                  match w1Pts.filter fun z => li.any (· == idxVec (fun k => vecIdx z k + vecIdx phij k)) with
                  | [z] => (c2CoordsInBasisZMod p e bVecs (vecIdx z)).map fun cs => fun k => cs.getD k.1 0
                  | _ => none
            match mulRows? with
            | none => none
            | some tbl =>
              let F : C2FQFieldData p dQ :=
                { mulTable := fun i j => (tbl.getD i.1 []).getD j.1 (fun _ => 0)
                  oneVec := fun k => if k.1 == 0 then 1 else 0 }
              if c2FQCheckField p dQ hdQ F then some (F, bPts) else none
    else none

/-- Build an `𝔽_Q`-basis `{u_0, …, u_{a₀ - 1}}` of `A₀(0)` from `r0` aligned via `SmallUnion`. -/
def c2AlignFQSpaceA (n p e dQ a₀ : ℕ) (_F : C2FQFieldData p dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n))) (src0 : Fin n)
    (r0 a0 : List (Fin n)) (bPts0 : List (Fin n)) (thresh : ℕ) :
    Option (List (List (Fin n)) × (Fin n → Fin a₀ → Fin dQ → ZMod p)) :=
  let smallLine (x : Fin n) :=
    (src0 :: (c2SmallOrbitUnion n orb3 src0 x thresh).filter fun u => a0.any (· == u)).eraseDups
  let alignTo (bPtsI : List (Fin n)) (uNew : Fin n) : Option (List (Fin n)) :=
    if !(bPtsI.all fun b => r0.any (· == idxVec (fun k => vecIdx b k + vecIdx uNew k))) then none
    else
      let wNewPts := smallLine uNew
      let sumLine0 := smallLine (idxVec (fun k => vecIdx (bPtsI.getD 0 src0) k + vecIdx uNew k))
      if wNewPts.length != p ^ dQ || sumLine0.length != p ^ dQ then none
      else bPtsI.mapM fun bi =>
        match wNewPts.filter fun y => sumLine0.any (· == idxVec (fun k => vecIdx bi k + vecIdx y k)) with
        | [y] => some y
        | _ => none
  let rec build : ℕ → List (List (Fin n)) → List (Fin e → ZMod p) → List (List (Fin n))
    | 0, acc, _ => acc
    | fuel + 1, acc, spanVecs =>
      if acc.length == a₀ then acc
      else
        let r0Out := r0.filter fun u => c2RankZMod p e (spanVecs ++ [vecIdx u]) == spanVecs.length + 1
        match r0Out.findSome? fun u =>
            acc.findSome? fun bPtsI => (alignTo bPtsI u).map fun bNew => (bNew, bNew.map vecIdx) with
        | none => acc
        | some (bNew, bNewVecs) =>
          let nextSpan := c2ExtractBasisZMod p e (spanVecs ++ bNewVecs)
          if nextSpan.length == spanVecs.length + dQ then build fuel (acc ++ [bNew]) nextSpan else acc
  let basisGroups := build a₀ [bPts0] (bPts0.map vecIdx)
  let flatVecs := (basisGroups.flatMap id).map vecIdx
  if basisGroups.length != a₀ || flatVecs.length != a₀ * dQ || c2RankZMod p e flatVecs != a₀ * dQ then
    none
  else
    let toCoords (x : Fin n) :=
      (c2CoordsInBasisZMod p e flatVecs (vecIdx x)).map fun cs i j => cs.getD (i.1 * dQ + j.1) 0
    if a0.all fun x => (toCoords x).isSome then
      some (basisGroups, fun x => (toCoords x).getD (fun _ _ => 0))
    else none

/-- Align `b` basis tensor slices `basisSpaces = [A₀(0), …, A_{b-1}(0)]` to `basisGroups0` up to
unknown per-slice scalars `β_m ∈ 𝔽_Q^×`, returning raw `𝔽_p`-linear basis and coordinates. -/
def c2AlignSlicesFQ (n p e dQ a₀ b : ℕ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n))) (src0 : Fin n)
    (r0 : List (Fin n)) (basisSpaces : List (List (Fin n)))
    (basisGroups0 : List (List (Fin n))) (thresh : ℕ) :
    Option (List (Fin e → ZMod p) × (Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)) :=
  if basisSpaces.length != b then none
  else
    let b0Group := basisGroups0.getD 0 []
    let u0 := b0Group.getD 0 src0
    let w0Line := c2SmallOrbitUnion n orb3 src0 u0 thresh
    let isOrthR0 (grp : List (Fin n)) (uRef : Fin n) : Bool :=
      grp.all fun u => r0.any (· == idxVec (fun k => vecIdx u k + vecIdx uRef k))
    let alignSlice (m : ℕ) (am : List (Fin n)) : Option (List (List (Fin n))) :=
      if m == 0 then some basisGroups0
      else
        (w0Line.filter fun z => z != src0 && am.any (· == z)).head?.bind fun z0 =>
          let alignFromAnchor (anchor : Fin n) (zAnchor : Fin n) (targetGroup : List (Fin n)) :
              Option (List (Fin n)) :=
            let wt := (c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z =>
              z != src0 && am.any (· == z)
            if !(isOrthR0 targetGroup anchor) then none
            else targetGroup.mapM fun utk =>
              let wTR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx utk k + vecIdx anchor k)) thresh).filter
                fun z => z != src0 && am.any (· == z)
              match wt.filter fun ztk => wTR.any (· == idxVec (fun k => vecIdx ztk k + vecIdx zAnchor k)) with
              | [ztk] => some ztk
              | _ => none
          let mkLineGroup (u : Fin n) : List (Fin n) :=
            (c2ExtractBasisZMod p e
              (((c2SmallOrbitUnion n orb3 src0 u thresh).filter fun z =>
                z != src0 && (basisSpaces.getD 0 []).any (· == z)).map vecIdx)).map idxVec
          let orthoRef? := r0.findSome? fun ur =>
            if w0Line.any (· == ur) || !(isOrthR0 b0Group ur) then none
            else
              let wR := (c2SmallOrbitUnion n orb3 src0 ur thresh).filter fun z => z != src0 && am.any (· == z)
              let w0R := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0 k + vecIdx ur k)) thresh).filter
                fun z => z != src0 && am.any (· == z)
              match wR.filter fun zr => w0R.any (· == idxVec (fun k => vecIdx z0 k + vecIdx zr k)) with
              | [zr] => some (ur, zr)
              | _ => none
          orthoRef?.bind fun (uRef, zRef) =>
            let wz0 := (c2SmallOrbitUnion n orb3 src0 z0 thresh).filter fun z => z != src0 && am.any (· == z)
            let z0Group? := b0Group.mapM fun u0k =>
              if u0k == u0 then some z0
              else
                let wKR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0k k + vecIdx uRef k)) thresh).filter
                  fun z => z != src0 && am.any (· == z)
                match wz0.filter fun zk => wKR.any (· == idxVec (fun k => vecIdx zk k + vecIdx zRef k)) with
                | [zk] => some zk
                | _ => none
            z0Group?.bind fun z0Group => (List.finRange a₀).mapM fun i =>
              if i.1 == 0 then some z0Group
              else
                let biGroup := basisGroups0.getD i.1 []
                match alignFromAnchor u0 z0 biGroup, alignFromAnchor uRef zRef biGroup with
                | some res, _ => some res
                | _, some res => some res
                | none, none => r0.findSome? fun uMid =>
                    if !(w0Line.any (· == uMid)) && isOrthR0 b0Group uMid && isOrthR0 biGroup uMid then
                      let mGrp := mkLineGroup uMid
                      if mGrp.length != dQ then none
                      else (alignFromAnchor u0 z0 mGrp).bind fun zMGrp =>
                        alignFromAnchor uMid (zMGrp.getD 0 src0) biGroup
                    else none
    match (basisSpaces.mapIdx fun m am => (m, am)).mapM (fun pr => alignSlice pr.1 pr.2) with
    | none => none
    | some groupsAll =>
      let flatBasis := (groupsAll.flatMap fun g => g.flatMap id).map vecIdx
      if flatBasis.length != a₀ * dQ * b || flatBasis.length != e || c2RankZMod p e flatBasis != e then
        none
      else
        let coordsAll := (List.finRange n).map fun x => c2CoordsInBasisZMod p e flatBasis (vecIdx x)
        if !(coordsAll.all Option.isSome) then none
        else
          let rawTensor (x : Fin n) : Fin a₀ → Fin b → Fin dQ → ZMod p :=
            match c2CoordsInBasisZMod p e flatBasis (vecIdx x) with
            | none => fun _ _ _ => 0
            | some cs => fun i m j => cs.getD (m.1 * (a₀ * dQ) + i.1 * dQ + j.1) 0
          some (flatBasis, rawTensor)

/-- Coset representatives of `𝔽_Q^× / 𝔽_q^×` inside `Fin dQ → ZMod p` (starting with `F.oneVec`). -/
def c2FQCosetReps (p dQ f₀ : ℕ) (hp : 2 ≤ p) (F : C2FQFieldData p dQ) :
    List (Fin dQ → ZMod p) :=
  let fqBasis := c2FQSubBasis p dQ f₀ F
  let sameCoset (x y : Fin dQ → ZMod p) : Bool :=
    (c2CoordsInBasisZMod p dQ fqBasis (c2FQMul F y (c2FQInv F x))).isSome
  let allNz : List (Fin dQ → ZMod p) :=
    ((List.finRange (p ^ dQ)).map (zvecEquivFin p dQ hp).symm).filter fun x => !(c2IsZeroQ x)
  allNz.foldl (fun reps x =>
    if reps.any fun r => sameCoset r x then reps else reps ++ [x]) [F.oneVec]

/-- Enumerate all tuples of length `len` from `reps` (with size cap `cap`). -/
def c2TuplesCapped {α : Type} (reps : List α) (cap : ℕ) : ℕ → List (List α)
  | 0 => [[]]
  | len + 1 =>
    let sub := c2TuplesCapped reps cap len
    (sub.flatMap fun t => reps.map fun r => r :: t).take cap

/-- Rescale slice `m ≥ 1` of `rawTensor` by `γ_{m-1} ∈ 𝔽_Q^×`. -/
def c2ScaleTensor {n p dQ a₀ b : ℕ} (F : C2FQFieldData p dQ)
    (raw : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (gam : List (Fin dQ → ZMod p)) : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p :=
  fun x i m =>
    let c := if m.1 == 0 then F.oneVec else gam.getD (m.1 - 1) F.oneVec
    c2FQMul F c (raw x i m)

/-- Check on `orb3` that `W := π_GL(G)` preserves `𝔽_q`-lines, `A' ⊗ ⟨w⟩`-slices, and `⟨v⟩_Q ⊗ B`. -/
def c2CheckWInN1 {n p e f₀ dQ a₀ b : ℕ} (F : C2FQFieldData p dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n)))
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
  let fqBasis := c2FQSubBasis p dQ f₀ F
  let inSmallSub (x : Fin dQ → ZMod p) : Bool := (c2CoordsInBasisZMod p dQ fqBasis x).isSome
  let sameFQLineVec (u v : Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
    match (List.finRange a₀).findSome? fun i => (List.finRange b).findSome? fun m =>
        if c2IsZeroQ (u i m) then none else some (i, m) with
    | none => false
    | some (i0, m0) =>
      let ratio := c2FQMul F (v i0 m0) (c2FQInv F (u i0 m0))
      inSmallSub ratio && (List.finRange a₀).all fun i => (List.finRange b).all fun m =>
        let prod := c2FQMul F ratio (u i m); (List.finRange dQ).all fun k => prod k == v i m k
  let isRank1 (u : Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
    match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (u i m)) with
    | none => false
    | some m0 => (List.finRange b).all fun m =>
        if (List.finRange a₀).all fun i => c2IsZeroQ (u i m) then true
        else match (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i m0)) with
          | none => false
          | some i0 =>
            let ratio := c2FQMul F (u i0 m) (c2FQInv F (u i0 m0))
            inSmallSub ratio && (List.finRange a₀).all fun i =>
              let prod := c2FQMul F ratio (u i m0); (List.finRange dQ).all fun k => prod k == u i m k
  let sameASlice (u v : Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
    match (List.finRange a₀).find? fun i => (List.finRange b).any fun m => !(c2IsZeroQ (u i m)),
          (List.finRange a₀).find? fun i => (List.finRange b).any fun m => !(c2IsZeroQ (v i m)) with
    | some iu, some iv => (c2FQRref F 2 ((List.finRange b).map fun m j => if j.1 == 0 then u iu m else v iv m)).1 == 1
    | _, _ => false
  let sameBSlice (u v : Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
    match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (u i m)),
          (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (v i m)) with
    | some mu, some mv => (c2FQRref F 2 ((List.finRange a₀).map fun i j => if j.1 == 0 then u i mu else v i mv)).1 == 1
    | _, _ => false
  orb3.all fun B => match B with
    | [] => true
    | t0 :: _ =>
      let pairOf (t : Fin 3 ↪ Fin n) :=
        (toTensor (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)),
         toTensor (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)))
      let predFQ (t : Fin 3 ↪ Fin n) : Bool := let (ut, vt) := pairOf t; sameFQLineVec ut vt
      let predA (t : Fin 3 ↪ Fin n) : Bool := let (ut, vt) := pairOf t; isRank1 ut && isRank1 vt && sameASlice ut vt
      let predB (t : Fin 3 ↪ Fin n) : Bool := let (ut, vt) := pairOf t; isRank1 ut && isRank1 vt && sameBSlice ut vt
      B.all fun t => (predFQ t == predFQ t0) && (predA t == predA t0) && (predB t == predB t0)

/-- Projective `𝔽_q`-classes (`saQ`) and `𝔽_Q`-classes (`saBig`) inside `r0 ⊆ A₀(0)`. -/
def c2ProjClasses {n p dQ a₀ : ℕ} (F : C2FQFieldData p dQ) (f₀ : ℕ)
    (r0 : List (Fin n)) (coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p) :
    Option (List (List (Fin n)) × List (List (Fin n))) :=
  let fqBasis : List (Fin dQ → ZMod p) := c2FQSubBasis p dQ f₀ F
  if fqBasis.length != f₀ then none
  else
    let sameBigLine (u v : Fin a₀ → Fin dQ → ZMod p) : Bool :=
      (c2FQRref F 2 ((List.finRange a₀).map fun i j => if j.1 == 0 then u i else v i)).1 == 1
    let sameSmallLine (u v : Fin a₀ → Fin dQ → ZMod p) : Bool :=
      match (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i)) with
      | none => false
      | some i0 =>
        let ratio := c2FQMul F (v i0) (c2FQInv F (u i0))
        (c2CoordsInBasisZMod p dQ fqBasis ratio).isSome && (List.finRange a₀).all fun i =>
          let prod := c2FQMul F ratio (u i)
          (List.finRange dQ).all fun k => prod k == v i k
    let groupBy (rel : (Fin a₀ → Fin dQ → ZMod p) → (Fin a₀ → Fin dQ → ZMod p) → Bool) :
        List (List (Fin n)) :=
      r0.foldl (fun (cls : List (List (Fin n))) pt =>
        let cPt := coordsA pt
        let idx := cls.findIdx fun c => match c.head? with | none => false | some h => rel (coordsA h) cPt
        if idx < cls.length then cls.modify idx (pt :: ·) else cls ++ [[pt]]) []
    some (groupBy sameSmallLine, groupBy sameBigLine)

/-- Reconstruct the polar form (`SL`, `Sp`, `SU`, or `Ω`) on `A'`, using `e_i` and `e_0 + e_i`
perp equations in the symplectic case to guarantee 1-dimensional nullspace on every basis. -/
def c2RecoverPolarForm {n p e dQ a₀ : ℕ} (F : C2FQFieldData p dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (r0 a0 : List (Fin n)) (saQBigClasses : List (List (Fin n)))
    (coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p) (orb3 : List (List (Fin 3 ↪ Fin n)))
    (src0 : Fin n) : Option (C2PolarData p dQ a₀) :=
  if r0.length == a0.length - 1 then
    let targetSz := (p ^ dQ) ^ (a₀ - 1) - p ^ dQ
    let basisU := (List.finRange a₀).filterMap fun i => r0.find? fun u =>
      (List.finRange a₀).all fun j =>
        if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k else c2IsZeroQ (coordsA u j)
    if basisU.length != a₀ then none
    else
      let u0 := basisU.getD 0 src0
      let sumU := ((List.finRange a₀).filter (·.1 != 0)).map fun i =>
        idxVec (fun k => vecIdx u0 k + vecIdx (basisU.getD i.1 src0) k)
      let probeU := basisU ++ sumU
      let perpLists := probeU.map fun ui =>
        (orb3.filterMap fun B =>
          let hits := B.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)
          if hits.length == targetSz then some (hits.map (· 2)) else none).flatten.eraseDups
      if perpLists.all (·.isEmpty) then
        some { xType := .sl, spB := none, suH := none, omegaQ := none }
      else if perpLists.all (·.length == targetSz) then
        let nVars := a₀ * (a₀ - 1) / 2
        let varIdx (j k : ℕ) : ℕ := if j < k then j * (2 * a₀ - j - 1) / 2 + (k - j - 1) else 0
        let pairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 < ·.1)).map (j, ·)
        let eqRows : List (Fin nVars → Fin dQ → ZMod p) :=
          (probeU.zip perpLists).flatMap fun (ui, perps) =>
            let cui := coordsA ui
            (ui :: perps).map fun v varCol =>
              let cv := coordsA v
              match pairs.find? fun pr => varIdx pr.1.1 pr.2.1 == varCol.1 with
              | none => fun _ => 0
              | some (j, k) =>
                let t1 := c2FQMul F (cui j) (cv k)
                let t2 := c2FQMul F (cui k) (cv j)
                fun m => t1 m - t2 m
        match c2FQNullspace F nVars eqRows with
        | [sol] =>
          let getSol (idx : ℕ) : Fin dQ → ZMod p := if h : idx < nVars then sol ⟨idx, h⟩ else fun _ => 0
          let B : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
            if j.1 == k.1 then fun _ => 0
            else if j.1 < k.1 then getSol (varIdx j.1 k.1)
            else fun m => -(getSol (varIdx k.1 j.1) m)
          if c2IsZeroQ (c2FQDet F a₀ B) then none
          else some { xType := .sp, spB := some B, suH := none, omegaQ := none }
        | _ => none
      else none
  else
    let reps := saQBigClasses.filterMap List.head?
    let nQVars := a₀ * (a₀ + 1) / 2
    let qVarIdx (j k : ℕ) : ℕ := j * (2 * a₀ - j + 1) / 2 + (k - j)
    let qPairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)
    let qRows : List (Fin nQVars → Fin dQ → ZMod p) := reps.map fun v varCol =>
      match qPairs[varCol.1]? with
      | none => fun _ => 0
      | some (j, k) => c2FQMul F (coordsA v j) (coordsA v k)
    match c2FQNullspace F nQVars qRows with
    | [solQ] =>
      let Qmat : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
        if j.1 ≤ k.1 then
          let idx := qVarIdx j.1 k.1
          if h : idx < nQVars then solQ ⟨idx, h⟩ else fun _ => 0
        else fun _ => 0
      let polarB : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
        if j == k then fun m => (2 : ZMod p) * Qmat j j m
        else if j.1 < k.1 then Qmat j k else Qmat k j
      let evalQ (v : Fin a₀ → Fin dQ → ZMod p) : Fin dQ → ZMod p :=
        qPairs.foldl (fun acc ⟨j, k⟩ =>
          let term := c2FQMul F (Qmat j k) (c2FQMul F (v j) (v k))
          fun m => acc m + term m) (fun _ => 0)
      let okAllSing := a0.all fun v => v == src0 || (c2IsZeroQ (evalQ (coordsA v)) == r0.any (· == v))
      if c2IsZeroQ (c2FQDet F a₀ polarB) || !okAllSing then none
      else some { xType := .orth, spB := none, suH := none, omegaQ := some Qmat }
    | _ =>
      if dQ % 2 != 0 then none
      else
        let d0 := dQ / 2
        let sigma0 (x : Fin dQ → ZMod p) : Fin dQ → ZMod p := c2FQFrob F x d0
        let nHVars := a₀ * a₀ * dQ
        let symRows : List (Fin nHVars → ZMod p) := (List.finRange a₀).flatMap fun i =>
          ((List.finRange a₀).filter (i.1 ≤ ·.1)).flatMap fun j => (List.finRange dQ).map fun m col =>
            let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
            (if i' == j.1 && j' == i.1 && k' == m.1 then (1 : ZMod p) else 0) -
              (if i' == i.1 && j' == j.1 then sigma0 (fun t => if t.1 == k' then 1 else 0) m else 0)
        let evalRows : List (Fin nHVars → ZMod p) := reps.flatMap fun v => (List.finRange dQ).map fun m col =>
          let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
          if hi : i' < a₀ then if hj : j' < a₀ then
            (c2FQMul F (c2FQMul F (sigma0 (coordsA v ⟨i', hi⟩)) (fun t => if t.1 == k' then 1 else 0))
              (coordsA v ⟨j', hj⟩)) m
          else 0 else 0
        let nsH := c2NullspaceZMod p nHVars (symRows ++ evalRows)
        if nsH.length != d0 then none
        else nsH.head?.bind fun solH =>
          let Hmat : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun i j k =>
            let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < nHVars then solH ⟨idx, h⟩ else 0
          let evalH (v : Fin a₀ → Fin dQ → ZMod p) : Fin dQ → ZMod p :=
            ∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (sigma0 (v i)) (Hmat i j)) (v j)
          let okAllIso := a0.all fun v => v == src0 || (c2IsZeroQ (evalH (coordsA v)) == r0.any (· == v))
          if c2IsZeroQ (c2FQDet F a₀ Hmat) || !okAllIso then none
          else some { xType := .su, spB := none, suH := some Hmat, omegaQ := none }

/-- Check on `orb3` that `W := π_GL(G)` preserves the recovered polar form (`B`-orthogonality for
`Sp`, isotropic set for `SU`, singular set for `Ω`). -/
def c2CheckPolarInN1 {n p e f₀ dQ a₀ b : ℕ} (F : C2FQFieldData p dQ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n)))
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (polar : C2PolarData p dQ a₀) : Bool :=
  let fqBasis := c2FQSubBasis p dQ f₀ F
  let inSmallSub (x : Fin dQ → ZMod p) : Bool := (c2CoordsInBasisZMod p dQ fqBasis x).isSome
  let isRank1 (u : Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
    match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (u i m)) with
    | none => false
    | some m0 => (List.finRange b).all fun m =>
        if (List.finRange a₀).all fun i => c2IsZeroQ (u i m) then true
        else match (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i m0)) with
          | none => false
          | some i0 =>
            let ratio := c2FQMul F (u i0 m) (c2FQInv F (u i0 m0))
            inSmallSub ratio && (List.finRange a₀).all fun i =>
              let prod := c2FQMul F ratio (u i m0); (List.finRange dQ).all fun k => prod k == u i m k
  let vecAOf (u : Fin a₀ → Fin b → Fin dQ → ZMod p) : Option (Fin a₀ → Fin dQ → ZMod p) :=
    if !isRank1 u then none
    else ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (u i m))).map fun m0 i => u i m0
  match polar.xType with
  | .sl => true
  | .sp =>
    match polar.spB with
    | none => false
    | some Bmat =>
      let isPerp (t : Fin 3 ↪ Fin n) : Bool :=
        let u := toTensor (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k))
        let v := toTensor (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k))
        match vecAOf u, vecAOf v with
        | some ua, some va =>
          let val : Fin dQ → ZMod p :=
            ∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (ua i) (Bmat i j)) (va j)
          c2IsZeroQ val
        | _, _ => false
      orb3.all fun B => match B with | [] => true | t0 :: _ => B.all fun t => isPerp t == isPerp t0
  | .su =>
    match polar.suH with
    | none => false
    | some Hmat =>
      let sigma0 (x : Fin dQ → ZMod p) : Fin dQ → ZMod p := c2FQFrob F x (dQ / 2)
      let isIso (t : Fin 3 ↪ Fin n) : Bool :=
        let u := toTensor (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k))
        match vecAOf u with
        | some ua =>
          let val : Fin dQ → ZMod p :=
            ∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (sigma0 (ua i)) (Hmat i j)) (ua j)
          c2IsZeroQ val
        | none => false
      orb3.all fun B => match B with | [] => true | t0 :: _ => B.all fun t => isIso t == isIso t0
  | .orth =>
    match polar.omegaQ with
    | none => false
    | some Qmat =>
      let qPairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)
      let isSing (t : Fin 3 ↪ Fin n) : Bool :=
        let u := toTensor (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k))
        match vecAOf u with
        | some ua =>
          let val : Fin dQ → ZMod p :=
            qPairs.foldl (fun acc ⟨j, k⟩ =>
              let term := c2FQMul F (Qmat j k) (c2FQMul F (ua j) (ua k))
              fun m => acc m + term m) (fun _ => 0)
          c2IsZeroQ val
        | none => false
      orb3.all fun B => match B with | [] => true | t0 :: _ => B.all fun t => isSing t == isSing t0

/-- Build `t = 2` `G`-invariant block system `parts` of length `ptsA.length` on `O_orb`, together
with `fibArr : Array (Option ℕ)` mapping `d ∈ n0` to its exact block index. -/
def c2BuildProjBlocksAux {n p e dQ a₀ b : ℕ} (F : C2FQFieldData p dQ) (f₀ : ℕ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n))) (src0 : Fin n) (n0 : List (Fin n))
    (coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p)
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (useSmall : Bool) (ptsA : List (List (Fin n))) :
    Option (List (Fin 2 ↪ Fin n) × List (List (Fin 2 ↪ Fin n)) × Array (Option ℕ)) :=
  let fqBasis := if useSmall then c2FQSubBasis p dQ f₀ F else []
  let sameLineA (u v : Fin a₀ → Fin dQ → ZMod p) : Bool :=
    if useSmall then
      match (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i)) with
      | none => false
      | some i0 =>
        let ratio := c2FQMul F (v i0) (c2FQInv F (u i0))
        (c2CoordsInBasisZMod p dQ fqBasis ratio).isSome && (List.finRange a₀).all fun i =>
          let prod := c2FQMul F ratio (u i)
          (List.finRange dQ).all fun k => prod k == v i k
    else (c2FQRref F 2 ((List.finRange a₀).map fun i j => if j.1 == 0 then u i else v i)).1 == 1
  let tensorVecA (z : Fin n) : Option (Fin a₀ → Fin dQ → ZMod p) :=
    let tz := toTensor z
    ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (tz i m))).map fun m0 i => tz i m0
  let fibers := ptsA.map fun P =>
    let c0 := coordsA (P.headD src0)
    n0.filter fun z => match tensorVecA z with | none => false | some cz => sameLineA c0 cz
  if (fibers.map List.length).sum != n0.length || fibers.any (·.isEmpty) then none
  else
    let fibArr := (fibers.mapIdx fun idx fib => (idx, fib)).foldl (fun arr (idx, fib) =>
      fib.foldl (fun a d => a.set! d.1 (some idx)) arr) (Array.replicate n none)
    let okPart := n0.all (fun d => (fibArr.getD d.1 none).isSome) &&
      (fibers.mapIdx fun idx fib => (idx, fib)).all fun (idx, fib) =>
        fib.all fun d => fibArr.getD d.1 none == some idx
    let okOrb3 := orb3.all fun B => match B with
      | [] => true
      | t0 :: _ =>
        let fibOf (t : Fin 3 ↪ Fin n) : Option ℕ × Option ℕ :=
          (fibArr.getD (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)).1 none,
           fibArr.getD (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)).1 none)
        let sameFib (t : Fin 3 ↪ Fin n) : Bool :=
          match fibOf t with | (some j1, some j2) => j1 == j2 | _ => false
        match fibOf t0 with
        | (some _, some _) => B.all fun t => sameFib t == sameFib t0
        | _ => B.all fun t => let (f1, f2) := fibOf t; f1.isNone || f2.isNone
    if !okPart || !okOrb3 then none
    else
      let parts := fibers.map fun fib => (List.finRange n).flatMap fun x => fib.filterMap fun d =>
        let y := idxVec (fun k => vecIdx x k + vecIdx d k)
        if hne : x ≠ y then some ⟨![x, y], fun a1 a2 h => by fin_cases a1 <;> fin_cases a2 <;> simp_all [Ne.symm]⟩ else none
      some (parts.flatten, parts, fibArr)

/-- Higman primitivity test for `π_A(G₀)` on `Fin N_P` (`PG_Q(S_{A'})`): checks `2 ≤ N_P`,
transitivity via `orb2`, and connectivity of every nontrivial `G₀`-orbital graph via `orb3`. -/
def c2CheckG0PrimOnProj {n : ℕ} (src0 : Fin n) (numPts : ℕ) (fibArr : Array (Option ℕ))
    (orb2 : List (List (Fin 2 ↪ Fin n))) (orb3 : List (List (Fin 3 ↪ Fin n))) : Bool :=
  if numPts < 2 then false
  else
    let okTrans := (List.range numPts).all fun j =>
      orb2.any fun B =>
        (B.any fun t => t 0 == src0 && fibArr.getD (t 1).1 none == some 0) &&
        (B.any fun t => t 0 == src0 && fibArr.getD (t 1).1 none == some j)
    let okConn := orb3.all fun B =>
      let pairs : List (ℕ × ℕ) := B.filterMap fun t =>
        if t 0 != src0 then none
        else match fibArr.getD (t 1).1 none, fibArr.getD (t 2).1 none with
          | some i, some j => if i != j then some (i, j) else none
          | _, _ => none
      if pairs.isEmpty then true
      else
        let adjArr : Array (Array Bool) :=
          pairs.foldl (fun mat (i, j) =>
            let mat1 := mat.set! i ((mat.getD i (Array.replicate numPts false)).set! j true)
            mat1.set! j ((mat1.getD j (Array.replicate numPts false)).set! i true))
            (Array.replicate numPts (Array.replicate numPts false))
        let G_B : GraphData := ⟨numPts, fun u v => (adjArr.getD u.1 #[]).getD v.1 false⟩
        (graphComponents G_B).length == 1
    okTrans && okConn

/-! ### Section 3: Computable `GProg`s (`c2CheckC3SubfieldP` and `f3ClBGe2RecogP`) -/

/-- Verify via `ask (.subfieldChain hA)`, `Core.primTest hBig`, and `Core.factorQP` that the
recovered `C₃` block system `PG_Q(S_{A'})` coarsening `PG_q(S_A)` is primitive on `PG_Q(S_{A'})`.

Uncharged local steps: `O(deg(hA)^2 + deg(hBig)^2)` arithmetic checks, charged by `stepsLinP`. -/
def c2CheckC3SubfieldP (hA hBig : ℤ[X]) (k : ℕ) : GProg Bool := do
  let chainA ← ask (.subfieldChain hA)
  let primBig ← Core.primTest hBig
  let facBig ← Core.factorQP hBig
  let facA ← Core.factorQP hA
  stepsLinP (hA.natDegree ^ 2 + hBig.natDegree ^ 2 + 1)
  if !primBig || facBig.length != 1 || facA.length != 1 then
    pure false
  else if k == 1 then
    pure (chainA.length ≤ 2)
  else
    pure (3 ≤ chainA.length && hBig.natDegree < hA.natDegree && hA.natDegree % hBig.natDegree == 0)

/-- Computable `Theorem C.2` Steps 1–2 recognition over `ℚ`.

Uncharged local steps:
* `c2FactorPrimePower f.natDegree` and `c2Divisors dQ` (`O(n)` arithmetic);
* slice extraction, parallel-slice foliations, Cartesian coordinates, diagonal-slice translation
  recovery, `c2BuildBasisFromPerms`, `c2CheckAGL`, `c2NullspaceZMod` (`O(n^4)` vertex/edge ops,
  charged by `stepsLinP`);
* `c2RecoverSliceFQ`, `c2AlignFQSpaceA`, `c2AlignSlicesFQ`, `(𝔽_Q^× / 𝔽_q^×)^{b-1}` rescaling
  search (`< n` tuples), `c2CheckWInN1`, `c2RecoverPolarForm`, `c2CheckPolarInN1`,
  `c2BuildProjBlocksAux`, `c2CheckG0PrimOnProj` (`O(n^4 + |orb2| + |orb3| + |orb4|)` ops,
  charged by `stepsLinP`). -/
def f3ClBGe2RecogP (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (F3ClBGe2Model f.natDegree)) := do
  let n := f.natDegree
  match c2FactorPrimePower n with
  | none => pure none
  | some (p, e) =>
    if hpe : 2 ≤ p ∧ n = p ^ e ∧ 0 < e then
      let hp : 2 ≤ p := hpe.1
      let hn : n = p ^ e := hpe.2.1
      let src0 : Fin n := ⟨0, by rw [hn]; exact Nat.pow_pos (by omega)⟩
      let lBigG ← Core.landauLabP f a (n ^ 8)
      match lBigG with
      | some _ => pure none
      | none => do
      let graphs ← symOrbitalGraphsP f a
      let orb2 ← tupleOrbBoundedP f a 2 (by decide)
      let orb3 ← tupleOrbBoundedP f a 3 (by decide)
      let orb4? ← if p == 2 then do
          let o4 ← tupleOrbBoundedP f a 4 (by decide)
          pure (some o4)
        else pure none
      let orb2Len := (orb2.map List.length).sum
      let orb3Len := (orb3.map List.length).sum
      let orb4Len := match orb4? with | none => 0 | some o4 => (o4.map List.length).sum
      stepsLinP (graphs.length * (n * n * n + 1) + n * n * n * n + orb2Len + orb3Len + orb4Len + 1)
      let tryGraph (Γ : GraphData) : GProg (Option (F3ClBGe2Model n)) := do
        if hΓN : Γ.N = n then
          let castΓ : Fin Γ.N → Fin n := Fin.cast hΓN
          let castΓ' : Fin n → Fin Γ.N := Fin.cast hΓN.symm
          let src0G : Fin Γ.N := castΓ' src0
          let n0G := c2Nbrs Γ src0G
          let thresh := Nat.sqrt n0G.length
          let rSlicesG := c2RootSlicesAt Γ src0G
          if rSlicesG.length < 2 then pure none
          else
            let aSpacesG := rSlicesG.map fun rs => c2CloseSliceBFS Γ src0G rs thresh
            let m := (aSpacesG.headD []).length
            match c2LogExact p m with
            | none => pure none
            | some dA =>
              if hbCond : dA ≠ 0 ∧ e % dA = 0 ∧ 2 ≤ e / dA then
                let b := e / dA
                have hb : 2 ≤ b := hbCond.2.2
                let rsArr : Array (List (List (Fin Γ.N))) := Array.ofFn fun x => c2RowSpacesAt Γ x
                match c2BuildCartesianCoords Γ rsArr src0G b m aSpacesG with
                | none => pure none
                | some (basisSpacesG, coordArr) =>
                  let transPerms := (c2RecoverTransPerms Γ graphs src0G basisSpacesG coordArr).map
                    fun π => (finCongr hΓN).permCongr π
                  match c2BuildBasisFromPerms n p e hp hn src0 transPerms with
                  | none => pure none
                  | some (transGens, vecIdx, idxVec) =>
                    let okΓInv := graphs.all fun Γ' =>
                      if hN' : Γ'.N = n then
                        transGens.all fun t =>
                          (List.finRange n).all fun x =>
                            (List.finRange n).all fun y =>
                              Γ'.adj (Fin.cast hN'.symm x) (Fin.cast hN'.symm y) ==
                                Γ'.adj (Fin.cast hN'.symm (t x)) (Fin.cast hN'.symm (t y))
                      else false
                    let okIrredG0 := graphs.all fun Γ' =>
                      if hN' : Γ'.N = n then
                        let nbrs := c2Nbrs Γ' (Fin.cast hN'.symm src0)
                        nbrs.isEmpty || (c2NullspaceZMod p e (nbrs.map fun u => vecIdx (Fin.cast hN' u))).isEmpty
                      else false
                    if !okΓInv || !okIrredG0 || !(c2CheckAGL n p e vecIdx orb3 orb4?) then pure none
                    else
                      let basisSpaces := basisSpacesG.map (·.map castΓ)
                      let a0 := basisSpaces.getD 0 []
                      let r0 := (rSlicesG.find? fun rs =>
                        (c2CloseSliceBFS Γ src0G rs thresh).length == m &&
                          rs.all fun u => a0.any (· == castΓ u)).getD (rSlicesG.getD 0 []) |>.map castΓ
                      let n0 := n0G.map castΓ
                      match r0.head? with
                      | none => pure none
                      | some s1 =>
                        let w1Sz := ((src0 :: (c2SmallOrbitUnion n orb3 src0 s1 thresh).filter fun u =>
                          a0.any (· == u)).eraseDups).length
                        match c2LogExact p w1Sz with
                        | none => pure none
                        | some dQ =>
                          if hdQCond : 1 ≤ dQ ∧ dA % dQ = 0 then
                            have hdQ1 : 1 ≤ dQ := hdQCond.1
                            let a₀ := dA / dQ
                            if ha0 : 14 ≤ a₀ ∧ 6 * b ≤ a₀ then
                              match c2RecoverSliceFQ n p e dQ hp hdQ1 vecIdx idxVec orb3 src0 s1 r0 a0 thresh with
                              | none => pure none
                              | some (fqData, bPts0) =>
                                match c2AlignFQSpaceA n p e dQ a₀ fqData vecIdx idxVec orb3 src0 r0 a0 bPts0 thresh with
                                | none => pure none
                                | some (basisGroups0, coordsA) =>
                                  match c2AlignSlicesFQ n p e dQ a₀ b vecIdx idxVec orb3 src0 r0 basisSpaces basisGroups0 thresh with
                                  | none => pure none
                                  | some (_flatBasis, rawTensor) =>
                                    let fCands := (c2Divisors dQ).reverse
                                    let tryF (f₀ : ℕ) : GProg (Option (F3ClBGe2Model n)) :=
                                      let k := dQ / f₀
                                      if hk : dQ = k * f₀ ∧ e = dQ * a₀ * b ∧ b ≤ k * a₀ ∧ 1 ≤ f₀ ∧ 1 ≤ k then
                                        have hdQ_eq : dQ = k * f₀ := hk.1
                                        have he_eq : e = dQ * a₀ * b := hk.2.1
                                        have hbka : b ≤ k * a₀ := hk.2.2.1
                                        have hf0 : 1 ≤ f₀ := hk.2.2.2.1
                                        have hk1 : 1 ≤ k := hk.2.2.2.2
                                        if (c2FQSubBasis p dQ f₀ fqData).length != f₀ then pure none
                                        else
                                          let reps := c2FQCosetReps p dQ f₀ hp fqData
                                          let gams := c2TuplesCapped reps n (b - 1)
                                          let tryGam (gam : List (Fin dQ → ZMod p)) : GProg (Option (F3ClBGe2Model n)) := do
                                            let toTensor := c2ScaleTensor fqData rawTensor gam
                                            if !(c2CheckWInN1 (f₀ := f₀) fqData vecIdx idxVec orb3 toTensor) then
                                              pure none
                                            else
                                              match c2ProjClasses fqData f₀ r0 coordsA with
                                              | none => pure none
                                              | some (saQ, saBig) =>
                                                match c2RecoverPolarForm fqData vecIdx idxVec r0 a0 saBig coordsA orb3 src0 with
                                                | none => pure none
                                                | some polar =>
                                                  if (polar.xType != .sl && (a₀ < 26 || a₀ < 12 * b)) ||
                                                      !(c2CheckPolarInN1 (f₀ := f₀) fqData vecIdx idxVec orb3 toTensor polar) then
                                                    pure none
                                                  else
                                                    match c2BuildProjBlocksAux fqData f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor true saQ,
                                                          c2BuildProjBlocksAux fqData f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor false saBig with
                                                    | some (orbQ, partsQ, _), some (orbBig, partsBig, fibArrBig) => do
                                                      if !(c2CheckG0PrimOnProj src0 partsBig.length fibArrBig orb2 orb3) then
                                                        pure none
                                                      else
                                                        let resA? ← lemmaBResolventsP f a 2 orbQ partsQ
                                                        let resBig? ← lemmaBResolventsP f a 2 orbBig partsBig
                                                        match resA?, resBig? with
                                                        | some (_, _, hA, _), some (_, _, hBig, aBig) => do
                                                          let lHBig ← Core.landauLabP hBig aBig (hBig.natDegree ^ 8)
                                                          let okC3 ← c2CheckC3SubfieldP hA hBig k
                                                          if okC3 && lHBig.isNone then
                                                            pure (some
                                                              { p := p, e := e, hp := hp, hn := hn,
                                                                f₀ := f₀, k := k, dQ := dQ, hdQpos := hdQ1, a₀ := a₀, b := b,
                                                                hdQ := hdQ_eq, he := he_eq, hb := hb,
                                                                hbka := hbka, hf0 := hf0, hk1 := hk1,
                                                                vecIdx := vecIdx, idxVec := idxVec,
                                                                fqData := fqData, toTensor := toTensor,
                                                                polar := polar,
                                                                saQPoints := saQ, saBigPoints := saBig,
                                                                hRes := hBig, aRes := aBig,
                                                                transGens := transGens })
                                                          else pure none
                                                        | _, _ => pure none
                                                    | _, _ => pure none
                                          firstSomeM tryGam gams
                                      else pure none
                                    firstSomeM tryF fCands
                            else pure none
                          else pure none
              else pure none
        else pure none
      firstSomeM tryGraph graphs
    else pure none

section ComputabilityProg
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2PropagateFoliation
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2BuildCartesianCoords
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2RecoverTransPerms
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2BuildBasisFromPerms
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2CheckAGL
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2RecoverSliceFQ
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2AlignFQSpaceA
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2AlignSlicesFQ
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2FQCosetReps
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2CheckWInN1
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2RecoverPolarForm
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2CheckPolarInN1
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2BuildProjBlocksAux
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2CheckG0PrimOnProj
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2CheckC3SubfieldP
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2RecogP
end ComputabilityProg

end GaloisGroups.E2E.Primitive.PhaseC_HA

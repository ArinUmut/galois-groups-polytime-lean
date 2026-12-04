import Mathlib
import GaloisGroups.E2E.Core.LandauProg
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ProjCoord
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Descent
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NondegRed

/-!
# Computable Recognition Program for Family `G4` (`g4RecogCandsP`, `g4RecogP`)
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Prog`)

Defines:
- `G4Model n`: verified polar-space recognition model (type `PSp`/`PSU`/`PΩ`, ambient `PG(d-1, q)`,
  explicit coordinates, form matrix, singular-point resolvent `(h_pts, b_pts)`, equivariant subset
  family `B_pts : Fin M → List (Fin n)`, and injective incidence map `inc : Fin n → List (Fin M)`).
- `verifySingSpaceP`: Higman primitivity verification + orbital-graph `perpS` extraction +
  `buildProjPolarData?` / `verifyProjPolarB` certification on a singular-point resolvent.
- `trySingCandP`: resolvent construction via `subsetFamilyResolventP` followed by `verifySingSpaceP`.
- `g4RecogCandsP` & `g4RecogP`: full computable `G4` recognition program covering `S`, `TS_k`
  (`polarGrassDescent`), and `N_k` (`nKBlockCands`), guarded by `Core.landauLabP f a (g4Cutoff n)`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv GaloisGroups GaloisGroups.E2E

/-- Verified projective polar-space recognition model for a primitive `G4` Galois group of degree `n`. -/
structure G4Model (n : ℕ) : Type where
  M : ℕ
  perpS : Fin M → Fin M → Bool
  data : ProjPolarData M
  h_pts : ℤ[X]
  b_pts : List (ℚ × ℚ)
  B_pts : Fin M → List (Fin n)
  inc : Fin n → List (Fin M)

/-- Given a degree-`M` singular-point resolvent `(h_pts, b_pts)` and subset family `B_pts`, verify
irreducibility, Higman primitivity via `tupleOrbFastP 2` + `graphComponentsP`, extract reflexive
symmetric orbital relations `perpS`, and build/verify projective polar models via
`buildProjPolarData?` and `verifyProjPolarB`. -/
def verifySingSpaceP (f : ℤ[X]) (M : ℕ) (B_pts : Fin M → List (Fin f.natDegree))
    (h_pts : ℤ[X]) (b_pts : List (ℚ × ℚ)) : GProg (List (G4Model f.natDegree)) := do
  let n := f.natDegree
  let inc : Fin n → List (Fin M) := fun r =>
    (List.finRange M).filter fun y => decide (r ∈ B_pts y)
  if !(decide (4 ≤ M) && decide (M ≤ 6 * n) && isIncInjectiveB B_pts) then
    pure []
  else if hdeg : h_pts.natDegree = M then
    let facs ← Core.factorQP h_pts
    if facs.length != 1 then
      pure []
    else
      let castOrb (B : List (Fin 2 ↪ Fin h_pts.natDegree)) : List (Fin 2 ↪ Fin M) :=
        B.map fun ω =>
          ⟨fun i => ⟨(ω i).1, hdeg ▸ (ω i).2⟩, fun _i _j h =>
            ω.injective (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))⟩
      let orbs2_pts := ((← tupleOrbFastP h_pts b_pts 2).filter fun B => !B.isEmpty).map castOrb
      if orbs2_pts.isEmpty then
        pure []
      else
        let compsList : List (List (List (Fin M))) ←
          orbs2_pts.mapM fun O₂ => (graphComponentsP (pairOrbGraph M O₂) : GProg (List (List (Fin M))))
        if !compsList.all (fun cs => cs.length == 1) then
          pure []
        else
          let models : List (G4Model n) := orbs2_pts.flatMap fun O₂ =>
            let adj := (pairOrbGraph M O₂).adj
            let perpS : Fin M → Fin M → Bool := fun x y => (x == y) || adj x y
            (buildProjPolarData? n M perpS).filterMap fun D =>
              if verifyProjPolarB n M perpS D then
                some ⟨M, perpS, D, h_pts, b_pts, B_pts, inc⟩
              else none
          pure models
  else
    pure []

/-- Build the degree-`M` subset-family resolvent via `subsetFamilyResolventP` and run
`verifySingSpaceP`. -/
def trySingCandP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B_pts : Fin M → List (Fin f.natDegree)) : GProg (List (G4Model f.natDegree)) := do
  if !(decide (4 ≤ M) && decide (M ≤ 6 * f.natDegree) && isIncInjectiveB B_pts) then
    pure []
  else
    match ← subsetFamilyResolventP f a M B_pts with
    | none => pure []
    | some (h_pts, b_pts) => verifySingSpaceP f M B_pts h_pts b_pts

/-- Full computable `G4` candidate-model recognizer covering direct singular points `S`, totally
singular `k`-subspaces `TS_k` (`polarGrassDescent`), and non-degenerate `k`-subspaces `N_k`
(`nKBlockCands`), guarded by the Landau cutoff `g4Cutoff f.natDegree`. -/
def g4RecogCandsP (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (List (G4Model f.natDegree)) := do
  let n := f.natDegree
  if n < 4 then
    pure []
  else
    let lRes ← Core.landauLabP f a (g4Cutoff n)
    if lRes.isSome then
      pure []
    else
      -- Path 1: Direct singular-point action `S`.
      let candsS ← verifySingSpaceP f n (fun i => [i]) f a
      -- Compute `0..4`-tuple orbits on `(f, a)`.
      let o0 ← tupleOrbFastP f a 0
      let o1 ← tupleOrbFastP f a 1
      let o2 ← tupleOrbFastP f a 2
      let o3 ← tupleOrbFastP f a 3
      let o4 ← tupleOrbFastP f a 4
      -- Path 2: `TS_k` polar-Grassmann descent from each nonempty pair orbital.
      let tsCands : List (Σ M : ℕ, Fin M → List (Fin n)) :=
        (o2.filter fun B => !B.isEmpty).map fun O₂ =>
          let res := polarGrassDescent (pairOrbGraph n O₂).adj
          ⟨res.1, res.2.2⟩
      let candsTSList ← tsCands.mapM fun c => trySingCandP f a c.1 c.2
      -- Path 3: `N_k` orbital-join block reduction.
      let nkCands := nKBlockCands o0 o1 o2 o3 o4
      let candsNKList ← nkCands.mapM fun c => trySingCandP f a c.1 c.2
      pure (candsS ++ candsTSList.flatten ++ candsNKList.flatten)

/-- Top-level `G4` recognition program returning the first verified `G4Model`. -/
def g4RecogP (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Option (G4Model f.natDegree)) := do
  let cs ← g4RecogCandsP f a
  pure cs.head?

#assert_computable verifySingSpaceP trySingCandP g4RecogCandsP g4RecogP

end GaloisGroups.E2E.Primitive

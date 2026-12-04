import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineHeringBridge
import GaloisGroups.E2E.Primitive.CartProdCore.CoordTower
import GaloisGroups.E2E.Primitive.CyclotomicSLP.AffineK0
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.Bridge

set_option autoImplicit false

/-!
# Tier-1 Affine `PA` Recognition (`PhaseB_PA_Classical.AffineRecog`)

Affine component recognition for the product-action branch, reusing the compiled engines
* `CyclotomicSLP.AffineK0.mkK0AtP` (`K₀`-anchoring at an arbitrary origin `orig`),
* `SetupCore.{paLinkingIrredTestP, paThmB1CutP}` (one-point-stabilizer linking partition and
  `m ^ 10` Landau fiber cutoff on the coordinate-tower base),
* `CartProdCore.{paAnchoredPointOrbP, orbitP}` (anchor orbit and anchored point orbits),
* `ComplexA4Bridge.FamLSep.Bridge.complexA4BridgeAffQRHFreeP` (complex-label fallback).

Contents:
1. `AffinePAcData` and the two-stage pipeline `paAffineAnchorK0P`, `paAffinePAcP` that returns the
   affine component generators together with the anchor field, the linking partition of `Fin l`,
   the anchor orbit and the anchored intra-block orbits.
2. `paAffineRecogP`, which tags its output: `false` means "the affine base component on the first
   coordinate block", `true` means "the full Galois group" (obtained from the QRH-free complex
   bridge).
3. Run equations, soundness, component completeness (small component), bridge completeness (large
   component) and uniform `PolyB` cost bounds for all three programs.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.ComplexA4Bridge
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

/-! ## Section 1: Computable definitions -/

section ComputableDefs

/-- Recognition data for an affine `PA` component.  `n = f.natDegree`, `cand.l` is the number of
coordinate blocks, `cand.m` the block size. -/
structure AffinePAcData (n l m : ℕ) where
  /-- The `K₀`-anchored field at the origin `orig`. -/
  K₀ : NFData
  /-- Orbits of the `1`-point stabilizer linking graph on the blocks `Fin l`. -/
  links : List (List (Fin l))
  /-- The orbit of the anchor `orig` under the candidate translation generators. -/
  anchorOrbit : OrbList n
  /-- Anchored point orbits on the block `Fin m` fixing the anchor. -/
  anchoredOrbs : List (List (Fin m))
  /-- Generators of the affine component group on the first coordinate block. -/
  gens : List (Perm (Fin m))

/-- Output of the tagged affine recognition: either the affine base component on a block of size
`m`, or generators of the full Galois group on the labels. -/
inductive AffineRecogOut (n m : ℕ) where
  /-- Generators of the affine base component (`Perm (Fin m)` on one coordinate block). -/
  | comp (gens : List (Perm (Fin m)))
  /-- Generators of the full Galois group on the `n` labels. -/
  | full (gens : List (Perm (Fin n)))

/-- **`K₀`-anchoring at `orig` (`paAffineAnchorK0P`)**.  Charges the label scan against
`f.natDegree` and runs `mkK0AtP`. -/
def paAffineAnchorK0P (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree) :
    GProg (Option NFData) := do
  let K₀ ← mkK0AtP f a orig
  stepsLinP (a.length + 1)
  pure (some K₀)

/-- **Affine `PA` component recognition (`paAffinePAcP`)**.  Runs the anchor field, the
one-point-stabilizer linking partition, the anchor orbit, the anchored point orbits of the block `cb`
and the `m ^ 10` Landau fiber cutoff on the coordinate tower, and returns them together with the
component generators.

Uncharged local steps: `OrbList`/`List` packing, and the traversal of the linking partition
(at most `cand.l` blocks) and of the anchor orbit (at most `f.natDegree` points), charged as
`cand.l + f.natDegree` via `stepsLinP`.  The anchored orbit filtering is charged inside
`paAnchoredPointOrbP`, the orbit search inside `orbitP`, and the Landau fiber and linking engines by
their own oracles. -/
def paAffinePAcP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l) (z₀ orig : Fin f.natDegree)
    (vTransGens : List (Perm (Fin f.natDegree))) :
    GProg (Option (AffinePAcData f.natDegree cand.l cand.m)) := do
  let K₀ ← mkK0AtP f a orig
  let links ← paLinkingIrredTestP f a cand td
  let L ← orbitP vTransGens orig
  match ← paAnchoredPointOrbP f a cand td.c₀ cb z₀ with
  | none => pure none
  | some orbs =>
    match ← paThmB1CutP f a cand td with
    | none => pure none
    | some gens => do
      stepsLinP (cand.l + f.natDegree + 2)
      pure (some ⟨K₀, links, L, orbs, gens⟩)

/-- **Tagged affine `PA` recognition (`paAffineRecogP`)**.  The `comp` tag marks generators of the
affine base component on the first coordinate block, the `full` tag marks generators of the full
Galois group obtained from the QRH-free complex bridge. -/
def paAffineRecogP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l) (z₀ orig : Fin f.natDegree)
    (vTransGens : List (Perm (Fin f.natDegree))) :
    GProg (Option (AffineRecogOut f.natDegree cand.m)) := do
  match ← paAffinePAcP f a cand td cb z₀ orig vTransGens with
  | some d => pure (some (.comp d.gens))
  | none => do
    match ← complexA4BridgeAffQRHFreeP f a with
    | none => pure none
    | some gens => pure (some (.full gens))

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineAnchorK0P
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffinePAcP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineRecogP

end ComputableDefs

/-! ## Section 2: Orbit bound, run equations and cost helpers -/

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

variable {O : GOracle}

/-- The orbit of a point under a transitive generating list has full length. -/
theorem pa_orbit_length_eq_of_trans {n : ℕ} {vTransGens : List (Perm (Fin n))} {orig : Fin n}
    (htrans : ∀ v : Fin n, ∃ t ∈ genGroup vTransGens, t orig = v) :
    (orbit vTransGens orig).length = n := by
  have hall : (orbKeys (orbit vTransGens orig)).toFinset = Finset.univ := by
    ext v
    simp [mem_orbKeys_iff (oValid_orbit _ _) (orbit_closed _ _) (prefix_orbit _ _), htrans v]
  have h1 := List.toFinset_card_of_nodup (nodup_orbit vTransGens orig)
  rw [hall, Finset.card_univ, Fintype.card_fin, length_orbKeys] at h1
  exact h1.symm

/-- The orbit length never exceeds the degree. -/
theorem pa_orbit_length_le {n : ℕ} (vTransGens : List (Perm (Fin n))) (orig : Fin n) :
    (orbit vTransGens orig).length ≤ n := length_orbit_le vTransGens orig

/-- Run equation of `paAffineAnchorK0P`. -/
theorem paAffineAnchorK0P_run (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree) :
    (paAffineAnchorK0P f a orig).run O = some ((mkK0AtP f a orig).run O) := by
  simp only [paAffineAnchorK0P, Prog.run_bind, Prog.run_pure']

/-- Run equation of `paAffinePAcP` in the successful branch. -/
theorem paAffinePAcP_run_some (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l) (z₀ orig : Fin f.natDegree)
    (vTransGens : List (Perm (Fin f.natDegree))) {orbs : List (List (Fin cand.m))}
    {gens : List (Perm (Fin cand.m))}
    (ha : (paAnchoredPointOrbP f a cand td.c₀ cb z₀).run O = some orbs)
    (hb : (paThmB1CutP f a cand td).run O = some gens) :
    (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O =
      some ⟨(mkK0AtP f a orig).run O, (paLinkingIrredTestP f a cand td).run O,
        orbit vTransGens orig, orbs, gens⟩ := by
  simp only [paAffinePAcP, Prog.run_bind, ha, hb, run_stepsLinP, run_orbitP, Prog.run_pure']

/-- Run equation of `paAffinePAcP` when the anchored orbit engine fails. -/
theorem paAffinePAcP_run_none_anchored (f : ℤ[X]) (a : List (ℚ × ℚ))
    (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l)
    (z₀ orig : Fin f.natDegree) (vTransGens : List (Perm (Fin f.natDegree)))
    (ha : (paAnchoredPointOrbP f a cand td.c₀ cb z₀).run O = none) :
    (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O = none := by
  simp only [paAffinePAcP, Prog.run_bind, ha, run_stepsLinP, run_orbitP, Prog.run_pure']

/-- Run equation of `paAffinePAcP` when the Landau fiber cutoff fails. -/
theorem paAffinePAcP_run_none_base (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l) (z₀ orig : Fin f.natDegree)
    (vTransGens : List (Perm (Fin f.natDegree))) {orbs : List (List (Fin cand.m))}
    (ha : (paAnchoredPointOrbP f a cand td.c₀ cb z₀).run O = some orbs)
    (hb : (paThmB1CutP f a cand td).run O = none) :
    (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O = none := by
  simp only [paAffinePAcP, Prog.run_bind, ha, hb, run_stepsLinP, run_orbitP, Prog.run_pure']

/-- Run equation of `paAffineRecogP` in the component branch. -/
theorem paAffineRecogP_run_component (f : ℤ[X]) (a : List (ℚ × ℚ))
    (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l)
    (z₀ orig : Fin f.natDegree) (vTransGens : List (Perm (Fin f.natDegree)))
    {d : AffinePAcData f.natDegree cand.l cand.m}
    (hd : (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O = some d) :
    (paAffineRecogP f a cand td cb z₀ orig vTransGens).run O = some (.comp d.gens) := by
  simp only [paAffineRecogP, Prog.run_bind, hd, Prog.run_pure']

/-- Run equation of `paAffineRecogP` in the bridge branch. -/
theorem paAffineRecogP_run_bridge (f : ℤ[X]) (a : List (ℚ × ℚ))
    (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l)
    (z₀ orig : Fin f.natDegree) (vTransGens : List (Perm (Fin f.natDegree)))
    {gens : List (Perm (Fin f.natDegree))}
    (hnone : (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O = none)
    (hbr : (complexA4BridgeAffQRHFreeP f a).run O = some gens) :
    (paAffineRecogP f a cand td cb z₀ orig vTransGens).run O = some (.full gens) := by
  simp only [paAffineRecogP, Prog.run_bind, hnone, hbr, Prog.run_pure']

/-- Failure equation of `paAffineRecogP`. -/
theorem paAffineRecogP_run_none (f : ℤ[X]) (a : List (ℚ × ℚ))
    (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l)
    (z₀ orig : Fin f.natDegree) (vTransGens : List (Perm (Fin f.natDegree)))
    (hnone : (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O = none)
    (hbr : (complexA4BridgeAffQRHFreeP f a).run O = none) :
    (paAffineRecogP f a cand td cb z₀ orig vTransGens).run O = none := by
  simp only [paAffineRecogP, Prog.run_bind, hnone, hbr, Prog.run_pure']

/-! ## Section 3: Soundness, completeness and cost of the anchor field -/

/-- Soundness of `paAffineAnchorK0P`: the anchored field is valid, has defining polynomial `f` and
generator `ℓ orig`. -/
theorem paAffineAnchorK0P_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (orig : Fin f.natDegree) {K₀ : NFData}
    (hrun : (paAffineAnchorK0P f a orig).run O = some K₀) :
    K₀.Valid ∧ K₀.μ = f ∧ K₀.gen = (ℓ orig : ℂ) := by
  rw [paAffineAnchorK0P_run, Option.some.injEq] at hrun
  subst hrun
  exact ⟨(mkK0AtP_valid hO hg orig).1, (mkK0AtP_valid hO hg orig).2.1,
    (mkK0AtP_valid hO hg orig).2.2.1⟩

/-- Completeness of `paAffineAnchorK0P`. -/
theorem paAffineAnchorK0P_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree) :
    ∃ K₀, (paAffineAnchorK0P f a orig).run O = some K₀ :=
  ⟨_, paAffineAnchorK0P_run f a orig⟩

/-- Uniform `PolyB` cost bound for `paAffineAnchorK0P`. -/
theorem paAffineAnchorK0P_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree),
      (paAffineAnchorK0P f a orig).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kk, hKk⟩ := mkK0AtP_cost (O := O) hO hA
  obtain ⟨K0, hK0⟩ := hO.cost
  have hc : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (stepsLinP (a.length + 1)).cost O ≤ (inSize f a + 1) * (K0 * 3 ^ K0) := fun f a => by
    refine (cost_stepsLinP (O := O) hK0 (a.length + 1)).trans (Nat.mul_le_mul_right _ ?_)
    have hlen : a.length ≤ inSize f a := by
      have h1 : a.length ≤ (a.map approxSize).sum := by
        have h2 := List.length_le_sum_of_one_le (a.map approxSize) (fun i hi => by
          obtain ⟨z, -, rfl⟩ := List.mem_map.1 hi
          exact one_le_approxSize z)
        simpa only [List.length_map] using h2
      simp only [inSize, approxListSize]
      omega
    exact Nat.add_le_add_right hlen 1
  let G : ℕ → ℕ := fun X => Kk * (X + 2) ^ Kk + (X + 1) * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a orig => ?_⟩
  rw [paAffineAnchorK0P, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', Nat.add_zero]
  exact (Nat.add_le_add (hKk f a orig) (hc f a)).trans (hK (inSize f a))

/-! ## Section 4: Soundness and completeness of the affine component engine -/

/-- Soundness of `paAffinePAcP`: the anchor field is valid with generator `ℓ orig`, the linking
list is a partition of `Fin cand.l`, the anchor orbit is the orbit of `orig`, the anchored orbits
cover `Fin cand.m`, and the returned generators are exactly the affine component group on the
first block; its order is at most `cand.m ^ 10`. -/
theorem paAffinePAcP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {td : CoordTowerData f.natDegree cand}
    (htd : CoordTowerSpec ℓ td) {cb : Fin cand.l} {z₀ orig : Fin f.natDegree}
    {vTransGens : List (Perm (Fin f.natDegree))}
    {d : AffinePAcData f.natDegree cand.l cand.m}
    (hrun : (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O = some d) :
    d.K₀.Valid ∧ d.K₀.μ = f ∧ d.K₀.gen = (ℓ orig : ℂ) ∧
      (∀ B ∈ d.links, B ≠ [] ∧ B.Nodup) ∧
      (∀ c : Fin cand.l, ∃ B ∈ d.links, c ∈ B) ∧
      (∀ B₁ ∈ d.links, ∀ B₂ ∈ d.links, ∀ c : Fin cand.l, c ∈ B₁ → c ∈ B₂ → B₁ = B₂) ∧
      d.anchorOrbit = orbit vTransGens orig ∧ d.anchorOrbit.length ≤ f.natDegree ∧
      (∀ B ∈ d.anchoredOrbs, B ≠ [] ∧ B.Nodup) ∧
      (∀ x : Fin cand.m, ∃ B ∈ d.anchoredOrbs, x ∈ B) ∧
      genGroup d.gens = coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩ ∧
      Nat.card (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤
        cand.m ^ 10 := by
  obtain ⟨K₀, links, L, orbs, gens, hdc⟩ :
      ∃ K₀ links L orbs gens, d = ⟨K₀, links, L, orbs, gens⟩ :=
    ⟨d.K₀, d.links, d.anchorOrbit, d.anchoredOrbs, d.gens, rfl⟩
  subst hdc
  have hbase : ∀ (gens : List (Perm (Fin cand.m))), (paThmB1CutP f a cand td).run O = some gens →
      Nat.card (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤ cand.m ^ 10 ∧
      genGroup gens = coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩ :=
    fun gens h => paThmB1CutP_sound (O := O) (a := a) hO htd |>.1 gens h
  have hlink : (∀ B ∈ (paLinkingIrredTestP f a cand td).run O, B ≠ [] ∧ B.Nodup) ∧
      (∀ c : Fin cand.l, ∃ B ∈ (paLinkingIrredTestP f a cand td).run O, c ∈ B) ∧
      (∀ B₁ ∈ (paLinkingIrredTestP f a cand td).run O,
        ∀ B₂ ∈ (paLinkingIrredTestP f a cand td).run O,
        ∀ c : Fin cand.l, c ∈ B₁ → c ∈ B₂ → B₁ = B₂) :=
    ⟨(paLinkingIrredTestP_sound (O := O) (a := a) hO hg hle htd).2.1,
      (paLinkingIrredTestP_sound (O := O) (a := a) hO hg hle htd).2.2.1,
      (paLinkingIrredTestP_sound (O := O) (a := a) hO hg hle htd).2.2.2.1⟩
  obtain ⟨hKvalid, hKμ, hKgen, -⟩ := mkK0AtP_valid (O := O) hO hg orig
  cases ha : (paAnchoredPointOrbP f a cand td.c₀ cb z₀).run O with
  | none =>
    rw [paAffinePAcP_run_none_anchored _ _ _ _ _ _ _ _ ha] at hrun
    cases hrun
  | some orbs' =>
    cases hb : (paThmB1CutP f a cand td).run O with
    | none =>
      rw [paAffinePAcP_run_none_base _ _ _ _ _ _ _ _ ha hb] at hrun
      cases hrun
    | some gens' =>
      rw [paAffinePAcP_run_some _ _ _ _ _ _ _ _ ha hb, Option.some.injEq] at hrun
      simp only [AffinePAcData.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrun
      have hanch : (∀ B ∈ orbs', B ≠ [] ∧ B.Nodup) ∧
          (∀ x : Fin cand.m, ∃ B ∈ orbs', x ∈ B) :=
        ⟨(paAnchoredPointOrbP_sound (O := O) (a := a) hO hg hle ha).1,
          (paAnchoredPointOrbP_sound (O := O) (a := a) hO hg hle ha).2.1⟩
      exact ⟨hKvalid, hKμ, hKgen, hlink.1, hlink.2.1, hlink.2.2, rfl,
        pa_orbit_length_le vTransGens orig, hanch.1, hanch.2,
        (hbase gens' hb).2, (hbase gens' hb).1⟩

/-- Completeness of `paAffinePAcP` when the component order is at most `cand.m ^ 10`. -/
theorem paAffinePAcP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {td : CoordTowerData f.natDegree cand}
    (htd : CoordTowerSpec ℓ td) (cb : Fin cand.l) (z₀ orig : Fin f.natDegree)
    (vTransGens : List (Perm (Fin f.natDegree)))
    (hcard : Nat.card (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤
      cand.m ^ 10) :
    ∃ d, (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O = some d ∧
      genGroup d.gens = coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩ ∧
      d.anchorOrbit = orbit vTransGens orig := by
  obtain ⟨orbs, ha⟩ := paAnchoredPointOrbP_complete (O := O) (a := a) hO hg hle htd.theta_inj cb z₀
  obtain ⟨gens, hb, hgens⟩ := (paThmB1CutP_complete (O := O) (a := a) hO htd).1 hcard
  exact ⟨_, paAffinePAcP_run_some _ _ _ _ _ _ _ _ ha hb, hgens, rfl⟩

/-- Failure characterization of `paAffinePAcP`: with a valid coordinate tower the program fails
exactly when the component order exceeds the `m ^ 10` Landau cutoff. -/
theorem paAffinePAcP_none_iff (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {td : CoordTowerData f.natDegree cand}
    (htd : CoordTowerSpec ℓ td) (cb : Fin cand.l) (z₀ orig : Fin f.natDegree)
    (vTransGens : List (Perm (Fin f.natDegree))) :
    (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O = none ↔
      cand.m ^ 10 < Nat.card (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) := by
  constructor
  · intro hnone
    by_contra hgt
    push Not at hgt
    obtain ⟨d, hd, -⟩ := paAffinePAcP_complete (O := O) hO hg hle htd cb z₀ orig vTransGens hgt
    rw [hd] at hnone
    cases hnone
  · intro hgt
    obtain ⟨orbs, ha⟩ := paAnchoredPointOrbP_complete (O := O) (a := a) hO hg hle htd.theta_inj cb z₀
    exact paAffinePAcP_run_none_base _ _ _ _ _ _ _ _ ha
      ((paThmB1CutP_complete (O := O) (a := a) hO htd).2 hgt)

/-- Uniform `PolyB` cost bound for `paAffinePAcP`. -/
theorem paAffinePAcP_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    {B_td B_c₀ B_vt : ℕ → ℕ} (hB_td : PolyB B_td) (hB_c₀ : PolyB B_c₀) (hB_vt : PolyB B_vt) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
      (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l) (z₀ orig : Fin f.natDegree)
      (vTransGens : List (Perm (Fin f.natDegree))),
      (td.baseNF (⟨0, by have := cand.hl; omega⟩ : Fin cand.l)).size +
          (td.slicePoly (⟨0, by have := cand.hl; omega⟩ : Fin cand.l)).size +
          approxListSize (td.sliceApprox (⟨0, by have := cand.hl; omega⟩ : Fin cand.l)) ≤
        B_td (inSize f a) →
      bitLen td.c₀ ≤ B_c₀ (inSize f a) →
      vTransGens.length ≤ B_vt (inSize f a) →
      (paAffinePAcP f a cand td cb z₀ orig vTransGens).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kk, hKk⟩ := mkK0AtP_cost (O := O) hO hA
  obtain ⟨Kl, hKl⟩ := paLinkingIrredTestP_cost (O := O) hO hA (B_c₀ := B_c₀) hB_c₀
  obtain ⟨Ka, hKa⟩ := paAnchoredPointOrbP_cost (O := O) hO hA (B0 := B_c₀) hB_c₀
  obtain ⟨Kb, hKb⟩ := paThmB1CutP_cost (O := O) hO hA (B_td := B_td) hB_td
  obtain ⟨K0, hK0⟩ := hO.cost
  let G : ℕ → ℕ := fun X => Kk * (X + 2) ^ Kk + Kl * (X + 2) ^ Kl +
    X * (X * B_vt X * (K0 * 3 ^ K0)) + Ka * (X + 2) ^ Ka + Kb * (X + 2) ^ Kb +
    (2 * X + 2) * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a cand td cb z₀ orig vTransGens htd_sz hc0 hvt => ?_⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hl : cand.l ≤ X := (cartProdCand_mul_le cand).2.1.trans hdeg
  have hstep : O.cost (.prim .step) ≤ K0 * 3 ^ K0 := hK0 _
  have hcK : (mkK0AtP f a orig).cost O ≤ Kk * (X + 2) ^ Kk := hKk f a orig
  have hcL : (paLinkingIrredTestP f a cand td).cost O ≤ Kl * (X + 2) ^ Kl :=
    hKl f a cand td hc0
  have hcA : (paAnchoredPointOrbP f a cand td.c₀ cb z₀).cost O ≤ Ka * (X + 2) ^ Ka :=
    hKa f a cand td.c₀ cb z₀ hc0
  have hcB : (paThmB1CutP f a cand td).cost O ≤ Kb * (X + 2) ^ Kb := hKb f a cand td htd_sz
  have hcO : (orbitP vTransGens orig).cost O ≤ X * (X * B_vt X * (K0 * 3 ^ K0)) := by
    refine (cost_orbitP_le O vTransGens orig).trans (Nat.mul_le_mul hdeg ?_)
    exact Nat.mul_le_mul (Nat.mul_le_mul hdeg (hvt.trans (by omega))) hstep
  have hst : (stepsLinP (cand.l + f.natDegree + 2)).cost O ≤ (2 * X + 2) * (K0 * 3 ^ K0) := by
    refine (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ ?_)
    omega
  have hGX := hK X
  cases ha : (paAnchoredPointOrbP f a cand td.c₀ cb z₀).run O with
  | none =>
    simp only [paAffinePAcP, Prog.cost_bind, ha, run_orbitP, Prog.cost_pure', Nat.add_zero]
    dsimp only [G] at hGX
    omega
  | some orbs =>
    cases hb : (paThmB1CutP f a cand td).run O with
    | none =>
      simp only [paAffinePAcP, Prog.cost_bind, ha, hb, run_orbitP, Prog.cost_pure', Nat.add_zero]
      dsimp only [G] at hGX
      omega
    | some gens =>
      simp only [paAffinePAcP, Prog.cost_bind, ha, hb, run_orbitP, run_stepsLinP,
        Prog.cost_pure', Nat.add_zero]
      dsimp only [G] at hGX
      omega

end Proofs

/-! ## Section 5: Tagged recognition — soundness, completeness and cost -/

noncomputable section RecogProofs

variable {O : GOracle}

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

/-- Soundness of `paAffineRecogP`: the `comp` tag certifies the affine base component on the first
block, the `full` tag certifies the full Galois group. -/
theorem paAffineRecogP_sound (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {td : CoordTowerData f.natDegree cand} (htd : CoordTowerSpec ℓ td) {cb : Fin cand.l}
    {z₀ orig : Fin f.natDegree} {vTransGens : List (Perm (Fin f.natDegree))}
    {out : AffineRecogOut f.natDegree cand.m}
    (hrun : (paAffineRecogP f a cand td cb z₀ orig vTransGens).run O = some out) :
    (∀ gens, out = .comp gens →
      genGroup gens = coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ∧
    (∀ gens, out = .full gens → genGroup gens = GalLab f ℓ) := by
  cases hd : (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O with
  | some d =>
    rw [paAffineRecogP_run_component _ _ _ _ _ _ _ _ hd, Option.some.injEq] at hrun
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hgen, -⟩ :=
      paAffinePAcP_sound (O := O) hO hg hle htd hd
    rw [← hrun]
    refine ⟨?_, ?_⟩
    · intro gens h
      cases h
      exact hgen
    · intro gens h
      cases h
  | none =>
    cases hbr : (complexA4BridgeAffQRHFreeP f a).run O with
    | none =>
      rw [paAffineRecogP_run_none _ _ _ _ _ _ _ _ hd hbr] at hrun
      cases hrun
    | some gens' =>
      rw [paAffineRecogP_run_bridge _ _ _ _ _ _ _ _ hd hbr, Option.some.injEq] at hrun
      rw [← hrun]
      refine ⟨?_, ?_⟩
      · intro gens h
        cases h
      · intro gens h
        cases h
        exact complexA4BridgeAffQRHFreeP_sound hO hLit hg hbr

/-- Component completeness of `paAffineRecogP`: a small component is returned with tag `false`. -/
theorem paAffineRecogP_complete_component (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {td : CoordTowerData f.natDegree cand} (htd : CoordTowerSpec ℓ td) (cb : Fin cand.l)
    (z₀ orig : Fin f.natDegree) (vTransGens : List (Perm (Fin f.natDegree)))
    (hcard : Nat.card (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤
      cand.m ^ 10) :
    ∃ gens, (paAffineRecogP f a cand td cb z₀ orig vTransGens).run O = some (.comp gens) ∧
      genGroup gens = coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩ := by
  obtain ⟨d, hd, hgens, -⟩ :=
    paAffinePAcP_complete (O := O) hO hg hle htd cb z₀ orig vTransGens hcard
  exact ⟨d.gens, paAffineRecogP_run_component _ _ _ _ _ _ _ _ hd, hgens⟩

/-- Bridge completeness of `paAffineRecogP`: a large component falls through to the QRH-free complex
bridge, which returns the full group with tag `true`. -/
theorem paAffineRecogP_complete_bridge (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {td : CoordTowerData f.natDegree cand} (htd : CoordTowerSpec ℓ td) (cb : Fin cand.l)
    (z₀ orig : Fin f.natDegree) (vTransGens : List (Perm (Fin f.natDegree)))
    (hgt : cand.m ^ 10 <
      Nat.card (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩))
    (hpos : 0 < f.natDegree)
    (h2tr : IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 2)
    (h3tr : ¬ IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 3)
    (hnotP : f.natDegree ≤ 3481 ∨ Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 4 ∨
      ¬ ∃ (p e d : ℕ) (_ : Fact p.Prime), 1 ≤ e ∧ 3 ≤ d ∧
        ∃ ψ : Fin f.natDegree ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
          PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ (GalLab f ℓ) ∧
          tr ψ (GalLab f ℓ) ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e)) :
    ∃ gens, (paAffineRecogP f a cand td cb z₀ orig vTransGens).run O = some (.full gens) ∧
      genGroup gens = GalLab f ℓ := by
  obtain ⟨gens, hbr, hgens⟩ :=
    complexA4BridgeAffQRHFreeP_complete (O := O) hO hLit hg hpos h2tr h3tr hnotP
  have hnone : (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O = none :=
    (paAffinePAcP_none_iff (O := O) hO hg hle htd cb z₀ orig vTransGens).2 hgt
  exact ⟨gens, paAffineRecogP_run_bridge _ _ _ _ _ _ _ _ hnone hbr, hgens⟩

/-- Cost of `paAffineRecogP` is bounded by the sum of the two engines. -/
theorem paAffineRecogP_cost_le (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l) (z₀ orig : Fin f.natDegree)
    (vTransGens : List (Perm (Fin f.natDegree))) (O : GOracle) :
    (paAffineRecogP f a cand td cb z₀ orig vTransGens).cost O ≤
      (paAffinePAcP f a cand td cb z₀ orig vTransGens).cost O +
      (complexA4BridgeAffQRHFreeP f a).cost O := by
  unfold paAffineRecogP
  rw [Prog.cost_bind]
  cases hd : (paAffinePAcP f a cand td cb z₀ orig vTransGens).run O with
  | some d => simp only [hd, Prog.cost_pure', Nat.add_zero]; exact Nat.le_add_right _ _
  | none =>
    rw [Prog.cost_bind]
    cases hbr : (complexA4BridgeAffQRHFreeP f a).run O <;>
      simp only [hbr, Prog.cost_pure', Nat.add_zero, Nat.le_refl]

/-- Uniform `PolyB` cost bound for `paAffineRecogP`. -/
theorem paAffineRecogP_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    {B_td B_c₀ B_vt : ℕ → ℕ} (hB_td : PolyB B_td) (hB_c₀ : PolyB B_c₀) (hB_vt : PolyB B_vt) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
      (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l) (z₀ orig : Fin f.natDegree)
      (vTransGens : List (Perm (Fin f.natDegree))),
      (td.baseNF (⟨0, by have := cand.hl; omega⟩ : Fin cand.l)).size +
          (td.slicePoly (⟨0, by have := cand.hl; omega⟩ : Fin cand.l)).size +
          approxListSize (td.sliceApprox (⟨0, by have := cand.hl; omega⟩ : Fin cand.l)) ≤
        B_td (inSize f a) →
      bitLen td.c₀ ≤ B_c₀ (inSize f a) →
      vTransGens.length ≤ B_vt (inSize f a) →
      (paAffineRecogP f a cand td cb z₀ orig vTransGens).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kp, hKp⟩ := paAffinePAcP_cost (O := O) hO hA hB_td hB_c₀ hB_vt
  obtain ⟨Kb, hKb⟩ := complexA4BridgeAffQRHFreeP_cost (O := O) hO hA
  let G : ℕ → ℕ := fun X => Kp * (X + 2) ^ Kp + Kb * (X + 2) ^ Kb
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a cand td cb z₀ orig vTransGens htd hc0 hvt => ?_⟩
  refine (paAffineRecogP_cost_le f a cand td cb z₀ orig vTransGens O).trans ?_
  refine (Nat.add_le_add (hKp f a cand td cb z₀ orig vTransGens htd hc0 hvt) (hKb f a)).trans ?_
  exact hK (inSize f a)

end RecogProofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

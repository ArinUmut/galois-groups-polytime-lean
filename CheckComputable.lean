import GaloisGroups

/-! Computability audit: every algorithm of the end-to-end development is compiled code, so it is a
genuine algorithm. `#assert_computable` (`GaloisGroups/E2E/Interface/Computable.lean`) fails on any
definition that the compiler did not accept. Programs that take subprograms as arguments are
instantiated with computable subprograms. Run with `lake env lean CheckComputable.lean`; CI fails on
any error. -/

-- Theorem A3 (`GaloisGroups/E2E/Three`)
open GaloisGroups.E2E Polynomial Equiv

/-- `algA3` with computable subprograms. -/
def algA3Inst (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Option (List (Perm (Fin f.natDegree)))) :=
  algA3 (fun _ _ _ => pure []) (fun _ _ _ => pure []) (fun _ _ => pure (false, false))
    (fun _ _ _ => pure none) f a

/-- `thmA3Prog` with computable subprograms. -/
def thmA3Inst : TheoremA3Prog :=
  thmA3Prog (fun f => pure (f, [], [])) (fun _ _ _ => pure []) (fun _ _ _ => pure [])
    (fun _ _ => pure (false, false)) (fun _ _ _ => pure none)

-- the programs
#assert_computable algA3Inst thmA3Inst algA3 step34 step4 thmA3Prog
-- step 4: output generators and the greedy basis
#assert_computable aglGens stdGens transvPerm greedyStep greedyRun greedyBasis encode allVecs
  decode encEquiv? addW
-- step 2: giants
#assert_computable giantGens swapGens dswapGens
-- loops and tables
#assert_computable stepAll transTest fixedTest selectFlags allTriples toFinMod complTable sameOrb4
  inBlock4 quadEmb

-- The Cameron branch (`GaloisGroups/E2E/CameronGalois`)
open GaloisGroups GaloisGroups.E2E

/-- info: GaloisGroups.cameronProg is computable -/
#guard_msgs in
#assert_computable GaloisGroups.cameronProg

/-- info: GaloisGroups.structProg is computable -/
#guard_msgs in
#assert_computable GaloisGroups.structProg

/-- info: GaloisGroups.structList is computable -/
#guard_msgs in
#assert_computable GaloisGroups.structList

/-- info: GaloisGroups.repStruct is computable -/
#guard_msgs in
#assert_computable GaloisGroups.repStruct

/-- info: GaloisGroups.sortByR is computable -/
#guard_msgs in
#assert_computable GaloisGroups.sortByR

/-- info: GaloisGroups.askFHS is computable -/
#guard_msgs in
#assert_computable GaloisGroups.askFHS

/-- info: GaloisGroups.pairList is computable -/
#guard_msgs in
#assert_computable GaloisGroups.pairList

/-- info: GaloisGroups.orbitGraphData is computable -/
#guard_msgs in
#assert_computable GaloisGroups.orbitGraphData

/-- info: GaloisGroups.pairEmb is computable -/
#guard_msgs in
#assert_computable GaloisGroups.pairEmb

/-- info: GaloisGroups.structOfC is computable -/
#guard_msgs in
#assert_computable GaloisGroups.structOfC

/-- info: GaloisGroups.coordIso is computable -/
#guard_msgs in
#assert_computable GaloisGroups.coordIso

/-- info: GaloisGroups.coordInv is computable -/
#guard_msgs in
#assert_computable GaloisGroups.coordInv

/-- info: GaloisGroups.factorIsoC is computable -/
#guard_msgs in
#assert_computable GaloisGroups.factorIsoC

/-- info: GaloisGroups.recF is computable -/
#guard_msgs in
#assert_computable GaloisGroups.recF

/-- info: GaloisGroups.johnsonIsoC is computable -/
#guard_msgs in
#assert_computable GaloisGroups.johnsonIsoC

/-- info: GaloisGroups.isoOfCheckC is computable -/
#guard_msgs in
#assert_computable GaloisGroups.isoOfCheckC

/-- info: GaloisGroups.psiInv is computable -/
#guard_msgs in
#assert_computable GaloisGroups.psiInv

/-- info: GaloisGroups.famList is computable -/
#guard_msgs in
#assert_computable GaloisGroups.famList

/-- info: GaloisGroups.famEquiv is computable -/
#guard_msgs in
#assert_computable GaloisGroups.famEquiv

/-- info: GaloisGroups.outGens is computable -/
#guard_msgs in
#assert_computable GaloisGroups.outGens

/-- info: GaloisGroups.threeCycleList is computable -/
#guard_msgs in
#assert_computable GaloisGroups.threeCycleList

/-- info: GaloisGroups.threeCyclesL is computable -/
#guard_msgs in
#assert_computable GaloisGroups.threeCyclesL

/-- info: GaloisGroups.tripleList is computable -/
#guard_msgs in
#assert_computable GaloisGroups.tripleList

/-- info: GaloisGroups.liftSign is computable -/
#guard_msgs in
#assert_computable GaloisGroups.liftSign

/-- info: GaloisGroups.permOfInj is computable -/
#guard_msgs in
#assert_computable GaloisGroups.permOfInj

/-- info: GaloisGroups.injInv is computable -/
#guard_msgs in
#assert_computable GaloisGroups.injInv

/-- info: GaloisGroups.signPerm is computable -/
#guard_msgs in
#assert_computable GaloisGroups.signPerm

/-- info: GaloisGroups.thetaSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.thetaSLP

/-- info: GaloisGroups.etaSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.etaSLP

/-- info: GaloisGroups.uSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.uSLP

/-- info: GaloisGroups.wList is computable -/
#guard_msgs in
#assert_computable GaloisGroups.wList

/-- info: GaloisGroups.E2E.SExpr.toSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.SExpr.toSLP

/-- info: GaloisGroups.E2E.SExpr.emit is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.SExpr.emit

/-- info: GaloisGroups.E2E.firstSomeM is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.firstSomeM

/-- info: GaloisGroups.optBind is computable -/
#guard_msgs in
#assert_computable GaloisGroups.optBind

/-- info: GaloisGroups.tagSome is computable -/
#guard_msgs in
#assert_computable GaloisGroups.tagSome

/-- info: GaloisGroups.askFactorQ is computable -/
#guard_msgs in
#assert_computable GaloisGroups.askFactorQ

/-- info: GaloisGroups.blockTup is computable -/
#guard_msgs in
#assert_computable GaloisGroups.blockTup

/-- info: GaloisGroups.blockTup5 is computable -/
#guard_msgs in
#assert_computable GaloisGroups.blockTup5

/-- info: GaloisGroups.toEmb is computable -/
#guard_msgs in
#assert_computable GaloisGroups.toEmb

/-- info: GaloisGroups.tA is computable -/
#guard_msgs in
#assert_computable GaloisGroups.tA

/-- info: GaloisGroups.uEnum is computable -/
#guard_msgs in
#assert_computable GaloisGroups.uEnum

/-- info: GaloisGroups.blockEnum is computable -/
#guard_msgs in
#assert_computable GaloisGroups.blockEnum

/-- info: GaloisGroups.signEnum is computable -/
#guard_msgs in
#assert_computable GaloisGroups.signEnum

-- The algebraic-numerical core (`GaloisGroups/E2E/Core`)
section Core
open GaloisGroups.E2E.Core
#assert_computable caddP csubP cmulP stepsP approxP labApproxP qsubP qaddP qmulP qleP distSqP nearestStepP nearestP labelStepP matchLabelP powMulP monoP pairCheckP powQP vdmP parityP mulLinAuxP prodLinP qroundP roundListP primTest factorQP valsS injCheckP candsP resolventTestP transP giantP closeP blockP orbitsWithP tupleOrbP setOrbP stabOrbP symPolySLPP labResP landauQ landauLabP tupleList intPoly hornerR tupleSLP linSLP ratNF fNF assemble bijEquiv stabPoint resVals monicReduceC
end Core

-- Towers over Q, Theorem B, Proposition 1.3 (`GaloisGroups/E2E/TowersField`)
section TowersField
/-- info: GaloisGroups.E2E.TowersField.negList is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.negList

/-- info: GaloisGroups.E2E.TowersField.sqPoly is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.sqPoly

/-- info: GaloisGroups.E2E.TowersField.squareTestNF is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.squareTestNF

/-- info: GaloisGroups.E2E.TowersField.anySq is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.anySq

/-- info: GaloisGroups.E2E.TowersField.layerTest is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.layerTest

/-- info: GaloisGroups.E2E.TowersField.scanLayers is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.scanLayers

/-- info: GaloisGroups.E2E.TowersField.thm62cProg is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.thm62cProg

/-- info: GaloisGroups.E2E.TowersField.decodeB is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.decodeB

/-- info: GaloisGroups.E2E.TowersField.thmBProg is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.thmBProg

/-- info: GaloisGroups.E2E.TowersField.prop13Prog is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.prop13Prog

/-- info: GaloisGroups.E2E.TowersField.check13 is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.TowersField.check13
end TowersField

-- The geometry recognition (`GaloisGroups/E2E/Geometry`)
section Geometry
open GaloisGroups.E2E.Geometry
#assert_computable recogLocal
#assert_computable cstarNEB lineSizeB affK projK isPow2 y2Found y2Gens qPartner qGen qGens
#assert_computable vyB
#assert_computable affGens foundT passY
#assert_computable checkG gramB gramN bformC gensSY gensAY
#assert_computable check2 gens2 perm2 labelOf2 gramM cc coordsY2 complB sizeAt
#assert_computable recogProg
#assert_computable transvList gensA gseq gensSA gensAA tlistA
end Geometry

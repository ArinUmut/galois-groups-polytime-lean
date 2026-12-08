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

-- The number-theory programs (`GaloisGroups/E2E/NumberTheoryProg`)
section NumberTheoryProg
#assert_computable GaloisGroups.E2E.NumberTheoryProg.coeffs GaloisGroups.E2E.NumberTheoryProg.homog GaloisGroups.E2E.NumberTheoryProg.normPoly GaloisGroups.E2E.NumberTheoryProg.cinv GaloisGroups.E2E.NumberTheoryProg.cdiv GaloisGroups.E2E.NumberTheoryProg.cevalZ
  GaloisGroups.E2E.NumberTheoryProg.t2c GaloisGroups.E2E.NumberTheoryProg.ulist GaloisGroups.E2E.NumberTheoryProg.cubicL GaloisGroups.E2E.NumberTheoryProg.t3l GaloisGroups.E2E.NumberTheoryProg.t3c GaloisGroups.E2E.NumberTheoryProg.aCoef GaloisGroups.E2E.NumberTheoryProg.mCoef GaloisGroups.E2E.NumberTheoryProg.a1Coef GaloisGroups.E2E.NumberTheoryProg.quinticA GaloisGroups.E2E.NumberTheoryProg.quinticY
  GaloisGroups.E2E.NumberTheoryProg.gammaQ GaloisGroups.E2E.NumberTheoryProg.gammaExp GaloisGroups.E2E.NumberTheoryProg.coordPrec GaloisGroups.E2E.NumberTheoryProg.clampC GaloisGroups.E2E.NumberTheoryProg.coordPt
  GaloisGroups.E2E.NumberTheoryProg.digitOf GaloisGroups.E2E.NumberTheoryProg.readFun GaloisGroups.E2E.NumberTheoryProg.readoff GaloisGroups.E2E.NumberTheoryProg.actOf GaloisGroups.E2E.NumberTheoryProg.decode
  GaloisGroups.E2E.NumberTheoryProg.derivAux GaloisGroups.E2E.NumberTheoryProg.derivL GaloisGroups.E2E.NumberTheoryProg.isPrimeB GaloisGroups.E2E.NumberTheoryProg.sepModB GaloisGroups.E2E.NumberTheoryProg.rootModP GaloisGroups.E2E.NumberTheoryProg.goodPrime GaloisGroups.E2E.NumberTheoryProg.primeList
  GaloisGroups.E2E.NumberTheoryProg.phiE GaloisGroups.E2E.NumberTheoryProg.bound12 GaloisGroups.E2E.NumberTheoryProg.cMax GaloisGroups.E2E.NumberTheoryProg.coordGroups GaloisGroups.E2E.NumberTheoryProg.varOf GaloisGroups.E2E.NumberTheoryProg.phiSLP GaloisGroups.E2E.NumberTheoryProg.findStep GaloisGroups.E2E.NumberTheoryProg.findRes GaloisGroups.E2E.NumberTheoryProg.red12Fin GaloisGroups.E2E.NumberTheoryProg.red12Core GaloisGroups.E2E.NumberTheoryProg.red12Tail GaloisGroups.E2E.NumberTheoryProg.red12

#assert_computable GaloisGroups.E2E.NumberTheoryProg.modBE GaloisGroups.E2E.NumberTheoryProg.remLE GaloisGroups.E2E.NumberTheoryProg.mulMod GaloisGroups.E2E.NumberTheoryProg.powMod GaloisGroups.E2E.NumberTheoryProg.eqMod GaloisGroups.E2E.NumberTheoryProg.frobFun GaloisGroups.E2E.NumberTheoryProg.frobPerm GaloisGroups.E2E.NumberTheoryProg.resStep GaloisGroups.E2E.NumberTheoryProg.resRoots
  GaloisGroups.E2E.NumberTheoryProg.readingP GaloisGroups.E2E.NumberTheoryProg.scanPrimes GaloisGroups.E2E.NumberTheoryProg.genTest GaloisGroups.E2E.NumberTheoryProg.bound49 GaloisGroups.E2E.NumberTheoryProg.outerOut GaloisGroups.E2E.NumberTheoryProg.outerProg
end NumberTheoryProg

-- The final theorems (`GaloisGroups/E2E/Main`)
section FinalTheorems
open GaloisGroups GaloisGroups.E2E
#assert_computable divApprox prepP algA3Main capLandau aglOrder stepA6 stepA5 stepA4 stepA3 coreA
  algAWith algA4With paperAlgorithms recogMain groupOrderP algAMain paperAlgorithmsMain
  paperAlgorithmsFinal chainTest giantRelP askFactorNF
#assert_computable TowersField.thmBProg TowersField.prop13Prog TowersField.check13
end FinalTheorems

-- The outer package (`GaloisGroups/E2E/OuterSubs`)
section OuterSubs
open GaloisGroups.E2E.OuterSubs
#assert_computable modelMain coordMain
#assert_computable coordFastP coordFastAff coordFastY coordFastY2 coordFastQ
end OuterSubs

-- Primitive polynomial-time Layer 0–1 & Omega2fSLP (`GaloisGroups/E2E/Primitive`)
section PrimitiveLayer01
open GaloisGroups.E2E.Primitive

/-- `giantRelTestP` with a computable `RootStageProg`. -/
def giantRelTestPInst (K : NFData) (g : NFPoly) : GProg Bool :=
  giantRelTestP (fun K' g' _ => pure (K', g')) K g

-- RelNF
#assert_computable isIrredNFP nfSquareTestP giantRelTestP giantRelTestPInst approxNFGenP
  selectRootStepP selectRootP nearestIdx nearestIdxP assembleRel landauLabRelP

-- SymPolyNF
#assert_computable qdivP cdivP cevalPolyP cpolyScaleP cpolyAddP lagrangeInterpP discrP symPolyNFP

-- PolyTools
#assert_computable GaloisGroups.E2E.Primitive.stepAll stepsLinP stabChainP memGenP
  isSubgroupGenP eqGenP isNormalGenP normalClosureP commutatorSubgroupP derivedSubgroupP
  solvableResidualP isSolvableGenP centralizerInListP findConjugatorInListP induceOnBlocksP
  multilinearSumSLP ordered2LinearSumSLP ordered3LinearSumSLP ordered4LinearSumSLP
  checkPairSepP multilinearSepP multilinearSepFamilyP
  symOrbitalGraphsP cartesianFactorP fhsProductStructureP
  stabOrbWrapP setOrbWrapP tupleOrbBoundedP
  graphComponentsP joinPartitionsP tupleOrbitalGraphsP blockSymSLP lemmaBResolventsP
  pairCheckFastP symPolySLPFastOfApproxP labResFastP closeFastP blockFastP
  injCheckFastP orbitsWithValsFastP tupleOrbFastP

-- FrontEnd
#assert_computable frontEndP frontEndPrimP

-- Omega2fSLP
section Omega2fSLP
open GaloisGroups.E2E.Primitive.Omega2fSLP
#assert_computable berkowitzLinearDetSLP berkowitzDetSLPP
  o6mUVCandidatesP o6mTCandidatesP o6mBucketPlaceP o6mDicksonRank2Mod2P
  mProjLinearEntries mProjSLP mProjSLPP vandermondeRoundStepP vandermondeCoordRoundP
  ryserPermSLP ryserPermSLPP altFrameDetSLP altFrameDetSLPP
  flagKCommonNbrP p1CurveBoxSearchP uDet2ResolventP
end Omega2fSLP

-- PhaseA_SD
#assert_computable sdRelRecoverP sdAutP phaseASDProg sdNormalCoreGens sdQuotientReps

-- Bench
#assert_computable Bench.primEvalC Bench.mkBenchOracle Bench.runProgBench Bench.runBenchSuite

-- Main.Combinators
#assert_computable Main.orElseBranch Main.firstBranchP Main.branchWithFallbackP
  Main.primToBranchP Main.mkPrimitiveCoreProg Main.mkPrimitiveMainProg

end PrimitiveLayer01

-- Primitive polynomial-time Layer 2 foundations (`GaloisGroups/E2E/Primitive`)
section PrimitiveLayer2
open GaloisGroups.E2E.Primitive

-- CartProdCore
#assert_computable CartProdCore.vecAct CartProdCore.vecHom CartProdCore.candOfFHS
  CartProdCore.isConnectedGraphP CartProdCore.filterConnectedGraphsP
  CartProdCore.findCartCandsP CartProdCore.bestCartCand CartProdCore.paFactorizeP

-- CyclotomicSLP
#assert_computable CyclotomicSLP.cyclotomicIntPoly CyclotomicSLP.reduceModPoly
  CyclotomicSLP.cycSLPMul CyclotomicSLP.cycSLPProd CyclotomicSLP.lineCycFactor
  CyclotomicSLP.fThetaCycSLPs CyclotomicSLP.fThetaCycSLPP

-- OuterShared
#assert_computable OuterShared.ringSLPMul OuterShared.ringEmitBerkowitzCharPoly
  OuterShared.ringEmitBerkowitzDet OuterShared.ringSLPBerkowitzDet
  OuterShared.ringSLPBerkowitzDetP

-- PhaseC_HA.SharedK0
#assert_computable PhaseC_HA.mkK0P PhaseC_HA.slpRootsEvalPrec PhaseC_HA.approxSLPRootsP
  PhaseC_HA.symSepPrec PhaseC_HA.zvecToFin PhaseC_HA.finToZvec PhaseC_HA.zvecEquivFin
  PhaseC_HA.permOfTables PhaseC_HA.qRemMonic PhaseC_HA.nfTrimDeg PhaseC_HA.ratTrim

-- PhaseD_AS.CoreHelpers
#assert_computable normSubset subsetProdSLP subsetFamilyLoopP subsetFamilyResolventP
  factorOrbitsP factorOrbitsOfP grassStep verifyGrassB grassDescent algorithmGP

-- PhaseD_AS.F1
#assert_computable tripleSLP tripleLoopP validBlockPartsB verifyF1Orbit
  tryF1GraphP tryF1OrbitP f1BranchP

-- ComplexA4Bridge
#assert_computable ComplexA4Bridge.ppowPart ComplexA4Bridge.MaxPrimePowDiv
  ComplexA4Bridge.isNormalFamPB ComplexA4Bridge.dispatchBranch
  ComplexA4Bridge.recogMainTripleP ComplexA4Bridge.mkAlpha0NF
#assert_computable ComplexA4Bridge.cyclotomicList ComplexA4Bridge.cyclotomicZ
  ComplexA4Bridge.SLPArena.embedSLP ComplexA4Bridge.SLPArena.emitLinComb
  ComplexA4Bridge.SLPArena.emitHorner ComplexA4Bridge.arenaBerkowitz
#assert_computable ComplexA4Bridge.p1ResSLP ComplexA4Bridge.vdmCurveAt
  ComplexA4Bridge.pairCheckResP ComplexA4Bridge.vdmBoxScanP
  ComplexA4Bridge.p1VandermondeSepP ComplexA4Bridge.p1OuterP
#assert_computable ComplexA4Bridge.cosetsP ComplexA4Bridge.solveViaAlpha0P
  ComplexA4Bridge.cyclicPolyProdSLP
#assert_computable ComplexA4Bridge.famYSet ComplexA4Bridge.famYFam ComplexA4Bridge.famYSepP

-- WreathLift (GroupHelpers, NormalChain, LinearAndPolyHelpers)
#assert_computable bfsTransversalP pointStabStepP pointStabChainP
  checkOrbitalBlockP findBlockSystemP
#assert_computable derivedChainAuxP peelAbelianPrimeP refineAbelianStepP
  findMinimalNormalChainP
#assert_computable modPRankSolveP modPKernelBasisP qevalCP nfPolyEvalAtP
  interpQPolyP roundNFPolyP

-- CyclotomicSLP.AffineK0
#assert_computable CyclotomicSLP.mkK0AtP CyclotomicSLP.varSLP CyclotomicSLP.shiftGate
  CyclotomicSLP.nonEmptySLP CyclotomicSLP.combineAddScale CyclotomicSLP.combineSLPTuple
  CyclotomicSLP.approxSLPsAtP CyclotomicSLP.pairApproxSepP CyclotomicSLP.slpTupleSepK
  CyclotomicSLP.sepTestSLPsP CyclotomicSLP.firstSomeM CyclotomicSLP.combineSepSLPsP
  CyclotomicSLP.solveAffineOuterK0P CyclotomicSLP.solveAffineOuterSingleK0P

-- ComplexA4Bridge.FamLSep
#assert_computable ComplexA4Bridge.powFeN ComplexA4Bridge.famLSet ComplexA4Bridge.famLFam
  ComplexA4Bridge.lineEquivB ComplexA4Bridge.canonLineRep ComplexA4Bridge.lineReps
  ComplexA4Bridge.linePt ComplexA4Bridge.powGates ComplexA4Bridge.powVarSLP
  ComplexA4Bridge.powBase ComplexA4Bridge.famLLinePoly ComplexA4Bridge.famLCycPoly
  ComplexA4Bridge.famLFZ ComplexA4Bridge.famLThetaAt ComplexA4Bridge.box5Quints
  ComplexA4Bridge.pairCheckAlpha0P ComplexA4Bridge.scan5Aux ComplexA4Bridge.famLBoxScanP
  ComplexA4Bridge.famLSepP ComplexA4Bridge.complexA4BridgeAffQRHFreeP

-- OuterShared.TschirnhausBase
#assert_computable OuterShared.cdivQ OuterShared.qpolyAddScale OuterShared.qpolyMulLinear
  OuterShared.lagrangeBasis OuterShared.lagrangeCoeffsQ OuterShared.mapIdxFrom
  OuterShared.sumVarsSLP OuterShared.relocGate OuterShared.embedSLPInState
  OuterShared.embedList OuterShared.substSLP OuterShared.composeSLPs
  OuterShared.vdmCoordExpr OuterShared.hornerPolyExpr OuterShared.buildVandermondeEvalSLP
  OuterShared.mProjRingEntries OuterShared.argmaxSqNormGo OuterShared.argmaxSqNorm
  OuterShared.vandermondeSeqRoundP OuterShared.composeTschirnhausSLPs
  OuterShared.mProjTschirnhausPrecBound OuterShared.mProjTschirnhausP

-- OuterShared.ChebCert
#assert_computable OuterShared.resRootsBound OuterShared.certReadingP OuterShared.cert2LoopP
  OuterShared.cyclicNormalChebCertP OuterShared.chebCertBound

-- PhaseD_AS.G5
#assert_computable edgeParaGraph pairOrbGraph isSelfPairedOrb2 isBaryParaOrb4
  buildDomClasses buildPerpRel buildLineRel findSympPairsLoop findSympPairs?
  collinFin stdSympFin addVecFin smulVecFin onLineFin verifyFieldTableB
  sympFrameOfPairs buildSympFromPairs buildSympSpaceData? verifySympSpaceB
  findPointOfVec sympTransvOnM powFin isFieldAutTableB findFieldAuts frobOnM
  liftPermViaInc? tryG5SpaceP tryG5PairP f2Q_G5BranchP

-- CartProdCore.CoordTowerBase & CoordTower
#assert_computable CartProdCore.castFin? CartProdCore.resFactorWithOrbitsP
  CartProdCore.firstSomeLabResP CartProdCore.coordFiber CartProdCore.coordFiberE
  CartProdCore.coordFiberSLP CartProdCore.coordTopE CartProdCore.coordTopSLP
  CartProdCore.coordRootRadius CartProdCore.coordBlockEnum CartProdCore.coordConjPairs
  CartProdCore.findFiberResP CartProdCore.findTopResP CartProdCore.buildCoordTowerBaseP
  CartProdCore.resFactorOrbitsP CartProdCore.filterFinOrbs CartProdCore.firstSomeOrbitsFilterP
  CartProdCore.coordTupleEnum CartProdCore.coordTupleE CartProdCore.coordTupleSLP
  CartProdCore.paCoordTupleOrbP CartProdCore.coordAnchEnum CartProdCore.coordAnchE
  CartProdCore.coordAnchSLP CartProdCore.paAnchoredPointOrbP CartProdCore.paIntraBlockOrbP

-- PhaseC_HA.F3ClB1Recog (FieldOps, OrthForm, UnitaryForm, Prog)
#assert_computable PhaseC_HA.FFOps.sub PhaseC_HA.FFOps.div PhaseC_HA.FFOps.pow
  PhaseC_HA.checkFieldOps PhaseC_HA.zmod2Ops PhaseC_HA.ffScaleVec PhaseC_HA.ffSubScaledVec
  PhaseC_HA.firstNonzeroCol PhaseC_HA.insertRREF PhaseC_HA.matRank PhaseC_HA.extractNullVec
  PhaseC_HA.pairsOrth PhaseC_HA.orthRow PhaseC_HA.qMatOfVec PhaseC_HA.evalQuadMat
  PhaseC_HA.polarRows PhaseC_HA.solveOrthForm?
  PhaseC_HA.checkFrobAut PhaseC_HA.strictPairs PhaseC_HA.hermRow PhaseC_HA.hMatOfVec
  PhaseC_HA.evalHermMat PhaseC_HA.hermRows PhaseC_HA.solveUnitaryForm?
  PhaseC_HA.smallestDivAux PhaseC_HA.stripPowAux PhaseC_HA.factorPrimePow? PhaseC_HA.divisorsOf
  PhaseC_HA.vecToNat PhaseC_HA.natToVec PhaseC_HA.buildUncoord? PhaseC_HA.mkGensV
  PhaseC_HA.affOnLineB PhaseC_HA.extractAffGeom3? PhaseC_HA.singlesInSortedOrb
  PhaseC_HA.mkWFromO4 PhaseC_HA.checksBool PhaseC_HA.allOrb4Preserved
  PhaseC_HA.extractAffGeom2? PhaseC_HA.g0OrbitOf PhaseC_HA.candidateOrbits
  PhaseC_HA.tryAllCands? PhaseC_HA.recogLocalWork PhaseC_HA.f3ClB1RecogP

-- PhaseA_TW_HC_CD.ProductAlgebraBase & PhaseB_PA_Cameron_F1.F1Algebra
#assert_computable PhaseA_TW_HC_CD.wrOfProductForm
  PhaseB_PA_Cameron_F1.finMulEquiv PhaseB_PA_Cameron_F1.deletePtEquiv

-- PhaseC_HA.F3Alt (Model, SliceRecog, OuterSLP, CertAcV, B1Recog, OuterCert, B1Branch, BGe2Step, BGe2Tree, BGe2Recog, BGe2Branch)
#assert_computable PhaseC_HA.altDim PhaseC_HA.liftAltVec PhaseC_HA.projAltVec PhaseC_HA.rootVecA
  PhaseC_HA.matToVec PhaseC_HA.vecToMat PhaseC_HA.tensorVec PhaseC_HA.permActA PhaseC_HA.tensorActVec
  PhaseC_HA.modelTransPerm PhaseC_HA.modelLinPerm PhaseC_HA.modelLinPermB1 PhaseC_HA.conjPermVia
  PhaseC_HA.gAdj PhaseC_HA.checkGraphIso PhaseC_HA.commonNbrs PhaseC_HA.nbrList PhaseC_HA.heavyAdj
  PhaseC_HA.heavySliceCompsFrom PhaseC_HA.heavySliceComps PhaseC_HA.modelGraphOfGenList
  PhaseC_HA.genW2Tensor PhaseC_HA.genW2P2 PhaseC_HA.genW2Odd PhaseC_HA.primePowerDecomp
  PhaseC_HA.matMulZMod PhaseC_HA.isIdMatZMod PhaseC_HA.finToMatZMod PhaseC_HA.allGLB
  PhaseC_HA.isBasisMatZMod PhaseC_HA.lookupVertex
  PhaseC_HA.basisPair PhaseC_HA.heavyCompOf PhaseC_HA.checkRookTable PhaseC_HA.reconRookSlice
  PhaseC_HA.reconJ2Slice PhaseC_HA.reconSliceCore PhaseC_HA.twoOther PhaseC_HA.oneOther
  PhaseC_HA.slpSepK PhaseC_HA.checkSLPsDistinctP PhaseC_HA.idMatZMod PhaseC_HA.nzBVecs
  PhaseC_HA.allGLBIdFirst PhaseC_HA.outerPairs PhaseC_HA.starVecs PhaseC_HA.etaSExpr
  PhaseC_HA.deltaASExpr PhaseC_HA.asymOrbitA PhaseC_HA.sigSExpr PhaseC_HA.outerSLPE
  PhaseC_HA.findD0P PhaseC_HA.findD1P PhaseC_HA.findLambdaP PhaseC_HA.modelTransGens
  PhaseC_HA.modelAcGens PhaseC_HA.liftOuterPerm
  PhaseC_HA.acvParamsOk PhaseC_HA.nonzeroBVecs PhaseC_HA.mkTripleEmb PhaseC_HA.buildAcTupleBlocks
  PhaseC_HA.certAcVP PhaseC_HA.buildPOutGeneralP
  PhaseC_HA.paraUniqueCand PhaseC_HA.stepSameSlice PhaseC_HA.expandSliceTree PhaseC_HA.invTableFin
  PhaseC_HA.reconB1FromSlice PhaseC_HA.reconPGe5B1 PhaseC_HA.f3AltB1ModelP PhaseC_HA.f3AltB1P
  PhaseC_HA.finTraverse PhaseC_HA.blockToIdx PhaseC_HA.idxToBlock PhaseC_HA.stepCrossSliceScore
  PhaseC_HA.stepCrossSliceUniqueHigh PhaseC_HA.stepCrossSliceHelperOk
  PhaseC_HA.stepCrossSliceDispatch PhaseC_HA.stepCrossSliceTryOrient PhaseC_HA.stepCrossSlice
  PhaseC_HA.expandLayerLoop PhaseC_HA.expandLayer PhaseC_HA.expandMultiTree
  PhaseC_HA.buildIndepSlices PhaseC_HA.vecToBlockIdx PhaseC_HA.reconRawTensor
  PhaseC_HA.matchRootSpan PhaseC_HA.colAlignVec PhaseC_HA.alignPairImg PhaseC_HA.alignImgOpt
  PhaseC_HA.alignRecColPerm PhaseC_HA.alignVerifyAndBuild PhaseC_HA.alignTensorModel
  PhaseC_HA.f3AltBGe2ModelP PhaseC_HA.f3AltBGe2P

-- PhaseB_PA_Cameron_F1.CameronStructBridge & PhaseA_TW_HC_CD.ProductSetup
#assert_computable PhaseB_PA_Cameron_F1.camSwapEquiv PhaseB_PA_Cameron_F1.wrToFinPerm
  PhaseA_TW_HC_CD.buildSliceTowerP PhaseA_TW_HC_CD.coarsenCartCandsP
  PhaseA_TW_HC_CD.sliceLandauCompP

-- WreathLift (TowerSetup & GiantCore)
#assert_computable GaloisGroups.E2E.Primitive.buildTowerNodeP
  GaloisGroups.E2E.Primitive.buildTowerStepP GaloisGroups.E2E.Primitive.buildStepsAlongP
  GaloisGroups.E2E.Primitive.buildTowerP
  GaloisGroups.E2E.Primitive.sepPairsRelabelP GaloisGroups.E2E.Primitive.findBlockProdsP
  GaloisGroups.E2E.Primitive.findSepIntP GaloisGroups.E2E.Primitive.combineSLPsP
  GaloisGroups.E2E.Primitive.giantCoreRecP GaloisGroups.E2E.Primitive.giantCoreSLPBndP
  GaloisGroups.E2E.Primitive.giantCoreSLPP

-- OuterShared.Orth2fKSN
#assert_computable GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.smallestOddPrimeDiv
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.cycPsi
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.f2q2Mul
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.f2q2Norm
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.findMuGenerator
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.buildThetaTable
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.evalQuadF2q
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.evalPolarF2q
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.enumN1Vecs
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.buildAdjS
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.buildTransvAct
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNPrecBound
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNDataOf
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNBuildP
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNDicksonSLPP

-- PhaseD_AS.G3Flag (OuterQRHFree, OuterCheb, Branch)
#assert_computable GaloisGroups.E2E.Primitive.g3OuterQRHFreeP
  GaloisGroups.E2E.Primitive.g3BranchQRHFreeLoopP GaloisGroups.E2E.Primitive.g3BranchQRHFreeP
  GaloisGroups.E2E.Primitive.g3OuterChebP GaloisGroups.E2E.Primitive.g3BranchChebLoopP
  GaloisGroups.E2E.Primitive.g3BranchP

-- Main.Common dispatch programs
#assert_computable GaloisGroups.E2E.Primitive.Main.qrhFreeEntries
  GaloisGroups.E2E.Primitive.Main.primitiveQRHFreeBranchP
  GaloisGroups.E2E.Primitive.Main.primitiveQRHFreeProg

-- Cameron, PA-F1, G4 elliptic cycles, Case 2 separation, F3.cl b = 1 Dickson input
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.cameronBranchProg
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.paF1BranchProg
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.g4EllProdSLP
#assert_computable GaloisGroups.E2E.Primitive.findBetaSepParamsP
#assert_computable GaloisGroups.E2E.Primitive.findThetaSepP
#assert_computable GaloisGroups.E2E.Primitive.findTransversalSepP
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.orthGeomOfModel?

end PrimitiveLayer2

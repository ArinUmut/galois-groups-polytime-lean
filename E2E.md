# From the paper to the Lean development

This file maps the statements of the paper

> Arin Umut Güneş, *Quasi-polynomial and polynomial-time algorithms for primitive Galois groups*, 2026

to the end-to-end development in `GaloisGroups/E2E/` and to the files at the root of `GaloisGroups/`.

The development proves the statements of the paper in Lean. Cited results enter as explicit
hypotheses: each is a proposition (`def … : Prop`, or a field of a structure of such propositions)
whose docstring names its source, and none is an axiom. Running times are proved in the oracle
model. An algorithm is a program in the cost monad `Prog` (`Interface/Prog`) over an oracle `O`
that answers the queries of the cited subroutines; oracle calls and loop steps are counted, each
program lists its uncharged local steps in its docstring, and every program the algorithms run
passes `#assert_computable` (`Interface/Computable`, run on the programs by `CheckComputable.lean`). The
final theorems are `paper_theoremsMain` and `paperAlgorithmsMain_correct` in
[`GaloisGroups/E2E/Main/Final.lean`](GaloisGroups/E2E/Main/Final.lean), built on `paper_theoremsFinal` and
`paperAlgorithmsFinal_correct` in [`GaloisGroups/E2E/Main/Paper.lean`](GaloisGroups/E2E/Main/Paper.lean). They state Theorems A, 1.1,
A3, A4, B, 6.4 and C2 and Propositions 1.2 and 1.3 for named programs; their hypotheses are `hSG`,
the generation of the symplectic group by transvections, and the cited computations, listed in the
last section. The repository has 546 Lean modules; `CheckAxioms.lean` prints 1399 theorems. Worked
examples, the scripts of §7.1 and a few side remarks are outside the formalization, and the notes of
the corresponding rows say what Lean covers.

## How to read the map

Each row is a statement of the paper, including the statements of the introduction, the unnumbered
Lemmas S, U, H90, Proposition W, Theorems A, A3, A4, B, C2, and the unnumbered definitions and
displayed claims of §2.1 and §3.3. The column `Lean` gives the main Lean names with their module. A
module path such as `Core/GiantTest` stands for `GaloisGroups/E2E/Core/GiantTest.lean`; a path of the
form `GaloisGroups/LemmaU` stands for the file `GaloisGroups/LemmaU.lean` at the root of the
library. Names are written without namespace prefix. The column `hypotheses` lists what the Lean
statement assumes beyond the statement of the paper; `none` means that it assumes nothing further.

A theorem about a program that calls a further program takes the contract of that program as a
parameter, for example `IsOrderAlg ord` or `IsSqTestAlg sq`. The statements `TheoremA`, `Theorem11`,
`TheoremA3`, `TheoremA4`, `Prop12`, `Prop13`, `TheoremB` (`Interface/Statements`) have the form
`∃ prog, ∀ O, Level0Spec O → correctness ∧ cost`, and `Interface/Statements2` restates them for a
named program. `Level0Spec O` (`Interface/Oracles`) states that the oracle answers meet the
specifications of the cited algorithms and that every query and every answer has size and cost at
most `K (size + 2)^K`. The running time of a program is `Prog.cost O`, the sum of the costs of the
queries along the run.

`CheckAxioms.lean` prints the axioms of 1399 main theorems, the final theorems included; each depends
on `propext`, `Classical.choice` and `Quot.sound` alone.

## §1 Introduction

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| All algorithmic statements: Theorems A, 1.1, A3, A4, B, Propositions 1.2, 1.3; Theorem 6.4; Theorem C2 | `PaperAlgorithms`, `PaperAlgorithms.Correct`, `PaperAlgorithms.statements` (`Interface/Statements2`); `paperAlgorithms`, `paperAlgorithms_correct`, `paper_statements`, `paper_theorems`, `paperAlgorithmsFinal`, `paperAlgorithmsFinal_correct`, `paper_theoremsFinal` (`Main/Paper`); `paperAlgorithmsMain_correct_generic`, `paper_theoremsMain_generic` (`Main/Paper`); `paperAlgorithmsMain_correct`, `paper_theoremsMain` (`Main/Final`) | `paper_theorems`: the contracts `IsOrderAlg ord`, `IsOuterAlgA4 outer`, `IsProp12Alg red`, `IsSqTestAlg sq`, `IsChainPresAlg pres`, `IsGiantTestRelAlg giantRel`; `paper_theoremsFinal`: `IsOuterAlgA4 outer`, `CitedSqTestAlg sq`, `CitedChainPresAlg pres`, `IsRootStageAlg stage`; `paper_theoremsMain`: `hSG`, `CitedSqTestAlg sq`, `CitedChainPresAlg pres`, `IsRootStageAlg stage`; inside the statements `Level0Spec O`, `Literature`, `AnalyticLiterature`, `QRH δ`, `AutAlternating` | `paper_theorems` is the conjunction `(TheoremA ∧ Theorem11 ∧ TheoremA3 ∧ TheoremA4 ∧ Prop12 ∧ Prop13 ∧ TheoremB) ∧ Theorem64 ∧ TheoremC2` under six contracts. `paper_theoremsFinal` is the same conjunction for `ord := groupOrderP`, `red := red12`, `giantRel := giantRelP stage`; these programs meet their contracts by `isOrderAlg_groupOrderP` (`Main/Paper`), `isProp12Alg_red12` (`NumberTheoryProg/P12Cost3`) and `giantRel_isAlg` (`Main/GiantRel`). `paper_theoremsMain` is `paper_theoremsFinal` with `outer := outerProg modelMain coordMain`; `isOuterAlgA4_main` (`OuterSubs/OuterSubsSpecMain`) discharges `IsOuterAlgA4` with `hSG` |
| Theorem A (primitivity test; `G` and `\|G\|` in time `n^{O(log n)} poly(s)`) | statement `TheoremA`, `IsTheoremAAlg` (`Interface/Statements`), `TheoremAFor` (`Interface/Statements2`); program `algAWith` (`Main/TheoremAProg`); correctness `algAWith_correct`, `coreA_correct` (`Main/TheoremAProg`); cost `algAWith_cost`, `coreA_cost` (`Main/TheoremACost`); `algAWith_theoremAFor` (`Main/Paper`); preparation `prepP`, `prep_correct`, `prep_cost` (`Main/Prep`) | `Level0Spec O`; `Literature` (fields `maroti`, `sixTransitive`, `burnside`, `threeTransitive`, `heringEven`, `imrichMiller`, `sabidussi`); `AutAlternating`; `IsOrderAlg ord` | `algAWith ord` runs the steps of §3 in the paper's order (step 6 last). The cost clause is `K (polySize f + 2)^(K (⌊log₂ n⌋+1))`. The order of a Cameron output is read from its generators by the parameter `ord` (`IsOrderAlg`, `Main/TheoremAProg`), which the Schreier–Sims program `groupOrderP` (`Main/GroupOrder`) meets (`isOrderAlg_groupOrderP`, `Main/Paper`); the paper reads it from Lemma 3.6(b). `prepP` carries out the reduction to monic input and computes the labels; the input of `TheoremA` is any irreducible `f ∈ ℤ[X]` (`InputOK`). `algAWith_theoremAFor` gives `TheoremAFor (algAWith ord)` from `IsOrderAlg ord`, and `theoremA_of` (`Interface/Statements2`) turns it into `TheoremA` |
| Theorem 1.1 (i)–(iii) (running times) | `Theorem11`, `IsTheorem11Alg` (`Interface/Statements`), `Theorem11Costs`, `Theorem11For` (`Interface/Statements2`); `algAWith_theorem11Costs` (`Main/Theorem11`), `algAWith_theorem11For` (`Main/Paper`); `five_pow_le_card` (`Main/Bridges`), `five_pow_le` (`Cameron/Branch`); `length_cameronProg_le`, `length_cameronProg_le_of_cameron` (`Main/CameronLen`) | as Theorem A | The three cases are `IsGiant (GalLab f ℓ)`, `IsKTransitiveGal f 3`, and `IsCameron (GalLab f ℓ) m k r` with `5 ≤ m`, with bounds `poly(s)` and `poly(s, 2^r r!)`. `5^r ≤ n` (the bound `r ≤ log_5 n`) is `five_pow_le_card`. The consequence `n^{O(log log n)}` for the Cameron branch is `two_pow_mul_factorial_le` (`CameronGalois/CostUtil`). The remark that the bound is polynomial for `r = O(log n/log log n)` is outside the formalization |
| Theorem A3 (3-transitivity test; `G` on complex labels in `poly(n,s)`) | `TheoremA3` (`Interface/Statements`), `theoremA3` (`Main/TheoremA3`); program `algA3Main`; `algA3Main_correct`, `algA3Main_cost` (`Main/TheoremA3`); `thmA3Prog_isTheoremA3Alg` (`Three/Spec2`) | none (`Level0Spec O` and `Literature`, fields `burnside`, `threeTransitive`, `heringEven`, `sixTransitive`, occur inside `TheoremA3`) | Details in the rows of §4.1 |
| Theorem A4 (under QRH; 2-transitive groups, `p_0`-adic or complex labels) | `TheoremA4`, `TheoremA4Clauses`, `IsTheoremA4Alg` (`Interface/Statements`, `Interface/Statements2`); `algA4With`, `algA4With_correct_run`, `algA4With_cost`, `algA4With_isTheoremA4Alg` (`Main/TheoremA4`); `paper_theorems` (`Main/Paper`) | `QRH δ` (with `0 < δ ≤ 1/2`), `AnalyticLiterature`, `Literature`, `Level0Spec O` in `TheoremA4`; `IsOuterAlgA4 outer` in `algA4With_isTheoremA4Alg` and the final theorems | The Lean statement has monic input and residue labels `OuterOut` in place of `p_0`-adic labels. `algA4With outer c` carries out steps 1–4 (`transP`, Landau with `b = n⁴` and `b = n!`, `algA3`); steps 5–6 are the parameter `outer c` with the contract `IsOuterAlgA4` (`Main/TheoremA4`), and `isOuterAlg_of_A4` derives `IsOuterAlg` (`Interface/Contracts2`) from it. The mathematics of steps 5–6 is the recognition (`recogProg_correct`, `Geometry/RecognitionCorrect`) followed by the twisted branch of Proposition 4.9 (`outer_eq`, `readings_field_part`, `readings_linear_part` in `NumberTheory/Readings`, `chebScanQuot` in `NumberTheory/ScanBound`, `henselLift_eq_root` in `NumberTheory/HenselLabels`, `frobCycleType` in `NumberTheory/FrobLab`) |
| QRH (definition; GRH implies QRH with `δ = 1/2`; QRH with `δ = 1/32` [CT26]) | `QRH`, `ZetaZeroFree`, `CureThornerQRH` (`Interface/Cheb`); `cureThornerQRH_of_zeroFree`, `CTZeroFreeStatement`, `c2SpecQRH_one_thirty_second` (`Main/QRH`) | none | `ZetaZeroFree L δ` asks for a function holomorphic on `ℂ ∖ {1}` that agrees with Mathlib's `dedekindZeta L` on `Re s > 1` and has no zeros in `Re s > 1 - δ`; Mathlib's `dedekindZeta` is the Dirichlet series and vanishes outside `Re s > 1`. `CureThornerQRH` is the proposition `QRH (1/32)`. `cureThornerQRH_of_zeroFree` derives it from `CTZeroFreeStatement`, the statement of the main theorem of the Lean formalization of [CT26] ([AxiomMath/DedekindZetaZeroFree](https://github.com/AxiomMath/DedekindZetaZeroFree)), so a dependency on that repository discharges the hypothesis. `c2SpecQRH_one_thirty_second` is Theorem C2(3) for `δ = 1/32`. The implication GRH ⇒ QRH is not formalized. QRH is used through Theorem 2.10, that is, `FSWChebotarev` |
| Kantor's question; a normal subgroup of prime index is tested in polynomial time once `G` is given by generators | no Lean statement | | Cited fact on permutation-group algorithms (Sims, Furst–Hopcroft–Luks) |
| Proposition 1.2 (QRH; a polynomial-time primitive oracle gives `2^{O(k)}`) | `Prop12`, `Prop12Spec`, `IsProp12Alg` (`Interface/Statements`, `Interface/Contracts`, `Interface/Statements2`); `isProp12Alg_red12` (`NumberTheoryProg/P12Cost3`) for `red12` (`NumberTheoryProg/P12Prog`); `prop12_of` (`Interface/Statements2`) | `QRH δ` (with `0 < δ ≤ 1/2`), `AnalyticLiterature`, `Literature`, `Level0Spec O`, `PrimitiveAlgorithm primAlg` (in `Prop12Spec`; `PrimitiveAlgorithmSized primAlg` in `IsProp12Alg`) | Mathematics: `prop12_math_full` (`NumberTheory/Prop12Full`); program `red12` with `red12Core_correct`, `red12Tail_correct`, `prop12_main` (`NumberTheoryProg/P12Prog`, `NumberTheoryProg/P12Correct5`, `NumberTheoryProg/P12Main`). `isProp12Alg_red12` shows that `red12` meets `IsProp12Alg`. Details in the rows of §5 |
| Proposition 1.3 (towers without large giants; `2^{O_C(k)}`) | `Prop13`, `IsProp13Alg` (`Interface/Statements`, `Interface/Statements2`); `prop13_statement`, `prop13_main` (`Main/Towers`); `prop13_isProp13Alg` (`TowersField/Prop13Prog`); `prop13_card_bound` (`TowersField/Prop13Bound`) | `Literature`; `Level0Spec O`; `7 ≤ C` (in `Prop13Spec`); `IsChainPresAlg pres` and `IsGiantTestRelAlg giant` (hypotheses of `prop13_main`) | `C ≥ 7`. In `paper_theoremsFinal`, `giant := giantRelP stage` and `pres` is the cited computation `CitedChainPresAlg`. Details in the rows of §5 |
| Orders of primitive non-giant groups, `S_m ≀ S_2` on `m²` points, `\|AGL_d(2)\| = n^{log₂ n + O(1)}`, Babai's bound | `card_wr`, `card_le_of_isCameron` (`Cameron/MarotiArith`), `card_AGL` (`Classical/Orders`); the cited bound [Mar02]: `MarotiTheorem` | `MarotiTheorem` for the bound | The exact orders `(m!)^r r!` and `\|GL_d(2)\|·2^d` are proved; the asymptotic forms are stated in the paper only |
| §1.3 announcements: Lemma S, Lemma U, Lemma H90, Proposition W, Theorem 6.2, Theorem 6.4, Theorem B, Theorem C2 | see the rows of §6 | | |
| §1.5 the audit file `CheckAxioms.lean`; classification results enter as hypotheses | `CheckAxioms.lean`, `CheckComputable.lean` (repository root); the hypotheses are the fields of `Literature` | | See the section on hypotheses |

## §2 Preliminaries

### §2.1 Input, output and labelled roots

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Reduction to monic `f` (`a_n^{n-1} f(x/a_n)`), polynomial bit size | `monicReduce`, `monicReduce_monic`, `galPermGroup_monicLabel`, `irreducible_monicReduce`, `polySize_monicReduce_le` (`Core/Monic`); computable form `monicReduceC`, `monicReduceC_eq` (`Core/MonicC`); program `prepP`, `prepP_isPrepA3Alg` (`Main/Prep`) | `Level0Spec O` for `prepP` | `monicReduceC` takes the coefficient list `c_i a^{n-1-i}`; `monicReduceC_eq` identifies it with Mathlib's `integralNormalization` |
| Labels: a permutation group on `{1,…,n}` is a subgroup of `Sym{α_i}` | `Labelling`, `GalLab`, `galLabEquiv`, `exists_labelling`, `galLab_isPretransitive`, `IsPrimitiveGal`, `IsKTransitiveGal` (`Interface/Labels`); `galPerm`, `galPermGroup`, `mem_galPermGroup_iff`, `galPermGroup_isPretransitive` (`Galois/Labels`); `LabelledBy`, `LabelledBy.unique` (`Interface/Contracts`) | none | A labelling is a bijection `Fin n ≃ roots of f in ℂ`; `GalLab f ℓ` is the image of `Gal(f)` in `Perm (Fin n)`; `LabelledBy p a ℓ` says that each approximation `a_i` is strictly nearest to `ℓ i`, which determines `ℓ` |
| Root approximation to `P` bits in time `poly(n,s,P)` [Pan02] | `PanSpec` (field `pan` of `Level0Spec`, `Interface/Oracles`); `labApprox_spec`, `labApproxP` (`Core/LabApprox`); `matchLabel_spec`, `matchLabelP`, `matchLabelP_isMatchLabelAlg` (`Core/MatchLabel`, `Core/ContractsWP1`); `exists_labelledBy_pan` (`Main/Prep`) | `Level0Spec O` | Approximations to `matchExp n T` bits label the roots by the nearest-point rule |
| `p`-adic labels: roots in the unramified extension, computed by [Sho90], Berlekamp and Hensel lifting | `ResidueCompatible`, `residue_isRoot` (`Interface/Labels`); `IsFrobLab` (`Interface/Contracts`); `henselLift`, `henselLift_eq_root`, `sub_mem_pow_of_aeval_mem` (`NumberTheory/HenselLabels`); `ShoupSpec`, `BerlekampSpec` (`Interface/Oracles`; fields `shoup`, `berlekamp` of `Level0Spec`) | `Level0Spec O` for the constructions | The Lean labels of Theorem A4 are residue labels: roots of `f` modulo a prime of `ℤ[α_1,…,α_n]`, in `𝔽_p[x]/(m)`. `henselLift_eq_root` shows that Hensel lifting of a residue root gives the root modulo `Q^{N+1}` |
| Separation `\|a - b\| ≥ (2B)^{-M²}` for distinct `a, b` in a `G`-stable family of `M` algebraic integers bounded by `B` | `conjClosed_iff_galStable`, `natDegree_minpoly_sub_lt`, `one_le_norm_sub_mul`, `separation`, `separation_of_card_le` (`Precision/Separation`) | none | |
| Approximations of precision `P = O(M² log B)` decide equalities in `ℰ` | `eq_iff_norm_approx_lt_of_conjClosed`, `existsUnique_near_of_conjClosed` (`Precision/Rounding`); `norm_eval_sub_eval_le`, `pan_eval_eq_iff` (`Precision/ErrorProp`); `stable_sep` (`Core/StableSep`) | none | |
| Polynomial whose roots form such a family: integer coefficients bounded by `(1+B)^M`, computed by rounding | `exists_int_poly_eq_prod`, `exists_int_poly_coeff_le` (`Precision/CoeffBound`); `roundPoly_eq`, `roundPoly_prod_eq` (`Precision/Rounding`); `symPoly_spec`, `symPolySLP_spec`, `symPolySLPP_isSymPolySLPAlgL` (`Core/SymPoly`, `Core/SymSLP`), `labRes_spec`, `labResP_isLabelledResolventAlg` (`Core/LabRes`) | `Level0Spec O` for the programs | The programs take the expressions as straight-line programs (`SLP`, `Interface/SLP`) |
| The same in the `p`-adic setting when `p ∤ disc` of the resolvent | `separable_map_of_discr`, `nodup_map_mk_of_discr` (`NumberTheory/Reduction`); `reduceRootEquiv` (`NumberTheory/FrobCycle`) | none | |

### §2.2 Algorithms over number fields

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Factoring over number fields [Len83, Lan85] and over `ℚ` [LLL82] | `LLLSpec`, `NFFactorSpec` (fields `lll`, `nfFactor` of `Level0Spec`, `Interface/Oracles`) | `Level0Spec O` | Cited; the factors are monic irreducible with product `f` |
| Theorem 2.1 (Landau [Len92, Thm 3.2]) | `LandauSpec'` (`Interface/Oracles`; field `landau` of `Level0Spec`); `landauLabP`, `landau_labels`, `landauLab_spec`, `assemble_eq` (`Core/LandauProg`); `landauLabP_isLandauLabSepAlg`, `landauLabP_isLandauLabAlg` (`Core/LandauCost`) | `Level0Spec O` | The oracle returns a presentation of the splitting field, the roots and all elements of `Gal(M/K)`; `landau_labels` matches them with the complex labels, as in the paragraph after Theorem 2.1. `landauLabP g a b` returns all elements of `G` if `\|G\| ≤ b` and `none` otherwise |
| Theorem 2.2 (Landau–Miller [LM85]) | `LandauMillerSpec` (`Interface/Oracles`; field `landauMiller`); `isPrimitiveGal_iff_no_intermediate`, `isPrimitiveGal_iff_chain_length` (`Core/Primitivity`); `primTest`, `primTest_isPrimitivityTestAlg` (`Core/Primitivity`, `Core/ContractsWP1`) | `Level0Spec O` | `G` is primitive iff `ℚ(α)` has no proper intermediate field, iff a maximal chain has two members |
| Lemma 2.3 (`K_t`, orbits of `G_{(α_1,…,α_t)}`, `(t+1)`-transitivity in time `poly(n^t,s)`) | `lemma_2_3`, `fixingSubgroup_adjoin` (`Galois/Lemma23`); `finrank_adjoin_roots_le`, `transitivity_test` (`Core/Stabilizer`); `transP_spec` (`Core/TransTest`), `transP_cost` (`Core/TransCost`); `stabOrbP_isStabOrbitsAlg` (`Core/Orbits2`) | `Level0Spec O` for the programs | `[K_t:F] ≤ n^t` is `finrank_adjoin_roots_le`; `transitivity_test` is the criterion with the cofactors `f_s` |
| Theorem 2.4 (Landau [Len92, Thm 3.6]: `A_n ≤ G` iff 6-transitive for `n ≥ 8`; `G = S_n` iff in addition `disc f` is not a square) | `isGiant_iff_sixTransitive`, `eq_top_iff_isGiant_not_le`, `alternatingGroup_sixTransitive` (`Core/Giant`); `galLab_le_alternating_iff`, `parity_spec`, `parity_cost` (`Core/Parity`); `giant_spec`, `giant_cost` (`Core/GiantTest`); `giantP_isGiantTestAlg` (`Core/ContractsWP1`) | `SixTransitiveGiant` (field `sixTransitive`, [Cam81]); `Level0Spec O` | The relative statement over a number field `F`: `galPermGroup_le_alternating_iff` (`Core/Giant`) holds over any base field. The relative test is the program `giantRelP stage` (`Main/GiantRelProg`) with `chainTest_cost` (`Main/GiantRelProg`), `chainTest_claim` (`Main/GiantRelChain`), `irreducible_iff_restProd`, `isGiant_iff_gal` (`Main/GiantRelField`), `giantRel_run_iff` and `giantRel_isAlg : IsGiantTestRelAlg (giantRelP stage)` (`Main/GiantRel`), from the cited computation `IsRootStageAlg stage`; it uses Lemma 2.3 in the form `transitivity_test` (`Core/Stabilizer`) |
| Lemma 2.5 (orbits on `t`-subsets and `t`-tuples via resolvents) | `exists_nat_not_root`, `exists_injective_eval` (`GaloisGroups/ResolventPoint`); `exists_separating_nat` (`Galois/Separation`); `lemma_2_5` (`Galois/Lemma25`); `lemma_2_5_tuples` (`Galois/Tuples`); `orbitFactorEquiv` (`Galois/Resolvent`); programs `setOrbP_isResolventOrbitsAlg` (`Core/Orbits2`), `tupleOrbP_isResolventTupleOrbitsAlg`, `tupleOrb_spec` (`Core/TupleOrb`) | `Level0Spec O` for the programs | `lemma_2_5` and `lemma_2_5_tuples` give the resolvent in `K[X]`, the bijection of orbits with monic irreducible factors and the assignment rule; the integrality and the algorithmic form are in `Core/OrbitRes`, `Core/TransTest`, `Core/TupleOrb` |

### §2.3 Permutation groups

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Definition 2.6 (Cameron group of type `(m,k,r)`) | `IsCameron`, `IsCameronGroup`, `KSet`, `wreathProd`, `productGroup` (`Interface/ClassicalDefs`) | none | `IsCameron G m k r` is `A_m^r ≤ G ≤ S_m ≀ S_r` on `Δ_{m,k}^r` through a bijection, with `1 ≤ k`, `2k < m`, `1 ≤ r`, `(k,r) ≠ (1,1)`. The Cameron package has its own `IsCameron`, defined through `actVia` (`Cameron/Branch`); `isCameron_of_E2E` (`CameronGalois/Bridge`) connects the two |
| Theorem 2.7 (Maróti [Mar02, Thm 1.1]) | `MarotiTheorem` (field `maroti` of `Literature`); `marotiTheorem_cameron` (`Main/Bridges`) | `MarotiTheorem` | The Mathieu groups are recorded by the degrees 11, 12, 23, 24 |
| Remark after Theorem 2.7 (Cameron groups with `m ≤ 4`, `n > 24`; a primitive group of order `≥ n^{1+⌊log₂ n⌋}` is a giant or Cameron with `m ≥ 5`) | `cameron_small_m_bound`, `five_pow_le`, `pow_factorial_lt` (`Cameron/Branch`); `card_wr`, `card_le_of_isCameron`, `card_of_isCameron`, `prod_sub_pow_lt`, `large_order_giant_or_cameron` (`Cameron/MarotiArith`); `large_order_giant_or_cameron'` (`Main/TheoremAProg`) | `MarotiTheorem` | The equality statement for `AGL_d(2)` is not used by the algorithm and is not formalized |
| Lemma 2.8 (subdirect products of a nonabelian simple group) | `subdirect_structure`, `prod_eq_top_or_graph`, `subdirect_eq_top`, `subdirect_eq_top_of_not_linked` (`GaloisGroups/Subdirect`) | none | `subdirect_structure` is the lemma in full |
| Classification inputs of §2.3: list of 2-transitive groups [DM96, Cam99], Hering's theorem [Her74, Her85], Cameron–Kantor [CK79] | `BurnsideTwoTransitive`, `TwoTransitiveAlmostSimpleList`, `ThreeTransitiveAlmostSimple`, `HeringTheorem`, `HeringTheoremEven`, `CameronKantor` (`Interface/Literature`; fields `burnside`, `twoTransitiveList`, `threeTransitive`, `hering`, `heringEven`, `cameronKantor` of `Literature`) | the fields named | Orders and degree bounds stand for the groups that the paper uses through these bounds (docstrings of `Interface/Literature`). `heringEven_of_literature`, `heringTheorem_two_of_even` (`Main/Bridges`) relate the two forms of Hering's theorem. The proofs of §4 do not use `cameronKantor` |

### §2.4 Graphs

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Lemma 2.9(a) (unique prime factorization [Sab60]; polynomial-time factorization with coordinates [FHS85]) | `SabidussiUnique` (field `sabidussi`); `FHSSpec` (`Interface/Oracles`; field `fhs` of `Level0Spec`); `IsPrimeGraph`, `piBox`, `boxPow` (`Interface/Literature`) | `SabidussiUnique`; `Level0Spec O` | Both parts cited |
| Lemma 2.9(b) (`J(m,k)` is prime) | `johnson_prime` (`GaloisGroups/JohnsonPrime`); `johnson_connected`, `johnson_isPrimeGraph` (`Cameron/JohnsonGraph`) | none | `johnson_prime` holds for every `k` without `m > 2k` |
| Lemma 2.9(c) (`Aut J(m,k) = S_m` [RD11]; `Aut(J(m,k)^{□r}) = S_m ≀ S_r`) | `johnson_aut_induced` (`Cameron/JohnsonRec`); `aut_johnsonPow`, `wreathAut` (`Cameron/JohnsonGraph`); `ProductStructure.aut_eq_wreath` (`Cameron/Structure`) | `ImrichMillerPower` (field `imrichMiller`, [HIK11 §6.2]) for the second statement | The first statement for `m > 2k` follows from Lemma 3.2 (`johnson_aut_induced`); the field `ramrasDonovan` of `Literature` is not used for it |

### §2.5 Chebotarev density under QRH

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Theorem 2.10 (Frei–Sofos–Widmer [FSW26, Thm 1.1, Cor. 1.2]) | `FSWChebotarev` (fields `part_a`, `part_b`), `FSWHypothesis`, `chebPrimes`, `frobClass`, `Li` (`Interface/Cheb`); consequences `exists_chebPrime`, `classDensity_pos` (`NumberTheory/ChebConseq`) | `ZetaZeroFree L δ` for the field in question; `FSWChebotarev δ` (field `fsw` of `AnalyticLiterature`) | In (a) the constant `c₁` may depend on `δ`; in (b) the hypothesis `3 ≤ Δ_L` excludes `log log 1 = 0` |
| Lemma 2.11 (Serre [Ser81, Prop. 6]; ramified primes divide `disc f`) | `primeFactors_discr_subset`, `serre_bound_poly`, `serre_bound_log_discr` (`NumberTheory/ChebConseq`); `natAbs_discr_le`, `log_natAbs_discr_le` (`NumberTheory/DiscBound`); `ramificationIdx_eq_one_of_not_dvd_discr`, `not_dvd_discr_of_not_dvd_discr_poly` (`NumberTheory/Unramified`) | `SerreDiscBound` (field `serre` of `AnalyticLiterature`) for the bound on `log Δ_M`; none for `primeFactors_discr_subset` and the polynomial bound on `log\|disc f\|` | `serre_bound_log_discr` states `log Δ_M ≤ ((n_M-1) + n_M log n_M/log 2) log\|disc f\|` |
| Consequence after Lemma 2.11 (under QRH every conjugacy class of `Gal(M/ℚ)` is a Frobenius class of a prime `p ≤ (n_M n s)^{O(1/δ)}`) | `frobenius_exists_below`, `exists_rational_frob_prime` (`NumberTheory/ChebConseq`, `NumberTheory/ScanPrimes`); `chebScanQuot` (`NumberTheory/ScanBound`) | `QRH δ`, `AnalyticLiterature` | `chebScanQuot` is the form used by Proposition 4.9: normal subgroup `N`, prime `p ≤ K (\|G/N\| + n + s + 2)^{K/δ}`, Frobenius element modulo `N` |

## §3 Primitive groups in quasi-polynomial time

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Lemma 3.1 (the Johnson orbital) | (a) `top_transitive_of_isPreprimitive` (`GaloisGroups/JohnsonOrbital`), `ProductStructure.topTransitive_pull` (`Cameron/TopTransitive`); (b) `gammaJ_invariant`, `gammaJ_orbital` (`Cameron/Orbital`), `johnson_pair_alternating`, `exists_alternating_smul_finset` (`GaloisGroups/JohnsonTransitive`), `exists_even_pair`, `exists_even_finset` (`GaloisGroups/JohnsonOrbital`); `orbitGraph_eq_gammaJ`, `gammaJ_connected` (`CameronGalois/BranchComplete`, `CameronGalois/Orbitals`) | `ImrichMillerPower` for `topTransitive_pull` (the identification of `Aut Γ`); none for the others | (a) holds for every primitive subgroup of `Sym(Δ) ≀ S_r` in product action with `\|Δ\| ≥ 2`. (b) `gammaJ_orbital`: a Cameron group with transitive top action is transitive on the ordered edges of `Γ_J`, for `1 ≤ k`, `2k < m`, `m ≥ 5` |
| Lemma 3.2 (recognition of `J(m,k)`, with the family `V_x` permuted by `Aut F`) | `johnsonRecognize`, `johnsonRecognize_sound`, `johnsonRecognize_sound'`, `johnsonRecognize_of_iso`, `johnsonRecognize_aut`, `recog_eq_of_le` (`Cameron/JohnsonRec`); computable form `johnsonIsoC`, `isoOfCheckC` (`CameronGalois/JohnsonComp`) | none | `johnsonRecognize` is the recursion on `k`; `recog_eq_of_le` shows that the fuel `\|V(F)\|` suffices (termination); soundness holds for every input graph; `johnsonRecognize_of_iso` is the non-rejection on `J(m,k)`, `m > 2k` |
| Proposition 3.3 (product structure of a connected graph) | `structureAlg`, `structureAlg_sound`, `structureAlg_complete`, `ProductStructure.aut_W`, `ProductStructure.aut_eq_wreath`, `wreathAutOf` (`Cameron/Structure`); computable form `structOfC`, `structOfC_sound`, `structOfC_complete`, `structOfC_params_eq_structureAlg` (`CameronGalois/StructComp`) | `SabidussiUnique` (completeness); `ImrichMillerPower` (`Aut Γ = S_m ≀ S_r`); the factorization answer is `FHSSpec` (`Level0Spec`) | `structureAlg_complete` carries the hypothesis `(k,r) ≠ (1,1)`, which the paper's completeness clause leaves implicit: for `(k,r) = (1,1)` the output condition forces rejection. `structOfC` computes the isomorphism `ι` where `structureAlg` chooses it; the two return the same parameters `(m,k,r)` |
| Remark 3.4 (maximal cliques of `F^{□r}`) | `power_clique_line`, `power_maxClique_lift` (`GaloisGroups/CartesianPower`); `clique_sub_row_or_col`, `maximal_clique_iff`, `row_inter_col` (`GaloisGroups/RookCliques`) | none | The sentence on the largest maximal cliques of `J(m,k)^{□r}` (lifts of stars) is not used by the algorithm and is not formalized |
| §3.3 coordinate polynomial: `G ≤ S_m ≀ S_r` through `ι`, faithful on the sets `W_{c,x}`; `θ_{c,x}` pairwise distinct for some `c_0`; `h ∈ ℤ[X]` of degree `rm`; `η_c`; `F_c = ℚ(η_c)` is the fixed field of `G_c`; `h_c ∈ F_c[X]` | `Wr.blockAct_injective` (`Cameron/ProductAction`); `ProductStructure.toPerm_injective` (`Cameron/Branch`); `rhoOf`, `thetaOf`, `etaOf`, `exists_c0`, `exists_c1`, `coordSetting` (`CameronGalois/Instance`); `exists_theta`, `exists_eta`, `adjoin_eta_eq_fixedField`, `exists_coordPoly`, `exists_h`, `minpoly_eta_map` (`Galois/Coordinate`); `exists_unique_discr_mul`, `interpolation_of_conjugates`, `roundPoly_eq_of_interpolate` (`Precision/Interpolation`); `roundPoly_interpolate_approx` (`Core/Interp`) | none | The interpolation of `disc(μ) e_c = u(η_c)` is `interpolation_of_conjugates`; its numerical form is `roundPoly_interpolate_approx`. The programs build `θ̂`, `η̂`, `√D̂`, `û` as straight-line programs (`thetaSLP`, `etaSLP`, `uSLP`, `CameronGalois/CamSLP`) with measure bounds in `CameronGalois/SLPCost` |
| Lemma 3.5 (certifying the socle: `A_m^r ≤ G` iff (a), (b), (c)) | group part `certify_iff`, `altBase_le_of_conds`, `conds_of_altBase_le`, `not_linked`, `perm_eq_of_fix4` (`Cameron/Certify`), `certify_iff_of_primitive` (`Cameron/TopTransitive`), `alternating_le_of_normal`, `commutator_alternating`, `alternating_le_map_commutator` (`GaloisGroups/CertifySocle`), `centralizer_alternating_trivial`, `linked_components_conj`, `linked_fixes` (`GaloisGroups/LinkingTest`), `subdirect_eq_top_of_not_linked` (`GaloisGroups/Subdirect`); Galois side `condA_iff`, `condC_iff`, `fixingSubgroup_Ltop`, `condB_iff`, `irreducible_hcE_iff` (`CameronGalois/CertifyGalois`); tests `condA_iff_orbits`, `condB_iff_orbits` (`CameronGalois/Certificate`), `condC_iff_cards` (`CameronGalois/Certificate2`), `alternating_le_iff_six` (`CameronGalois/OrbitTests`); cost `cost_structProg_le` (`CameronGalois/StructCost`) | `AutAlternating` for `m ≥ 7`; `SixTransitiveGiant` for the test (a) with `m ≥ 8`; `Level0Spec O` | The cases `m = 5, 6` (the outer automorphism of `A_6` included) are proved without `AutAlternating` (`perm_eq_of_fix4`). The program decides (a), (b) by orbit tests on the coordinate polynomial `h` (tuple resolvents of `θ`), (c) by two calls of Landau's algorithm (`structProg`, `CameronGalois/StructProg`); the equivalences with (a)–(c) of the paper are `condA_iff`, `condB_iff`, `condC_iff` and the `_orbits`/`_cards` forms |
| Lemma 3.6 (the top quotient; `U ∈ ℤ[X]`, `Gal(U) = G/A_m^r`, `G = π⁻¹(Ḡ)`, `\|G\| = (m!/2)^r \|Ḡ\|`) | `Wr.ker_signHom`, `Wr.symAct_trivial_iff`, `Wr.eq_comap_map_signHom`, `Wr.card_altBase`, `Wr.card_eq_of_altBase_le`, `Wr.altBase_eq_closure`, `Wr.eq_closure_sup_ker`, `ringHom_sqrtD`, `exists_lambda` (`Cameron/TopQuotient`); `exists_U`, `galPermGroup_U`, `mem_G_iff_galU`, `G_eq_closure` (`CameronGalois/TopGalois`); `galLab_U_eq`, `card_galLab_U_le`, `galLab_eq_closure_output` (`CameronGalois/Certificate2`); `galLab_eq_genGroup_outGens` (`CameronGalois/OutGens`) | none | The generators of `G` are the 3-cycles in each coordinate (`threeCyclesL`, `CameronGalois/ThreeCycles`) and lifts of the generators of `Ḡ` (`liftSign`, `CameronGalois/ProgUtil`) |
| Algorithm 3.7 (the Cameron branch) | `cameronProg` (`CameronGalois/BranchProg`); `structProg` (`CameronGalois/StructProg`); `capLandau`, `capLandau_isLandauLabSepAlg` (`Main/CameronLen`); subroutines `tupleOrbP`, `labResP`, `landauLabP` (`Core/TupleOrb`, `Core/LabRes`, `Core/LandauProg`) | contracts `IsResolventTupleOrbitsAlg`, `IsLabelledResolventAlg`, `IsLandauLabSepAlg` for the subroutine parameters | Step 2 tries all `n(n-1)` ordered pairs in place of the self-paired orbitals; the structures are sorted by `r` (`sortByR`, `structList`). Landau's bound for `Ḡ` is `2^r r!`, for the test (c) it is capped (`landauCap`, `Interface/Contracts2`) |
| Theorem 3.8 (outputs are correct; `poly(n,s,2^r r!)` on Cameron groups with `m ≥ 5`; `n^{O(log log n)} poly(s)` always) | `isCameronBranchAlg_cameronProg`, `cameronProg_correct`, `cameronProg_cost` (`CameronGalois/Main`); `cameronProg_sound` (`CameronGalois/BranchProg`); `cameronProg_complete`, `cameronProg_complete_struct` (`CameronGalois/BranchComplete`); `structProg_sound`, `structProg_complete` (`CameronGalois/StructSound`, `CameronGalois/StructComplete`); `two_pow_mul_factorial_le` (`CameronGalois/CostUtil`); `length_cameronProg_le`, `length_cameronProg_le_of_cameron` (`Main/CameronLen`) | `Level0Spec O` (fields `lll`, `fhs`, `cost`, `ansBound`); `Literature` (fields `sixTransitive`, `imrichMiller`, `sabidussi`); `AutAlternating` | The contract `IsCameronBranchAlg` (`Interface/Contracts2`) is the statement: correctness for primitive `G`, completeness and the cost `K (inSize + 2^r r! + 2)^K` for Cameron groups of type `(m,k,r)` with `m ≥ 5`, and `K (inSize + 2)^{K (log₂ log₂ n + 1)}` on every input. `length_cameronProg_le` bounds the number of generators returned by `n^{log₂ log₂ n + 2} + n⁴`, and by `2^r r! + n⁴` on Cameron groups |
| Proof of Theorem A and Theorem 1.1 (steps 1–6; a Cameron group with `(k,r) ≠ (1,1)` is not 2-transitive) | `coreA`, `stepA3`, `stepA4`, `stepA5`, `stepA6` (`Main/TheoremAProg`; Lean's `stepA3` is the giant test, the paper's step 3); `stepA3_correct`, …, `stepA6_correct`, `cost_coreA_le` (`Main/TheoremAProg`, `Main/TheoremACost`); `johnsonPow_not_twoTransitive` (`Cameron/Branch`) | as Theorem A | The Lean program calls Landau's algorithm for `n ≤ 24` with `b = n!` (step 2), the giant test (step 3), Algorithm 4.3 with the order from Landau's list for `b = n⁴` or `\|AGL_d(2)\|` (`aglOrder`, step 4), the Cameron branch (step 5), Landau with `b = n^{1+⌊log₂ n⌋}` (step 6) |

## §4 Multiply transitive groups

### §4.1 Three-transitive groups

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Proposition 4.1 (3-transitive, `n > 24`, `A_n ⊄ G`: `AGL_d(2)` or `PSL_2(q) ≤ G ≤ PΓL_2(q)`, `\|G\| ≤ n⁴`) | `prop41`, `affine_case`, `almostSimple_case` (`Three/Prop41`); `GL_le_of_hering`, `not_twoTransNZ_GammaL`, `not_twoTransNZ_GammaSp`, `not_twoTransNZ_GammaL_one`, `not_twoTransNZ_of_coprime` (`Three/Hering`); `coords_of_exp`, `map_eq_AGL_of`, `not_two_trans_odd` (`Three/Affine`); `affine_coords` (`Geometry/AffineStructure`); `card_PGammaL_two_le` (`Classical/Orders`) | `BurnsideTwoTransitive`, `HeringEven` (equal to `HeringTheoremEven`, field `heringEven`), `ThreeTransitiveAlmostSimple` | `not_two_trans_odd` is the argument for odd `p` (`w = -v`). The characteristic 2 case of Hering's theorem is a field of its own because the order bound for `G₂(q)'` does not exclude `G₂(2)'` in degree 64 |
| `IsCompletion` is `G`-equivariant | `IsCompletion`, `IsCompletion.map`, `IsCompletion.unique` (`GaloisGroups/A3Correct`); `isCompletion_map`, `isCompletion_map_iff` (`Three/AlgCore`) | none | |
| Lemma 4.2 (completion in `AGL(V)`) | `AGL_completion` (`GaloisGroups/A3Correct`); `affine_fixes_fourth`, `affine_preserves_completion` (`GaloisGroups/PlaneAffine`) | none | |
| Algorithm 4.3 | `algA3`, `step34`, `step4` (`Three/AlgA3`); `stepAll`, `all_transTest_iff`, `all_fixedTest_iff`, `complTable`, `isCompletion_complTable` (`Three/Steps`); `addW`, `CheckAt`, `Checks`, `aglGens`, `greedyBasis`, `encEquiv?` (`Three/Checks`); `stdGens`, `giantGens` (`Three/AlgCore`) | contracts `IsStabOrbitsAlg`, `IsResolventTupleOrbitsAlg`, `IsGiantTestAlg`, `IsLandauLabAlg` for the subroutine parameters | `w(a,b,c)` is read from the `G`-orbits on ordered 4-tuples (`complTable`) in place of the evaluation of `P(α_a,α_b,α_c)`; for a 3-transitive group the two give the same map. The coordinates of step 4 are found by a greedy basis (`greedyBasis`, `greedyBasis_spec`) |
| Proof of Theorem A3 (correctness, converse for `AGL_d(2)`, cost) | `algA3_correct` (`Three/AlgA3`); `algA3_cost`, `a3BranchSpec_proof` (`Three/Cost`); `algA3_isA3BranchAlg`, `thmA3Prog_isTheoremA3Alg` (`Three/Spec2`); `a3_checks_imply_affine`, `AGL_checks_pass`, `a3_output_eq`, `AffineThreeTransitiveIsFull` (`GaloisGroups/A3Correct`); `affine_of_plane_map`, `plane_completion_closed`, `group_le_AGL` (`GaloisGroups/PlaneAffine`); `checks_of_AGL`, `genGroup_aglGens` (`Three/Checks`); `affineThreeTransitiveIsFull_of_five_le`, `AGL_le_alternating`, `not_isGiant_of_le_AGL`, `exp_eq_one_of_pow_add_one`, `exists_odd_of_sharp` (`Three/AffineFull`) | `BurnsideTwoTransitive`, `HeringEven`, `ThreeTransitiveAlmostSimple` (inside `Literature`); `Level0Spec O` | The hypothesis `AffineThreeTransitiveIsFull V` of `a3_output_eq` is proved for `5 ≤ dim V` (`affineThreeTransitiveIsFull_of_five_le`). The odd element in the paper's argument is a `(q+1)`-cycle of `PGL_2(q)`; Lean uses an involution fixing two points in the sharply 3-transitive group (`exists_odd_of_sharp`) |
| Remark 4.4 (factorization patterns cannot certify the ordered-triple resolvent) | no Lean statement | | A computation over the 1344 elements of `AGL_3(2)` (§7.1); not used in a proof |

### §4.2 Two-transitive groups

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Proposition 4.5 (families (P), (L), (Y), (Q)) | `prop45`, `prop45_affine`, `prop45_almostSimple`, `order_bound_GL1`, `order_bound_GL2`, `order_bound_G2`, `order_bound_PGL2`, `order_bound_U3`, `order_bound_Sz`, `order_bound_Ree` (`Geometry/Prop45`); `FamP`, `FamL`, `FamY`, `FamQ` (`Geometry/Families`); `gammaLOrderBound`, `pGammaL2OrderBound`, `hyperplanePointIso`, `slTransIndepPairs` (`Geometry/WP5Bridge`) | `BurnsideTwoTransitive`, `TwoTransitiveAlmostSimpleList`, `HeringTheorem` | The four classical-group inputs of `prop45` (`GammaLOrderBound`, `PGammaL2OrderBound`, `HyperplanePointIso`, `SLTransIndepPairs`, `Geometry/Assumed`) are proved from `card_GammaL`, `classicalOrders`, `hyperplane_action_iso`, `classicalTransitivity'` (`Classical/Orders`, `Classical/Hyperplanes`, `Classical/ContractsWP5`). The GAP check for `q ≤ 2^{16}` belongs to §7.1 |
| Lemma 4.6 (`C_*` is the set of collinear triples in (P), (L), (Y) with `q ≥ 3`; empty in (Y) with `q = 2` and in (Q)) | `sNum_indep`, `cstar_iff_of` (`Geometry/Collinear`); `cstar_iff_P`, `cstar_iff_L`, `cstar_iff_Y`, `cstar_empty_Y2` (`Geometry/CollinearFam`); `cstar_empty_Q` (`Geometry/QCstar`); `PSL_transitive_noncollinear_triples`, `SL_transitive_independent_pairs`, `Sp_orbits_pairs` (`Classical/Transitivity`); `card_fiber_B`, `pow_add_le_pow` (`Classical/Counting`); `witt_pair` (`Geometry/QWitt`) | `WittSymplectic` (via `spTransPairs_of_witt`, `Geometry/WP5Bridge`); `WittQuadraticChar2` for (Q) | `SL_transitive_independent_pairs` requires `a ≥ 3`; for `a = 2` and `q ≥ 3` the statement is false, and the paper's family (L) has `a ≥ 3` |
| Lemma 4.7 (coordinatization of `PG(d-1,q)`, `d ≥ 3`, and `AG(a,q)`, `a ≥ 2`, `q ≥ 3`) | `vsAdd`, `vsMul`, `vsAdd_std`, `vsMul_std` (`Geometry/VonStaudt`); `coordWith_std` (`Geometry/CoordModel`); `frame_transitive` (`Geometry/Frame`); `coord_complete` (`Geometry/CoordAlg`); `spanL_aff` (`Geometry/AffineSpan`); `isLineIso_psiHat` (`Geometry/AffineModel`); `affMap_eq` (`Geometry/AffCoord`); `vyB`, `vyB_iff`, `not_vy_aff` (`Geometry/CompVY`, `Geometry/RecognizeL2`); computable forms `compP_correct` (`Geometry/CompP6`), `compL_correct` (`Geometry/CompAff8`); `veblen_young`, `onLine_unique`, `exists_third_point`, `card_line`, `card_affine_line`, `onLine_affine_line`, `infPt_eq_iff`, `isProjectiveTriple_iff_projective` (`GaloisGroups/ProjectiveGeometry`) | none | Lean proves the completeness statement: on `PG(d-1,q)` and `AG(a,q)` the algorithm returns the field and the coordinatization, for every frame and every choice of auxiliary points, by transport through `PGL_d` (`frame_transitive`); the Veblen–Young theorem is not needed for it. The final verification step (rejection of non-geometries) is not formalized. `FTPGProjective` and `FTPGAffine` (fields `ftpgProjective`, `ftpgAffine`, [Art57]) are not used by the proofs of Proposition 4.8 |
| Proposition 4.8 (recognition: `S ⊴ G ≤ A`, `S` by generators, `A/S` solvable of order `≤ n`) | `recogP_correct` (`Geometry/RecognizeP`); `recogL_correct` (`Geometry/RecognizeL2`); `recogAff_Y`, `prop_of_inv`, `no_form_L` (`Geometry/RecognizeY`, `Geometry/OrthInv`); `recogY2_correct` (`Geometry/Y2`); `recogQ_correct`, `Sp2dOmega_blocks`, `mem_Sp2dOmega_of_blocks` (`Geometry/QBranch`, `Geometry/QAut`); quotient `recog_good_P`, `recog_good_L` (`Geometry/Quotient`), `recogPLY_good_Y` (`Geometry/QuotientY`); generators `compP_correct` (`Geometry/CompP6`), `compL_correct` (`Geometry/CompAff8`), `compY_correct` (`Geometry/YAffine`), `comp2_sound`, `comp2_complete` (`Geometry/Y2Sound2`), `qGens_generate` (`Geometry/QGen3`); dispatcher `recogLocal` (`Geometry/Dispatch`); program `recogProg`, `recogProg_correct` (`Geometry/Recognition`, `Geometry/RecognitionCorrect`); final form `isRecognitionAlg_recogMain`, `recognitionSpec'_main` (`Main/Recognition`) | `Literature` (fields `burnside`, `twoTransitiveList`, `hering`, `wittSymplectic`, `wittQuadratic`); `SymplecticTransvectionsGenerate`; `OuterQuotientSpec` and `QuadFormFacts` (proved: `outerQuotientSpec`, `quadFormFacts`); `Level0Spec O`; the contracts `OrbAlg AB progR`, `TupAlg AB progT` of the orbit programs (`IsResolventOrbitsAlg`, `IsResolventTupleOrbitsAlg` with the answer-size predicate `AB` as a parameter; `setOrbP_isResolventOrbitsAlg` and `tupleOrbP_isResolventTupleOrbitsAlg` give them for `setOrbP`, `tupleOrbP`); the statement carries `Prop45Hyp f ℓ` (the conclusion of Proposition 4.5 for `GalLab f ℓ`) | `recogProg_correct` is the contract `IsRecognitionAlg` with `AB := AnsSizeBound`. `S ≤ G ≤ A` and `PSL_d(q) ≤ G` in case (P) come from Proposition 4.5, so `CameronKantor` is not used. The form `B` in (Y) is any nondegenerate alternating form whose zero set on triples is `G`-invariant; `prop_of_inv` shows that it is a multiple of the true form, and the same test separates (L) from (Y). Case (Q): `QBlocks` and `mem_Sp2dOmega_of_blocks` are the union–find argument. The quotient order `\|A:S\| ≤ n` uses `outerQuotient_proof` (`Classical/OuterQuotient`) and `index_Sp_GammaSp_le` (`Geometry/QuotientY`) |
| Proposition 4.9 (`C_m`, `C_{e'}` and `σ_0` under QRH; `G = ⟨ν⁻¹(C_m) ∩ A_1, σ_0⟩`) | `reading_eq_conj`, `exists_frob_mem_residueGroup`, `zpowers_conj_eq_of_isCyclic`, `readings_field_part`, `readings_linear_part`, `outer_eq` (`NumberTheory/Readings`); `eq_inf_ker_sup_zpowers` (`GaloisGroups/OuterPart`); `frobCycleType`, `frobLab_partition`, `exists_frobLab` (`NumberTheory/FrobLab`); `chebScanQuot` (`NumberTheory/ScanBound`); `henselLift_eq_root` (`NumberTheory/HenselLabels`); `elementOrderBound_proof`, `orderOf_PGammaL_le`, `orderOf_AGammaL_le` (`Classical/ElementOrders`); `elementOrderBound` (`Classical/ContractsWP5`); program `isOuterAlg_outerProg` (`NumberTheoryProg/P49Cost`) | `QRH δ`, `AnalyticLiterature` for `chebScanQuot`; `OuterSubsSpec` (`NumberTheoryProg/P49Spec`) for `isOuterAlg_outerProg` | The group theory (readings, images in `A/A_1`, the identity for `G`) and the number theory (search bound, Frobenius cycle type, residue labels, order bound `κ ≤ n²`) are proved. `isOuterAlg_outerProg` gives `IsOuterAlg` for the program of Proposition 4.9 under the subroutine contract `OuterSubsSpec`; `outerSpec_of` (`Interface/Contracts2`) turns `IsOuterAlg` into the specification `OuterSpec`. Theorem A4 uses the stronger contract `IsOuterAlgA4` (see the hypotheses) |
| Proof of Theorem A4 (steps 1–6) | `algA4With`, `algA4With_correct_run`, `algA4With_cost`, `algA4With_isTheoremA4Alg` (`Main/TheoremA4`) | see Theorem A4 in §1 | Step 1: `transP_spec`; steps 2, 3: `landauLabP`; step 4: `algA3` (`algA3_isA3BranchAlg`); in the correctness proof the fall-through case establishes `Prop45Hyp f ℓ` (`n > 3481`, 2-transitive, not 3-transitive, `\|G\| > n⁴`). Steps 5–6 are the parameter `outer c` (`IsOuterAlgA4`) |
| Remark after Theorem A4 (the three groups between `PSL_3(4)` and `PΓL_3(4)`) | no Lean statement | | Not used by the proofs |

## §5 From primitive groups to the general case

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Lemma 5.1 (`A_5^k ≤ G ≤ S_5 ≀ S_k` with transitive top action is primitive) | `lemma51`, `productAction_isPreprimitive`, `block_eq_box`, `blockCoords_closed` (`GaloisGroups/ProductPrimitive`); `alternating_base_le`, `isPreprimitive_of_prod` (`NumberTheory/Prop12Group`, `NumberTheory/Prop12Core`) | none | `productAction_isPreprimitive` holds for a 2-transitive `A ≤ Sym(Δ)` with `\|Δ\| ≥ 3` and a group containing the base group `A^k`, with an element in product form moving coordinate `i` to `j` for all `i, j`; `lemma51` is the case `A_5`, without the hypothesis `G ≤ S_5 ≀ S_k` |
| Proof of Proposition 1.2, primes: `Δ_F ∣ disc h`, three primes `ℓ_j ∤ 30 disc h` with a root of `h mod ℓ_j` below `K (k+s+2)^{K/δ}` | `discr_dvd_of_powerBasis`, `discr_mem_conductor`, `exponent_dvd_discr`, `not_dvd_exponent_of_not_dvd_discr` (`NumberTheory/ConductorDisc`); `absDisc_fixedField_adjoin`, `exists_three_primes`, `e3_primes` (`NumberTheory/E3Primes`); `exists_degOne_prime` (`NumberTheory/Prop12Full`) | `QRH δ`, `AnalyticLiterature` | Theorem 2.10(b) with `L = K = F` |
| Proof of Proposition 1.2, the quintic `g ∈ ℤ[γ][X]` by CRT with Frobenius `5`-cycle and transposition, `Gal(g/F) = S_5` | `exists_quintic`, `exists_quintic_symm` (`NumberTheory/Quintic`); `galActionHom_surjective_of_frob` (`NumberTheory/GaloisSp`); `minimalPeriod_eq_card_support_cycleOf` (`NumberTheory/FrobCycle`, `NumberTheory/Partition`), `partition_eq_normalizedFactors` (`NumberTheory/Dedekind`) | none | |
| Proof of Proposition 1.2, the polynomial `f` of degree `5^k` | `exists_Phi_injective` (`NumberTheory/Prop12Abstract`); `exists_f` (`NumberTheory/Prop12Final`) | none | |
| Proof of Proposition 1.2, the Galois group: distinct roots (ramified against unramified), product action, faithfulness, inertia, primitivity | `eisenstein_exp`, `separable_exp` (`NumberTheory/Distinct`); `no_common_root_conj` (`NumberTheory/Prop12Arith`); `exists_inertia_moves_root` (`NumberTheory/Eisenstein`); `prop12_primitive` (`NumberTheory/Prop12Group`); `isPrimitiveGal_of_blocks` (`NumberTheory/Prop12Final`); `prop12_math`, `prop12_math_full` (`NumberTheory/Prop12Exists`, `NumberTheory/Prop12Full`) | `QRH δ`, `AnalyticLiterature` for `prop12_math_full`; none for the others | `prop12_math_full`: there is `K` such that every monic irreducible `h` of degree `k ≥ 2` has three primes below `K (k+s+2)^{K/δ}` with the stated properties and a monic `f ∈ ℤ[X]` of degree `5^k` with `IsPrimitiveGal f`. The ramified-versus-unramified argument over the completion is replaced by valuations of ideal powers (`eisenstein_exp`, `separable_exp`) |
| Proof of Proposition 1.2, read-off and cost | `red12`, `red12Core_correct`, `red12Tail_correct` (`NumberTheoryProg/P12Prog`, `NumberTheoryProg/P12Correct5`); `prop12_main` (`NumberTheoryProg/P12Main`); `isProp12Alg_red12` (`NumberTheoryProg/P12Cost3`); `readoff_eq`, `exists_qsetup`, `quinticData_spec`, `normPoly_spec`, `coord_match` (`NumberTheoryProg/`) | `PrimitiveAlgorithmSized primAlg`, `Level0Spec O` | `prop12_main`: `IsPrimitiveGal f` and `genGroup gens = GalLab f ℓ_f` imply `genGroup (gens.map readoff) = GalLab h ℓ_h` |
| Proof of Proposition 1.3 (chain, embedding in `H_t ≀ ⋯ ≀ H_1`, order bound) | `card_range_step`, `exists_galois_smul` (`TowersField/ChainGalois`); `card_range_le_of_fibres` (`TowersField/ChainCount`); `card_gal_layer`, `prop13_card_bound` (`TowersField/Prop13Bound`); `card_le_of_primitive`, `card_cameron_le`, `card_productGroup_le`, `cameron_arith` (`TowersField/MarotiBound`) | `MarotiTheorem` | The order bound is `\|Gal(h)\| ≤ 2^{2C k}` for `C ≥ 5`, from the linear bound `\|H_i\| ≤ 2^{C a_i}` for primitive components (`card_le_of_primitive`: degree `≤ C`, Mathieu degrees, Cameron groups, last case of Theorem 2.7); it replaces the paper's `O(√a log a)` estimate. The inequalities `sum_prod_mul_le`, `sum_prod_range_add_two_le`, `log_div_sqrt_le_one`, `log_le_sqrt` (`GaloisGroups/ChainBound`) are the paper's final estimate; this proof does not need them |
| Proof of Proposition 1.3, the algorithm and the check of the hypothesis | `prop13Prog`, `prop13Prog_correct`, `prop13Prog_cost`, `prop13_galLab_bound`, `check13`, `check13_correct`, `check13_cost`, `run_check13`, `prop13_isProp13Alg` (`TowersField/Prop13Prog`); `isPrimitiveGal_iff_chain_length` (`Core/Primitivity`) | `MarotiTheorem`; `SixTransitiveGiant` for `check13_correct`; `Level0Spec O`; `IsChainPresAlg pres`; `IsGiantTestRelAlg giant` | `prop13Prog C` is Landau's algorithm (`landauLabP`) with `b = 2^{2C(k+1)}`. `check13 pres giant C` computes the Landau–Miller chain, the presentations of the layers (`pres`) and the relative giant test (`giant`) on layers of degree `> C`, `C ≥ 7`. `giant` is met by `giantRelP stage` (`giantRel_isAlg`, `Main/GiantRel`); `pres` is the cited computation `CitedChainPresAlg` (`Main/Cited`) |

## §6 Quadratic towers, giant tops and prime degree

### Setting

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Setting: `G_j` is a transitive subgroup of `W_j` acting on the embeddings of `K_j`; `R_j` is a `G_{j-1}`-submodule; `\|G_j\| = \|G_{j-1}\| 2^{2^{j-1} - dim R_j}` | `QTower`, `lab`, `labEquiv` (`TowersField/Labelling`); `wperm`, `wperm_mem_wreathW`, `relMod`, `Lc_succ_eq`, `finrank_Lc_succ`, `ker_wperm`, `card_range_wperm` (`TowersField/Closure`); `tower_gal_le_W`, `tower_order` (`Towers/TowerGalois`); `mem_wreathW_iff_isTreeAut`, `card_wreathW` (`Towers/Wreath`); `permAct_mem_relationModule`, `finrank_adjoin_range`, `finrank_mul_card_relationModule` (`GaloisGroups/MultiQuadratic`); `relMod_invariant` (`TowersField/Thm62`) | none | The tower is `QTower F L r` over a field `F` of characteristic 0 inside a finite Galois extension `L`; the statements specialize to `ℚ` in `TowerSpecs` (`TowersField/Specs`) |
| Each `V_j` is a `W_r`-submodule | `Vspan_levelFlip_mem`, `Vspan_wreathW_mem`, `flip_invariant_iff_wreathW_invariant` (`GaloisGroups/LemmaU`) | none | |
| Lemma U (the `W_r`-submodules of `𝔽_2^{2^r}` are `0` and the `V_j`) | `linearIndependent_bmono`, `finrank_Vspan`, `finrank_Vspan_of_le`, `eq_bot_or_eq_Vspan`, `eq_Vspan_finrank_of_wreathW_invariant`, `eq_Vspan_finrank_of_ne_bot`, `wreathW_invariant_le_total` (`GaloisGroups/LemmaU`) | none | |

### The square test

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Lemma S (Stoll) | `lemmaS` (`GaloisGroups/LemmaS`) | none | |
| Corollary 6.1 (`R_j ≠ 0` iff `D_j ∈ L_{j-1}^{×2}`; `G_r = W_r` iff `D_1,…,D_r` independent modulo squares; decision without factorization) | `relationModule_ne_bot_iff`, `finrank_adjoin_range_eq_two_pow_iff` (`GaloisGroups/MultiQuadratic`); `kummerEquiv`, `kummer_quadratic_duality`, `exists_isSquare_mul_prod_of_card_le` (`Towers/Kummer2`); `levelChar`, `card_hom_wreathW`, `abelianization_W` (`Towers/Wreath`); `cor61_norm`, `cor61_level`, `cor61_maximal`, `cor61` (`Towers/Stoll`); `cor61_tower` (`TowersField/Levels`); `isSquare_prod_pow_iff`, `exists_nonsquare_base`, `isSquare_prod_D_iff`, `cor61_test` (`Towers/IndepTest`) | none; the cost of factor refinement [BDS93] is `FactorRefinementSpec` (field `factorRefinement` of `Level0Spec`) | Quadratic Kummer duality is proved from Hilbert 90 (`kummerHom_surjective`). `cor61_test` proves that the decision procedure (coprime base, square-root replacement, `𝔽_2` linear algebra) is correct; the procedure is not written as a program with a cost bound |
| Theorem 6.2(a) (`R_r = V_{j*}`, `\|G_r\| = \|W_{r-1}\| 2^{2^{r-1} - j*}`) | `relationModule_wreathW_invariant`, `relationModule_eq_Vspan_finrank` (`GaloisGroups/TowerOrder`); `thm62a_tower` (`TowersField/Thm62`) | none | |
| Theorem 6.2(b) (`V_j ⊆ R_r` iff `γ_S ∈ Θ_S`; `[F_S:ℚ] ≤ 2^{2^k-1}`; `t_S ≤ 2^k + (\|S\|+1)(r-1-k)`) | `thm62b_reduction`, `gammaS_mem_fixedField`, `thm62b_kummer`, `thm62b_card`, `thm62b` (`Towers/H1Layers`); `finrank_fieldS_le`, `index_stabW_le` (`Towers/ThetaDegree`); `eq_deepChar`, `closure_deepFlips` (`Towers/ThetaChars`); `exists_stab_topMap`, `card_hom_stabW_le`, `thm62b_tS` (`Towers/ThetaCount`); `thetaZ`, `kummer_thetaZ`, `thetaZ_mem_fixedField` (`TowersField/Thm62`) | none | The bound is proved as `t_S ≤ 2^k - 1 + (\|S\|+1)(r-1-k)`. The proof uses the upper bound `\|S\|+1` on the number of `H'`-orbits. The computation of `L_k` with Landau's algorithm to find the quadratic subextensions of `L_k/F_S` enters through the contract `LayerDataOK` (`TowersField/Thm62c`) |
| Theorem 6.2(c), unconditional bound `2^{O_C(r log r)}` | `thm62c_tS_bound`, `thm62c_iterate`, `thm62c_two_pow_lt` (`Towers/H1Layers`); `squareTestNF`, `squareTestNF_correct`, `layerTest`, `scanLayers`, `thm62cProg`, `thm62c_run`, `thm62c_cost` (`TowersField/SqTestNF`, `TowersField/Thm62c`); `fieldS_degree_le` (`TowersField/Thm62c`) | `Level0Spec O` (field `nfFactor`); `LayerDataOK data O n hn` (presentation of `F_S` and of the `2^{t_S}` candidates) | `thm62c_run`: the scan returns `(dim R, [L_{n+1}:ℚ])`. `thm62c_cost`: cost `≤ K j_max 2^t (s+2)^K` for layer data of cost `K 2^t (sz+2)^K`. `LayerDataOK` is a contract on the layer data; Theorem 6.2 is not among the final theorems |
| Theorem 6.2(c) under QRH (polynomial in `2^r`) | `mem_span_iff_symbol_mem_span`, `mem_span_iff_exists_solution`, `symbolMap_injective_iff`, `symbolMap_injective` (`GaloisGroups/SymbolSeparation`); `thm62c_cost_qrh` (`TowersField/Thm62c`) | `LayerDataOK` | Lean proves the linear algebra over `𝔽_2` of the symbol vectors and the scan cost `≤ j_max K (2^n + sz + 2)^K` for a layer test of cost polynomial in `2^n`. The relative Chebotarev estimate for `F_S(√α)/F_S` and the discriminant bounds of the proof (`Δ_{F_S}^{[L:F_S]} ≤ Δ_L`) are not formalized; `chebScanQuot` scans over `ℚ` and gives `2^{O(r²)}` |

### Descent

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Lemma H90 | `h90_identity`, `h90_square_class` (`GaloisGroups/H90Descent`) | none | |
| Corollary 6.3 (descent when `N(δ_r)` is a square) | `cor63a_class`, `cor63a`, `sib_gen`, `cor63b`, `cor63c` (`TowersField/Cor63`) | none | `cor63b`, `cor63c` are also the clauses of `TowerSpecs` (`TowersField/Specs`) |

### A lower bound for local methods

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Proposition W (group part: `G_1`, `G_2` transitive, index 2, same orbits on `k`-tuples for `k < N/4`; the relations separating them have weight `N/4`, orbit size `2^{N/4}`) | `propW_index`, `propW_transitive`, `propW_same_orbits`, `mem_layer_iff`, `layer_card_support`, `card_layer`, `layer_eq_orbit`, `wrSub_transitive`, `wrSub_relIndex`, `treeW_Vlow`, `treeW_Vhigh`, `treeW_transitive` (`GaloisGroups/PropW`); `exists_ann_agree`, `same_orbits`, `Vhigh_weight`, `W_same_orbits` (`GaloisGroups/WOrbits`); `layer_weight` (`GaloisGroups/WeightLayer`) | none | |
| Proposition W for towers (Šafarevič's theorem gives towers with relation module `V_{n/2}`, `V_{n/2+1}`; the product over a separating relation lies in a field of degree `2^{N/4}`) | `treeW_le_wreathW`, `propWG1_isPGroup`, `propWG2_isPGroup`, `propW_realized`, `propWG_top`, `separating_index`, `separating_fixedField` (`TowersField/PropWTowers`) | `Shafarevich` (field `shafarevich`, [Saf54, SW98]) for `propW_realized` | `propWG_top` is the group form of the statement on the top layer; the identification of the top relation module is quadratic Kummer duality |

### Classes invisible to local tests

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Local symbols and `Ш_cyc` (central extension `c_γ`, symbol `-1` iff the lift has order `2f`; `H²(C,𝔽_2) = 0` for odd cyclic `C`) | `isCoboundaryOn_of_odd`, `isCoboundaryOn_zmultiples_of_odd`, `isCoboundary2_of_odd`, `H2_trivial_eq_zero_of_odd` (`GaloisGroups/OddCohomology`); `ShaCycVanishes`, `IsCocycle2`, `IsCoboundary2` (`GaloisGroups/ShaCyc`); `ShaCycZero`, `H2π_eq_zero_iff_isCoboundaryT` (`Towers/ShaGeneral`) | none | The identification of the local symbol with the order of a Frobenius lift in a central extension is not formalized |
| Theorem 6.4(1) (`Ш_cyc = 0` for elementary abelian, cyclic, `W_r`) | `Theorem64`, `ShaCycSpec` (`Interface/Statements`, `Interface/Contracts`); `theorem64`, `shaCycSpec_proof`, `shaCycVanishesM_iff`, `detects_iff` (`Main/Bridges`); `shaCycZero_of_elementary` (`Towers/ShaGeneral`); `shaCycZero_of_cyclic'`, `sha_W` (`Towers/ShaWr`); `shaCycVanishes_of_elementary`, `shaCycVanishes_of_cyclic` (`GaloisGroups/ShaCyc`) | none for `theorem64`, which takes no argument; the `W_r` clause of `ShaCycSpec` has the premises `AdemMilgramDetection` (field `ademMilgram`, [AM04, Cor. VI.1.4]) and `KunnethDetection` (`Interface/Literature`) | `ShaCycSpec` states the `W_r` clause as `AdemMilgramDetection → KunnethDetection → ∀ r, ShaCycVanishesM (wreathW r)`; the elementary abelian and cyclic clauses have no premise. The detection statements are in degrees `≤ 2`, with the subgroups given by homomorphisms |
| Theorem 6.4(2) (`Ш_cyc(C_{2^a} × C_{2^b}) ≠ 0`, `a ≥ 2`, `b ≥ 1`; `Ш_cyc(Q_8) = H²(Q_8,𝔽_2)`) | `not_shaCycZero_prod` (`Towers/ShaWr`); `not_shaCycVanishes_prod`, `cupCocycle_isCycTrivial` (`GaloisGroups/ShaCyc`); `sha_Q8` (`Towers/ShaQ8`) | none | The `Q_8` clause is proved from the relations `hgh⁻¹ = g⁻¹`, `h² = g²` and a cyclic coboundary criterion (`isCoboundaryOnT_zpowers_of_sum`), without the cohomology ring |
| `SmallGroup(32,2)` and the 7 of 26 transitive `2`-subgroups of `S_8` with `Ш_cyc ≠ 0` | no Lean statement | | GAP computation of §7.1 |

### Giant tops

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Theorem B(a) (`R ∈ {0, ⟨1⟩, E, 𝔽_2^m}`; `\|Gal f\| = \|P\| 2^{m - dim R}`) | `TheoremBPartA` (`Interface/Statements2`), `theoremBPartA` (`TowersField/ThmBField`); `thmB_order`, `relMod_lattice`, `minpoly_sqrt_eq`, `adjoin_rootSet_sqrt` (`TowersField/ThmBField`); `theoremB_a`, `relationModule_lattice` (`Towers/TheoremB`); `invariant_lattice`, `symmetric_lattice`, `alternating_lattice` (`GaloisGroups/KummerLattice`) | none | The Lean form is `\|Gal(f)\| · \|R\| = \|P\| · 2^m` for `f` the minimal polynomial of `√δ` |
| Theorem B(b) (the three tests decide `R`; at most four square tests) | `IsSqTestAlg`, `thmBProg`, `thmBProg_isThmBAlg`, `theoremBFor_thmBProg` (`TowersField/ThmBProg`); `theoremB_main`, `theoremBFor_main` (`Main/Towers`); `theoremB_tests_determine` (`GaloisGroups/TheoremBTests`); `aut_vdm`, `fixes_of_even`, `sq_LP_iff` (`TowersField/ThmBTests`); `TheoremB`, `ThmBSpec`, `IsThmBAlg` (`Interface/Statements`, `Interface/Contracts`, `Interface/Contracts2`) | `IsSqTestAlg sq` (square tests in `ℚ`, `ℚ(β_1)`, `ℚ(β_1,β_2)` in polynomial time); `Level0Spec O` | `theoremB_main (hsq : IsSqTestAlg sq) : TheoremB`. `thmBProg sq` makes six square tests (the element and `w²` times the element, in each of the three fields), `w = ∏_{i<j}(β_i - β_j)`, and decodes `R`. In `paper_theoremsFinal`, `sq` is the cited computation `CitedSqTestAlg`, which presents the three fields and tests squares through the factorization oracle (`squareTestNF_correct`, `TowersField/SqTestNF`) |

### Prime degree

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Theorem C2(1) (a certificate proves that `G` is not solvable) | `c2_part1`, `theoremC2` (`Main/TheoremC2`); `galois_not_solvable_of_certificate`, `certificate_labelled`, `rootCountMod_eq_natCard` (`NumberTheory/PrimeDegreeCert`, `NumberTheory/C2Final`); `certificate_not_solvable'`, `galoisPrimeDegree`, `IsAffine.fixCount_le_one` (`GaloisGroups/PrimeDegree`) | none | Galois's theorem on solvable groups of prime degree (`galoisPrimeDegree`) is proved. `IsC2Certificate` (`Interface/Statements`): `q ∤ disc f`, `2 ≤ rootCountMod f q ≤ p - 1` |
| Theorem C2(2) (under [JZ23] a certificate proves `A_p ≤ G`) | `c2_part2` (`Main/TheoremC2`); `certificate_alternating'` (`GaloisGroups/PrimeDegree`) | `JZ23PrimeDegree` (field `jz23`, [JZ23]), for `p ∉ {11, 23}` and `p ≠ (ℓ^d - 1)/(ℓ - 1)` | The hypothesis is a premise of the statement, `JZ23PrimeDegree → …` |
| Theorem C2(3) (under QRH a certificate exists below `(δ⁻¹ p log\|disc f\|)^{C/δ}`) | `c2SpecQRH` (`Main/TheoremC2`); `c2SpecDelta`, `certC2_of_constant`, `exists_kPointFieldsIn`, `abs_sum_fixed_sub_primeCount_le` (`NumberTheory/C2Final`, `NumberTheory/C2Bridge`, `NumberTheory/C2Count`); `certC2_exists`, `primeSum_approx` (`Towers/PrimeCert`); `li_dominates` (`Towers/LiBound`); `fswComponents_of_fsw`, `discComponents_of_serre` (`NumberTheory/C2Bridge`); `phi_nonneg_and_pos_iff`, `sum_phi_fixCount`, `exists_mem_two_le_fixCount_of_not_isSolvable`, `one_le_moment_of_not_isSolvable` (`GaloisGroups/PrimeDegree`) | `QRH δ`, `AnalyticLiterature` (`FSWChebotarev δ` part (a), `SerreDiscBound`) | `C2SpecQRH` (`Interface/Contracts`) has `C` after `δ`, since the constant `c₁` of [FSW26] (a) in `FSWChebotarev δ` may depend on `δ` and `C` grows with it. The statement with `C` before `δ` (`C2Spec`) follows from `FSWUniform` (`c2Spec_of_uniform`, `NumberTheory/C2Final`) |

## §7 Computations and formalization

### §7.1 Computations

The computations of §7.1 are Python and GAP scripts. The rows list the Lean results that prove the
mathematical steps those scripts use.

| statement | Lean | hypotheses | notes |
|---|---|---|---|
| Algorithm A3 on the three octic fields: `R_4 = 14·56`, Steiner system, `\|G\| = 1344` | `affine_of_plane_map` (`GaloisGroups/PlaneAffine`); `stdGens`, `closure_stdGens` (`Three/AlgCore`) | none | The step "`φ(x,y,z) = x ⊕ y ⊕ z` is preserved, so `G ≤ AGL(V)`" is `affine_of_plane_map`; the output `AGL(V)` with its generators is `stdGens`, `closure_stdGens` |
| The obstruction of Remark 4.4 | no Lean statement | | See Remark 4.4 |
| Cameron demonstrations and their table | `rook3_self_complementary`, `rook3_ambiguous` (`GaloisGroups/RookCliques`) | none | These prove the statements on `K_3 □ K_3`. `Gal(x^m - x - 1) = S_m` for `m = 7, 8` is cited from [Osa87] |
| Recognition checks (affine planes, `ASp`, `Sp_{2d}(2)`) | `recogProg_correct` (`Geometry/RecognitionCorrect`) and the rows of Proposition 4.8 | as Proposition 4.8 | The recognition steps are proved for all parameters |
| Tower checks (module structure of `W_r`, Kummer giant tops, the census of `Ш_cyc`) | `eq_bot_or_eq_Vspan` (`GaloisGroups/LemmaU`); `propW_same_orbits`, `layer_eq_orbit` (`GaloisGroups/PropW`); `theoremBPartA` (`TowersField/ThmBField`) | none | Lemma U and Proposition W are proved for all `r`, Theorem B(a) in general; the census of `Ш_cyc` for `8Tk` and `SmallGroup(32,2)` is a GAP computation |

### §7.2 Formalization

The text of §7.2 describes the 33 modules at the root of `GaloisGroups/`. The table maps them to the
statements of this map.

| module of §7.2 | statements in this map |
|---|---|
| `ControlFlow` | case analysis of Theorems A and A4 over an abstract output type: `algA`, `algA_correct`, `algA4`, `algA4_correct`, `quasipoly_bound`, `boundA_quasipoly`. The end-to-end proof of Theorem A is `algAWith_correct` (`Main/TheoremAProg`), which does not use `ControlFlow` |
| `ResolventPoint` | Lemma 2.5 (`exists_nat_not_root`, `exists_injective_eval`); the choice of `c_0` in §3.3 and of `c` in Proposition 1.2 |
| `Subdirect` | Lemma 2.8 |
| `JohnsonPrime`, `JohnsonCliques` | Lemma 2.9(b) (`johnson_prime`); Lemma 3.2 (`common_neighbour_cases`, `star_part_adj`, `top_part_adj`, `star_top_not_adj`, `star_inter`, `star_meet_of_card_inter`, `biUnion_erase`) |
| `JohnsonOrbital`, `JohnsonTransitive` | Lemma 3.1 |
| `RookCliques`, `CartesianPower` | Remark 3.4; §7.1 |
| `LinkingTest`, `CertifySocle` | Lemma 3.5 |
| `OuterPart` | Lemma 3.6(b), Proposition 4.9 |
| `PlaneAffine`, `A3Correct` | Lemma 4.2, Theorem A3, §7.1 |
| `ProjectiveGeometry` | Lemmas 4.6 and 4.7 (lines, counts, Veblen–Young, closure of an affine space) |
| `QuadraticForms` | Proposition 4.8, case (Q) (`QuadForm2.add_polar_shift`, `QuadForm2.card_zeros_shift`, `QuadForm2.completion_iff`, `QuadForm2.basepoint_free`) |
| `ProductPrimitive` | Lemma 5.1 |
| `ChainBound` | the final inequalities of the proof of Proposition 1.3 |
| `LemmaU`, `LemmaS`, `H90Descent` | Lemma U, Lemma S, Lemma H90 |
| `MultiQuadratic`, `TowerOrder` | §6.1 order formula, Corollary 6.1, Theorem 6.2(a) |
| `SymbolSeparation` | Theorem 6.2(c) under QRH |
| `WeightLayer`, `WOrbits`, `PropW` | Proposition W |
| `ShaCyc`, `OddCohomology` | `H²` of odd cyclic groups (classes invisible to local tests); Theorem 6.4 |
| `KummerLattice`, `TheoremBTests` | Theorem B(a), B(b) |
| `PrimeDegree` | Theorem C2 (Galois's theorem, certificates, the moment `(p-2) o_2 - o_3`) |
| `PrimeDegreeAverage` | the alternative route to `(p-2) o_2 - o_3 ≥ 1` through Burnside's theorem on groups of prime degree (`sum_phi`, `orbits_three_le`, `sum_phi_ge`); the proof of Theorem C2(3) uses `one_le_moment_of_not_isSolvable` (`GaloisGroups/PrimeDegree`) |

The five hypotheses listed at the end of §7.2 (and in the README) correspond to the end-to-end
development as follows.

| hypothesis of §7.2 | form in the end-to-end development |
|---|---|
| `MarotiTrichotomy` | `MarotiTheorem` (field `maroti` of `Literature`) with `large_order_giant_or_cameron'` (`Main/TheoremAProg`) |
| `LandauSpec` | `LandauSpec'` (field `landau` of `Level0Spec`), with the output matched to the labels by `landau_labels` |
| `TwoTransClassification`, `RecognitionSpec` | `prop45` (`Geometry/Prop45`), `recogProg_correct` (`Geometry/RecognitionCorrect`) and the rows of Proposition 4.9; the classification enters through `BurnsideTwoTransitive`, `TwoTransitiveAlmostSimpleList`, `HeringTheorem` |
| `AffineThreeTransitiveIsFull V` | proved for `5 ≤ dim V` (`affineThreeTransitiveIsFull_of_five_le`, `Three/AffineFull`) |
| `PrimeDegreeDichotomy p` | `JZ23PrimeDegree` (field `jz23`) |

### §7.3 Further directions

The section states no theorem; the orders `n^{Θ(log n)}` of `PGL_d(q)` on 2-spaces and of
`𝔽_q^d ⋊ O_d(q)` are not formalized.

### Programs

Each program is a computable definition in the cost monad; the algorithmic theorems are stated for
these named programs.

| program | module | statement | correctness and cost |
|---|---|---|---|
| `algAWith ord` (with `coreA`, `stepA3`–`stepA6`) | `Main/TheoremAProg` | Theorem A, Theorem 1.1 | `algAWith_correct` (`Main/TheoremAProg`), `algAWith_cost` (`Main/TheoremACost`), `algAWith_theorem11Costs` (`Main/Theorem11`), `algAWith_theoremAFor`, `algAWith_theorem11For` (`Main/Paper`) |
| `algA3Main` | `Main/TheoremA3` | Theorem A3 | `algA3Main_correct`, `algA3Main_cost`, `theoremA3` |
| `algA4With outer c` | `Main/TheoremA4` | Theorem A4 (steps 1–4; steps 5–6 through the parameter `outer`) | `algA4With_correct_run`, `algA4With_cost`, `algA4With_isTheoremA4Alg` |
| `paperAlgorithms ord outer red sq pres giantRel` | `Main/Paper` | the named programs of all algorithmic statements | `paperAlgorithms_correct`, `paper_statements`, `paper_theorems`; `paperAlgorithmsMain outer red sq pres giantRel` (`ord = groupOrderP`): `paperAlgorithmsMain_correct_generic`, `paper_theoremsMain_generic`; `paperAlgorithmsFinal outer sq pres stage` (`ord = groupOrderP`, `red = red12`, `giantRel = giantRelP stage`): `paperAlgorithmsFinal_correct`, `paper_theoremsFinal`; with `outer := outerProg modelMain coordMain`: `paperAlgorithmsMain_correct`, `paper_theoremsMain` (`Main/Final`) |
| `groupOrderP` | `Main/GroupOrder` | order of a permutation group from generators (Schreier–Sims) | `isOrderAlg_groupOrderP` (`Main/Paper`) |
| `thmBProg sq` | `TowersField/ThmBProg` | Theorem B(b) | `thmBProg_isThmBAlg`, `theoremBFor_thmBProg` (`TowersField/ThmBProg`), `theoremB_main`, `theoremBFor_main` (`Main/Towers`) |
| `prop13Prog C` | `TowersField/Prop13Prog` | Proposition 1.3 | `prop13Prog_correct`, `prop13Prog_cost` |
| `check13 pres giant C` | `TowersField/Prop13Prog` | Proposition 1.3 (check of the hypothesis) | `check13_correct`, `check13_cost`, `prop13_isProp13Alg` (`TowersField/Prop13Prog`), `prop13_main` (`Main/Towers`) |
| `thm62cProg test n jmax` | `TowersField/Thm62c` | Theorem 6.2(c) | `thm62c_run`, `thm62c_cost`, `thm62c_cost_qrh` |
| `cameronProg progT progR progL` (with `structProg`) | `CameronGalois/BranchProg`, `CameronGalois/StructProg` | Algorithm 3.7, Theorem 3.8 | `isCameronBranchAlg_cameronProg` (`CameronGalois/Main`) |
| `capLandau` | `Main/CameronLen` | Landau's algorithm with the list cut at the bound, used by `cameronProg` in `algAWith` | `capLandau_isLandauLabSepAlg`, `length_capLandau_le` |
| `algA3 stab tup giant landau`, `thmA3Prog prep stab tup giant landau` | `Three/AlgA3`, `Three/Cost`, `Three/Spec2` | Algorithm 4.3 | `algA3_correct`, `algA3_cost`, `algA3_isA3BranchAlg`, `thmA3Prog_isTheoremA3Alg` |
| `recogProg progR progT` (with `recogLocal`) | `Geometry/Recognition`, `Geometry/RecognitionCorrect`, `Geometry/Dispatch` | Proposition 4.8 | `recogProg_correct`, `recogProg_run`, `recogProg_cost` |
| `prepP` | `Main/Prep` | reduction to monic input and labels (§2.1) | `prepP_isPrepA3Alg`, `prep_correct`, `prep_cost` |
| `red12 c primAlg` | `NumberTheoryProg/P12Prog` | Proposition 1.2 | `red12Core_correct`, `red12Tail_correct` (`NumberTheoryProg/P12Correct5`), `isProp12Alg_red12` (`NumberTheoryProg/P12Cost3`); `prop12_of` (`Interface/Statements2`) gives `Prop12` |

The subroutine programs of the algebraic–numerical core, each with the theorem that it meets its
contract in `Interface/Contracts2`:

| program | module | contract theorem | paper |
|---|---|---|---|
| `primTest` | `Core/Primitivity` | `primTest_isPrimitivityTestAlg` (`Core/ContractsWP1`) | Theorem 2.2 |
| `giantP` | `Core/GiantTest` | `giantP_isGiantTestAlg` (`Core/ContractsWP1`) | Theorem 2.4 |
| `giantRelP stage` | `Main/GiantRelProg` | `giantRel_isAlg` (`Main/GiantRel`) | Theorem 2.4, relative form |
| `stabOrbP` | `Core/Orbits2` | `stabOrbP_isStabOrbitsAlg` | Lemma 2.3 |
| `setOrbP` | `Core/Orbits2` | `setOrbP_isResolventOrbitsAlg` | Lemma 2.5 (subsets) |
| `tupleOrbP` | `Core/TupleOrb` | `tupleOrbP_isResolventTupleOrbitsAlg` | Lemma 2.5 (tuples) |
| `labResP` | `Core/LabRes` | `labResP_isLabelledResolventAlg` | §2.1, Lemma 2.5, §3.3 |
| `symPolySLPP` | `Core/SymSLP` | `symPolySLPP_isSymPolySLPAlgL` | §2.1 (integer polynomials by rounding) |
| `symPolyP` | `Core/SymPoly` | `symPolyP_isSymPolyAlg` (`Core/ContractsWP1`) | §2.1, on expanded polynomials, whose support has no computable enumeration; its computable form is `symPolySLPP`, which the algorithms use |
| `landauLabP` | `Core/LandauProg` | `landauLabP_isLandauLabSepAlg`, `landauLabP_isLandauLabAlg` (`Core/LandauCost`) | Theorem 2.1 |
| `matchLabelP` | `Core/MatchLabel` | `matchLabelP_isMatchLabelAlg` (`Core/ContractsWP1`) | §2.1 (labels) |
| `labApproxP` | `Core/LabApprox` | `labApprox_spec`, `labApprox_cost` | §2.1 (labelled approximations) |

## Hypotheses of the final theorems

`paper_theoremsMain` and `paperAlgorithmsMain_correct` take `hSG : SymplecticTransvectionsGenerate`
(the generation of the symplectic group by transvections, Artin, *Geometric Algebra*, ch. III) and
the cited computations `CitedSqTestAlg sq`, `CitedChainPresAlg pres` and `IsRootStageAlg stage`.
The outer program is `outerProg modelMain coordMain`, and `isOuterAlgA4_main` proves that it meets
`IsOuterAlgA4`. `paper_theoremsOuter` and `paperAlgorithmsOuter_correct` keep the model and
coordinatization programs as parameters (`OuterSubsSpec model coord`), and `paper_theoremsFinal` and
`paperAlgorithmsFinal_correct` take `IsOuterAlgA4 outer` in place of `hSG`.
The cited literature occurs inside the statements: `TheoremA` assumes `Literature` and
`AutAlternating`, `TheoremA4` and `Prop12` assume `QRH δ`, `AnalyticLiterature` and `Literature`,
`TheoremC2` has `JZ23PrimeDegree` as the premise of part (2), and `Theorem64` has
`AdemMilgramDetection` and `KunnethDetection` as the premises of its `W_r` clause. Every algorithmic
statement assumes `Level0Spec O` of the oracle.

### Cited literature

The fields of `Literature` ([`Interface/Literature.lean`](GaloisGroups/E2E/Interface/Literature.lean)):

| Lean name (field) | content | citation | used in |
|---|---|---|---|
| `MarotiTheorem` (`maroti`) | primitive `G` is a giant, a Cameron group, `M_11`, `M_12`, `M_23`, `M_24` (by degree), or `\|G\| ≤ n ∏_{i<⌊log₂ n⌋}(n - 2^i)` | [Mar02, Thm 1.1] | Theorem 2.7; Theorems A, 1.1; Proposition 1.3 |
| `SixTransitiveGiant` (`sixTransitive`) | a 6-transitive group of degree `≥ 8` contains `A_n` | [Cam81]; [Len92, Thm 3.6] | Theorem 2.4; Theorems A, A3, 3.8; Proposition 1.3 |
| `BurnsideTwoTransitive` (`burnside`) | a 2-transitive group is of affine type or almost simple | [DM96, Thm 4.1B] | §2.3; Propositions 4.1, 4.5 |
| `TwoTransitiveAlmostSimpleList` (`twoTransitiveList`) | the almost simple 2-transitive groups, with order bounds in place of the unitary, Suzuki and Ree families and degree bounds for the sporadic cases | [DM96, §7.7], [Cam99, Ch. 7] | Proposition 4.5 |
| `ThreeTransitiveAlmostSimple` (`threeTransitive`) | an almost simple 3-transitive group of degree `> 24` that is not a giant lies between `PSL_2(q)` and `PΓL_2(q)` | [DM96, §7.7] | Proposition 4.1 |
| `HeringTheorem` (`hering`) | transitive linear groups on nonzero vectors; the `G_2(q)'` class by an order bound, the exceptional classes by `p^m ≤ 3481` | [Her74, Her85], [Cam99, App. 1] | Proposition 4.5 |
| `HeringTheoremEven` (`heringEven`) | the case `p = 2` with the `G_2(q)'` class as `G_0 ≤ ΓL_6(q)`, `\|G_0\|` dividing `q⁶(q⁶-1)(q²-1)(q-1)f`, and the exceptional class as `m = 4` | [Her74, Her85] | Proposition 4.1 (as `HeringEven`, `Three/Hering`) |
| `CameronKantor` (`cameronKantor`) | a 2-transitive subgroup of `PΓL_d(q)`, `d ≥ 3`, contains `PSL_d(q)`, apart from `A_7` on 15 points | [CK79] | §2.3; not used by the proofs |
| `FTPGProjective`, `FTPGAffine` (`ftpgProjective`, `ftpgAffine`) | fundamental theorems of projective and affine geometry, for finite fields | [Art57] | §4.2; not used by the proofs |
| `WittSymplectic` (`wittSymplectic`) | Witt's extension theorem for alternating forms | [Art57, Ch. III] | Lemma 4.6 (Y), Proposition 4.8 |
| `WittQuadraticChar2` (`wittQuadratic`) | Witt's extension theorem for quadratic forms on `𝔽_2^a` with nondegenerate polar form | docstring of `WittQuadraticChar2` | Lemma 4.6 (Q), Proposition 4.8 |
| `SabidussiUnique` (`sabidussi`) | unique prime factorization of connected graphs | [Sab60] | Lemma 2.9(a); Proposition 3.3; Theorems A, 3.8 |
| `ImrichMillerPower` (`imrichMiller`) | automorphisms of `F^{□r}` for prime `F` permute the factors | [HIK11, §6.2] | Lemma 2.9(c); Proposition 3.3; Theorems A, 3.8 |
| `RamrasDonovan` (`ramrasDonovan`) | `Aut J(m,k) = S_m` for `m ≠ 2k` | [RD11] | Lemma 2.9(c); not used (`johnson_aut_induced` proves it for `m > 2k`) |
| `JZ23PrimeDegree` (`jz23`) | `PrimeDegreeDichotomy p` for `p ∉ {11, 23}`, `p ≠ (ℓ^d-1)/(ℓ-1)` | [JZ23] | Theorem C2(2) |
| `Shafarevich` (`shafarevich`) | every finite solvable group is `Gal(L/ℚ)` | [Saf54], [SW98] | Proposition W (realization) |
| `AdemMilgramDetection` (`ademMilgram`) | `H^{≤2}(W_{r+1}; 𝔽_2)` is detected by an elementary abelian subgroup and `W_r × W_r` | [AM04, Cor. VI.1.4] | Theorem 6.4(1) |

Three standard facts that the paper uses without citation are definitions in `Interface/Literature`
outside the structure `Literature`:

| Lean name | content | used in |
|---|---|---|
| `AutAlternating` | for `m ≥ 5`, `m ≠ 6`, every automorphism of `A_m` is conjugation by an element of `S_m` ([DM96, Thm 8.2A] in the docstring) | Lemma 3.5 for `m ≥ 7`; Theorems 3.8, A |
| `KunnethDetection` | Künneth detection of `H^{≤2}(·; 𝔽_2)` by products of detecting families ([AM04, Ch. II] in the docstring) | Theorem 6.4(1) for `W_r` |
| `SymplecticTransvectionsGenerate` | `Sp(V,B)` is generated by symplectic transvections ([Art57, Ch. III] in the docstring) | Proposition 4.8 (Y), (Q) |

The fields of `AnalyticLiterature` ([`Interface/Cheb.lean`](GaloisGroups/E2E/Interface/Cheb.lean)):

| Lean name (field) | content | citation | used in |
|---|---|---|---|
| `FSWHypothesis` (`fsw`), `FSWChebotarev δ` | effective Chebotarev density under a zero-free region: (a) counting estimate, (b) primes of norm in `(x/2, x]` | [FSW26, Thm 1.1, Cor. 1.2] | Theorem 2.10; Propositions 1.2, 4.9; Theorems 6.2(c), C2(3) |
| `SerreDiscBound` (`serre`) | `log Δ_M ≤ (n_M - 1) Σ_{p ∈ P(M)} log p + n_M log n_M · \|P(M)\|` for `M/ℚ` Galois | [Ser81, Prop. 6] | Lemma 2.11; Proposition 4.9; Theorems 6.2(c), C2(3) |

The assumption `QRH δ` (`Interface/Cheb`) is a hypothesis of Theorem A4, Proposition 1.2,
`chebScanQuot`, `prop12_math_full`, `c2SpecDelta` and of the statements that use them. GRH implies
it with `δ = 1/2`, and [CT26] proves it with `δ = 1/32`: `CureThornerQRH` is `QRH (1/32)`, and
`cureThornerQRH_of_zeroFree` (`Main/QRH`) derives it from the statement `CTZeroFreeStatement` of the
Lean formalization of [CT26].

### Cited algorithms

The fields of `Level0Spec O` ([`Interface/Oracles.lean`](GaloisGroups/E2E/Interface/Oracles.lean))
specify the cited subroutines and the cost model:

| field | content | citation | used in |
|---|---|---|---|
| `pan` (`PanSpec`) | approximations of the roots of a monic separable `f ∈ ℤ[X]` to `P` bits, matched with the roots | [Pan02] | §2.1; every program |
| `lll` (`LLLSpec`) | monic irreducible factors over `ℚ` | [LLL82] | Lemmas 2.3, 2.5; Algorithms 3.7 and 4.3 |
| `nfFactor` (`NFFactorSpec`) | monic irreducible factors over a number field | [Len83, Lan85] | Theorems B(b), 6.2(c) |
| `landau` (`LandauSpec'`) | Landau's algorithm: presentation of the splitting field, roots and all elements of `Gal(g/K)` when `\|Gal\| ≤ b`, `none` otherwise | [Len92, Thm 3.2] | Theorem 2.1; every branch of Theorem A |
| `landauMiller` (`LandauMillerSpec`) | a maximal chain of subfields of `ℚ(α)` | [LM85] | Theorem 2.2; Proposition 1.3 |
| `fhs` (`FHSSpec`) | Cartesian prime factorization with coordinates | [FHS85], [Sab60] | Lemma 2.9(a); Proposition 3.3 |
| `shoup` (`ShoupSpec`) | an irreducible polynomial of degree `κ` over `𝔽_p` | [Sho90] | §2.1; Propositions 1.2, 4.9 |
| `berlekamp` (`BerlekampSpec`) | the roots of a polynomial in `𝔽_p[x]/(m)` | Berlekamp's deterministic algorithm (§2.1) | §2.1; Propositions 1.2, 4.9 |
| `factorRefinement` (`FactorRefinementSpec`) | a coprime base of a list of integers | [BDS93] | Corollary 6.1 (cost) |
| `prim` | the primitive operations of the cost model are answered exactly | | every program |
| `cost` | every query costs at most `K (size + 2)^K` | the polynomial running times of the cited algorithms | every cost statement |
| `ansBound` (`AnsSizeBound`) | every answer has size at most `K (size + 2)^K` | a subroutine writes at most as many symbols as its running time | every cost statement (`sizeHyp`, `Interface/Contracts2`) |

Three further computations in number fields are standard on top of the cited factorization
[Len83, Lan85]: primitive elements, minimal polynomials by resultants and coordinates (H. Cohen,
*A Course in Computational Algebraic Number Theory*, GTM 138, Springer 1993). Each is a contract on
a program, and each is a hypothesis of the final theorems:

| contract | file | content | used in |
|---|---|---|---|
| `CitedSqTestAlg sq` | [`Main/Cited.lean`](GaloisGroups/E2E/Main/Cited.lean) | square tests in `ℚ`, `ℚ(β₁)`, `ℚ(β₁, β₂)` at polynomial cost; equal to `IsSqTestAlg sq` (`TowersField/ThmBProg`) | Theorem B(b) |
| `CitedChainPresAlg pres` | [`Main/Cited.lean`](GaloisGroups/E2E/Main/Cited.lean) | presentations of the layers of the Landau–Miller chain at polynomial cost; equal to `IsChainPresAlg pres` (`TowersField/Prop13Prog`) | Proposition 1.3 |
| `IsRootStageAlg stage` | [`Main/GiantRelProg.lean`](GaloisGroups/E2E/Main/GiantRelProg.lean) | adjoining a root of an irreducible factor `h` of `g` to a number field `K`: a presentation of `K(α)` and the cofactor of `g`, at polynomial cost | relative giant test (Theorem 2.4), through `giantRel_isAlg`; Proposition 1.3 |

### The `OuterSubs` package

`GaloisGroups/E2E/OuterSubs/` (129 modules) contains the model and coordinatization programs of
Proposition 4.9. `modelMain` computes the model data `(S, e, ψ)` from the recognition output and
`coordMain` the residue coordinates at every prime of the scan; the families (P), (L), (Y), (Y2) and
(Q) are coordinatized by `coordFastP`, `coordFastAff`, `coordFastY`, `coordFastY2` and `coordFastQ`.
`isOuterAlgA4_main` proves that `outerProg modelMain coordMain` meets the contract `IsOuterAlgA4` of
steps 5–6 of Theorem A4, with `SymplecticTransvectionsGenerate` as the only geometric hypothesis.
The final statements with this program are `paper_theoremsMain` and `paperAlgorithmsMain_correct`.

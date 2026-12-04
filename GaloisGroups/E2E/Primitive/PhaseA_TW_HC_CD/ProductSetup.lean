import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebra
import GaloisGroups.E2E.Primitive.CartProdCore.CoordTower
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.PolyTools

/-!
# Product-Action Tower Setup (`PhaseA_TW_HC_CD.ProductSetup`)
Layer 2 setup utilities shared by `PhaseA_TW_HC_CD` and `PhaseB` PA branches:
`SliceTowerData`/`buildSliceTowerP`, `coarsenCartCandsP`, and `sliceLandauCompP`.
-/
set_option autoImplicit false
namespace GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open Equiv MulAction Finset BigOperators SimpleGraph
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.CartProdCore
open scoped Polynomial
local macro "polyB_auto" : tactic =>
  `(tactic| repeat first | assumption | exact polyB_id | exact polyB_const _ | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)
/-! ## Section 1: `SliceTowerData`, `buildSliceTowerP`, and Uniform Size/Cost Bounds -/
section SliceTower

/-- Coordinate-field tower packaged with the precomputed base and fiber SLPs per slice. -/
structure SliceTowerData (n : ℕ) (cand : CartProdCand n) where
  tower : CoordTowerData n cand
  baseSLPs : Fin cand.l → SLP n
  fiberSLPs : Fin cand.l → Fin cand.m → SLP n

/-- Correctness specification for `SliceTowerData`, extending `CoordTowerSpec` with slice
irreducibility and SLP consistency. -/
structure SliceTowerSpec {f : ℤ[X]} (ℓ : Labelling f) {cand : CartProdCand f.natDegree}
    (st : SliceTowerData f.natDegree cand) : Prop where
  tower_spec : CoordTowerSpec ℓ st.tower
  slice_irred : ∀ c : Fin cand.l, Irreducible ((st.tower.slicePoly c).toK (st.tower.baseNF c))
  baseSLPs_eq : ∀ c, st.baseSLPs c = coordTopSLP cand st.tower.c₀ st.tower.c₁ c
  fiberSLPs_eq : ∀ c x, st.fiberSLPs c x = coordFiberSLP cand st.tower.c₀ c x

/-- Builds the coordinate-field tower and verifies irreducibility of every slice polynomial over `baseNF c`. -/
def buildSliceTowerP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) :
    GProg (Option (SliceTowerData f.natDegree cand)) := do
  match ← buildCoordTowerBaseP f a cand with
  | none => pure none
  | some td => do
    let flags ← (List.finRange cand.l).mapM fun c => isIrredNFP (td.baseNF c) (td.slicePoly c)
    stepsLinP (cand.l * (cand.m + 1) + 1)
    if flags.all id then pure (some ⟨td, fun c => coordTopSLP cand td.c₀ td.c₁ c, fun c x => coordFiberSLP cand td.c₀ c x⟩)
    else pure none

#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.buildSliceTowerP

private theorem irreducible_of_pretransitive_galPermGroup {K : Type*} [Field K] [Algebra K ℂ]
    {g : K[X]} (hmon : g.Monic) (hsep : g.Separable) {m : ℕ} (hm : 0 < m)
    (e : Fin m ≃ g.rootSet ℂ) (htr : IsPretransitive (galPermGroup g ℂ e) (Fin m)) : Irreducible g := by
  let r0 : g.rootSet ℂ := e ⟨0, hm⟩; have hr0 : Polynomial.aeval (r0 : ℂ) g = 0 := (Polynomial.mem_rootSet_of_ne hmon.ne_zero).1 r0.2
  have hint : IsIntegral K (r0 : ℂ) := ⟨g, hmon, hr0⟩; set q := minpoly K (r0 : ℂ)
  have hall : ∀ r : g.rootSet ℂ, Polynomial.aeval (r : ℂ) q = 0 := fun r => by
    obtain ⟨⟨_, σ, rfl⟩, hσ⟩ := htr.exists_smul_eq (e.symm r0) (e.symm r)
    have hrσ : σ • r0 = r := by
      have h2 : e (galPerm g ℂ e σ (e.symm r0)) = e (e.symm r) := congrArg e hσ
      rwa [galPerm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    let sf := splittingFieldLabel g ℂ e
    have hsf0 : algebraMap g.SplittingField ℂ (sf (e.symm r0)) = (r0 : ℂ) := by simpa using algebraMap_splittingFieldLabel g ℂ e (e.symm r0)
    have hsf_r : algebraMap g.SplittingField ℂ (σ (sf (e.symm r0))) = (r : ℂ) := by rw [← splittingFieldLabel_galPerm g ℂ e σ (e.symm r0), algebraMap_splittingFieldLabel, galPerm_apply, Equiv.apply_symm_apply, hrσ]
    have h0_sf : Polynomial.aeval (sf (e.symm r0) : g.SplittingField) q = 0 := by apply (algebraMap g.SplittingField ℂ).injective; rw [map_zero, ← Polynomial.aeval_algebraMap_apply, hsf0]; exact minpoly.aeval K (r0 : ℂ)
    have hσ_sf := Polynomial.aeval_algHom_apply σ.toAlgHom (sf (e.symm r0) : g.SplittingField) q; rw [h0_sf, map_zero] at hσ_sf
    rw [← hsf_r]; change Polynomial.aeval (algebraMap g.SplittingField ℂ (σ.toAlgHom ↑(sf (e.symm r0)))) q = 0; rw [Polynomial.aeval_algebraMap_apply, hσ_sf, map_zero]
  have hle_deg : g.natDegree ≤ q.natDegree := by
    let : Fintype (q.rootSet ℂ) := Fintype.ofFinite _
    have hcard_r := Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits (g.map (algebraMap K ℂ)))
    have hle1 : Fintype.card (g.rootSet ℂ) ≤ Fintype.card (q.rootSet ℂ) :=
      Fintype.card_le_of_injective (fun r => ⟨r.1, (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hint)).2 (hall r)⟩)
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hle2 : Fintype.card (q.rootSet ℂ) ≤ q.natDegree := by
      rw [show Fintype.card (q.rootSet ℂ) = (q.aroots ℂ).toFinset.card from by rw [← Set.toFinset_card]; congr 1; ext z; rw [Set.mem_toFinset]; rfl]
      exact (Multiset.toFinset_card_le _).trans (by simpa [Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective] using Polynomial.card_roots' (q.map (algebraMap K ℂ)))
    omega
  obtain ⟨u, hu⟩ := minpoly.dvd K (r0 : ℂ) hr0; have hu0 : u ≠ 0 := fun h0 => hmon.ne_zero (by simpa [h0] using hu)
  have hu_deg : u.natDegree = 0 := by
    have hdm : (q * u).natDegree = q.natDegree + u.natDegree := Polynomial.natDegree_mul (minpoly.ne_zero hint) hu0
    rw [← hu] at hdm; omega
  have hu_eq : u = Polynomial.C 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hu; rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hint).leadingCoeff, one_mul] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg, ← Polynomial.leadingCoeff_C (u.coeff 0), ← Polynomial.eq_C_of_natDegree_eq_zero hu_deg, ← hlc]
  rw [hu, hu_eq, map_one, mul_one]; exact minpoly.irreducible hint

theorem buildSliceTowerP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {st : SliceTowerData f.natDegree cand}
    (hrun : (buildSliceTowerP f a cand).run O = some st) : SliceTowerSpec ℓ st := by
  classical
  unfold buildSliceTowerP at hrun; rw [Prog.run_bind] at hrun
  cases hbase : (buildCoordTowerBaseP f a cand).run O with
  | none => rw [hbase] at hrun; simp at hrun
  | some td =>
    rw [hbase] at hrun; simp only [Prog.run_bind] at hrun
    set flags := ((List.finRange cand.l).mapM fun c => isIrredNFP (td.baseNF c) (td.slicePoly c)).run O
    split_ifs at hrun with hfl
    swap; · rw [Prog.run_pure'] at hrun; cases hrun
    rw [Prog.run_pure'] at hrun; obtain rfl := Option.some.inj hrun
    have htd := buildCoordTowerBaseP_sound hO hg hle hbase
    refine ⟨htd, fun c => ?_, fun _ => rfl, fun _ _ => rfl⟩
    obtain ⟨-, -, -, -, -, -, -, hKval, -, -, -, hmon, -, -, -, -, -, -, -, -⟩ := htd.coord_spec c
    have hmem : (isIrredNFP (td.baseNF c) (td.slicePoly c)).run O ∈ flags := by
      simp only [flags, Prog.run_mapM, List.mem_map]; exact ⟨c, List.mem_finRange c, rfl⟩
    exact (isIrredNFP_spec hO hKval hmon).1 (by simpa using (List.all_eq_true.1 hfl) _ hmem)

theorem buildSliceTowerP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (cand : CartProdCand f.natDegree) (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (hcoord_prim : ∀ c : Fin cand.l, IsPreprimitive (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) (Fin cand.m)) :
    ∃ st : SliceTowerData f.natDegree cand, (buildSliceTowerP f a cand).run O = some st := by
  classical
  obtain ⟨td, hbase⟩ := buildCoordTowerBaseP_complete hO hg cand hle
  have htd := buildCoordTowerBaseP_sound hO hg hle hbase
  have hall : (((List.finRange cand.l).mapM fun c => isIrredNFP (td.baseNF c) (td.slicePoly c)).run O).all id = true := by
    rw [Prog.run_mapM, List.all_eq_true]; rintro b hb; rw [List.mem_map] at hb; obtain ⟨c, -, rfl⟩ := hb
    obtain ⟨-, -, -, -, -, -, -, hKval, -, -, -, hmon, hsep, -, -, _, e_c, -, -, hgal⟩ := htd.coord_spec c
    simp only [id_eq, isIrredNFP_spec hO hKval hmon]
    exact irreducible_of_pretransitive_galPermGroup hmon hsep (by have := cand.hm; omega) e_c
      (by rw [hgal]; exact (hcoord_prim c).toIsPretransitive)
  refine ⟨⟨td, fun c => coordTopSLP cand td.c₀ td.c₁ c, fun c x => coordFiberSLP cand td.c₀ c x⟩, ?_⟩
  unfold buildSliceTowerP; rw [Prog.run_bind, hbase]; simp only [Prog.run_bind, hall]; rfl

theorem buildSliceTowerP_complete_of_prim {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (cand : CartProdCand f.natDegree) (hle : GalLab f ℓ ≤ cand.wrToPerm.range) :
    ∃ st : SliceTowerData f.natDegree cand, (buildSliceTowerP f a cand).run O = some st :=
  buildSliceTowerP_complete hO hg cand hle fun c => coord_prim_of_global_prim cand ((isPrimitiveGal_iff ℓ).1 hprim) hle c

private theorem symSepPrec_le_conjMeasure {f : ℤ[X]}
    {cp : List (SLP f.natDegree × List (SLP f.natDegree))} {B X : ℕ}
    (hB : conjMeasure cp ≤ B) (hpf : polySize f ≤ X) :
    PhaseC_HA.symSepPrec f cp ≤ ((B + 1) * ((B + 1) ^ 2 * (B + 1) + 1) * (X + 2) + 1) * B ^ 2 + 2 := by
  have hM : (cp.map fun p => p.2.length).sum ≤ B :=
    (sum_map_le_of_forall cp _ _ fun p _ => by omega : _ ≤
      (cp.map fun p => slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum).sum).trans (by unfold conjMeasure at hB; omega)
  have hΔ : conjDelta cp ≤ (B + 1) * ((B + 1) ^ 2 * (B + 1) + 1) := by
    unfold conjDelta
    have key : ∀ (l : List (SLP f.natDegree × List (SLP f.natDegree))) (acc : ℕ), acc ≤ (B + 1) * ((B + 1) ^ 2 * (B + 1) + 1) →
        (∀ p ∈ l, slpMeasure p.1 ≤ B ∧ p.2.length ≤ B ∧ ∀ Q ∈ p.2, slpMeasure Q ≤ B) →
        l.foldl (fun acc p => max acc (slpΔ p.1 + (p.2.map slpΔ).sum)) acc ≤ (B + 1) * ((B + 1) ^ 2 * (B + 1) + 1) := by
      intro l; induction l with
      | nil => exact fun _ h _ => h
      | cons p ps ih =>
        intro acc hacc hl; obtain ⟨h1, h2, h3⟩ := hl p List.mem_cons_self
        refine ih _ (max_le hacc ?_) fun q hq => hl q (List.mem_cons_of_mem p hq)
        have hs2 : (p.2.map slpΔ).sum ≤ B * ((B + 1) ^ 2 * (B + 1) + 1) :=
          (SExpr.sum_map_le p.2 slpΔ _ fun Q hQ => slpΔ_le Q (h3 Q hQ)).trans (Nat.mul_le_mul_right _ h2)
        have := slpΔ_le p.1 h1; rw [Nat.add_mul, one_mul]; omega
    refine key cp 0 (Nat.zero_le _) fun p hp => ?_
    have hsum : slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum ≤ B := (List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun p : SLP f.natDegree × List (SLP f.natDegree) => slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum) hp)).trans (by unfold conjMeasure at hB; omega)
    exact ⟨by omega, by omega, fun Q hQ => (List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hQ)).trans (by omega)⟩
  unfold PhaseC_HA.symSepPrec; exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hΔ (by omega)) 1) (Nat.pow_le_pow_left hM 2)) 2
/-- Uniform polynomial cost and output-size bounds for `buildSliceTowerP`. -/
theorem buildSliceTowerP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree),
      (buildSliceTowerP f a cand).cost O ≤ K * (inSize f a + 2) ^ K ∧
      ∀ st, (buildSliceTowerP f a cand).run O = some st →
        bitLen st.tower.c₀ ≤ K * (inSize f a + 2) ^ K ∧
        bitLen st.tower.c₁ ≤ K * (inSize f a + 2) ^ K ∧
        inSize st.tower.topPoly st.tower.topApprox ≤ K * (inSize f a + 2) ^ K ∧
        (∀ c, (st.tower.baseNF c).size + (st.tower.slicePoly c).size +
            approxListSize (st.tower.sliceApprox c) ≤ K * (inSize f a + 2) ^ K) ∧
        (∀ c, slpMeasure (st.baseSLPs c) ≤ K * (inSize f a + 2) ^ K) ∧
        (∀ c x, slpMeasure (st.fiberSLPs c x) ≤ K * (inSize f a + 2) ^ K) := by
  obtain ⟨Kbase, hKbase⟩ := buildCoordTowerBaseP_cost hO hA; obtain ⟨Kfib, hKfib⟩ := findFiberResP_cost hO hA
  let B0 : ℕ → ℕ := fun X => X ^ 3 + 3; have hB0 : PolyB B0 := by dsimp only [B0]; polyB_auto
  obtain ⟨Ktop, hKtop⟩ := findTopResP_cost hO hA hB0; obtain ⟨Kfac, hKfac⟩ := resFactorWithOrbitsP_cost hO hA
  obtain ⟨Ksym, hKsym⟩ := symPolyNF_cost hO hA; obtain ⟨Kapp, hKapp⟩ := PhaseC_HA.approxSLPRootsP_cost hO hA
  obtain ⟨Kirr, hKirr⟩ := isIrredNFP_cost hO; obtain ⟨K₀, hK₀⟩ := hO.cost; obtain ⟨KA, hKA⟩ := hA
  let TopSz : ℕ → ℕ := fun X => cbd Ktop X; let FacB : ℕ → ℕ := fun X => cbd Kfac (TopSz X)
  let SepB : ℕ → ℕ := fun X => (FacB X + 1) * (FacB X) ^ 2 + 3
  let LabP : ℕ → ℕ := fun X => (TopSz X + SepB X) + matchExp (TopSz X + SepB X) (TopSz X + SepB X + 2) + 4
  let LabSz : ℕ → ℕ := fun X => cbd KA (TopSz X + LabP X) + 6; let NFB : ℕ → ℕ := fun X => FacB X + LabSz X + SepB X + 7
  let Mfib : ℕ → ℕ := fun X => X * (B0 X + 7) + 5; let Mtop : ℕ → ℕ := fun X => X * (X * (B0 X + 7) + B0 X + 12) + 5
  let CMeas : ℕ → ℕ := fun X => (FacB X + 1) * (Mtop X + X * Mfib X + X + 1)
  let SymP : ℕ → ℕ := fun X => ((CMeas X + 1) * ((CMeas X + 1) ^ 2 * (CMeas X + 1) + 1) * (X + 2) + 1) * (CMeas X) ^ 2 + 2
  let SymC : ℕ → ℕ := fun X => cbd Ksym (2 * X + NFB X + CMeas X); let AppC : ℕ → ℕ := fun X => cbd Kapp (3 * X + X * Mfib X + SymP X)
  let SliceB : ℕ → ℕ := fun X => NFB X + SymC X + AppC X + 10; let StepB : ℕ → ℕ := fun X => (X * (X + 1) + 1) * (K₀ * 3 ^ K₀)
  let G : ℕ → ℕ := fun X => cbd Kbase X + X * (cbd Kirr (SliceB X)) + StepB X + B0 X + TopSz X + SliceB X + Mtop X + Mfib X
  have hTopSz : PolyB TopSz := (by dsimp only [TopSz]; polyB_auto); have hFacB : PolyB FacB := (by dsimp only [FacB]; polyB_auto)
  have hSepB : PolyB SepB := (by dsimp only [SepB]; polyB_auto); have hTopSep : PolyB fun X => TopSz X + SepB X := polyB_add hTopSz hSepB
  have hLabP : PolyB LabP := by dsimp only [LabP]; exact polyB_add (polyB_add hTopSep (polyB_comp (h := fun Y => matchExp Y (Y + 2)) polyB_matchExp hTopSep)) (polyB_const 4)
  have hLabSz : PolyB LabSz := (by dsimp only [LabSz]; polyB_auto); have hNFB : PolyB NFB := (by dsimp only [NFB]; polyB_auto)
  have hMfib : PolyB Mfib := (by dsimp only [Mfib]; polyB_auto); have hMtop : PolyB Mtop := (by dsimp only [Mtop]; polyB_auto)
  have hCMeas : PolyB CMeas := (by dsimp only [CMeas]; polyB_auto); have hC1 : PolyB fun X => CMeas X + 1 := polyB_add hCMeas (polyB_const 1)
  have hSymP : PolyB SymP := polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_mul hC1
    (polyB_add (polyB_mul (polyB_pow hC1 2) hC1) (polyB_const 1))) (polyB_add polyB_id (polyB_const 2))) (polyB_const 1)) (polyB_pow hCMeas 2)) (polyB_const 2)
  have hSymC : PolyB SymC := (by dsimp only [SymC]; polyB_auto); have hAppC : PolyB AppC := (by dsimp only [AppC]; polyB_auto)
  have hSliceB : PolyB SliceB := (by dsimp only [SliceB]; polyB_auto); obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G, StepB]; polyB_auto
  refine ⟨K, fun f a cand => ?_⟩; set X := inSize f a with hX; have hGX : G X ≤ K * (X + 2) ^ K := hK X; dsimp only [G] at hGX
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hl : cand.l ≤ X := (cartProdCand_mul_le cand).2.1.trans hdeg; have hm : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans hdeg
  have h_td_bounds : ∀ td, (buildCoordTowerBaseP f a cand).run O = some td →
      bitLen td.c₀ ≤ B0 X ∧ bitLen td.c₁ ≤ B0 X ∧ inSize td.topPoly td.topApprox ≤ TopSz X ∧
      (∀ c, (td.baseNF c).size + (td.slicePoly c).size + approxListSize (td.sliceApprox c) ≤ SliceB X) ∧
      (∀ c, slpMeasure (coordTopSLP cand td.c₀ td.c₁ c) ≤ Mtop X) ∧
      (∀ c x, slpMeasure (coordFiberSLP cand td.c₀ c x) ≤ Mfib X) := by
    intro td htd_run; unfold buildCoordTowerBaseP at htd_run; rw [Prog.run_bind] at htd_run
    cases hfib : (findFiberResP f a cand).run O with
    | none => rw [hfib] at htd_run; simp at htd_run
    | some fib =>
      rcases fib with ⟨c₀, blockPoly, blockApprox⟩; rw [hfib] at htd_run; simp only [Prog.run_bind] at htd_run
      have hfib_out := (hKfib f a cand).2 c₀ blockPoly blockApprox hfib; rw [← hX] at hfib_out
      have hc₀_bl : bitLen c₀ ≤ B0 X := (bitLen_le_natAbs_add_two c₀).trans (by have := hfib_out.1; dsimp only [B0]; omega)
      cases htop : (findTopResP f a cand c₀).run O with
      | none => rw [htop] at htd_run; simp at htd_run
      | some top =>
        rcases top with ⟨c₁, topPoly, topApprox⟩; rw [htop] at htd_run; simp only [Prog.run_bind] at htd_run
        have htop_out := (hKtop f a cand c₀ (by rw [← hX]; exact hc₀_bl)).2 c₁ topPoly topApprox htop; rw [← hX] at htop_out
        have hc₁_bl : bitLen c₁ ≤ B0 X := (bitLen_le_natAbs_add_two c₁).trans (by have := htop_out.1; dsimp only [B0]; omega)
        have htop_sz : inSize topPoly topApprox ≤ TopSz X := htop_out.2
        set facOrbs := (resFactorWithOrbitsP topPoly topApprox cand.l).run O; have hfac_sz := (hKfac topPoly topApprox cand.l).2
        split_ifs at htd_run with hAll
        swap; · rw [Prog.run_pure'] at htd_run; cases htd_run
        simp only [Prog.run_bind, Prog.run_pure'] at htd_run; obtain rfl := Option.some.inj htd_run
        let fo : Fin cand.l → ℤ[X] × List (Fin cand.l) := fun c => (facOrbs.find? fun p => decide (c ∈ p.2)).get (hAll c)
        have hVc_sz : ∀ c, polySize (fo c).1 ≤ FacB X := fun c => (List.le_sum_of_mem (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some (Option.get_mem (hAll c)), rfl⟩)).trans (le_trans (Nat.le_add_left _ _) (hfac_sz.trans (cbd_mono Kfac htop_sz)))
        have horb_len : ∀ c, (fo c).2.length ≤ FacB X := fun c => (List.le_sum_of_mem (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some (Option.get_mem (hAll c)), rfl⟩)).trans (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (hfac_sz.trans (cbd_mono Kfac htop_sz))))
        have hsep_sz : ∀ c, sepPrec (fo c).1 ≤ SepB X := fun c => by
          unfold sepPrec; have h1 := hVc_sz c; have h2 := (natDegree_le_polySize _).trans h1
          have := Nat.mul_le_mul (Nat.add_le_add_right h1 1) (Nat.pow_le_pow_left h2 2); dsimp only [SepB]; omega
        let nfItem : Fin cand.l → GProg NFData := fun c => do
          let cApp ← labApproxP topPoly topApprox (sepPrec (fo c).1)
          pure (⟨(fo c).1, cApp.getD c.1 (0, 0), coordRootRadius (fo c).1⟩ : NFData)
        set nfList := ((List.finRange cand.l).mapM nfItem).run O
        have hnf_sz : ∀ c, (nfList.getD c.1 ⟨(fo c).1, (0, 0), 0⟩).size ≤ NFB X := fun c => by
          have hVc := hVc_sz c; have hrr : coordRootRadius (fo c).1 ≤ SepB X := by unfold coordRootRadius; have := hsep_sz c; unfold sepPrec at this; omega
          by_cases hc_lt : c.1 < nfList.length
          · rw [List.getD_eq_getElem _ _ hc_lt]
            have hmem : nfList[c.1] ∈ (List.finRange cand.l).map fun c' => (nfItem c').run O := by
              rw [← Prog.run_mapM]; exact List.getElem_mem hc_lt
            rw [List.mem_map] at hmem; obtain ⟨c', -, hc'eq⟩ := hmem; simp only [nfItem, Prog.run_bind, Prog.run_pure'] at hc'eq
            set cApp := (labApproxP topPoly topApprox (sepPrec (fo c').1)).run O
            have hcApp_sz : approxSize (cApp.getD c'.1 (0, 0)) ≤ LabSz X := by
              by_cases hlt2 : c'.1 < cApp.length
              · rw [List.getD_eq_getElem _ _ hlt2]; rcases labApprox_mem hO (List.getElem_mem hlt2) with hw | hw
                · have h1a : approxSize cApp[c'.1] ≤ approxListSize (ansRoots O topPoly (matchPrec topPoly topApprox (sepPrec (fo c').1))) := (List.le_sum_of_mem (List.mem_map_of_mem hw)).trans (by unfold approxListSize; omega)
                  have hmp := matchPrec_le topPoly topApprox (sepPrec (fo c').1)
                  have hme : matchExp (inSize topPoly topApprox + sepPrec (fo c').1) (inSize topPoly topApprox + sepPrec (fo c').1 + 2) ≤
                      matchExp (TopSz X + SepB X) (TopSz X + SepB X + 2) :=
                    matchExp_mono (Nat.add_le_add htop_sz (hsep_sz c')) (by have := htop_sz; have := hsep_sz c'; omega)
                  have hpoly : polySize topPoly ≤ TopSz X := le_trans (by simp [inSize]) htop_sz
                  have hka : approxListSize (ansRoots O topPoly (matchPrec topPoly topApprox (sepPrec (fo c').1))) ≤ cbd KA (TopSz X + LabP X) :=
                    (hKA (.approxRoots topPoly (matchPrec topPoly topApprox (sepPrec (fo c').1)))).trans (cbd_mono KA (by have := hsep_sz c'; simp only [Query.size]; dsimp only [LabP]; omega))
                  exact h1a.trans (hka.trans (by dsimp only [LabSz]; omega))
                · rw [hw]; simp [approxSize, ratSize, bitLen, LabSz]
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt2)]; simp [approxSize, ratSize, bitLen, LabSz]
            have hVc' := hVc_sz c'; have hrr' : coordRootRadius (fo c').1 ≤ SepB X := by unfold coordRootRadius; have := hsep_sz c'; unfold sepPrec at this; omega
            rw [← hc'eq]; unfold NFData.size; have := bitLen_le_natAbs_add_two (coordRootRadius (fo c').1); dsimp only [NFB]; omega
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hc_lt)]; simp [NFData.size, approxSize, ratSize, bitLen]; dsimp only [NFB]; omega
        have hfib_le : ∀ c x, slpMeasure (coordFiberSLP cand c₀ c x) ≤ Mfib X := fun c x => (slpMeasure_coordFiberSLP_le cand c₀ c x).trans (by have := Nat.mul_le_mul hdeg (show bitLen c₀ + 7 ≤ B0 X + 7 by omega); dsimp only [Mfib]; omega)
        have htop_le : ∀ c, slpMeasure (coordTopSLP cand c₀ c₁ c) ≤ Mtop X := fun c => (slpMeasure_coordTopSLP_le cand c₀ c₁ c).trans (by
          have := Nat.mul_le_mul hm (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hdeg (show bitLen c₀ + 7 ≤ B0 X + 7 by omega)) hc₁_bl) 12); dsimp only [Mtop]; omega)
        refine ⟨hc₀_bl, hc₁_bl, htop_sz, fun c => ?_, htop_le, hfib_le⟩
        let sliceItem : Fin cand.l → GProg (NFPoly × List (ℚ × ℚ)) := fun c => do
          let conjPairs := coordConjPairs cand c₀ c₁ c (fo c).2; let h_c ← symPolyNFP f a (nfList.getD c.1 ⟨(fo c).1, (0, 0), 0⟩) conjPairs
          let a_c ← PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f conjPairs) ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c x); pure (h_c, a_c)
        set sliceList := ((List.finRange cand.l).mapM sliceItem).run O; have hlen_sl : sliceList.length = cand.l := by simp [sliceList, Prog.run_mapM]
        have hc_sl : c.1 < sliceList.length := by rw [hlen_sl]; exact c.2
        have hmem_sl : sliceList[c.1] ∈ (List.finRange cand.l).map fun c' => (sliceItem c').run O := by
          rw [← Prog.run_mapM]; exact List.getElem_mem hc_sl
        dsimp only; rw [List.getD_eq_getElem _ _ hc_sl]; rw [List.mem_map] at hmem_sl
        obtain ⟨c', -, hc'eq⟩ := hmem_sl; simp only [sliceItem, Prog.run_bind, Prog.run_pure'] at hc'eq
        set cp' := coordConjPairs cand c₀ c₁ c' (fo c').2; set Lc' := nfList.getD c'.1 ⟨(fo c').1, (0, 0), 0⟩
        have hfib_sum : ∀ d, (((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ d x).map slpMeasure).sum ≤ X * Mfib X := fun d =>
          (SExpr.sum_map_le _ _ (Mfib X) fun _ hx => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx; exact hfib_le d x).trans (by simp; exact Nat.mul_le_mul_right _ hm)
        have hcm' : conjMeasure cp' ≤ CMeas X := by
          unfold conjMeasure cp' coordConjPairs
          have hp : ∀ d, slpMeasure (coordTopSLP cand c₀ c₁ d) + ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ d x).length + (((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ d x).map slpMeasure).sum ≤ Mtop X + X * Mfib X + X := fun d => by have := htop_le d; have := hfib_sum d; rw [List.length_map, List.length_finRange]; omega
          simp only [List.length_cons, List.length_map, List.length_finRange, List.map_cons, List.sum_cons, List.map_map]
          have h2 : (((fo c').2.filter fun d => decide (d ≠ c')).map ((fun p : SLP f.natDegree × List (SLP f.natDegree) => slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum) ∘ fun d => (coordTopSLP cand c₀ c₁ d, (List.finRange cand.m).map fun x => coordFiberSLP cand c₀ d x))).sum ≤ FacB X * (Mtop X + X * Mfib X + X) :=
            (SExpr.sum_map_le _ _ (Mtop X + X * Mfib X + X) fun d _ => hp d).trans (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (horb_len c')))
          have h0 := hp c'; have hlen_f : ((fo c').2.filter fun d => decide (d ≠ c')).length ≤ FacB X := (List.length_filter_le _ _).trans (horb_len c')
          simp only [List.length_map, List.length_finRange, List.map_map, Function.comp_def] at h0 h2 ⊢; dsimp only [CMeas]
          have hm1 : FacB X * (Mtop X + X * Mfib X + X) + (Mtop X + X * Mfib X + X) + (FacB X + 1) = (FacB X + 1) * (Mtop X + X * Mfib X + X + 1) := by ring
          omega
        have hLc'_sz' : Lc'.size ≤ NFB X := hnf_sz c'
        have hsym_out : ((symPolyNFP f a Lc' cp').run O).size ≤ SymC X :=
          (hKsym f a Lc' cp').1.trans (cbd_mono Ksym (by have := hcm'; have := hdeg; omega))
        have hprec' : PhaseC_HA.symSepPrec f cp' ≤ SymP X := symSepPrec_le_conjMeasure hcm' (show polySize f ≤ X by simp [X, inSize])
        have happ_out : approxListSize ((PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f cp') ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c' x)).run O) ≤ AppC X :=
          (hKapp f a (PhaseC_HA.symSepPrec f cp') ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c' x)).1.trans
            (cbd_mono Kapp (by have := hfib_sum c'; have := hprec'; have := hdeg; have := hm; simp only [List.length_map, List.length_finRange]; omega))
        have hLc_sz := hnf_sz c; dsimp only [fo] at hLc_sz; have hsp := congrArg Prod.fst hc'eq; have hsa := congrArg Prod.snd hc'eq; dsimp only at hsp hsa; dsimp only [SliceB]; rw [← hsp, ← hsa]; omega
  refine ⟨?_, ?_⟩
  · unfold buildSliceTowerP; rw [Prog.cost_bind]; have hc_base : (buildCoordTowerBaseP f a cand).cost O ≤ cbd Kbase X := hKbase f a cand
    cases htd_run : (buildCoordTowerBaseP f a cand).run O with
    | none => simp only [Prog.cost_pure', add_zero]; omega
    | some td =>
      simp only [Prog.cost_bind]; obtain ⟨-, -, -, hslice_sz, -, -⟩ := h_td_bounds td htd_run
      have hc_map : (((List.finRange cand.l).mapM fun c => isIrredNFP (td.baseNF c) (td.slicePoly c))).cost O ≤
          X * cbd Kirr (SliceB X) :=
        (Prog.cost_mapM_le O (fun c => isIrredNFP (td.baseNF c) (td.slicePoly c)) (List.finRange cand.l) (c := cbd Kirr (SliceB X)) fun c _ =>
          (hKirr (td.baseNF c) (td.slicePoly c)).trans (cbd_mono Kirr (by have := hslice_sz c; omega))).trans
          (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ hl)
      have hc_tail : (stepsLinP (cand.l * (cand.m + 1) + 1) >>= fun _ =>
          if (((List.finRange cand.l).mapM fun c => isIrredNFP (td.baseNF c) (td.slicePoly c)).run O).all id then
            pure (some ⟨td, fun c => coordTopSLP cand td.c₀ td.c₁ c, fun c x => coordFiberSLP cand td.c₀ c x⟩)
          else pure none : GProg (Option (SliceTowerData f.natDegree cand))).cost O ≤ StepB X := by
        rw [Prog.cost_bind]
        have hs := (cost_stepsLinP hK₀ (cand.l * (cand.m + 1) + 1)).trans (Nat.mul_le_mul_right _
          (Nat.add_le_add_right (Nat.mul_le_mul hl (Nat.add_le_add_right hm 1)) 1))
        split_ifs <;> simp only [Prog.cost_pure', add_zero] <;> exact hs
      rw [Prog.cost_bind] at hc_tail; omega
  · intro st hrun; unfold buildSliceTowerP at hrun; rw [Prog.run_bind] at hrun
    cases htd_run : (buildCoordTowerBaseP f a cand).run O with
    | none => rw [htd_run] at hrun; simp at hrun
    | some td =>
      rw [htd_run] at hrun; simp only [Prog.run_bind] at hrun
      split_ifs at hrun <;> simp only [Prog.run_pure'] at hrun
      swap; · cases hrun
      obtain rfl := Option.some.inj hrun; obtain ⟨hc₀, hc₁, htop, hsl, hmtop, hmfib⟩ := h_td_bounds td htd_run; dsimp only
      exact ⟨by omega, by omega, by omega, fun c => by have := hsl c; omega, fun c => by have := hmtop c; omega, fun c x => by have := hmfib c x; omega⟩

end SliceTower
/-! ## Section 2: `coarsenCartCandsP` and Product-Action Completeness -/
section CoarsenCartCands
/-- Enumerates prime-factor Cartesian product decompositions of `GalLab f ℓ` with `max mMin 2 ≤ cand.m`. -/
def coarsenCartCandsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (mMin : ℕ) : GProg (List (CartProdCand f.natDegree)) :=
  findCartCandsP f a mMin

#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.coarsenCartCandsP

theorem coarsenCartCandsP_sound {O : GOracle} (hO : Level0Spec O) (hfhs : FHSSpec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (mMin : ℕ) {cand : CartProdCand f.natDegree}
    (hcand : cand ∈ (coarsenCartCandsP f a mMin).run O) :
    cand.Γ.toGraph.Connected ∧ cand.isPrimeFactors ∧ cand.autInvariant (GalLab f ℓ) ∧
      max mMin 2 ≤ cand.m ∧ GalLab f ℓ ≤ cand.wrToPerm.range :=
  findCartCandsP_sound hO hfhs hg mMin hcand

theorem coarsenCartCandsP_complete {O : GOracle} (hO : Level0Spec O)
    (hfhs : FHSSpec O) (hSab : SabidussiUnique)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {mMin l m : ℕ} (hl : 2 ≤ l) (hm : max mMin 2 ≤ m)
    (F : ∀ _ : Fin l, SimpleGraph (Fin m)) (hFprime : ∀ i, IsPrimeGraph (F i))
    (x₀ : Fin 2 ↪ Fin f.natDegree) (eOrb : orbGraph (GalLab f ℓ) x₀ ≃g piBox F) :
    ∃ cand ∈ (coarsenCartCandsP f a mMin).run O, cand.l = l ∧ cand.m = m :=
  (findCartCandsP_complete_of_prime_factor hO hfhs hSab hg hl hm F hFprime x₀ eOrb).1

private theorem isPrimeGraph_of_iso {V W : Type} {F : SimpleGraph V} {G : SimpleGraph W}
    (e : F ≃g G) (hF : IsPrimeGraph F) : IsPrimeGraph G :=
  ⟨e.connected_iff.1 hF.1, e.toEquiv.nontrivial_congr.1 hF.2.1,
    fun A B G₁ G₂ hA hB => ⟨fun φ => (hF.2.2 A B G₁ G₂ hA hB).false (e.trans φ)⟩⟩

/-- General product-action completeness for `coarsenCartCandsP`: any `ProductAlgebra`
wreath embedding `baseGroup K l ≤ G' ≤ wreathProd Δ l` with `K` transitive on `Δ`, top-transitive
`G'`, and prime component orbital graphs yields a candidate `cand` with `cand.l = l` and
`cand.m = Fintype.card Δ`. -/
theorem coarsenCartCandsP_complete_of_product {O : GOracle} (hO : Level0Spec O)
    (hfhs : FHSSpec O) (hSab : SabidussiUnique)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {mMin l : ℕ} (hl : 2 ≤ l) {Δ : Type} [Fintype Δ] [DecidableEq Δ]
    (hm : max mMin 2 ≤ Fintype.card Δ) (ι : Fin f.natDegree ≃ (Fin l → Δ))
    {K : Subgroup (Perm Δ)} (hKtr : IsPretransitive K Δ)
    (hbase : baseGroup K l ≤ (GalLab f ℓ).map (permCongrHom ι).toMonoidHom)
    (htop_wr : (GalLab f ℓ).map (permCongrHom ι).toMonoidHom ≤ wreathProd Δ l)
    (htop_tr : ∀ i j : Fin l, ∃ g ∈ (GalLab f ℓ).map (permCongrHom ι).toMonoidHom,
      ∃ τ : Perm (Fin l), ∃ σ : Fin l → Perm Δ, (∀ z k, g z (τ k) = σ k (z k)) ∧ τ i = j)
    (hprime : ∀ (c : Fin l) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
      IsPrimeGraph (symOrbGraph (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c) x₀ y₀ hne)) :
    ∃ cand ∈ (coarsenCartCandsP f a mMin).run O, cand.l = l ∧ cand.m = Fintype.card Δ := by
  classical
  let G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
  have hntΔ : Nontrivial Δ := Fintype.one_lt_card_iff_nontrivial.1 (by omega); obtain ⟨u₀, v₀, hne⟩ := hntΔ.exists_pair_ne
  let c₀ : Fin l := ⟨0, by omega⟩; let z₀ : Fin l → Δ := fun _ => u₀; let z₁ : Fin l → Δ := Function.update z₀ c₀ v₀
  have hz01 : z₀ ≠ z₁ := fun h => hne (by simpa [z₀, z₁] using congrFun h c₀)
  let x₀ : Fin 2 ↪ Fin f.natDegree := ⟨fun i => if i = 0 then ι.symm z₀ else ι.symm z₁, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact absurd hij hz01
    · exact absurd hij.symm hz01⟩
  choose gC hgC τC σC hfC hτC using (fun c : Fin l => htop_tr c₀ c); let eΔ : Δ ≃ Fin (Fintype.card Δ) := Fintype.equivFin Δ
  let F₀ := symOrbGraph (prodCompGroup G' c₀) u₀ v₀ hne
  let F : Fin l → SimpleGraph (Fin (Fintype.card Δ)) := fun c => SimpleGraph.comap (eΔ.symm.trans (σC c c₀).symm) F₀
  have hFprime : ∀ c, IsPrimeGraph (F c) := fun c => by
    let eF : F₀ ≃g F c := ⟨(σC c c₀ : Δ ≃ Δ).trans eΔ, fun {x y} => by simp [F]⟩
    exact isPrimeGraph_of_iso eF (hprime c₀ u₀ v₀ hne)
  let eι : Fin f.natDegree ≃ (Fin l → Fin (Fintype.card Δ)) := ι.trans (Equiv.piCongrRight fun _ => eΔ)
  have heOrb : orbGraph (GalLab f ℓ) x₀ ≃g piBox F := by
    refine ⟨eι, fun {a₁ b₁} => ?_⟩
    have hadj_iff : ∀ u v : Fin l → Δ, (∃ g ∈ G', g z₀ = u ∧ g z₁ = v) ↔ ∃ c : Fin l, (∀ j, j ≠ c → u j = v j) ∧
        ∃ h ∈ prodCompGroup G' c₀, h u₀ = (σC c c₀)⁻¹ (u c) ∧ h v₀ = (σC c c₀)⁻¹ (v c) := fun u v => by
      constructor
      · rintro ⟨g, hgG, rfl, rfl⟩; obtain ⟨τ, σ, hf⟩ := mem_wreathProd.1 (htop_wr hgG)
        refine ⟨τ c₀, fun j hj => ?_, (σC (τ c₀) c₀)⁻¹ * σ c₀, ?_, by simp [Perm.mul_apply, hf z₀ c₀, z₀], by simp [Perm.mul_apply, hf z₁ c₀, z₁]⟩
        · obtain ⟨k, rfl⟩ := τ.surjective j; rw [hf z₀ k, hf z₁ k]
          have hkc : k ≠ c₀ := fun h => hj (by rw [h])
          simp [z₀, z₁, Function.update_of_ne hkc]
        · refine ⟨(gC (τ c₀))⁻¹ * g, G'.mul_mem (G'.inv_mem (hgC _)) hgG, (τC (τ c₀))⁻¹ * τ,
            fun k => (σC (τ c₀) ((τC (τ c₀)).symm (τ k)))⁻¹ * σ k, fun z k => ?_,
            by change (τC (τ c₀)).symm (τ c₀) = c₀; rw [Equiv.symm_apply_eq]; exact (hτC (τ c₀)).symm,
            by simp [congrArg (σC (τ c₀)) (show (τC (τ c₀)).symm (τ c₀) = c₀ from by rw [Equiv.symm_apply_eq]; exact (hτC (τ c₀)).symm)]⟩
          have hτk : ((τC (τ c₀))⁻¹ * τ) k = (τC (τ c₀)).symm (τ k) := rfl
          have h2 := hfC (τ c₀) (((gC (τ c₀))⁻¹ * g) z) ((τC (τ c₀)).symm (τ k))
          rw [Equiv.apply_symm_apply] at h2
          have h3 := congrArg (fun a => (σC (τ c₀) ((τC (τ c₀)).symm (τ k)))⁻¹ a) (by simpa [Perm.mul_apply] using h2)
          change _ = (σC (τ c₀) ((τC (τ c₀)).symm (τ k))).symm ((σC (τ c₀) ((τC (τ c₀)).symm (τ k))) _) at h3
          rw [Equiv.symm_apply_apply] at h3; simpa [Perm.mul_apply, hf z k, hτk] using h3.symm
      · rintro ⟨c, hdiff, h, ⟨gh, hghG, τh, σh, hfh, hτh, rfl⟩, hu, hv⟩
        let g₁ := gC c * gh; have hg₁ : g₁ ∈ G' := G'.mul_mem (hgC c) hghG
        have hc_eq : g₁ z₀ c = u c ∧ g₁ z₁ c = v c := by
          have hg0 := hfC c (gh z₀) c₀; rw [hτC, show gh z₀ c₀ = σh c₀ u₀ by simpa [hτh, z₀] using hfh z₀ c₀] at hg0
          have hg1 := hfC c (gh z₁) c₀; rw [hτC, show gh z₁ c₀ = σh c₀ v₀ by simpa [hτh, z₁] using hfh z₁ c₀] at hg1
          exact ⟨by rw [show g₁ z₀ c = gC c (gh z₀) c from rfl, hg0, hu]; exact Equiv.apply_symm_apply (σC c c₀) (u c),
            by rw [show g₁ z₁ c = gC c (gh z₁) c from rfl, hg1, hv]; exact Equiv.apply_symm_apply (σC c c₀) (v c)⟩
        have hj_eq : ∀ j, j ≠ c → g₁ z₀ j = g₁ z₁ j := fun j hj => by
          obtain ⟨k, rfl⟩ := (τC c).surjective j; have hkc : k ≠ c₀ := fun h => hj (h ▸ hτC c)
          obtain ⟨m, hm⟩ := τh.surjective k; have hmc : m ≠ c₀ := fun h => hkc (by rw [← hτh, ← h, hm])
          have hz : z₀ m = z₁ m := by simp [z₀, z₁, Function.update_of_ne hmc]
          have h0 := hfh z₀ m; have h1 := hfh z₁ m; rw [hm] at h0 h1
          simp [g₁, Perm.mul_apply, hfC c (gh z₀) k, hfC c (gh z₁) k, h0, h1, hz]
        choose sK hsK_eq using (fun j : Fin l => hKtr.exists_smul_eq (g₁ z₀ j) (u j))
        let b : Perm (Fin l → Δ) := baseHom Δ l (Function.update (fun j => (sK j : Perm Δ)) c 1)
        have hbG : b ∈ G' := hbase (mem_baseGroup.2 ⟨_, fun j => by
          by_cases hj : j = c; · subst hj; rw [Function.update_self]; exact K.one_mem
          · rw [Function.update_of_ne hj]; exact (sK j).2, rfl⟩)
        refine ⟨b * g₁, G'.mul_mem hbG hg₁, funext fun j => ?_, funext fun j => ?_⟩
        · by_cases hj : j = c; · subst hj; simp [b, Perm.mul_apply, baseHom_apply, hc_eq.1]
          · simp [b, Perm.mul_apply, baseHom_apply, Function.update_of_ne hj]; exact hsK_eq j
        · by_cases hj : j = c; · subst hj; simp [b, Perm.mul_apply, baseHom_apply, hc_eq.2]
          · simp [b, Perm.mul_apply, baseHom_apply, Function.update_of_ne hj, ← hj_eq j hj, ← hdiff j hj]; exact hsK_eq j
    have hx0 : x₀ 0 = ι.symm z₀ := rfl; have hx1 : x₀ 1 = ι.symm z₁ := rfl
    constructor
    · rintro ⟨c, (⟨h, hh, hu, hv⟩ | ⟨h, hh, hv, hu⟩), hc⟩
      · obtain ⟨g, ⟨π, hπ, rfl⟩, h0, h1⟩ := (hadj_iff (ι a₁) (ι b₁)).2 ⟨c, fun j hj => eΔ.injective (by simpa [eι] using hc j hj), h, hh, by simpa [eι] using hu, by simpa [eι] using hv⟩
        exact Or.inl ⟨π, hπ, ι.injective (by simpa [hx0, permCongrHom] using h0), ι.injective (by simpa [hx1, permCongrHom] using h1)⟩
      · obtain ⟨g, ⟨π, hπ, rfl⟩, h0, h1⟩ := (hadj_iff (ι b₁) (ι a₁)).2 ⟨c, fun j hj => eΔ.injective (by simpa [eι] using (hc j hj).symm), h, hh, by simpa [eι] using hv, by simpa [eι] using hu⟩
        exact Or.inr ⟨π, hπ, ι.injective (by simpa [hx0, permCongrHom] using h0), ι.injective (by simpa [hx1, permCongrHom] using h1)⟩
    · rintro (⟨π, hπ, h0, h1⟩ | ⟨π, hπ, h0, h1⟩)
      · obtain ⟨c, hc, h, hh, hu, hv⟩ := (hadj_iff (ι a₁) (ι b₁)).1 ⟨permCongrHom ι π, ⟨π, hπ, rfl⟩, by simpa [hx0, permCongrHom] using congrArg ι h0, by simpa [hx1, permCongrHom] using congrArg ι h1⟩
        exact ⟨c, Or.inl ⟨h, hh, by simp [eι, hu], by simp [eι, hv]⟩, fun j hj => congrArg eΔ (hc j hj)⟩
      · obtain ⟨c, hc, h, hh, hv, hu⟩ := (hadj_iff (ι b₁) (ι a₁)).1 ⟨permCongrHom ι π, ⟨π, hπ, rfl⟩, by simpa [hx0, permCongrHom] using congrArg ι h0, by simpa [hx1, permCongrHom] using congrArg ι h1⟩
        exact ⟨c, Or.inr ⟨h, hh, by simp [eι, hv], by simp [eι, hu]⟩, fun j hj => (congrArg eΔ (hc j hj)).symm⟩
  exact coarsenCartCandsP_complete hO hfhs hSab hg hl hm F hFprime x₀ heOrb

/-- Uniform polynomial cost and list-length bound for `coarsenCartCandsP`. -/
theorem coarsenCartCandsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a mMin,
      (coarsenCartCandsP f a mMin).cost O ≤ K * (inSize f a + 2) ^ K ∧
      ((coarsenCartCandsP f a mMin).run O).length ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kc, hKc⟩ := findCartCandsP_cost hO hA; obtain ⟨Kl, hKl⟩ := symOrbitalGraphsP_length_bound hO hA
  let G : ℕ → ℕ := fun X => Kc * (X + X + 2) ^ Kc + Kl * (X ^ 2 + X + 2) ^ Kl
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a mMin => ?_⟩; set X := inSize f a
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hc1 : (findCartCandsP f a mMin).cost O ≤ Kc * (X + X + 2) ^ Kc :=
    (hKc f a mMin).trans (Nat.mul_le_mul_left Kc (Nat.pow_le_pow_left (by omega) _))
  have hc2 : ((findCartCandsP f a mMin).run O).length ≤ Kl * (X ^ 2 + X + 2) ^ Kl := by
    have hlen : ((findCartCandsP f a mMin).run O).length ≤ ((symOrbitalGraphsP f a).run O).length := by
      unfold findCartCandsP; simp only [Prog.run_bind, Prog.run_pure']
      exact (List.length_filterMap_le id _).trans (by rw [Prog.run_mapM, List.length_map]; exact filterConnectedGraphsP_length_le O _)
    exact hlen.trans ((hKl f a).trans (Nat.mul_le_mul_left Kl (Nat.pow_le_pow_left (by have := Nat.mul_le_mul hdeg hdeg; nlinarith) _)))
  have hGX := hK X; exact ⟨hc1.trans (le_trans (by dsimp only [G]; omega) hGX), hc2.trans (le_trans (by dsimp only [G]; omega) hGX)⟩
end CoarsenCartCands
/-! ## Section 3: `sliceLandauCompP` (Relative Landau on a Coordinate Slice) -/
section SliceLandau
/-- Runs `landauLabRelP` on slice `c` of a `SliceTowerData`, returning labelled perms if `|Gal| ≤ bound`. -/
def sliceLandauCompP (f : ℤ[X]) (_a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (st : SliceTowerData f.natDegree cand) (c : Fin cand.l) (bound : ℕ) : GProg (Option (List (Perm (Fin cand.m)))) := do
  if hlen : (st.tower.sliceApprox c).length = cand.m then
    if _ : 1 ≤ bound then
      match ← landauLabRelP (st.tower.baseNF c) (st.tower.slicePoly c) (st.tower.sliceApprox c) bound with
      | none => pure none
      | some gens => do stepsLinP (bound * (cand.m + 1) + 1); pure (some ((gens.take bound).map (finCongr hlen).permCongr))
    else pure none
  else pure none
#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.sliceLandauCompP

theorem sliceLandauCompP_sound {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} {cand : CartProdCand f.natDegree} {st : SliceTowerData f.natDegree cand}
    (hst : SliceTowerSpec ℓ st) (c : Fin cand.l) {bound : ℕ} (hb : 1 ≤ bound) :
    (∀ gens, (sliceLandauCompP f a cand st c bound).run O = some gens →
      Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) ≤ bound ∧
        genGroup gens = CartProdCore.coordCompGroup cand (GalLab f ℓ) c) ∧
    ((sliceLandauCompP f a cand st c bound).run O = none →
      bound < Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c)) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, hKval, -, -, -, -, hsep, -, -, hlen, e_c, -, hlab, hgal⟩ := hst.tower_spec.coord_spec c
  have hspec := landauLabRel_spec hO (e := (finCongr hlen).trans e_c) hKval hsep hlab hb
  have hcard_eq : Nat.card ((st.tower.slicePoly c).toK (st.tower.baseNF c)).Gal = Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) :=
    hgal ▸ Nat.card_congr (galPermGroupEquiv _ ℂ e_c).toEquiv
  have hmap_gal : (galPermGroup ((st.tower.slicePoly c).toK (st.tower.baseNF c)) ℂ
      ((finCongr hlen).trans e_c)).map (permCongrHom (finCongr hlen)).toMonoidHom = CartProdCore.coordCompGroup cand (GalLab f ℓ) c := by
    rw [← hgal]; ext π; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    have hconj : ∀ φ, (finCongr hlen).permCongr (galPerm ((st.tower.slicePoly c).toK (st.tower.baseNF c)) ℂ ((finCongr hlen).trans e_c) φ) =
        galPerm ((st.tower.slicePoly c).toK (st.tower.baseNF c)) ℂ e_c φ := fun φ => by
      ext x; have h1 := galPerm_apply ((st.tower.slicePoly c).toK (st.tower.baseNF c)) ℂ ((finCongr hlen).trans e_c) φ ((finCongr hlen).symm x)
      have h2 := galPerm_apply ((st.tower.slicePoly c).toK (st.tower.baseNF c)) ℂ e_c φ x
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h1
      rw [Equiv.permCongr_apply]; exact congrArg Fin.val (e_c.injective (h1.trans h2.symm))
    exact ⟨fun ⟨_, ⟨φ, rfl⟩, hπ⟩ => ⟨φ, (hconj φ).symm.trans hπ⟩, fun ⟨φ, hπ⟩ => ⟨_, ⟨φ, rfl⟩, (hconj φ).trans hπ⟩⟩
  constructor
  · intro gens hrun; unfold sliceLandauCompP at hrun; rw [dite_eq_left hlen, dite_eq_left hb, Prog.run_bind] at hrun
    cases hlrun : (landauLabRelP (st.tower.baseNF c) (st.tower.slicePoly c) (st.tower.sliceApprox c) bound).run O with
    | none => rw [hlrun] at hrun; simp at hrun
    | some g₀ =>
      rw [hlrun] at hrun; simp only [Prog.run_bind, Prog.run_pure'] at hrun; obtain rfl := Option.some.inj hrun
      have hle : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) ≤ bound := by
        by_contra hgt; push Not at hgt; rw [← hcard_eq] at hgt; have := hspec.2 hgt; rw [hlrun] at this; cases this
      obtain ⟨g₁, hg₁, hgen₁⟩ := hspec.1 (hcard_eq ▸ hle); rw [hlrun] at hg₁; obtain rfl := Option.some.inj hg₁
      have hlen_g : g₀.length ≤ bound := by
        cases hans : ansLandau O (st.tower.baseNF c) (st.tower.slicePoly c) bound with
        | none => have h0 := run_landauLabRelP_none (a := st.tower.sliceApprox c) hans; rw [hlrun] at h0; cases h0
        | some out =>
          have h0 := run_landauLabRelP_some (a := st.tower.sliceApprox c) hans; rw [hlrun] at h0
          dsimp only [assembleRel] at h0; split_ifs at h0; obtain rfl := Option.some.inj h0; simp only [List.length_map, List.length_take]; exact Nat.min_le_left _ _
      have hgm : genGroup (g₀.map (finCongr hlen).permCongr) = (genGroup g₀).map (finCongr hlen).permCongrHom.toMonoidHom := by
        unfold genGroup; rw [MonoidHom.map_closure]; congr 1; ext x; simp only [Set.mem_image, List.mem_map]; constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, by simpa using ha, rfl⟩
      exact ⟨hle, by rw [List.take_of_length_le hlen_g, hgm, hgen₁, hmap_gal]⟩
  · intro hrun; by_contra hle; push Not at hle; obtain ⟨gens, hgens, _⟩ := hspec.1 (hcard_eq ▸ hle)
    unfold sliceLandauCompP at hrun; rw [dite_eq_left hlen, dite_eq_left hb, Prog.run_bind, hgens] at hrun; simp only [Prog.run_bind, Prog.run_pure'] at hrun; cases hrun
theorem sliceLandauCompP_complete {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} {cand : CartProdCand f.natDegree} {st : SliceTowerData f.natDegree cand}
    (hst : SliceTowerSpec ℓ st) (c : Fin cand.l) {bound : ℕ} (hb : 1 ≤ bound) :
    (Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) ≤ bound →
      ∃ gens, (sliceLandauCompP f a cand st c bound).run O = some gens ∧ genGroup gens = CartProdCore.coordCompGroup cand (GalLab f ℓ) c) ∧
    (bound < Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) → (sliceLandauCompP f a cand st c bound).run O = none) := by
  obtain ⟨hs1, hs2⟩ := sliceLandauCompP_sound hO hst c hb; refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · cases hrun : (sliceLandauCompP f a cand st c bound).run O with
    | none => exact absurd hle (not_le_of_gt (hs2 hrun)) | some gens => exact ⟨gens, rfl, (hs1 gens hrun).2⟩
  · cases hrun : (sliceLandauCompP f a cand st c bound).run O with
    | none => rfl | some gens => exact absurd hgt (not_lt_of_ge (hs1 gens hrun).1)
/-- Uniform `PolyB` cost bound for `sliceLandauCompP` parameterized by `B_st` and `B_bnd`. -/
theorem sliceLandauCompP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {B_st B_bnd : ℕ → ℕ} (hB_st : PolyB B_st) (hB_bnd : PolyB B_bnd) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (st : SliceTowerData f.natDegree cand) (c : Fin cand.l) (bound : ℕ),
      (st.tower.baseNF c).size + (st.tower.slicePoly c).size + approxListSize (st.tower.sliceApprox c) ≤ B_st (inSize f a) →
      bound ≤ B_bnd (inSize f a) → (sliceLandauCompP f a cand st c bound).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨CL, hCL⟩ := landauLabRel_cost hO hA; obtain ⟨K₀, hK₀⟩ := hO.cost
  let G : ℕ → ℕ := fun X => CL * (B_bnd X + B_st X + 2) ^ CL + (B_bnd X * (X + 1) + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a cand st c bound hst_sz hbnd => ?_⟩; set X := inSize f a
  have hm : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans ((natDegree_le_polySize f).trans (by simp [X, inSize]))
  unfold sliceLandauCompP; split_ifs with hlen hb
  · rw [Prog.cost_bind]
    have hc1 : (landauLabRelP (st.tower.baseNF c) (st.tower.slicePoly c) (st.tower.sliceApprox c) bound).cost O ≤
        CL * (B_bnd X + B_st X + 2) ^ CL :=
      (hCL (st.tower.baseNF c) (st.tower.slicePoly c) (st.tower.sliceApprox c) bound).trans (Nat.mul_le_mul_left CL (Nat.pow_le_pow_left (by omega) _))
    cases hrun : (landauLabRelP (st.tower.baseNF c) (st.tower.slicePoly c) (st.tower.sliceApprox c) bound).run O with
    | none => simp only [Prog.cost_pure', add_zero]; exact hc1.trans (le_trans (by dsimp only [G]; omega) (hK X))
    | some _ =>
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      have hs := (cost_stepsLinP hK₀ (bound * (cand.m + 1) + 1)).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul hbnd (Nat.add_le_add_right hm 1)) 1))
      exact (Nat.add_le_add hc1 hs).trans (le_trans (by dsimp only [G]; omega) (hK X))
  · simp only [Prog.cost_pure', zero_le]
  · simp only [Prog.cost_pure', zero_le]
end SliceLandau
end GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

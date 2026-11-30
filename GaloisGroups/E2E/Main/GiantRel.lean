import Mathlib
import GaloisGroups.E2E.Main.GiantRelChain

/-!
# The relative giant test (Theorem 2.4 over a number field): correctness and cost

`giantRelP stage` (`Main/GiantRelProg`) decides, for `g` of degree `m ≥ 8` irreducible over the
number field `K`, whether `Gal(g/K) ⊇ A_m`:

* `giantRel_run_iff`: the answer is `true` iff the stabilizer chain of length `6` has irreducible
  cofactors at all levels (`chainTest_claim`), iff `Gal(L/K)` is `6`-transitive on the roots
  (`Core.transitivity_test`, Lemma 2.3), iff `Gal(g/K) ⊇ A_m` (`isGiant_iff_gal`, `SixTransitiveGiant`);
* `giantRel_isAlg`: **`IsGiantTestRelAlg (giantRelP stage)`** under the cited computation
  `IsRootStageAlg stage`; the cost is `C (size K + size g + 2)^C`.
-/

namespace GaloisGroups.E2E

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E.Core

theorem giantRel_run_iff {stage : RootStageProg} (hS : IsRootStageAlg stage) {O : GOracle}
    (hO : Level0Spec O) (hlit : SixTransitiveGiant) {K : NFData} {g : NFPoly} {m : ℕ}
    (e : Fin m ≃ (g.toK K).rootSet ℂ) (hK : K.Valid) (hmon : (g.toK K).Monic)
    (hirr : Irreducible (g.toK K)) (hm : 8 ≤ m) :
    (giantRelP stage K g).run O = true ↔ IsGiant (galPermGroup (g.toK K) ℂ e) := by
  classical
  have hsep : (g.toK K).Separable := hirr.separable
  have hmdeg : m = (g.toK K).natDegree := by
    have := card_labels (g.toK K) ℂ hsep e
    simpa using this
  have hinv : ChainInv K g 0 (fun _ => 0) K g := by
    refine ⟨hK, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
      ?_, by simp⟩
    have : (fun i : ℕ => (((fun _ => 0 : ℕ → rootField (g.toK K) ℂ) i : rootField (g.toK K) ℂ) : ℂ)) ''
        Set.Iio 0 = ∅ := by
      ext z; simp
    rw [this, adjoin_empty, restrictScalars_bot_eq_self]
  obtain ⟨α', -, hroots, hinj, hrun⟩ :=
    chainTest_claim hS hO hmon hsep 6 0 (by omega) (fun _ => 0) K g hinv
  haveI : IsSplittingField K.field (rootField (g.toK K) ℂ) (g.toK K) :=
    adjoin_rootSet_isSplittingField Fact.out
  haveI : FiniteDimensional K.field (rootField (g.toK K) ℂ) :=
    IsSplittingField.finiteDimensional _ (g.toK K)
  haveI : IsGalois K.field (rootField (g.toK K) ℂ) := IsGalois.of_separable_splitting_field hsep
  have hspl : ((g.toK K).map (algebraMap K.field (rootField (g.toK K) ℂ))).Splits :=
    IsSplittingField.splits _ (g.toK K)
  let a : Fin 6 ↪ (g.toK K).rootSet (rootField (g.toK K) ℂ) :=
    ⟨fun i => ⟨α' i, (mem_rootSet_rootField (g.toK K)).2 (hroots i (by omega))⟩, fun i j hij =>
      Fin.ext (hinj i (by omega) j (by omega) (congrArg Subtype.val hij))⟩
  have hpre : ∀ s (hs : s < 6),
      prefixRoots K.field (g.toK K) a s hs.le = fun i : Fin s => α' i := fun s hs => rfl
  rw [giantRelP, hrun, isGiant_iff_gal hlit (g.toK K) e hm,
    transitivity_test K.field (g.toK K) hmon hsep hspl a]
  simp only [Nat.zero_add]
  constructor
  · intro h s hs
    have := h s hs
    unfold ChainQ ChainQ' at this
    rw [← hpre s hs] at this
    exact this
  · intro h s hs
    have := h s hs
    unfold ChainQ ChainQ'
    rw [← hpre s hs]
    exact this

/-- **The relative giant test is correct and polynomial**: `IsGiantTestRelAlg (giantRelP stage)`
(Theorem 2.4, relative form), given the cited computation `IsRootStageAlg stage`. -/
theorem giantRel_isAlg {stage : RootStageProg} (hS : IsRootStageAlg stage) :
    IsGiantTestRelAlg (giantRelP stage) := by
  intro O hO
  refine ⟨fun hlit K g m e hK hmon hirr hm => giantRel_run_iff hS hO hlit e hK hmon hirr hm,
    fun _ => ?_⟩
  obtain ⟨C, hC⟩ := chainTest_cost hS hO 6
  refine ⟨C, fun K g => (hC K g).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  omega

end GaloisGroups.E2E

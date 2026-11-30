import Mathlib
import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Core.LabRes
import GaloisGroups.E2E.Core.Orbits2
import GaloisGroups.E2E.Core.GiantTest
import GaloisGroups.E2E.Core.Interp
import GaloisGroups.E2E.Core.Primitivity

/-!
# The contracts of WP-1b for named programs (`E2E.Interface.Contracts2`)

| contract | program | theorem |
|---|---|---|
| `IsLandauLabSepAlg` | `landauLabP` | `landauLabP_isLandauLabSepAlg` |
| `IsLandauLabAlg` | `landauLabP` | `landauLabP_isLandauLabAlg` |
| `IsLabelledResolventAlg` | `labResP` | `labResP_isLabelledResolventAlg` |
| `IsSymPolySLPAlg` (measure with `|E|`) | `symPolySLPP` | `symPolySLPP_isSymPolySLPAlgL` |
| `IsSymPolyAlg` | `symPolyP` | `symPolyP_isSymPolyAlg` |
| `IsResolventTupleOrbitsAlg` | `tupleOrbP` | `tupleOrbP_isResolventTupleOrbitsAlg` |
| `IsResolventOrbitsAlg` | `setOrbP` | `setOrbP_isResolventOrbitsAlg` |
| `IsStabOrbitsAlg` | `stabOrbP` | `stabOrbP_isStabOrbitsAlg` |
| `IsGiantTestAlg` | `giantP` | `giantP_isGiantTestAlg` |
| `IsMatchLabelAlg` | `matchLabelP` | `matchLabelP_isMatchLabelAlg` |
| `IsPrimitivityTestAlg` | `primTest` | `primTest_isPrimitivityTestAlg` |

All programs except `symPolyP` pass `#assert_computable` (`Check.lean`); `symPolyP` takes expanded
polynomials, whose support has no computable enumeration, and `symPolySLPP` is its computable form.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

/-- **Contract `IsGiantTestAlg`** for `giantP`. -/
theorem giantP_isGiantTestAlg : IsGiantTestAlg giantP := fun _ hO =>
  ⟨fun hlit _ _ _ hg hn => giant_spec hO hlit hg hn, fun hA => giant_cost hO hA⟩

/-- **Contract `IsMatchLabelAlg`** for `matchLabelP`. -/
theorem matchLabelP_isMatchLabelAlg : IsMatchLabelAlg matchLabelP := fun _ hO =>
  ⟨fun _ _ _ z hg i hz => matchLabel_spec hO hg z i hz, fun hA => matchLabel_cost hO hA⟩

/-- **Contract `IsSymPolyAlg`** for `symPolyP` (expanded polynomials; not computable). -/
theorem symPolyP_isSymPolyAlg : IsSymPolyAlg symPolyP := fun _ hO =>
  ⟨fun _ _ _ E hg hstab => symPoly_spec hO hg E hstab, fun hA => symPoly_cost hO hA⟩

/-- **Contract `IsPrimitivityTestAlg`** for `primTest` (Theorem 2.2 with B.13). -/
theorem primTest_isPrimitivityTestAlg : IsPrimitivityTestAlg primTest := by
  intro O hO
  refine ⟨fun f hm hf => ?_, fun _ => ?_⟩
  · have hirr := irreducible_map_rat hm.isPrimitive hf
    have hdeg : (fQ f).degree ≠ 0 := (irreducible_map_rat hm.isPrimitive hf).natDegree_pos.ne'
      |> fun h => by rw [degree_eq_natDegree hirr.ne_zero]; exact_mod_cast h
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (fQ f) hdeg
    have hαr : α ∈ (fQ f).rootSet ℂ := (mem_rootSet_of_ne hirr.ne_zero).2 hα
    obtain ⟨h1, h2, h3⟩ := hO.landauMiller f hm hf α hαr
    rw [isPrimitiveGal_iff_chain_length hm hf hαr _ h1 h2 h3, List.length_map]
    change chainShort (ansChain O f) = true ↔ _
    exact chainShort_iff _
  · obtain ⟨K, hK⟩ := hO.cost
    refine ⟨K, fun f => ?_⟩
    have : (primTest f).cost O = O.cost (.subfieldChain f) := by
      simp [primTest]
    rw [this]
    exact hK _

end GaloisGroups.E2E.Core

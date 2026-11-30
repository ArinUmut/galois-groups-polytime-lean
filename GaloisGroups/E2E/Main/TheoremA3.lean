import Mathlib
import GaloisGroups.E2E.Main.Prep
import GaloisGroups.E2E.Main.Poly
import GaloisGroups.E2E.Main.Bridges
import GaloisGroups.E2E.Core.Orbits2
import GaloisGroups.E2E.Core.TupleOrb
import GaloisGroups.E2E.Core.ContractsWP1
import GaloisGroups.E2E.Core.LandauCost

/-!
# Theorem A3

`algA3Main` is the three-transitive package's `thmA3Prog` with the preparation `prepP` (B.1, B.2)
and WP-1b's programs: `stabOrbP` (Lemma 2.3), `tupleOrbP` (Lemma 2.5), `giantP` (Theorem 2.4) and
`landauLabP` (Theorem 2.1 with B.12).

* `algA3Main_correct`: **`IsTheoremA3Alg algA3Main`**, from `Literature` (with the field
  `heringEven`);
* `theoremA3`: the statement `TheoremA3` of `Statements.lean`.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv

/-- **Theorem A3**, the named program: Algorithm 4.3 after the preparation of the input.

Uncharged local steps: those listed in the docstrings of `prepP`, `thmA3Prog`, `algA3`, `step34`,
`step4` and of WP-1b's `stabOrbP`, `tupleOrbP`, `giantP`, `landauLabP`. -/
def algA3Main : TheoremA3Prog :=
  thmA3Prog prepP Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP

theorem cost_thmA3Prog_le (O : GOracle) (prep : PrepA3Prog)
    (stab : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List ℕ))) (tup : TupleOrbitsProg)
    (giant : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool)) (landau : LandauLabProg) (f : ℤ[X]) :
    (thmA3Prog prep stab tup giant landau f).cost O ≤ (prep f).cost O +
      (algA3 stab tup giant landau ((prep f).run O).1 ((prep f).run O).2.1).cost O := by
  simp only [thmA3Prog, Prog.cost_bind]
  split_ifs <;> simp

/-- The running time of `algA3Main` is polynomial in `size f`. -/
theorem algA3Main_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f, (algA3Main f).cost O ≤ K * (polySize f + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := prep_cost hO hA
  obtain ⟨K₂, hK₂⟩ := algA3_cost O ((Core.stabOrbP_isStabOrbitsAlg O hO).2 hA)
    ((Core.tupleOrbP_isResolventTupleOrbitsAlg O hO).2 hA) ((Core.giantP_isGiantTestAlg O hO).2 hA)
    ((Core.landauLabP_isLandauLabAlg O hO).2 hA)
  refine ⟨K₁ + K₂ + (2 * K₁ + 2) * K₂, fun f => ?_⟩
  set X := polySize f
  obtain ⟨hc, hs⟩ := hK₁ f
  have h2 := (hK₂ ((prepP f).run O).1 ((prepP f).run O).2.1).trans
    (Nat.mul_le_mul_left K₂ (pow_comp_le K₂ hs))
  have hsum := poly_add_le X K₁ K₂ K₁ ((2 * K₁ + 2) * K₂)
  have hmono := pow_add_two_mono X (show K₁ + (2 * K₁ + 2) * K₂ ≤ K₁ + K₂ + (2 * K₁ + 2) * K₂ by
    omega)
  calc (algA3Main f).cost O
      ≤ (prepP f).cost O + (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP
          ((prepP f).run O).1 ((prepP f).run O).2.1).cost O := cost_thmA3Prog_le O _ _ _ _ _ f
    _ ≤ K₁ * (X + 2) ^ K₁ + K₂ * (X + 2) ^ ((2 * K₁ + 2) * K₂) := Nat.add_le_add hc h2
    _ ≤ (K₁ + K₂) * (X + 2) ^ (K₁ + (2 * K₁ + 2) * K₂) := hsum
    _ ≤ (K₁ + K₂ + (2 * K₁ + 2) * K₂) * (X + 2) ^ (K₁ + K₂ + (2 * K₁ + 2) * K₂) :=
        Nat.mul_le_mul (by omega) hmono

/-- **Theorem A3** for the named program `algA3Main` (`IsTheoremA3Alg` of `Statements2`). -/
theorem algA3Main_correct : IsTheoremA3Alg algA3Main := fun O hO =>
  ⟨fun hLit => ((thmA3Prog_isTheoremA3Alg prepP_isPrepA3Alg Core.stabOrbP_isStabOrbitsAlg
      Core.tupleOrbP_isResolventTupleOrbitsAlg Core.giantP_isGiantTestAlg
      Core.landauLabP_isLandauLabAlg (heringEven_of_literature hLit)) O hO).1 hLit,
    fun hA => algA3Main_cost hO hA⟩

/-- **Theorem A3** (`Statements.lean`). -/
theorem theoremA3 : TheoremA3 := theoremA3_of algA3Main_correct sizeHyp

end GaloisGroups.E2E

import Mathlib
import GaloisGroups.E2E.Interface.Cheb
import GaloisGroups.E2E.Interface.Contracts

/-!
# QRH with `δ = 1/32` from the Cureton–Thorner formalization

The Lean formalization of [CT26] (repository `AxiomMath/DedekindZetaZeroFree`, Lean v4.36.0, Mathlib
revision `fc4f59e5`, the revision of this repository) proves
`DedekindZetaZeroFree.dedekindZeta_ne_zero` (module `DedekindZetaZeroFree.Main`), whose statement is
`CTZeroFreeStatement` below. `cureThornerQRH_of_zeroFree` derives the interface's `CureThornerQRH`
(`QRH (1/32)`) from it, so a dependency on that repository closes the hypothesis with
`cureThornerQRH_of_zeroFree DedekindZetaZeroFree.dedekindZeta_ne_zero`.

* `c2SpecQRH_one_thirty_second`: Theorem C2 (3) with `δ = 1/32` under `CureThornerQRH`.
-/

namespace GaloisGroups.E2E

/-- The statement of `DedekindZetaZeroFree.dedekindZeta_ne_zero` [CT26, Theorem 1.1]: for every
number field `K`, a function holomorphic on `ℂ ∖ {1}` agrees with `ζ_K` on `Re s > 1` and does not
vanish on `Re s > 31/32`, `s ≠ 1`. -/
def CTZeroFreeStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0

/-- **QRH with `δ = 1/32`** from the statement of the Cureton–Thorner formalization. -/
theorem cureThornerQRH_of_zeroFree (h : CTZeroFreeStatement) : CureThornerQRH := by
  intro L _ _
  obtain ⟨F, hd, heq, hne⟩ := h L
  refine ⟨F, hd, heq, fun s hs1 hs => hne s ?_ hs1⟩
  have : (1 : ℝ) - 1 / 32 = 31 / 32 := by norm_num
  linarith

/-- **Theorem C2 (3) with `δ = 1/32`**, under `CureThornerQRH`. -/
theorem c2SpecQRH_one_thirty_second (hC2 : C2SpecQRH) (hCT : CureThornerQRH)
    (hA : AnalyticLiterature) : ∃ C : ℝ,
    ∀ (f : Polynomial ℤ) (ℓ : Labelling f), f.Monic → Irreducible f → f.natDegree.Prime →
      ¬ Group.IsSolvable (GalLab f ℓ) →
        ∃ (q : ℕ) (_ : Fact q.Prime), ¬ (q : ℤ) ∣ f.discr ∧ 2 ≤ rootCountMod f q ∧
          rootCountMod f q ≤ f.natDegree - 1 ∧
          (q : ℝ) ≤ ((1 / 32 : ℝ)⁻¹ * f.natDegree * Real.log |(f.discr : ℝ)|) ^ (C / (1 / 32)) :=
  hC2 (1 / 32) (by norm_num) (by norm_num) hCT hA

end GaloisGroups.E2E

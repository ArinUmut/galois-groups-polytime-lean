import Mathlib
import GaloisGroups.E2E.Core.Parity

/-!
# The giant test (Theorem 2.4): contract `GiantTestSpec`

`giantP f a` returns the pair `(b, b ∧ ¬p)`, where `b` is the 6-transitivity test (`transP`) and
`p` the parity test (`parityP`). Under `SixTransitiveGiant` and `n ≥ 8`, the first component
decides `A_n ≤ G` and the second `G = S_n` (`giant_spec`); the cost is polynomial in
`n + size f + size a` (`giant_cost`). `giantTestSpecA` is the contract under the answer-size
hypothesis `AnsSizeBound`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

variable {O : GOracle}

/-- **The giant test.**

Uncharged local steps: the Boolean combination `(b, b && !p)`; constant. -/
def giantP (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Bool × Bool) := do
  let b ← transP f a 6
  let p ← parityP f a
  pure (b, b && !p)

theorem giant_spec (hO : Level0Spec O) (hlit : SixTransitiveGiant) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 8 ≤ f.natDegree) :
    (((giantP f a).run O).1 = true ↔ IsGiant (GalLab f ℓ)) ∧
      (((giantP f a).run O).2 = true ↔ GalLab f ℓ = ⊤) := by
  have hcard : 8 ≤ Fintype.card (Fin f.natDegree) := by rw [Fintype.card_fin]; exact hn
  have h1 : (transP f a 6).run O = true ↔ IsGiant (GalLab f ℓ) := by
    rw [transP_spec hO hg (by omega), isGiant_iff_sixTransitive hlit _ hcard]
  have h2 := parity_spec hO hg
  simp only [giantP, Prog.run_bind, Prog.run_pure']
  refine ⟨h1, ?_⟩
  rw [eq_top_iff_isGiant_not_le (by omega), ← h1, ← h2]
  simp

theorem giant_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (giantP f a).cost O ≤ K * (f.natDegree + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := transP_cost hO hA 6
  obtain ⟨K₂, hK₂⟩ := parity_cost hO hA
  let G : ℕ → ℕ := fun Y => K₁ * (Y ^ 6 + Y + 2) ^ K₁ + K₂ * (Y + 2) ^ K₂
  have hG : PolyB G := polyB_add (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add (polyB_add
    (polyB_pow polyB_id 6) polyB_id) (polyB_const 2)) K₁))
    (polyB_mul (polyB_const K₂) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₂))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a => le_trans ?_ (hK (f.natDegree + inSize f a))⟩
  set Y := f.natDegree + inSize f a
  have e1 : (transP f a 6).cost O ≤ K₁ * (Y ^ 6 + Y + 2) ^ K₁ := by
    refine (hK₁ f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have : f.natDegree ^ 6 ≤ Y ^ 6 := Nat.pow_le_pow_left (by omega) 6
    omega
  have e2 : (parityP f a).cost O ≤ K₂ * (Y + 2) ^ K₂ :=
    (hK₂ f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  simp only [giantP, Prog.cost_bind, Prog.cost_pure', add_zero]
  change (transP f a 6).cost O + (parityP f a).cost O ≤ G Y
  simp only [G]
  omega

/-- `GiantTestSpec` with the answer-size hypothesis `AnsSizeBound O`. -/
def GiantTestSpecA : Prop :=
  ∃ prog : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool),
    ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      (SixTransitiveGiant → ∀ f a ℓ, GoodInput f a ℓ → 8 ≤ f.natDegree →
        (((prog f a).run O).1 = true ↔ IsGiant (GalLab f ℓ)) ∧
        (((prog f a).run O).2 = true ↔ GalLab f ℓ = ⊤)) ∧
      ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (f.natDegree + inSize f a + 2) ^ K

/-- **Contract `GiantTestSpec`**, under the answer-size hypothesis. -/
theorem giantTestSpecA : GiantTestSpecA :=
  ⟨giantP, fun _ hO hA =>
    ⟨fun hlit _ _ _ hg hn => giant_spec hO hlit hg hn, giant_cost hO hA⟩⟩

end

end GaloisGroups.E2E.Core

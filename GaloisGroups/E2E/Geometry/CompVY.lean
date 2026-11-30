import GaloisGroups.E2E.Geometry.CompBase
import GaloisGroups.E2E.Geometry.RecognizeL2

/-!
# The Veblen–Young test (computable layer)

`vyB Lb`: the Boolean version of `VYHolds (LR Lb)`; `vyB_iff`. Uncharged local work: `n⁵` evaluations of
`OnJb`.
-/

namespace GaloisGroups.E2E.Geometry

variable {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool)

/-- The Veblen–Young test. -/
def vyB : Bool :=
  (List.finRange n).all fun a => (List.finRange n).all fun b => (List.finRange n).all fun c =>
    (List.finRange n).all fun d =>
      !(decide (a ≠ b) && decide (c ≠ d) &&
          (List.finRange n).any fun p => OnJb Lb a c p && OnJb Lb b d p) ||
        (List.finRange n).any fun q => OnJb Lb a b q && OnJb Lb c d q

theorem vyB_iff : vyB Lb = true ↔ VYHolds (LR Lb) := by
  unfold vyB VYHolds
  simp [OnJb_iff]
  constructor
  · intro h a b c d hab hcd x hx1 hx2
    rcases h a b c d with ((h1 | h1) | h1) | h1
    · exact absurd h1 hab
    · exact absurd h1 hcd
    · exact absurd hx2 (h1 x hx1)
    · exact h1
  · intro h a b c d
    by_cases h1 : a = b
    · exact Or.inl (Or.inl (Or.inl h1))
    by_cases h2 : c = d
    · exact Or.inl (Or.inl (Or.inr h2))
    by_cases h3 : ∃ x, OnJ (LR Lb) a c x ∧ OnJ (LR Lb) b d x
    · obtain ⟨x, hx1, hx2⟩ := h3
      exact Or.inr (h a b c d h1 h2 x hx1 hx2)
    · exact Or.inl (Or.inr fun x hx1 hx2 => h3 ⟨x, hx1, hx2⟩)

end GaloisGroups.E2E.Geometry
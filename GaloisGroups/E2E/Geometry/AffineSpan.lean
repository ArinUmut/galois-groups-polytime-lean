import GaloisGroups.E2E.Geometry.LinearSpace

/-!
# Spans in affine spaces (Lemma 4.7, affine case)

In the affine space `V` over a field with at least three elements, the closure of a set `S` under
lines is its affine span: `spanL AffOnLine S = x + span (S - x)` for `x ∈ S` (`spanL_aff`). The
condition `|K| ≥ 3` is needed: over `𝔽₂` lines have two points and every set is closed. The proof that
a closed set `C` through `x` is a coset of a subspace uses, for `v, w` in `C - x`, the points
`a = x + λ v`, `b = x + μ w` with `μ ≠ 0, 1` and `λ = μ / (μ - 1)`: the point `x + v + w` lies on the
line `ab`.
-/

namespace GaloisGroups.E2E.Geometry

open GaloisGroups GaloisGroups.E2E

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem onJ_aff_iff {a b z : V} : OnJ (AffOnLine (K := K)) a b z ↔ ∃ t : K, z = a + t • (b - a) := by
  constructor
  · rintro (rfl | rfl | ⟨-, h⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact h
  · rintro ⟨t, rfl⟩
    by_cases hab : a = b
    · subst hab; left; simp
    · exact Or.inr (Or.inr ⟨hab, t, rfl⟩)

/-- **Spans in affine spaces.** -/
theorem spanL_aff (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) {S : Set V} {x : V} (hx : x ∈ S) :
    spanL (AffOnLine (K := K)) S = {z | z - x ∈ Submodule.span K ((· - x) '' S)} := by
  set W := Submodule.span K ((· - x) '' S)
  apply le_antisymm
  · refine spanL_min (fun s hs => Submodule.subset_span ⟨s, hs, rfl⟩) ?_
    intro a ha b hb z hz
    obtain ⟨t, rfl⟩ := onJ_aff_iff.1 hz
    have : a + t • (b - a) - x = (a - x) + t • ((b - x) - (a - x)) := by
      rw [sub_sub_sub_cancel_right]; abel
    change a + t • (b - a) - x ∈ W
    rw [this]
    exact W.add_mem ha (W.smul_mem t (W.sub_mem hb ha))
  · set C := spanL (AffOnLine (K := K)) S
    have hxC : x ∈ C := subset_spanL S hx
    have hcl := spanL_closed (L := AffOnLine (K := K)) S
    have hline : ∀ v : V, x + v ∈ C → ∀ c : K, x + c • v ∈ C := by
      intro v hv c
      refine hcl x hxC (x + v) hv _ (onJ_aff_iff.2 ⟨c, by simp⟩)
    obtain ⟨μ, hμ0, hμ1⟩ := h3
    let W' : Submodule K V :=
      { carrier := {v | x + v ∈ C}
        zero_mem' := by simpa using hxC
        add_mem' := by
          intro v w hv hw
          change x + (v + w) ∈ C
          have hμ1' : μ - 1 ≠ 0 := sub_ne_zero.2 hμ1
          set l := μ / (μ - 1)
          have ha := hline v hv l
          have hb := hline w hw μ
          refine hcl _ ha _ hb _ (onJ_aff_iff.2 ⟨μ⁻¹, ?_⟩)
          have hl : l - l * μ⁻¹ = 1 := by
            simp only [l]; field_simp
          calc x + (v + w) = x + (l - l * μ⁻¹) • v + (μ⁻¹ * μ) • w := by
                rw [hl, inv_mul_cancel₀ hμ0, one_smul, one_smul, add_assoc]
            _ = x + l • v + μ⁻¹ • (x + μ • w - (x + l • v)) := by
                rw [sub_smul, mul_smul, mul_smul]; module
        smul_mem' := by
          intro c v hv
          exact hline v hv c }
    have hW : W ≤ W' := by
      rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      change x + (s - x) ∈ C
      rw [add_sub_cancel]
      exact subset_spanL S hs
    intro z hz
    have := hW hz
    change x + (z - x) ∈ C at this
    rwa [add_sub_cancel] at this

end GaloisGroups.E2E.Geometry

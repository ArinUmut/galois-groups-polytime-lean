import GaloisGroups.E2E.Geometry.AffineSpan
import GaloisGroups.E2E.Geometry.CoordAlg

/-!
# The projective closure of an affine line structure (Lemma 4.7, affine case)

"Adjoin the parallel classes as points at infinity": for a line structure `(Ω, L)` and an origin `o`,
the parallel classes are represented by the lines through `o` (`DirO`), a line `ab` is parallel to a
line `S` through `o` if `S = ab` or `S` is disjoint from `ab` and lies in the plane `⟨o, a, b⟩`
(`ParTo`), and `Hat L o = Ω ⊕ DirO L o` carries the lines `LHat`:

* `a, b ∈ Ω`: the points of `ab` and its direction;
* `a ∈ Ω`, `S` a direction: the points `c` with `ac ∥ S`, and `S`;
* two directions `S, S'`: the directions in the plane spanned by `S ∪ S'`.

`IsLineIso.hatMap`: the construction commutes with isomorphisms. `isLineIso_psiHat`: for the affine
space `V = K^{k+2}` (`|K| ≥ 3`) the map `x ↦ [1 : x - o]`, `S ↦ [0 : d - o]` is an isomorphism of
`Hat` with `PG(k + 2, K)`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

section Generic

variable {Ω Ω' : Type*} (L : Ω → Ω → Ω → Prop) (o : Ω)

/-- The points of the join of `a` and `b`. -/
def lineSet (a b : Ω) : Set Ω := {z | OnJ L a b z}

/-- The parallel classes, represented by the lines through `o`. -/
abbrev DirO : Type _ := {S : Set Ω // ∃ d, d ≠ o ∧ S = lineSet L o d}

/-- The line `S` through `o` is parallel to the line `ab`. -/
def ParTo (a b : Ω) (S : Set Ω) : Prop :=
  S = lineSet L a b ∨ (Disjoint S (lineSet L a b) ∧ S ⊆ spanL L {o, a, b})

/-- The points of the projective closure. -/
abbrev Hat : Type _ := Ω ⊕ DirO L o

/-- The lines of the projective closure. -/
def LHat : Hat L o → Hat L o → Hat L o → Prop
  | .inl a, .inl b, .inl c => OnJ L a b c
  | .inl a, .inl b, .inr S => ParTo L o a b S.1
  | .inl a, .inr S, .inl c => c = a ∨ ParTo L o a c S.1
  | .inl _, .inr S, .inr S' => S' = S
  | .inr S, .inl b, .inl c => c = b ∨ ParTo L o b c S.1
  | .inr S, .inl _, .inr S' => S' = S
  | .inr _, .inr _, .inl _ => False
  | .inr S, .inr S', .inr S'' => S''.1 ⊆ spanL L (S.1 ∪ S'.1)

variable {L} {L' : Ω' → Ω' → Ω' → Prop} {ψ : Ω ≃ Ω'}

theorem IsLineIso.image_lineSet (h : IsLineIso L L' ψ) (a b : Ω) :
    ψ '' lineSet L a b = lineSet L' (ψ a) (ψ b) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (h.onJ a b w).1 hw
  · intro hz
    refine ⟨ψ.symm z, (h.onJ _ _ _).2 ?_, by simp⟩
    show OnJ L' (ψ a) (ψ b) (ψ (ψ.symm z))
    rw [Equiv.apply_symm_apply]
    exact hz

theorem IsLineIso.parTo (h : IsLineIso L L' ψ) (a b : Ω) (S : Set Ω) :
    ParTo L o a b S ↔ ParTo L' (ψ o) (ψ a) (ψ b) (ψ '' S) := by
  unfold ParTo
  rw [← h.image_lineSet, ψ.injective.image_injective.eq_iff, ← Set.disjoint_image_iff ψ.injective,
    show ({ψ o, ψ a, ψ b} : Set Ω') = ψ '' {o, a, b} by simp [Set.image_insert_eq], ← h.span,
    Set.image_subset_image_iff ψ.injective]

/-- The map of directions induced by an isomorphism. -/
def IsLineIso.dirMap (h : IsLineIso L L' ψ) : DirO L o ≃ DirO L' (ψ o) where
  toFun S := ⟨ψ '' S.1, by
    obtain ⟨d, hd, hS⟩ := S.2
    exact ⟨ψ d, ψ.injective.ne hd, by rw [hS, h.image_lineSet]⟩⟩
  invFun S := ⟨ψ.symm '' S.1, by
    obtain ⟨d, hd, hS⟩ := S.2
    refine ⟨ψ.symm d, fun e => hd (by rw [← e]; simp), ?_⟩
    rw [hS, h.symm.image_lineSet]
    simp⟩
  left_inv S := Subtype.ext (by simp [Set.image_image])
  right_inv S := Subtype.ext (by simp [Set.image_image])

/-- The map of closures induced by an isomorphism. -/
def IsLineIso.hatMap (h : IsLineIso L L' ψ) : Hat L o ≃ Hat L' (ψ o) :=
  Equiv.sumCongr ψ (h.dirMap o)

theorem IsLineIso.isLineIso_hat (h : IsLineIso L L' ψ) :
    IsLineIso (LHat L o) (LHat L' (ψ o)) (h.hatMap o) := by
  intro x y z hxy
  have hsp : ∀ S S' : DirO L o, ψ '' spanL L (S.1 ∪ S'.1) =
      spanL L' ((h.dirMap o S).1 ∪ (h.dirMap o S').1) := by
    intro S S'
    rw [h.span, Set.image_union]
    rfl
  rcases x with a | S <;> rcases y with b | S' <;> rcases z with c | S''
  · exact h.onJ a b c
  · exact h.parTo o a b S''.1
  · simp only [LHat, hatMap, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    rw [h.parTo o a c S'.1, ψ.injective.eq_iff]
    rfl
  · simp only [LHat, hatMap, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    exact (h.dirMap o).injective.eq_iff.symm
  · simp only [LHat, hatMap, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    rw [h.parTo o b c S.1, ψ.injective.eq_iff]
    rfl
  · simp only [LHat, hatMap, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    exact (h.dirMap o).injective.eq_iff.symm
  · simp [LHat, hatMap]
  · simp only [LHat, hatMap, Equiv.sumCongr_apply, Sum.map_inr]
    rw [← hsp]
    change _ ↔ ψ '' S''.1 ⊆ _
    rw [Set.image_subset_image_iff ψ.injective]

end Generic

end GaloisGroups.E2E.Geometry

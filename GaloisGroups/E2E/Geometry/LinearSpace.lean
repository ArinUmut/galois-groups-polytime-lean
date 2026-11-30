import GaloisGroups.E2E.Geometry.Families

/-!
# Line structures: joins, meets, spans (Lemma 4.7, steps 1–2)

The input of the coordinatization is a set `Ω` with a relation `L a b z` ("`z` lies on the line through
`a ≠ b`"). All constructions of the algorithm are built from three combinators:

* `OnJ L a b z`: `z ∈ {a, b}`, or `a ≠ b` and `L a b z` (the join of `a` and `b`);
* `meet L a b c d e`: the unique common point of the joins `ab` and `cd` (default `e`);
* `span L S`: the closure of `S` under joins.

`IsLineIso L L' ψ` says that `ψ : Ω ≃ Ω'` carries lines to lines. The three combinators commute with
such `ψ` (`IsLineIso.onJ`, `IsLineIso.meet`, `IsLineIso.span`); this is the transport used for
completeness. For the model `ℙ K V` with `OnLine`: `onJ_proj`, `meet_proj` (two distinct lines meet in
at most one point) and `span_proj` (the closure of a set of points is the set of points of the subspace
it spans).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups Projectivization

open scoped LinearAlgebra.Projectivization

section Combinators

variable {Ω Ω' : Type*} (L : Ω → Ω → Ω → Prop) (L' : Ω' → Ω' → Ω' → Prop)

/-- `z` lies on the join of `a` and `b`. -/
def OnJ (a b z : Ω) : Prop := z = a ∨ z = b ∨ (a ≠ b ∧ L a b z)

/-- `ψ` carries the lines of `L` onto the lines of `L'`. -/
def IsLineIso (ψ : Ω ≃ Ω') : Prop := ∀ a b z, a ≠ b → (L a b z ↔ L' (ψ a) (ψ b) (ψ z))

open Classical in
/-- The meet of the joins `ab` and `cd`: their unique common point, and `e` if there is none or more
than one. -/
noncomputable def meet (a b c d e : Ω) : Ω :=
  if h : ∃! z, OnJ L a b z ∧ OnJ L c d z then h.exists.choose else e

/-- `S` is closed under joins. -/
def IsClosedL (S : Set Ω) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ z, OnJ L a b z → z ∈ S

/-- The span of `S`: the smallest set containing `S` and closed under joins. -/
def spanL (S : Set Ω) : Set Ω := ⋂₀ {T | S ⊆ T ∧ IsClosedL L T}

variable {L L'}

theorem onJ_left (a b : Ω) : OnJ L a b a := Or.inl rfl

theorem onJ_right (a b : Ω) : OnJ L a b b := Or.inr (Or.inl rfl)

theorem meet_eq {a b c d e z : Ω} (hz : OnJ L a b z ∧ OnJ L c d z)
    (huniq : ∀ w, OnJ L a b w → OnJ L c d w → w = z) : meet L a b c d e = z := by
  have h : ∃! z, OnJ L a b z ∧ OnJ L c d z := ⟨z, hz, fun w hw => huniq w hw.1 hw.2⟩
  rw [meet, dif_pos h]
  have := h.exists.choose_spec
  exact huniq _ this.1 this.2

theorem subset_spanL (S : Set Ω) : S ⊆ spanL L S := fun _ hx _ hT => hT.1 hx

theorem spanL_closed (S : Set Ω) : IsClosedL L (spanL L S) :=
  fun _ ha _ hb z hz _ hT => hT.2 _ (ha _ hT) _ (hb _ hT) z hz

theorem spanL_min {S T : Set Ω} (hST : S ⊆ T) (hT : IsClosedL L T) : spanL L S ⊆ T :=
  fun _ hx => hx T ⟨hST, hT⟩

theorem spanL_mono {S T : Set Ω} (h : S ⊆ T) : spanL L S ⊆ spanL L T :=
  spanL_min (h.trans (subset_spanL T)) (spanL_closed T)

variable {ψ : Ω ≃ Ω'}

theorem IsLineIso.onJ (h : IsLineIso L L' ψ) (a b z : Ω) :
    OnJ L a b z ↔ OnJ L' (ψ a) (ψ b) (ψ z) := by
  unfold GaloisGroups.E2E.Geometry.OnJ
  simp only [ψ.injective.eq_iff, ne_eq]
  constructor
  · rintro (h1 | h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h1, (h a b z h1).1 h2⟩)
  · rintro (h1 | h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h1, (h a b z h1).2 h2⟩)

theorem IsLineIso.symm (h : IsLineIso L L' ψ) : IsLineIso L' L ψ.symm := by
  intro a b z hab
  have := h (ψ.symm a) (ψ.symm b) (ψ.symm z) (fun e => hab (ψ.symm.injective e))
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

theorem IsLineIso.trans {Ω'' : Type*} {L'' : Ω'' → Ω'' → Ω'' → Prop} {χ : Ω' ≃ Ω''}
    (h : IsLineIso L L' ψ) (h' : IsLineIso L' L'' χ) : IsLineIso L L'' (ψ.trans χ) := by
  intro a b z hab
  rw [h a b z hab, h' _ _ _ (ψ.injective.ne hab)]
  rfl

theorem IsLineIso.meet (h : IsLineIso L L' ψ) (a b c d e : Ω) :
    ψ (meet L a b c d e) = meet L' (ψ a) (ψ b) (ψ c) (ψ d) (ψ e) := by
  classical
  by_cases hu : ∃! z, OnJ L a b z ∧ OnJ L c d z
  · obtain ⟨z, hz, huniq⟩ := hu
    rw [meet_eq hz fun w h1 h2 => huniq w ⟨h1, h2⟩]
    symm
    refine meet_eq ⟨(h.onJ a b z).1 hz.1, (h.onJ c d z).1 hz.2⟩ fun w h1 h2 => ?_
    have := huniq (ψ.symm w) ⟨(h.onJ _ _ _).2 (by simpa using h1),
      (h.onJ _ _ _).2 (by simpa using h2)⟩
    rw [← this, Equiv.apply_symm_apply]
  · have hu' : ¬ ∃! z, OnJ L' (ψ a) (ψ b) z ∧ OnJ L' (ψ c) (ψ d) z := by
      rintro ⟨z, hz, huniq⟩
      apply hu
      refine ⟨ψ.symm z, ⟨(h.onJ _ _ _).2 (by simpa using hz.1),
        (h.onJ _ _ _).2 (by simpa using hz.2)⟩, fun w hw => ?_⟩
      have := huniq (ψ w) ⟨(h.onJ _ _ _).1 hw.1, (h.onJ _ _ _).1 hw.2⟩
      rw [← this, Equiv.symm_apply_apply]
    rw [GaloisGroups.E2E.Geometry.meet, dif_neg hu, GaloisGroups.E2E.Geometry.meet, dif_neg hu']

theorem IsLineIso.isClosed (h : IsLineIso L L' ψ) {T : Set Ω} (hT : IsClosedL L T) :
    IsClosedL L' (ψ '' T) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z hz
  refine ⟨ψ.symm z, hT a ha b hb _ ((h.onJ _ _ _).2 (by simpa using hz)), by simp⟩

theorem IsLineIso.span (h : IsLineIso L L' ψ) (S : Set Ω) :
    ψ '' spanL L S = spanL L' (ψ '' S) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hsub : S ⊆ ψ.symm '' spanL L' (ψ '' S) := by
      intro s hs
      exact ⟨ψ s, subset_spanL _ ⟨s, hs, rfl⟩, by simp⟩
    have hcl : IsClosedL L (ψ.symm '' spanL L' (ψ '' S)) := h.symm.isClosed (spanL_closed _)
    obtain ⟨y, hy, hyx⟩ := spanL_min hsub hcl hx
    rw [← hyx, Equiv.apply_symm_apply]
    exact hy
  · exact spanL_min (Set.image_mono (subset_spanL S)) (h.isClosed (spanL_closed S))

theorem IsLineIso.mem_span (h : IsLineIso L L' ψ) (S : Set Ω) (x : Ω) :
    x ∈ spanL L S ↔ ψ x ∈ spanL L' (ψ '' S) := by
  rw [← h.span, ψ.injective.mem_set_image]

end Combinators

/-! ### The model `ℙ K V` -/

section Model

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem onLine_self_iff {a z : ℙ K V} : OnLine a a z ↔ z = a := by
  constructor
  · intro h
    unfold OnLine at h
    rw [sup_idem] at h
    apply submodule_injective
    have h1 := finrank_submodule z
    have h2 := finrank_submodule a
    exact Submodule.eq_of_le_of_finrank_eq h (by rw [h1, h2])
  · rintro rfl
    exact onLine_left _ _

theorem onJ_proj_iff {a b z : ℙ K V} : OnJ OnLine a b z ↔ OnLine a b z := by
  constructor
  · rintro (rfl | rfl | ⟨-, h⟩)
    · exact onLine_left _ _
    · exact onLine_right _ _
    · exact h
  · intro h
    by_cases hab : a = b
    · subst hab
      exact Or.inl (onLine_self_iff.1 h)
    · exact Or.inr (Or.inr ⟨hab, h⟩)

/-- Two distinct lines have at most one common point. -/
theorem eq_of_onLine_both {a b c d z w : ℙ K V} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ∃ p, OnLine a b p ∧ ¬ OnLine c d p) (hz1 : OnLine a b z) (hz2 : OnLine c d z)
    (hw1 : OnLine a b w) (hw2 : OnLine c d w) : w = z := by
  by_contra hwz
  obtain ⟨p, hp1, hp2⟩ := hne
  apply hp2
  have e1 := onLine_unique hwz hab hw1 hz1 p
  have e2 := onLine_unique hwz hcd hw2 hz2 p
  exact e2.1 (e1.2 hp1)

/-- **Meets in the model.** -/
theorem meet_proj {a b c d e z : ℙ K V} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ∃ p, OnLine a b p ∧ ¬ OnLine c d p) (hz1 : OnLine a b z) (hz2 : OnLine c d z) :
    meet OnLine a b c d e = z :=
  meet_eq ⟨onJ_proj_iff.2 hz1, onJ_proj_iff.2 hz2⟩ fun w h1 h2 =>
    eq_of_onLine_both hab hcd hne hz1 hz2 (onJ_proj_iff.1 h1) (onJ_proj_iff.1 h2)

/-- The points of the subspace spanned by `S`. -/
def pointsOf (S : Set (ℙ K V)) : Set (ℙ K V) :=
  {p | p.submodule ≤ ⨆ s ∈ S, s.submodule}

theorem pointsOf_closed (S : Set (ℙ K V)) : IsClosedL OnLine (pointsOf S) := by
  intro a ha b hb z hz
  have hz' := onJ_proj_iff.1 hz
  exact hz'.trans (sup_le ha hb)

/-- **Spans in the model**: the closure of a set of points under lines is the set of points of the
subspace it spans. -/
theorem span_proj (S : Set (ℙ K V)) : spanL OnLine S = pointsOf S := by
  apply le_antisymm
  · exact spanL_min (fun s hs => (le_iSup₂ (f := fun s (_ : s ∈ S) => s.submodule) s hs :)) (pointsOf_closed S)
  · intro p hp
    set T := spanL OnLine S
    -- the vectors `0` and the representatives of points of `T` form a subspace
    let W : Submodule K V :=
      { carrier := {v | v = 0 ∨ ∃ hv : v ≠ 0, mk K v hv ∈ T}
        zero_mem' := Or.inl rfl
        add_mem' := by
          rintro v w hv hw
          by_cases hv0 : v = 0
          · subst hv0; simpa using hw
          by_cases hw0 : w = 0
          · subst hw0; simpa using hv
          by_cases hvw : v + w = 0
          · exact Or.inl hvw
          right
          refine ⟨hvw, ?_⟩
          obtain ⟨hv0', hvT⟩ := hv.resolve_left hv0
          obtain ⟨hw0', hwT⟩ := hw.resolve_left hw0
          by_cases he : mk K v hv0 = mk K w hw0
          · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ hv0 hw0).1 he
            have : mk K (v + w) hvw = mk K w hw0 := by
              rw [mk_eq_mk_iff']
              have h1 : (c + 1) ≠ 0 := by
                intro h1
                apply hvw
                rw [← hc]
                calc c • w + w = (c + 1) • w := by rw [add_smul, one_smul]
                  _ = 0 := by rw [h1, zero_smul]
              refine ⟨c + 1, ?_⟩
              rw [add_smul, one_smul, hc]
            rw [this]
            exact hwT
          · refine spanL_closed S _ hvT _ hwT _ (onJ_proj_iff.2 ?_)
            rw [onLine_mk_iff]
            exact ⟨1, 1, by rw [one_smul, one_smul]⟩
        smul_mem' := by
          rintro c v hv
          by_cases hc : c = 0
          · subst hc; exact Or.inl (zero_smul _ _)
          rcases hv with rfl | ⟨hv0, hvT⟩
          · exact Or.inl (smul_zero c)
          · right
            have hcv : c • v ≠ 0 := smul_ne_zero hc hv0
            refine ⟨hcv, ?_⟩
            have : mk K (c • v) hcv = mk K v hv0 := (mk_eq_mk_iff' K _ _ hcv hv0).2 ⟨c, rfl⟩
            rw [this]
            exact hvT }
    have hS : (⨆ s ∈ S, s.submodule) ≤ W := by
      refine iSup₂_le fun s hs => ?_
      rw [submodule_eq s, Submodule.span_singleton_le_iff_mem]
      exact Or.inr ⟨s.rep_ne_zero, by rw [mk_rep]; exact subset_spanL S hs⟩
    have hp' : p.rep ∈ W := by
      apply hS
      apply hp
      rw [submodule_eq p]
      exact Submodule.mem_span_singleton_self _
    rcases hp' with h0 | ⟨hp0, hpT⟩
    · exact absurd h0 p.rep_ne_zero
    · rwa [mk_rep] at hpT

theorem mem_span_proj {S : Set (ℙ K V)} {p : ℙ K V} :
    p ∈ spanL OnLine S ↔ p.rep ∈ ⨆ s ∈ S, s.submodule := by
  rw [span_proj]
  change p.submodule ≤ _ ↔ _
  rw [submodule_eq p, Submodule.span_singleton_le_iff_mem]

end Model

end GaloisGroups.E2E.Geometry

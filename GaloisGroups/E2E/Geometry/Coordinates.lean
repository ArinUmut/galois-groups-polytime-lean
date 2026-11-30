import GaloisGroups.E2E.Geometry.VonStaudt

/-!
# Homogeneous coordinates (Lemma 4.7, step 4)

For a frame `(e, u)` of dimension `d = k + 3` and a point `x`:

* `H0 = ⟨e_i : i ≠ 0⟩` (the coordinate hyperplane `x_0 = 0`);
* `proj j x` (`j ≠ 0`): the point of the line `e_0 e_j` in `⟨e_i : i ≠ 0, j⟩ + x`, i.e. the projection
  of `x` from that coordinate subspace (`[x_0 e_0 + x_j e_j]`);
* `center j = (e_j e_1) ∩ (u_j u_1)` and `ratio j x`: `proj j x` carried to the base line `e_0 e_1` by
  the perspectivity with centre `center j` (`ratio 1 x = proj 1 x`); in coordinates this is
  `P(x_j / x_0)`;
* `coordWith yf x i`: for `x ∉ H0`, `u_1 = P(1)` at `i = 0` and `ratio i x` elsewhere; for `x ∈ H0`,
  `e_0 = P(0)` at `i = 0` and `ratio i (yf x)` elsewhere, where `yf x` is a third point of the line
  `e_0 x` (supplied by the algorithm).

`IsLineIso.coordWith`: the construction commutes with isomorphisms. The model computations are in
`CoordModel.lean`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups Projectivization

section Generic

variable {Ω Ω' : Type*}

open Classical in
/-- The unique point with property `P`, or `dflt`. -/
noncomputable def uchoose (P : Ω → Prop) (dflt : Ω) : Ω :=
  if h : ∃! z, P z then h.exists.choose else dflt

theorem uchoose_eq {P : Ω → Prop} {dflt z : Ω} (hz : P z) (huniq : ∀ w, P w → w = z) :
    uchoose P dflt = z := by
  have h : ∃! z, P z := ⟨z, hz, huniq⟩
  rw [uchoose, dif_pos h]
  exact huniq _ h.exists.choose_spec

theorem uchoose_map (ψ : Ω ≃ Ω') (P : Ω → Prop) (P' : Ω' → Prop) (h : ∀ z, P z ↔ P' (ψ z))
    (dflt : Ω) : ψ (uchoose P dflt) = uchoose P' (ψ dflt) := by
  classical
  by_cases hu : ∃! z, P z
  · obtain ⟨z, hz, huniq⟩ := hu
    rw [uchoose_eq hz huniq]
    symm
    refine uchoose_eq ((h z).1 hz) fun w hw => ?_
    rw [← huniq (ψ.symm w) ((h _).2 (by simpa using hw)), Equiv.apply_symm_apply]
  · have hu' : ¬ ∃! z, P' z := by
      rintro ⟨z, hz, huniq⟩
      exact hu ⟨ψ.symm z, (h _).2 (by simpa using hz), fun w hw => by
        rw [← huniq (ψ w) ((h w).1 hw), Equiv.symm_apply_apply]⟩
    rw [uchoose, dif_neg hu, uchoose, dif_neg hu']

variable (L : Ω → Ω → Ω → Prop) {k : ℕ} (e u : Fin (k + 3) → Ω)

/-- The coordinate hyperplane `⟨e_i : i ≠ 0⟩`. -/
def H0 : Set Ω := spanL L (e '' {i | i ≠ i0 k})

/-- The projection of `x` from `⟨e_i : i ≠ 0, j⟩` onto the line `e_0 e_j`. -/
noncomputable def projC (j : Fin (k + 3)) (x : Ω) : Ω :=
  uchoose (fun p => OnJ L (e (i0 k)) (e j) p ∧ p ∈ spanL L (e '' {i | i ≠ i0 k ∧ i ≠ j} ∪ {x}))
    (e (i0 k))

/-- The centre `(e_j e_1) ∩ (u_j u_1)` of the perspectivity `e_0 e_j → e_0 e_1`. -/
noncomputable def center (j : Fin (k + 3)) : Ω :=
  meet L (e j) (e (i1 k)) (u j) (u (i1 k)) (e (i0 k))

open Classical in
/-- `ratio j x`: the coordinate `x_j / x_0` as a point of the base line. -/
noncomputable def ratio (j : Fin (k + 3)) (x : Ω) : Ω :=
  if j = i1 k then projC L e j x
  else meet L (projC L e j x) (center L e u j) (e (i0 k)) (e (i1 k)) (e (i0 k))

open Classical in
/-- The homogeneous coordinates of `x`, as points of the base line. -/
noncomputable def coordWith (yf : Ω → Ω) (x : Ω) (i : Fin (k + 3)) : Ω :=
  if x ∈ H0 L e then (if i = i0 k then e (i0 k) else ratio L e u i (yf x))
  else (if i = i0 k then u (i1 k) else ratio L e u i x)

variable {L} {L' : Ω' → Ω' → Ω' → Prop} {ψ : Ω ≃ Ω'}

theorem image_comp_image (ψ : Ω ≃ Ω') (e : Fin (k + 3) → Ω) (I : Set (Fin (k + 3))) :
    ψ '' (e '' I) = (ψ ∘ e) '' I := by
  rw [Set.image_image]
  rfl

theorem IsLineIso.mem_H0 (h : IsLineIso L L' ψ) (x : Ω) :
    x ∈ H0 L e ↔ ψ x ∈ H0 L' (ψ ∘ e) := by
  unfold H0
  rw [h.mem_span, image_comp_image]

theorem IsLineIso.projC (h : IsLineIso L L' ψ) (j : Fin (k + 3)) (x : Ω) :
    ψ (projC L e j x) = projC L' (ψ ∘ e) j (ψ x) := by
  unfold GaloisGroups.E2E.Geometry.projC
  refine uchoose_map ψ _ _ (fun z => ?_) _
  rw [h.onJ, h.mem_span, Set.image_union, image_comp_image, Set.image_singleton]
  rfl

theorem IsLineIso.center (h : IsLineIso L L' ψ) (j : Fin (k + 3)) :
    ψ (center L e u j) = center L' (ψ ∘ e) (ψ ∘ u) j := by
  unfold GaloisGroups.E2E.Geometry.center
  rw [h.meet]
  rfl

theorem IsLineIso.ratio (h : IsLineIso L L' ψ) (j : Fin (k + 3)) (x : Ω) :
    ψ (ratio L e u j x) = ratio L' (ψ ∘ e) (ψ ∘ u) j (ψ x) := by
  unfold GaloisGroups.E2E.Geometry.ratio
  split_ifs
  · exact h.projC e j x
  · rw [h.meet, h.projC, h.center]
    rfl

theorem IsLineIso.coordWith (h : IsLineIso L L' ψ) (yf : Ω → Ω) (x : Ω) (i : Fin (k + 3)) :
    ψ (coordWith L e u yf x i) =
      coordWith L' (ψ ∘ e) (ψ ∘ u) (ψ ∘ yf ∘ ψ.symm) (ψ x) i := by
  unfold GaloisGroups.E2E.Geometry.coordWith
  by_cases hx : x ∈ H0 L e
  · have hx' := (h.mem_H0 e x).1 hx
    rw [if_pos hx, if_pos hx']
    split_ifs
    · rfl
    · rw [h.ratio]
      simp
  · have hx' : ψ x ∉ H0 L' (ψ ∘ e) := fun h' => hx ((h.mem_H0 e x).2 h')
    rw [if_neg hx, if_neg hx']
    split_ifs
    · rfl
    · exact h.ratio e u i x

end Generic

end GaloisGroups.E2E.Geometry

import GaloisGroups.E2E.Geometry.CoordModel
import GaloisGroups.E2E.Geometry.CollinearFam

/-!
# Frames and their transitivity (Lemma 4.7, step 2; completeness by transport)

A frame of dimension `k + 3` is a family `e` of points none of which lies in the span of the others,
together with points `u j` on the lines `e 0 e j` other than `e 0`, `e j` (and `u 0 = e 0`)
(`IsFrame`). Frames are preserved by isomorphisms (`IsLineIso.isFrame`).

* `projPerm g`: the collineation of `ℙ(V)` induced by `g ∈ GL(V)`; it lies in `PGL(V)` and preserves
  lines (`isLineIso_projPerm`).
* `frame_transitive`: `PGL_d(K)` is transitive on frames of `ℙ(K^d)`: every frame is the image of the
  standard frame under some `projPerm g`. This replaces the Veblen–Young theorem in the completeness
  proof of Lemma 4.7: a line structure isomorphic to `PG(d-1, K)` is coordinatized correctly from any
  of its frames.
* `isFrame_std`, `exists_thirdPts`: the standard frame is a frame; admissible third points exist.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

section FrameDef

variable {Ω Ω' : Type*} (L : Ω → Ω → Ω → Prop) {k : ℕ}

/-- A frame of dimension `k + 3`. -/
structure IsFrame (e u : Fin (k + 3) → Ω) : Prop where
  indep : ∀ i, e i ∉ spanL L (e '' {j | j ≠ i})
  unit0 : u (i0 k) = e (i0 k)
  unit : ∀ j, j ≠ i0 k → OnJ L (e (i0 k)) (e j) (u j) ∧ u j ≠ e (i0 k) ∧ u j ≠ e j

variable {L} {L' : Ω' → Ω' → Ω' → Prop} {ψ : Ω ≃ Ω'}

theorem IsLineIso.isFrame (h : IsLineIso L L' ψ) {e u : Fin (k + 3) → Ω} (hf : IsFrame L e u) :
    IsFrame L' (ψ ∘ e) (ψ ∘ u) where
  indep i := by
    intro hi
    apply hf.indep i
    rw [h.mem_span, image_comp_image]
    exact hi
  unit0 := by simp [hf.unit0]
  unit j hj := by
    obtain ⟨h1, h2, h3⟩ := hf.unit j hj
    exact ⟨(h.onJ _ _ _).1 h1, ψ.injective.ne h2, ψ.injective.ne h3⟩

theorem IsLineIso.thirdPts (h : IsLineIso L L' ψ) {e : Fin (k + 3) → Ω} {yf : Ω → Ω}
    (hy : ThirdPts L e yf) : ThirdPts L' (ψ ∘ e) (ψ ∘ yf ∘ ψ.symm) := by
  intro x hx
  have hx' : ψ.symm x ∈ H0 L e := by rw [h.mem_H0 e]; simpa using hx
  obtain ⟨h1, h2, h3⟩ := hy _ hx'
  refine ⟨?_, ?_, ?_⟩
  · have := (h.onJ _ _ _).1 h1
    simpa using this
  · simpa using ψ.injective.ne h2
  · have := ψ.injective.ne h3
    simpa using this

/-- Admissible third points exist when every line has at least three points. -/
theorem exists_thirdPts {e u : Fin (k + 3) → Ω} (hf : IsFrame L e u)
    (h3 : ∀ a b, a ≠ b → ∃ c, OnJ L a b c ∧ c ≠ a ∧ c ≠ b) : ∃ yf, ThirdPts L e yf := by
  classical
  have hne : ∀ x ∈ H0 L e, e (i0 k) ≠ x := fun x hx h => hf.indep (i0 k) (h ▸ hx)
  refine ⟨fun x => if hx : x ∈ H0 L e then (h3 _ _ (hne x hx)).choose else x, fun x hx => ?_⟩
  simp only [dif_pos hx]
  exact (h3 _ _ (hne x hx)).choose_spec

end FrameDef

/-! ### Collineations from linear automorphisms -/

section ProjPerm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The collineation `[v] ↦ [g v]`. -/
noncomputable def projPerm (g : V ≃ₗ[K] V) : Perm (ℙ K V) where
  toFun := map (g : V →ₗ[K] V) g.injective
  invFun := map (g.symm : V →ₗ[K] V) g.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp [map_mk]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp [map_mk]

theorem projPerm_mk (g : V ≃ₗ[K] V) (v : V) (hv : v ≠ 0) :
    projPerm g (mk K v hv) = mk K (g v) (g.map_ne_zero_iff.2 hv) :=
  map_mk (g : V →ₗ[K] V) g.injective v hv

theorem projImage_mono {S T : Subgroup (Perm V)} (hS : ∀ g ∈ S, g 0 = 0) (hT : ∀ g ∈ T, g 0 = 0)
    (h : S ≤ T) : projImage K V S hS ≤ projImage K V T hT := by
  rintro π ⟨g, hg, hπ⟩
  exact ⟨g, h hg, hπ⟩

theorem PGL_le_PGammaL : PGL K V ≤ PGammaL K V :=
  projImage_mono _ _ (GLV_le_GammaL K V)

theorem PSL_le_PGL : PSL K V ≤ PGL K V :=
  projImage_mono _ _ (SLV_le_GLV K V)

theorem projPerm_mem_PGL (g : V ≃ₗ[K] V) : projPerm g ∈ PGL K V :=
  ⟨linearToPerm K V g, ⟨g, rfl⟩, fun v hv => ⟨(g.map_ne_zero_iff.2 hv : g v ≠ 0), projPerm_mk g v hv⟩⟩

theorem isLineIso_projPerm (g : V ≃ₗ[K] V) : IsLineIso OnLine OnLine (projPerm g) :=
  fun _ _ _ _ => (onLine_iff_of_mem_PGammaL (PGL_le_PGammaL (projPerm_mem_PGL g))).symm

end ProjPerm

/-! ### Transitivity on frames -/

section Transitive

variable {K : Type*} [Field K] {k : ℕ}

theorem isFrame_std : IsFrame OnLine (stdE K k) (stdU K k) where
  indep i := by
    intro hi
    rw [mem_span_proj] at hi
    have := iSup_le_ker (S := stdE K k '' {j | j ≠ i}) (LinearMap.proj i) (by
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨c, -, hc⟩ := stdE_rep (K := K) (k := k) j
      simp [hc, ev_apply_ne (Ne.symm hj)]) hi
    obtain ⟨c, hc0, hc⟩ := stdE_rep (K := K) (k := k) i
    simp [hc, ev_apply_self, hc0] at this
  unit0 := by
    unfold stdU stdE
    congr 1
    simp
  unit j hj := by
    have hu : stdU K k j = mk K (ev K k (i0 k) + ev K k j) (by
        intro h; have := congrFun h (i0 k); simp [ev_apply_self, ev_apply_ne hj, ev_apply_ne (Ne.symm hj)] at this) := by
      unfold stdU; congr 1; simp [hj]
    let φ : (Fin (k + 3) → K) →ₗ[K] K :=
      LinearMap.proj (R := K) (φ := fun _ : Fin (k + 3) => K) (i0 k) -
        LinearMap.proj (R := K) (φ := fun _ : Fin (k + 3) => K) j
    have hφ0 : φ (ev K k (i0 k)) = 1 := by simp [φ, ev_apply_self, ev_apply_ne hj]
    have hφj : φ (ev K k j) = -1 := by simp [φ, ev_apply_self, ev_apply_ne (Ne.symm hj)]
    refine ⟨onJ_proj_iff.2 ?_, ?_, ?_⟩
    · rw [hu, stdE, stdE, onLine_mk_iff]
      exact ⟨1, 1, by simp⟩
    · rw [hu, stdE]
      apply mk_ne_of_functional _ _ φ
      · rw [map_add, hφ0, hφj]; ring
      · rw [hφ0]; exact one_ne_zero
    · rw [hu, stdE]
      apply mk_ne_of_functional _ _ φ
      · rw [map_add, hφ0, hφj]; ring
      · rw [hφj]; exact neg_ne_zero.2 one_ne_zero

/-- **`PGL_d(K)` is transitive on frames.** -/
theorem frame_transitive {e u : Fin (k + 3) → ℙ K (Fin (k + 3) → K)} (hf : IsFrame OnLine e u) :
    ∃ g : (Fin (k + 3) → K) ≃ₗ[K] (Fin (k + 3) → K),
      ∀ i, projPerm g (stdE K k i) = e i ∧ projPerm g (stdU K k i) = u i := by
  classical
  set v : Fin (k + 3) → Fin (k + 3) → K := fun i => (e i).rep
  have hli : LinearIndependent K v := by
    rw [linearIndependent_iff_notMem_span]
    intro i hi
    apply hf.indep i
    rw [mem_span_proj]
    refine (Submodule.span_le.2 ?_) hi
    rintro _ ⟨j, hj, rfl⟩
    refine mem_iSup_of_mem' (s := e j)
      (Set.mem_image_of_mem e (show j ∈ {j | j ≠ i} from fun h => hj.2 h)) ?_
    rw [submodule_eq (e j)]
    exact Submodule.mem_span_singleton_self _
  let b0 := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  -- the coefficients of `u j = [α v_0 + β v_j]`
  have hab : ∀ j, j ≠ i0 k → ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧ α • v (i0 k) + β • v j = (u j).rep := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hf.unit j hj
    obtain ⟨s, t, hst⟩ := onLine_iff.1 (onJ_proj_iff.1 h1)
    refine ⟨s, t, ?_, ?_, hst⟩
    · rintro rfl
      apply h3
      rw [zero_smul, zero_add] at hst
      have ht : t ≠ 0 := by rintro rfl; rw [zero_smul] at hst; exact (u j).rep_ne_zero hst.symm
      rw [← mk_rep (u j), ← mk_rep (e j)]
      exact mk_eq_mk_of_smul _ _ t hst.symm
    · rintro rfl
      apply h2
      rw [zero_smul, add_zero] at hst
      rw [← mk_rep (u j), ← mk_rep (e (i0 k))]
      exact mk_eq_mk_of_smul _ _ s hst.symm
  let c : Fin (k + 3) → K := fun i =>
    if hi : i = i0 k then 1 else (hab i hi).choose_spec.choose / (hab i hi).choose
  have hc : ∀ i, c i ≠ 0 := by
    intro i
    by_cases hi : i = i0 k
    · simp [c, hi]
    · simp only [c, dif_neg hi]
      exact div_ne_zero (hab i hi).choose_spec.choose_spec.2.1 (hab i hi).choose_spec.choose_spec.1
  let b := b0.unitsSMul fun i => Units.mk0 (c i) (hc i)
  let g := (Pi.basisFun K (Fin (k + 3))).equiv b (Equiv.refl _)
  have hg : ∀ i, g (ev K k i) = c i • v i := by
    intro i
    have := (Pi.basisFun K (Fin (k + 3))).equiv_apply i b (Equiv.refl _)
    rw [Pi.basisFun_apply] at this
    rw [ev, this]
    simp [b, b0, Module.Basis.unitsSMul_apply]
  have hE : ∀ i, projPerm g (stdE K k i) = e i := by
    intro i
    rw [stdE, projPerm_mk]
    conv_rhs => rw [← mk_rep (e i)]
    exact mk_eq_mk_of_smul _ _ (c i) (hg i)
  refine ⟨g, fun i => ⟨hE i, ?_⟩⟩
  by_cases hi : i = i0 k
  · subst hi
    rw [hf.unit0, ← hE]
    congr 1
    unfold stdU stdE
    congr 1
    simp
  · obtain ⟨hα, hβ, hαβ⟩ := (hab i hi).choose_spec.choose_spec
    set α := (hab i hi).choose
    set β := (hab i hi).choose_spec.choose
    have hu : stdU K k i = mk K (ev K k (i0 k) + ev K k i) (by
        intro h; have := congrFun h (i0 k); simp [ev_apply_self, ev_apply_ne hi, ev_apply_ne (Ne.symm hi)] at this) := by
      unfold stdU; congr 1; simp [hi]
    rw [hu, projPerm_mk]
    conv_rhs => rw [← mk_rep (u i)]
    refine mk_eq_mk_of_smul _ _ α⁻¹ ?_
    rw [map_add, hg, hg, ← hαβ]
    have hc0 : c (i0 k) = 1 := by simp [c]
    have hci : c i = β / α := by simp [c, hi, α, β]
    rw [hc0, hci, one_smul, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]
    congr 1
    rw [div_eq_inv_mul]

end Transitive

end GaloisGroups.E2E.Geometry

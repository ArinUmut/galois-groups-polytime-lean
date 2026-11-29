import Mathlib
import GaloisGroups.ProjectiveGeometry
import GaloisGroups.E2E.Interface.ClassicalDefs
import GaloisGroups.E2E.Interface.Literature
import GaloisGroups.E2E.Classical.Orders

/-!
# Transitivity of the classical groups (WP-5; Lemma 4.6, inventory D.12)

* `exists_GL_map_family`: `GL(V)` maps any linearly independent family to any other one of the
  same index type.
* `exists_SL_map_family`: `SL(V)` does so up to a scalar on one chosen vector, and exactly when the
  family does not span `V` (`exists_SL_map_family_of_ne_top`). The determinant is corrected by a
  dilatransvection that fixes the other vectors.
* `SL_transitive_independent_pairs`: `SL_a(q)`, `a ≥ 3`, is transitive on pairs of linearly
  independent vectors (family (L) of Lemma 4.6).
* `PSL_transitive_noncollinear_triples`: `PSL_d(q)`, `d ≥ 3`, is transitive on triples of
  non-collinear points (family (P)).
* `Sp_orbits_pairs`: under `WittSymplectic` [Art57], two pairs of linearly independent vectors with
  the same value of the alternating form lie in one `Sp(V, B)`-orbit (family (Y)).
-/

noncomputable section

namespace GaloisGroups.E2E

open Equiv

open scoped LinearAlgebra.Projectivization

section Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `GL(V)` is transitive on linearly independent families with a given index type. -/
theorem exists_GL_map_family {ι : Type*} {u u' : ι → V} (hu : LinearIndependent K u)
    (hu' : LinearIndependent K u') : ∃ g : V ≃ₗ[K] V, ∀ i, g (u i) = u' i := by
  classical
  let f := hu.linearCombinationEquiv.symm ≪≫ₗ hu'.linearCombinationEquiv
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, fun i => ?_⟩
  have e1 : (⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span K (Set.range u)) =
      hu.linearCombinationEquiv (Finsupp.single i 1) := Subtype.ext (by simp)
  have h1 := hg ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
  have h2 : (f ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ : V) = u' i := by
    rw [e1]
    simp [f]
  exact h1.symm.trans h2

/-- The determinant of a dilatransvection `x ↦ x + f(x) v`. -/
theorem det_dilatransvection {f : Module.Dual K V} {v : V} (h : IsUnit (1 + f v)) :
    ((LinearEquiv.det (LinearEquiv.dilatransvection h) : Kˣ) : K) = 1 + f v := by
  rw [LinearEquiv.coe_det, LinearEquiv.dilatransvection.coe_toLinearMap,
    LinearMap.transvection.det]

/-- A dilatransvection of prescribed determinant `a` fixing a subspace `W` and scaling a vector
`w ∉ W` by `a`. -/
theorem exists_dilatransvection {W : Submodule K V} {w : V} (hw : w ∉ W) (a : Kˣ) :
    ∃ h : V ≃ₗ[K] V, LinearEquiv.det h = a ∧ (∀ x ∈ W, h x = x) ∧ h w = (a : K) • w := by
  obtain ⟨f, hfw, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  have hf0 : ∀ x ∈ W, f x = 0 := fun x hx => by
    have : f x ∈ W.map f := Submodule.mem_map_of_mem hx
    rwa [hf, Submodule.mem_bot] at this
  set v : V := (((a : K) - 1) / f w) • w with hv
  have hfv : 1 + f v = a := by
    rw [hv, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw]
    ring
  have hu : IsUnit (1 + f v) := by rw [hfv]; exact a.isUnit
  refine ⟨LinearEquiv.dilatransvection hu, ?_, fun x hx => ?_, ?_⟩
  · exact Units.ext (by rw [det_dilatransvection, hfv])
  · rw [LinearEquiv.dilatransvection.apply, hf0 x hx, zero_smul, add_zero]
  · rw [LinearEquiv.dilatransvection.apply, hv, smul_smul, mul_div_cancel₀ _ hfw, sub_smul,
      one_smul]
    abel

/-- **`SL(V)` on independent families, up to one scalar.** For linearly independent `u`, `u'` and
an index `j₀`, some `g ∈ SL(V)` maps `u i` to `u' i` for `i ≠ j₀` and `u j₀` to a multiple of
`u' j₀`. -/
theorem exists_SL_map_family {ι : Type*} {u u' : ι → V} (hu : LinearIndependent K u)
    (hu' : LinearIndependent K u') (j₀ : ι) :
    ∃ g : V ≃ₗ[K] V, LinearEquiv.det g = 1 ∧ (∀ i, i ≠ j₀ → g (u i) = u' i) ∧
      ∃ c : Kˣ, g (u j₀) = (c : K) • u' j₀ := by
  obtain ⟨g, hg⟩ := exists_GL_map_family hu hu'
  have hnot : u j₀ ∉ Submodule.span K (u '' {i | i ≠ j₀}) :=
    hu.notMem_span_image (by simp)
  obtain ⟨h, hdet, hfix, hj⟩ := exists_dilatransvection hnot (LinearEquiv.det g)⁻¹
  refine ⟨h.trans g, ?_, fun i hi => ?_, (LinearEquiv.det g)⁻¹, ?_⟩
  · change LinearEquiv.det (g * h) = 1
    rw [map_mul, hdet, mul_inv_cancel]
  · change g (h (u i)) = u' i
    rw [hfix _ (Submodule.subset_span ⟨i, hi, rfl⟩), hg]
  · change g (h (u j₀)) = _
    rw [hj, map_smul, hg]

/-- **`SL(V)` on independent families that do not span `V`**: transitive. -/
theorem exists_SL_map_family_of_ne_top {ι : Type*} {u u' : ι → V} (hu : LinearIndependent K u)
    (hu' : LinearIndependent K u') (htop : Submodule.span K (Set.range u) ≠ ⊤) :
    ∃ g : V ≃ₗ[K] V, LinearEquiv.det g = 1 ∧ ∀ i, g (u i) = u' i := by
  obtain ⟨g, hg⟩ := exists_GL_map_family hu hu'
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span K (Set.range u) := by
    by_contra hall
    push Not at hall
    exact htop (Submodule.eq_top_iff'.2 hall)
  obtain ⟨h, hdet, hfix, -⟩ := exists_dilatransvection hw (LinearEquiv.det g)⁻¹
  refine ⟨h.trans g, ?_, fun i => ?_⟩
  · change LinearEquiv.det (g * h) = 1
    rw [map_mul, hdet, mul_inv_cancel]
  · change g (h (u i)) = u' i
    rw [hfix _ (Submodule.subset_span ⟨i, rfl⟩), hg]

theorem linearToPerm_mem_SLV {g : V ≃ₗ[K] V} (hg : LinearEquiv.det g = 1) :
    linearToPerm K V g ∈ SLV K V :=
  ⟨g, by rw [SetLike.mem_coe, MonoidHom.mem_ker]; exact hg, rfl⟩

end Linear

/-! ### Family (L): `SL_a(q)` on independent pairs -/

/-- **`SL_a(K)`, `a ≥ 3`, is transitive on pairs of linearly independent vectors** (Lemma 4.6,
family (L)). -/
theorem SL_transitive_independent_pairs {K : Type*} [Field K] (a : ℕ) (ha : 3 ≤ a)
    (u v u' v' : Fin a → K) (huv : LinearIndependent K ![u, v])
    (huv' : LinearIndependent K ![u', v']) :
    ∃ g ∈ SLV K (Fin a → K), g u = u' ∧ g v = v' := by
  have htop : Submodule.span K (Set.range ![u, v]) ≠ ⊤ := by
    intro h
    have h1 := finrank_span_eq_card huv
    rw [h, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
    omega
  obtain ⟨g, hdet, hg⟩ := exists_SL_map_family_of_ne_top huv huv' htop
  exact ⟨_, linearToPerm_mem_SLV hdet, hg 0, hg 1⟩

/-! ### Family (P): `PSL_d(q)` on non-collinear triples -/

section Projective

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Representatives of a non-collinear triple of points are linearly independent. -/
theorem linearIndependent_of_not_onLine {x y z : ℙ K V} (hxy : x ≠ y) (hz : ¬ OnLine x y z) :
    LinearIndependent K ![z.rep, x.rep, y.rep] := by
  show LinearIndependent K (Fin.cons z.rep ![x.rep, y.rep])
  rw [linearIndependent_finCons]
  refine ⟨?_, ?_⟩
  · exact (Projectivization.linearIndependent_pair_iff_ne (K := K) (D := x) (D' := y)).2 hxy
  · intro hmem
    apply hz
    rw [onLine_iff]
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hmem
    exact hmem

theorem projHom_linear_apply [Nontrivial V] (g : V ≃ₗ[K] V) (x : ℙ K V) (w : V) (hw : w ≠ 0)
    (c : Kˣ) (h : g x.rep = (c : K) • w) :
    projHom K V ⟨linearToPerm K V g, GLV_le_GammaL K V ⟨g, rfl⟩⟩ x =
      Projectivization.mk K w hw := by
  have hx := Projectivization.mk_rep x
  calc projHom K V ⟨linearToPerm K V g, GLV_le_GammaL K V ⟨g, rfl⟩⟩ x
      = projHom K V ⟨linearToPerm K V g, GLV_le_GammaL K V ⟨g, rfl⟩⟩
          (Projectivization.mk K x.rep x.rep_ne_zero) :=
        (congrArg (fun p => projHom K V ⟨linearToPerm K V g, GLV_le_GammaL K V ⟨g, rfl⟩⟩ p) hx).symm
    _ = Projectivization.mk K (g x.rep) (GammaL_apply_ne_zero
          ⟨linearToPerm K V g, GLV_le_GammaL K V ⟨g, rfl⟩⟩ x.rep_ne_zero) := rfl
    _ = Projectivization.mk K w hw := (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, h.symm⟩

/-- **`PSL(V)`, `dim V ≥ 3`, is transitive on triples of non-collinear points** (Lemma 4.6,
family (P)); `dim V ≥ 3` is implicit in the existence of such a triple. -/
theorem PSL_transitive_noncollinear_triples {x y z x' y' z' : ℙ K V} (hxy : x ≠ y)
    (hz : ¬ OnLine x y z) (hxy' : x' ≠ y') (hz' : ¬ OnLine x' y' z') :
    ∃ g ∈ PSL K V, g x = x' ∧ g y = y' ∧ g z = z' := by
  have : Nontrivial V := ⟨⟨x.rep, 0, x.rep_ne_zero⟩⟩
  obtain ⟨g, hdet, hg, c, hc⟩ := exists_SL_map_family (linearIndependent_of_not_onLine hxy hz)
    (linearIndependent_of_not_onLine hxy' hz') 2
  have hz0 : g z.rep = z'.rep := by simpa using hg 0 (by decide)
  have hx1 : g x.rep = x'.rep := by simpa using hg 1 (by decide)
  have hy2 : g y.rep = (c : K) • y'.rep := by simpa using hc
  refine ⟨projHom K V ⟨linearToPerm K V g, GLV_le_GammaL K V ⟨g, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [PSL_eq_map]
    exact ⟨_, linearToPerm_mem_SLV hdet, rfl⟩
  · rw [projHom_linear_apply g x x'.rep x'.rep_ne_zero 1 (by rw [hx1, Units.val_one, one_smul]),
      Projectivization.mk_rep]
  · rw [projHom_linear_apply g y y'.rep y'.rep_ne_zero c hy2, Projectivization.mk_rep]
  · rw [projHom_linear_apply g z z'.rep z'.rep_ne_zero 1 (by rw [hz0, Units.val_one, one_smul]),
      Projectivization.mk_rep]

end Projective

/-! ### Family (Y): `Sp(V, B)` on independent pairs, from Witt's theorem -/

section Symplectic

variable {K : Type} [Field K] [Fintype K] {a : ℕ}

/-- The value of an alternating form on two combinations of `u` and `v`. -/
theorem alt_pair {V : Type*} [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
    (hB : B.IsAlt) (u v : V) (s t s' t' : K) :
    B (s • u + t • v) (s' • u + t' • v) = (s * t' - t * s') * B u v := by
  have huu := hB u
  have hvv := hB v
  have hvu : B v u = - B u v := neg_eq_iff_eq_neg.1 (LinearMap.BilinForm.IsAlt.neg_eq hB v u)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, huu, hvv,
    hvu]
  ring

/-- **Orbits of `Sp(V, B)` on independent pairs** (Lemma 4.6, family (Y)), under Witt's theorem
`WittSymplectic` [Art57, Chapter III]: independent pairs `(u, v)`, `(u', v')` with
`B(u, v) = B(u', v')` are in one orbit. -/
theorem Sp_orbits_pairs (hW : WittSymplectic) (B : LinearMap.BilinForm K (Fin a → K))
    (hBa : B.IsAlt) (hBn : B.Nondegenerate) (u v u' v' : Fin a → K)
    (huv : LinearIndependent K ![u, v]) (huv' : LinearIndependent K ![u', v'])
    (hB : B u v = B u' v') :
    ∃ g ∈ Sp K (Fin a → K) B, g u = u' ∧ g v = v' := by
  classical
  let f := huv.linearCombinationEquiv.symm ≪≫ₗ huv'.linearCombinationEquiv
  have hval : ∀ x : Submodule.span K (Set.range ![u, v]),
      (x : Fin a → K) = huv.repr x 0 • u + huv.repr x 1 • v ∧
        (f x : Fin a → K) = huv.repr x 0 • u' + huv.repr x 1 • v' := fun x => by
    constructor
    · conv_lhs => rw [← huv.linearCombination_repr x]
      simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
    · change ((huv'.linearCombinationEquiv (huv.repr x) : _) : Fin a → K) = _
      rw [LinearIndependent.linearCombinationEquiv_apply_coe]
      simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  obtain ⟨g, hg, hfg⟩ := hW K a B hBa hBn _ _ f fun x x' => by
    rw [(hval x).2, (hval x').2, (hval x).1, (hval x').1, alt_pair hBa, alt_pair hBa, hB]
  have e : ∀ i, f ⟨![u, v] i, Submodule.subset_span ⟨i, rfl⟩⟩ = ![u', v'] i := fun i => by
    have e1 : (⟨![u, v] i, Submodule.subset_span ⟨i, rfl⟩⟩ :
        Submodule.span K (Set.range ![u, v])) =
        huv.linearCombinationEquiv (Finsupp.single i 1) := Subtype.ext (by simp)
    rw [e1]
    simp [f]
  refine ⟨linearToPerm K _ g, ⟨g, hg, rfl⟩, ?_, ?_⟩
  · have := hfg ⟨![u, v] 0, Submodule.subset_span ⟨0, rfl⟩⟩
    rw [e 0] at this
    exact this
  · have := hfg ⟨![u, v] 1, Submodule.subset_span ⟨1, rfl⟩⟩
    rw [e 1] at this
    exact this

end Symplectic

end GaloisGroups.E2E

end

import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterTower

/-!
# Support lemmas for the Family `G3` recognition completeness proof

The lemmas collected here are the self-contained incidence, conjugation and
projectivization steps of `PhaseD_AS.G3Flag.Recog`.  They are stated over the
generic `FlagKData`, `GammaL` and subset-family data, so the completeness proof
keeps only the one-line instantiations.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open scoped LinearAlgebra.Projectivization Matrix

variable {n : ℕ}

/-- The `PG` half of `B_all` is `B_PG`. -/
theorem FlagKData.B_all_inl (D : FlagKData n) (P : Fin D.M) :
    D.B_all (inl2M D.M P) = D.B_PG P := by
  show (if h : P.1 < D.M then D.B_PG ⟨P.1, h⟩ else D.B_PGstar ⟨P.1 - D.M, by omega⟩) = D.B_PG P
  rw [dite_eq_left P.2]

/-- The `PG^*` half of `B_all` is `B_PGstar`. -/
theorem FlagKData.B_all_inr (D : FlagKData n) (Q : Fin D.M) :
    D.B_all (inr2M D.M Q) = D.B_PGstar Q := by
  show (if h : D.M + Q.1 < D.M then D.B_PG ⟨D.M + Q.1, h⟩
    else D.B_PGstar ⟨D.M + Q.1 - D.M, by omega⟩) = D.B_PGstar Q
  rw [dite_eq_right (show ¬ D.M + Q.1 < D.M by omega)]
  exact congrArg D.B_PGstar (Fin.ext (by simp))

/-- Conjugation of a permutation commutes with inversion. -/
theorem permCongr_symm_inv {α β : Type*} (e : α ≃ β) (p : Perm β) :
    (e.symm.permCongr p)⁻¹ = e.symm.permCongr p⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  rw [← Equiv.permCongr_mul, inv_mul_cancel]
  exact Equiv.permCongr_refl _

/-- An inverse permutation cancels the original application. -/
theorem inv_apply_self {α : Type*} (e : Perm α) (x : α) : e⁻¹ (e x) = x :=
  Equiv.symm_apply_apply e x

/-- Projectivization of a semilinear image matches the submodule image. -/
theorem mapSubmodule_projHom_submodule {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (g : GammaL K (Fin d → K)) (P : ℙ K (Fin d → K)) :
    mapSubmodule g P.submodule = (projHom K (Fin d → K) g P).submodule := by
  rw [← Projectivization.mk_rep P]
  change mapSubmodule g (Projectivization.mk K P.rep P.rep_ne_zero).submodule
      = (projPerm g (Projectivization.mk K P.rep P.rep_ne_zero)).submodule
  rw [projPerm_mk g P.rep P.rep_ne_zero (GammaL_apply_ne_zero g P.rep_ne_zero),
    Projectivization.submodule_mk, Projectivization.submodule_mk]
  ext v; simp only [mem_mapSubmodule, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨gammaSigma K _ g c, (gammaSigma_spec g c _).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨(gammaSigma K _ g).symm c • P.rep, ⟨_, rfl⟩, ?_⟩
    rw [gammaSigma_spec g, RingEquiv.apply_symm_apply]

/-- `dualGammaL` is a group homomorphism. -/
theorem dualGammaL_mul {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (g₁ g₂ : GammaL K (Fin d → K)) :
    dualGammaL (g₁ * g₂) = dualGammaL g₁ * dualGammaL g₂ :=
  dualGammaL_mul' g₁ g₂

/-- `dualGammaL` is an involution. -/
theorem dualGammaL_invol {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (g : GammaL K (Fin d → K)) :
    dualGammaL (dualGammaL g) = g :=
  dualGammaL_invol' g

/-- `dualGammaL` commutes with inversion. -/
theorem dualGammaL_inv {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (g : GammaL K (Fin d → K)) :
    dualGammaL g⁻¹ = (dualGammaL g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← dualGammaL_mul', inv_mul_cancel, dualGammaL_one]

/-- `dualGammaL` preserves projective orthogonality `dotInc`. -/
theorem dotInc_projHom_dual {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (g : GammaL K (Fin d → K)) (X Y : ℙ K (Fin d → K)) :
    dotInc (projHom K (Fin d → K) g X) (projHom K (Fin d → K) (dualGammaL g) Y) ↔
      dotInc X Y := by
  rw [← Projectivization.mk_rep X, ← Projectivization.mk_rep Y]
  change dotInc (projPerm g (Projectivization.mk K X.rep X.rep_ne_zero))
      (projPerm (dualGammaL g) (Projectivization.mk K Y.rep Y.rep_ne_zero)) ↔ _
  rw [projPerm_mk g _ X.rep_ne_zero (GammaL_apply_ne_zero g X.rep_ne_zero),
    projPerm_mk (dualGammaL g) _ Y.rep_ne_zero
      (GammaL_apply_ne_zero (dualGammaL g) Y.rep_ne_zero),
    dotInc_mk_iff, dotInc_mk_iff, dotBilin_dualGammaL]
  exact map_eq_zero_iff (gammaSigma K _ g) (RingEquiv.injective _)

/-- Projective incidence `dotInc` is symmetric. -/
theorem dotInc_symm {K : Type*} [Field K] {d : ℕ} (P Q : ℙ K (Fin d → K)) :
    dotInc P Q ↔ dotInc Q P := by
  simp only [dotInc, dotBilin_symm]

/-- The identity acts trivially on an invariant subset family. -/
theorem permOnSubsetFamily_one {n M : ℕ} {G : Subgroup (Perm (Fin n))}
    {B : Fin M → List (Fin n)} (hB : IsSubsetFamily G B) :
    permOnSubsetFamily B (1 : Perm (Fin n)) = 1 := by
  ext k
  refine congrArg Fin.val (hB.1 ?_)
  have h12 := permOnSubsetFamily_apply hB (G.one_mem) k
  have h1 : (B k).toFinset.map (1 : Perm (Fin n)).toEmbedding = (B k).toFinset := by
    ext z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨u, hu, he⟩ => by simp only [Perm.coe_one, id_eq] at he; exact he ▸ hu,
      fun hz => ⟨z, hz, rfl⟩⟩
  exact h12.symm.trans h1

end GaloisGroups.E2E.Primitive

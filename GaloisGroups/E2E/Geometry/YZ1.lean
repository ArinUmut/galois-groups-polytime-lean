import GaloisGroups.E2E.Geometry.CollinearFam
import GaloisGroups.E2E.Geometry.RecognizeY

/-!
# Family (Y): orthogonal triples form one `G`-orbit (model, step 1)

`exists_orth_move`: if `V ⋊ Sp(B) ≤ ι G ι⁻¹` and `(x, y, z)`, `(x', y', z')` are non-collinear with the
same value `B(y - x, z - x)`, some `g ∈ G` maps `x, y, z` to `x', y', z'`.
`exists_orth_pair`: for `m ≥ 4` there are independent `u, w` with `B(u, w) = 0`.
`P_*`: the relation `B(b - a, c - a) = 0` does not depend on the order of `a, b, c`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {Ω : Type} {K : Type} [Field K] {m : ℕ}

/-- The orthogonality of a triple: `B(b - a, c - a) = 0`. -/
def PO (B : LinearMap.BilinForm K (Fin m → K)) (a b c : Fin m → K) : Prop := B (b - a) (c - a) = 0

section PO

variable {B : LinearMap.BilinForm K (Fin m → K)} (hB : B.IsAlt) {a b c : Fin m → K}

include hB in
theorem PO_swap23 : PO B a b c ↔ PO B a c b := by
  unfold PO
  rw [← LinearMap.BilinForm.IsAlt.neg_eq hB (b - a) (c - a), neg_eq_zero]

include hB in
theorem PO_swap12 : PO B a b c ↔ PO B b a c := by
  unfold PO
  have h : B (a - b) (c - b) = - B (b - a) (c - a) := by
    have haa := hB a
    have hbb := hB b
    have hab : B a b = - B b a := (LinearMap.BilinForm.IsAlt.neg_eq hB b a).symm
    simp only [map_sub, LinearMap.sub_apply]
    linear_combination haa + hbb - hab
  rw [h, neg_eq_zero]

end PO

section Move

variable {B : LinearMap.BilinForm K (Fin m → K)}

theorem exists_orth_move (hSp : SpTransPairs) [Finite K] {G : Subgroup (Perm Ω)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate) (ι : Ω ≃ (Fin m → K)) (hS : ASp K B ≤ tr ι G)
    {x y z x' y' z' : Ω} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (h1 : ¬ AffOnLine (K := K) (ι x) (ι y) (ι z)) (h2 : ¬ AffOnLine (K := K) (ι x') (ι y') (ι z'))
    (hB : B (ι y - ι x) (ι z - ι x) = B (ι y' - ι x') (ι z' - ι x')) :
    ∃ g ∈ G, g x = x' ∧ g y = y' ∧ g z = z' := by
  have hind := (not_affOnLine_iff (ι.injective.ne hxy)).1 h1
  have hind' := (not_affOnLine_iff (ι.injective.ne hxy')).1 h2
  obtain ⟨s, hs, e1, e2⟩ := hSp K m B hBa hBn _ _ _ _ hind hind' hB
  have hadd := Sp_add K B hs
  set π := Equiv.addRight (ι x' - s (ι x)) * s with hπdef
  have hπ : π ∈ tr ι G := hS ((ASp K B).mul_mem
    (addRight_mem_affineImage _ _ _) (mem_affineImage_of_mem _ _ hs))
  obtain ⟨g, hg, hgπ⟩ := exists_of_mem_tr hπ
  have hπv : ∀ v, π v = s v + (ι x' - s (ι x)) := fun v => by simp [hπdef]
  refine ⟨g, hg, ι.injective ?_, ι.injective ?_, ι.injective ?_⟩
  · rw [← hgπ, hπv]; abel
  · rw [← hgπ, hπv]
    have : ι y = ι x + (ι y - ι x) := by abel
    rw [this, hadd, e1]
    abel
  · rw [← hgπ, hπv]
    have : ι z = ι x + (ι z - ι x) := by abel
    rw [this, hadd, e2]
    abel

end Move

section Pair

variable [Fintype K] {B : LinearMap.BilinForm K (Fin m → K)}

/-- Independent orthogonal vectors exist when `m ≥ 4`. -/
theorem exists_orth_pair (hm : 4 ≤ m) (hBn : B.Nondegenerate) (hBa : B.IsAlt) :
    ∃ u w : Fin m → K, LinearIndependent K ![u, w] ∧ B u w = 0 := by
  classical
  set u : Fin m → K := Pi.single ⟨0, by omega⟩ 1 with hudef
  have hu : u ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [hudef] at this
  set U : Submodule K (Fin m → K) := K ∙ u with hU
  have hUr : Module.finrank K U = 1 := finrank_span_singleton hu
  have hW : Module.finrank K (B.orthogonal U) = m - 1 := by
    rw [LinearMap.BilinForm.finrank_orthogonal hBn, hUr]; simp
  have hnle : ¬ B.orthogonal U ≤ U := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨w, hw, hwU⟩ := Set.not_subset.1 hnle
  refine ⟨u, w, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right hu, rfl⟩
    · exfalso
      apply hwU
      have : w = (-(t⁻¹ * s)) • u := by
        have h2 : t • w = -(s • u) := eq_neg_of_add_eq_zero_right hst
        calc w = t⁻¹ • (t • w) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = t⁻¹ • (-(s • u)) := by rw [h2]
          _ = (-(t⁻¹ * s)) • u := by rw [smul_neg, smul_smul, neg_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  · exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hw) u (Submodule.mem_span_singleton_self u)

end Pair

end GaloisGroups.E2E.Geometry

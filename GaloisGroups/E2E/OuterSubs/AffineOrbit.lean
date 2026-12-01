import GaloisGroups.E2E.OuterSubs.HatN
import GaloisGroups.E2E.Geometry.CompAff8
import GaloisGroups.E2E.Geometry.WP5Bridge
import GaloisGroups.E2E.Geometry.CollinearFam

/-!
# Transitivity of `ASL` on non-collinear triples

In `AG(a, K)` with `a ≥ 3`, `ASL_a(K)` is transitive on *ordered* non-collinear triples: translate
one triple to `{0, u, w}`, use `SLTransIndepPairs` on the two independent direction vectors, and
translate back. This is the model-level fact behind the `(L)` test (one non-collinear orbit of
ordered triples).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- Elements of `GL(V)` are additive. -/
theorem GLV_add {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {g : Perm V} (hg : g ∈ GLV K V) (x y : V) : g (x + y) = g x + g y := by
  obtain ⟨L, rfl⟩ := hg
  exact L.map_add x y

/-- Elements of `SL(V)` are additive. -/
theorem SLV_add {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {g : Perm V} (hg : g ∈ SLV K V) (x y : V) : g (x + y) = g x + g y :=
  GLV_add (SLV_le_GLV K V hg) x y

/-- A translation belongs to `ASL`. -/
theorem addRight_mem_ASL {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (b : V) : Equiv.addRight b ∈ ASL K V := by
  refine ⟨1, (SLV K V).one_mem, b, fun x => ?_⟩
  rfl

/-- A linear map in `SL(V)` belongs to `ASL`. -/
theorem linear_mem_ASL {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {g : Perm V} (hg : g ∈ SLV K V) : g ∈ ASL K V :=
  ⟨g, hg, 0, fun x => by simp⟩

/-- **`ASL` is transitive on ordered non-collinear triples** in `AG(a, K)`, `a ≥ 3`. -/
theorem ASL_pointwise_noncollinear {K : Type} [Field K] [Fintype K] {a : ℕ} (ha : 3 ≤ a)
    (hSL : SLTransIndepPairs) {x y z x' y' z' : Fin a → K}
    (hxy : x ≠ y) (hxy' : x' ≠ y')
    (hncol : ¬ AffOnLine (K := K) x y z) (hncol' : ¬ AffOnLine (K := K) x' y' z') :
    ∃ g ∈ ASL K (Fin a → K), g x = x' ∧ g y = y' ∧ g z = z' := by
  classical
  have hind : LinearIndependent K ![y - x, z - x] := (not_affOnLine_iff hxy).1 hncol
  have hind' : LinearIndependent K ![y' - x', z' - x'] := (not_affOnLine_iff hxy').1 hncol'
  obtain ⟨g, hgSL, hgu, hgw⟩ := hSL K a ha (y - x) (z - x) (y' - x') (z' - x') hind hind'
  have hg0 : g 0 = 0 := by
    have h0 : g 0 = g 0 + g 0 := by
      simpa using SLV_add hgSL 0 0
    have hz0 : (0 : Fin a → K) = g 0 := by
      apply add_left_cancel (a := g 0)
      rw [add_zero]
      exact h0
    exact hz0.symm
  set τ₁ : Perm (Fin a → K) := Equiv.addRight (-x) with hτ₁
  set τ₂ : Perm (Fin a → K) := Equiv.addRight x' with hτ₂
  set α : Perm (Fin a → K) := τ₁.trans (g.trans τ₂) with hα
  have hαmem : α ∈ ASL K (Fin a → K) :=
    (ASL K (Fin a → K)).mul_mem
      ((ASL K (Fin a → K)).mul_mem (addRight_mem_ASL x') (linear_mem_ASL hgSL))
      (addRight_mem_ASL (-x))
  have hαx : α x = x' := by
    simp only [hα, Equiv.trans_apply, hτ₁, hτ₂, Equiv.coe_addRight]
    rw [add_neg_cancel, hg0, zero_add]
  have hαy : α y = y' := by
    simp only [hα, Equiv.trans_apply, hτ₁, hτ₂, Equiv.coe_addRight]
    have hgu' : g (y + -x) = y' - x' := by simpa [sub_eq_add_neg] using hgu
    rw [hgu']
    abel
  have hαz : α z = z' := by
    simp only [hα, Equiv.trans_apply, hτ₁, hτ₂, Equiv.coe_addRight]
    have hgw' : g (z + -x) = z' - x' := by simpa [sub_eq_add_neg] using hgw
    rw [hgw']
    abel
  exact ⟨α, hαmem, hαx, hαy, hαz⟩

/-- **The group `G` is transitive on ordered non-collinear triples** in family `(L)`. -/
theorem G_pointwise_noncollinear {n a : ℕ} [NeZero n] {G : Subgroup (Perm (Fin n))}
    {K : Type} [Field K] [Fintype K] (ha : 3 ≤ a) (hSL : SLTransIndepPairs)
    {ι : Fin n ≃ (Fin a → K)} (hS : ASL K (Fin a → K) ≤ tr ι G)
    {x y z x' y' z' : Fin n} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (hncol : ¬ lineRel G x y z) (hncol' : ¬ lineRel G x' y' z')
    (hι : ∀ u v w, u ≠ v → (lineRel G u v w ↔ AffOnLine (K := K) (ι u) (ι v) (ι w))) :
    ∃ g ∈ G, g x = x' ∧ g y = y' ∧ g z = z' := by
  classical
  obtain ⟨α, hα, hαx, hαy, hαz⟩ := ASL_pointwise_noncollinear ha hSL
    (ι.injective.ne hxy) (ι.injective.ne hxy')
    (fun h => hncol ((hι x y z hxy).2 h)) (fun h => hncol' ((hι x' y' z' hxy').2 h))
  refine ⟨ι.symm.permCongr α, ?_, ?_, ?_, ?_⟩
  · have hαtr : α ∈ tr ι G := hS hα
    exact (mem_tr (ι := ι) (G := G) (π := α)).1 hαtr
  · rw [Equiv.permCongr_def]
    simp [hαx]
  · rw [Equiv.permCongr_def]
    simp [hαy]
  · rw [Equiv.permCongr_def]
    simp [hαz]

end GaloisGroups.E2E.OuterSubs

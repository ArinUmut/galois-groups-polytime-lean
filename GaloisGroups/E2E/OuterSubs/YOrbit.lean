import GaloisGroups.E2E.OuterSubs.AffineOrbit
import GaloisGroups.E2E.Geometry.Families
import GaloisGroups.E2E.Geometry.FormLemmas

/-!
# The symplectic area is a `(Y)`-orbit invariant

For `g ∈ AΓSp(B)`, the area `B (g y - g x) (g z - g x)` is `c · σ(B (y - x) (z - x))` with
`c ≠ 0` and `σ` a field automorphism. Hence the zero/nonzero value of the area is preserved: the
triples `{0,u,w}` with `B u w ≠ 0` and `{0,u,w'}` with `B u w' = 0` cannot be in the same orbit.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **`AΓSp(B)` preserves the zero set of the area form.** -/
theorem AGammaSp_area_zero_iff {K : Type} [Field K] {m : ℕ}
    {B : LinearMap.BilinForm K (Fin m → K)} {g : Perm (Fin m → K)}
    (hg : g ∈ AGammaSp K B) (x y z : Fin m → K) :
    B (g y - g x) (g z - g x) = 0 ↔ B (y - x) (z - x) = 0 := by
  classical
  obtain ⟨L, hL, b, hb⟩ := hg
  obtain ⟨σ, c, hc, hadd, hsmul, hB⟩ := hL
  have hsub : ∀ u v : Fin m → K, g v - g u = L (v - u) := by
    intro u v
    rw [hb v, hb u]
    have h1 : L v = L (v - u) + L u := by
      rw [← hadd (v - u) u, sub_add_cancel]
    rw [h1]
    abel
  rw [hsub x y, hsub x z, hB, mul_eq_zero]
  constructor
  · rintro (hc0 | hσ0)
    · exact absurd hc0 hc
    · exact σ.injective (by simpa using hσ0)
  · intro h0
    exact Or.inr (by rw [h0, map_zero])

end GaloisGroups.E2E.OuterSubs

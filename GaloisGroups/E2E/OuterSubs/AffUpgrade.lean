import GaloisGroups.E2E.OuterSubs.OrbitSets
import GaloisGroups.E2E.Geometry.FormLemmas
import GaloisGroups.E2E.Geometry.OrthInv
import GaloisGroups.E2E.Geometry.WP5Bridge

/-!
# From the orbit partition of triples to `AΓSp`

For `ASp(V, B) ≤ G ≤ AΓSp(V, B)` with `B` a nondegenerate alternating form on `V = K^m`, a
permutation `π` of `V` that is affine semilinear and preserves the `G`-orbit partition of injective
`3`-tuples is an affine semilinear similitude.

The proof is the one of `prop_of_inv`: the set `Q(B) = {(x, y, z) : B (y - x) (z - x) = 0}` of
`3`-tuples is a union of `G`-orbits, so its image under `π` is again a union of `G`-orbits
(`ClosedUnder.image`) and in particular of `Sp(V, B)`-orbits. That image is `Q(B₂)` for
`B₂ (u, w) = σ (B (g⁻¹ u) (g⁻¹ w))`, where `π = g + b` and `g` is `σ`-semilinear. Hence `Sp(V, B)`
preserves the zero set of the nondegenerate alternating form `B₂`, so `B₂ = c B`
(`prop_of_inv`), i.e. `B (g u) (g w) = c⁻¹ σ (B u w)` and `g ∈ ΓSp(V, B)`.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

variable {K : Type} [Field K] [Fintype K] {m : ℕ}

/-- The `3`-tuples `(x, y, z)` with `B (y - x) (z - x) = 0`. -/
def orthTuples (B : LinearMap.BilinForm K (Fin m → K)) : Set (Fin 3 ↪ Fin m → K) :=
  {x | B (x 1 - x 0) (x 2 - x 0) = 0}

theorem closedUnder_orthTuples {B : LinearMap.BilinForm K (Fin m → K)}
    {G : Subgroup (Perm (Fin m → K))} (hA : G ≤ AGammaSp K B) :
    ClosedUnder G (orthTuples B) := by
  rintro x hx g hg
  obtain ⟨h, hh, b, hb⟩ := hA hg
  have hsub : ∀ y z, h y - h z = h (y - z) := fun y z => gammaSp_sub hh z y
  obtain ⟨σ, c, hc, ha, hs, hB⟩ := hh
  have h1 : (x.trans g.toEmbedding) 1 = h (x 1) + b := hb (x 1)
  have h0 : (x.trans g.toEmbedding) 0 = h (x 0) + b := hb (x 0)
  have h2 : (x.trans g.toEmbedding) 2 = h (x 2) + b := hb (x 2)
  show B ((x.trans g.toEmbedding) 1 - (x.trans g.toEmbedding) 0)
      ((x.trans g.toEmbedding) 2 - (x.trans g.toEmbedding) 0) = 0
  rw [h1, h0, h2, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
    hsub, hsub, hB, hx, map_zero, mul_zero]

/-- **A permutation that is affine semilinear and preserves the orbit partition of triples is a
semilinear similitude.** -/
theorem agammaSp_of_orbits (hW : WittSymplectic) {B : LinearMap.BilinForm K (Fin m → K)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate) {G : Subgroup (Perm (Fin m → K))}
    (hS : ASp K B ≤ G) (hA : G ≤ AGammaSp K B) {π : Perm (Fin m → K)}
    (hπA : π ∈ AGammaL K (Fin m → K)) (hpres : PreservesTupleOrbits' 3 G π) :
    π ∈ AGammaSp K B := by
  obtain ⟨g, hgL, b, hb⟩ := hπA
  have hg0 : g 0 = 0 := GammaL_map_zero K _ hgL
  obtain ⟨σ, hadd, hsmul⟩ := hgL
  have hgneg : ∀ x, g (-x) = -g x := by
    intro x
    have h : g (-x) + g x = 0 := by rw [← hadd, neg_add_cancel, hg0]
    exact eq_neg_of_add_eq_zero_left h
  have hgsub : ∀ x y, g (x - y) = g x - g y := by
    intro x y; rw [sub_eq_add_neg, hadd, hgneg, sub_eq_add_neg]
  have hinv0 : g⁻¹ 0 = 0 := by
    have h := Equiv.symm_apply_apply g 0
    rwa [hg0] at h
  have hinvadd : ∀ x y, g⁻¹ (x + y) = g⁻¹ x + g⁻¹ y := by
    intro x y
    apply g.injective
    simp [hadd]
  have hinvneg : ∀ x, g⁻¹ (-x) = -g⁻¹ x := by
    intro x
    have h : g⁻¹ (-x) + g⁻¹ x = 0 := by rw [← hinvadd, neg_add_cancel, hinv0]
    exact eq_neg_of_add_eq_zero_left h
  have hinvsub : ∀ x y, g⁻¹ (x - y) = g⁻¹ x - g⁻¹ y := by
    intro x y; rw [sub_eq_add_neg, hinvadd, hinvneg, sub_eq_add_neg]
  have hinvsmul : ∀ (c : K) x, g⁻¹ (c • x) = σ.symm c • g⁻¹ x := by
    intro c x
    apply g.injective
    rw [hsmul, RingEquiv.apply_symm_apply]
    simp
  -- the transported form
  let B₂ : LinearMap.BilinForm K (Fin m → K) :=
    LinearMap.mk₂ K (fun u v => σ (B (g⁻¹ u) (g⁻¹ v)))
      (fun u u' v => by rw [hinvadd, map_add, LinearMap.add_apply, map_add])
      (fun c u v => by
        rw [hinvsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
          RingEquiv.apply_symm_apply, smul_eq_mul])
      (fun u v v' => by rw [hinvadd, map_add, map_add])
      (fun c u v => by
        rw [hinvsmul, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply, smul_eq_mul])
  have hB₂apply : ∀ u v, B₂ u v = σ (B (g⁻¹ u) (g⁻¹ v)) := fun _ _ => rfl
  have hσ0 : ∀ a : K, σ a = 0 ↔ a = 0 := by
    intro a
    constructor
    · intro h; exact σ.injective (by rw [h, map_zero])
    · intro h; rw [h, map_zero]
  have hB₂alt : B₂.IsAlt := by
    intro u
    rw [hB₂apply, hBa _, map_zero]
  have hB₂nondeg : B₂.Nondegenerate := by
    constructor
    · intro u hu
      have h1 : ∀ z, B (g⁻¹ u) z = 0 := by
        intro z
        have h2 := hu (g z)
        rw [hB₂apply] at h2
        rw [show g⁻¹ (g z) = z from by simp] at h2
        exact (hσ0 _).1 h2
      have h2 : g⁻¹ u = 0 := hBn.1 _ h1
      apply g⁻¹.injective
      rw [h2, hinv0]
    · intro v hv
      have h1 : ∀ z, B z (g⁻¹ v) = 0 := by
        intro z
        have h2 := hv (g z)
        rw [hB₂apply] at h2
        rw [show g⁻¹ (g z) = z from by simp] at h2
        exact (hσ0 _).1 h2
      have h2 : g⁻¹ v = 0 := hBn.2 _ h1
      apply g⁻¹.injective
      rw [h2, hinv0]
  -- the image of the orthogonality set is the orthogonality set of `B₂`
  have hE : ImageSet π (orthTuples B) = orthTuples B₂ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hπz : ∀ i, (z.trans π.toEmbedding) i = g (z i) + b := fun i => hb (z i)
      show B₂ ((z.trans π.toEmbedding) 1 - (z.trans π.toEmbedding) 0)
          ((z.trans π.toEmbedding) 2 - (z.trans π.toEmbedding) 0) = 0
      rw [hπz 1, hπz 0, hπz 2, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
        ← hgsub, ← hgsub, hB₂apply]
      simpa using congrArg σ hz
    · intro hx
      have hinj : Function.Injective fun i : Fin 3 => g⁻¹ (x i - b) := by
        intro i j h
        have h2 : x i - b = x j - b := g⁻¹.injective h
        have h3 := congrArg (fun z => z + b) h2
        simpa using h3
      refine ⟨⟨fun i => g⁻¹ (x i - b), hinj⟩, ?_, ?_⟩
      · show B ((fun i : Fin 3 => g⁻¹ (x i - b)) 1 - (fun i : Fin 3 => g⁻¹ (x i - b)) 0)
          ((fun i : Fin 3 => g⁻¹ (x i - b)) 2 - (fun i : Fin 3 => g⁻¹ (x i - b)) 0) = 0
        have e1 : g⁻¹ (x 1 - b) - g⁻¹ (x 0 - b) = g⁻¹ (x 1 - x 0) := by
          rw [← hinvsub]
          congr 1
          abel
        have e2 : g⁻¹ (x 2 - b) - g⁻¹ (x 0 - b) = g⁻¹ (x 2 - x 0) := by
          rw [← hinvsub]
          congr 1
          abel
        rw [e1, e2]
        have hx' : σ (B (g⁻¹ (x 1 - x 0)) (g⁻¹ (x 2 - x 0))) = 0 := by
          have h := hx
          simp only [orthTuples, Set.mem_setOf_eq] at h
          rwa [hB₂apply] at h
        exact (hσ0 _).1 hx'
      · refine Function.Embedding.ext fun i => ?_
        show π (g⁻¹ (x i - b)) = x i
        rw [hb]
        simp
  have hclosed : ClosedUnder G (orthTuples B₂) := by
    have h1 : ClosedUnder G (ImageSet π (orthTuples B)) :=
      ClosedUnder.image hpres (closedUnder_orthTuples hA)
    rwa [hE] at h1
  have hSpG : Sp K (Fin m → K) B ≤ G := fun h hh =>
    hS (mem_affineImage_of_mem (Sp K (Fin m → K) B) (fun _ hg => Sp_add K B hg) hh)
  -- a linear isometry of `B` preserves the zero set of `B₂`
  have hlin : ∀ (L : (Fin m → K) ≃ₗ[K] (Fin m → K)), (∀ x y, B (L x) (L y) = B x y) →
      ∀ u w, B₂ u w = 0 → B₂ (L u) (L w) = 0 := by
    intro L hL u w huw
    have hL0 : L 0 = 0 := map_zero L
    by_cases hu : u = 0
    · subst hu
      simp [hL0]
    by_cases hw : w = 0
    · subst hw
      simp [hL0]
    by_cases huw' : u = w
    · subst huw'
      exact hB₂alt (L u)
    · let x : Fin 3 ↪ Fin m → K := ⟨![0, u, w], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all⟩
      have hx : x ∈ orthTuples B₂ := by
        have e1 : x 1 - x 0 = u := by
          show (![0, u, w] : Fin 3 → Fin m → K) 1 - (![0, u, w] : Fin 3 → Fin m → K) 0 = u
          simp
        have e2 : x 2 - x 0 = w := by
          show (![0, u, w] : Fin 3 → Fin m → K) 2 - (![0, u, w] : Fin 3 → Fin m → K) 0 = w
          simp
        show B₂ (x 1 - x 0) (x 2 - x 0) = 0
        rw [e1, e2]; exact huw
      have hmove := hclosed x hx (linearToPerm K (Fin m → K) L) (hSpG ⟨L, hL, rfl⟩)
      show B₂ (L u) (L w) = 0
      have h1 : (x.trans (linearToPerm K (Fin m → K) L).toEmbedding) 1 -
          (x.trans (linearToPerm K (Fin m → K) L).toEmbedding) 0 = L u := by
        show L (x 1) - L (x 0) = L u
        rw [← map_sub]
        rw [show x 1 - x 0 = u from by
          show (![0, u, w] : Fin 3 → Fin m → K) 1 - (![0, u, w] : Fin 3 → Fin m → K) 0 = u
          simp]
      have h2 : (x.trans (linearToPerm K (Fin m → K) L).toEmbedding) 2 -
          (x.trans (linearToPerm K (Fin m → K) L).toEmbedding) 0 = L w := by
        show L (x 2) - L (x 0) = L w
        rw [← map_sub]
        rw [show x 2 - x 0 = w from by
          show (![0, u, w] : Fin 3 → Fin m → K) 2 - (![0, u, w] : Fin 3 → Fin m → K) 0 = w
          simp]
      have hmove' : B₂ ((x.trans (linearToPerm K (Fin m → K) L).toEmbedding) 1 -
          (x.trans (linearToPerm K (Fin m → K) L).toEmbedding) 0)
          ((x.trans (linearToPerm K (Fin m → K) L).toEmbedding) 2 -
          (x.trans (linearToPerm K (Fin m → K) L).toEmbedding) 0) = 0 := by
        simpa only [orthTuples, Set.mem_setOf_eq] using hmove
      rwa [h1, h2] at hmove'
  have hinv : ∀ h ∈ Sp K (Fin m → K) B, ∀ u w, B₂ u w = 0 → B₂ (h u) (h w) = 0 := by
    intro h hh u w huw
    obtain ⟨L, hL, rfl⟩ := hh
    exact hlin L hL u w huw
  obtain ⟨c, hc, hB₂⟩ := prop_of_inv (spTransPairs_of_witt hW) hB₂alt hB₂nondeg hBa hBn hinv
  refine ⟨g, ?_, b, hb⟩
  refine ⟨σ, c⁻¹, inv_ne_zero hc, hadd, hsmul, fun x y => ?_⟩
  have h1 : B₂ (g x) (g y) = σ (B x y) := by
    rw [hB₂apply]
    simp
  have h2 : B₂ (g x) (g y) = c * B (g x) (g y) := by
    rw [hB₂]
    rfl
  calc B (g x) (g y) = c⁻¹ * (c * B (g x) (g y)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    _ = c⁻¹ * σ (B x y) := by rw [← h2, h1]

end GaloisGroups.E2E.OuterSubs

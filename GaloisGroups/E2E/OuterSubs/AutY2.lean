import GaloisGroups.E2E.OuterSubs.AffUpgrade
import GaloisGroups.E2E.Geometry.Y2Comp1

/-!
# (D), family (Y2): automorphisms of the orbit partition of triples and quadruples lie in `ASp`

In family (Y) with `q = 2` the group is `G = ASp(V, B)`. Two facts combine:

* the completion `4`-sets `CompSets G` (the `{x, y, z, w}` with `w` fixed by the pointwise stabilizer
  of `x, y, z`) are exactly the affine planes (`compSets_iff`), and a permutation of the orbit
  partition of `4`-tuples carries `CompSets G` to itself (`isComplG_map_iff`), because the
  pointwise stabilizer of three points is recovered from the orbit partition; so it is affine
  (`mem_AGL_of_planes`);
* the orbit partition of `3`-tuples then makes it a semilinear similitude
  (`agammaSp_of_orbits`), and over `𝔽₂` every semilinear similitude is symplectic.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

section Compl

variable {n : ℕ}

/-- Transport of a finset along a bijection and back. -/
theorem map_symm_map_equiv {Ω Ω' : Type} [DecidableEq Ω] [DecidableEq Ω']
    (S : Finset Ω) (ψ : Ω ≃ Ω') :
    (S.map ψ.toEmbedding).map ψ.symm.toEmbedding = S := by
  rw [Finset.map_map]
  have h : ψ.toEmbedding.trans ψ.symm.toEmbedding = (Equiv.refl Ω).toEmbedding := by
    ext i; simp
  rw [h]
  simp

/-- Transport of a finset along a bijection and back, from the other side. -/
theorem map_symm_map_equiv' {Ω Ω' : Type} [DecidableEq Ω] [DecidableEq Ω']
    (S : Finset Ω') (ψ : Ω ≃ Ω') :
    (S.map ψ.symm.toEmbedding).map ψ.toEmbedding = S := by
  rw [Finset.map_map]
  have h : ψ.symm.toEmbedding.trans ψ.toEmbedding = (Equiv.refl Ω').toEmbedding := by
    ext i; simp
  rw [h]
  simp

/-- **The pointwise stabilizer of `x, y, z` is recovered from the orbit partition of `4`-tuples.** -/
theorem isComplG_map_of {G : Subgroup (Perm (Fin n))} {a : Perm (Fin n)}
    (h : PreservesTupleOrbits' 4 G a) {x y z w : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hc : IsComplG G x y z w) : IsComplG G (a x) (a y) (a z) (a w) := by
  intro σ hσ hx hy hz
  have haxy : a x ≠ a y := fun e => hxy (a.injective e)
  have haxz : a x ≠ a z := fun e => hxz (a.injective e)
  have haxw : a x ≠ a w := fun e => hxw (a.injective e)
  have hayz : a y ≠ a z := fun e => hyz (a.injective e)
  have hayw : a y ≠ a w := fun e => hyw (a.injective e)
  have hazw : a z ≠ a w := fun e => hzw (a.injective e)
  set w' : Fin n := a.symm (σ (a w)) with hw'
  have hxw' : x ≠ w' := by
    intro e
    have e2 : σ (a w) = a x := by rw [e, hw']; simp
    exact hxw (a.injective (σ.injective (hx.trans e2.symm)))
  have hyw' : y ≠ w' := by
    intro e
    have e2 : σ (a w) = a y := by rw [e, hw']; simp
    exact hyw (a.injective (σ.injective (hy.trans e2.symm)))
  have hzw' : z ≠ w' := by
    intro e
    have e2 : σ (a w) = a z := by rw [e, hw']; simp
    exact hzw (a.injective (σ.injective (hz.trans e2.symm)))
  let e4 : Fin 4 ↪ Fin n := tup4 x y z w hxy hxz hxw hyz hyw hzw
  let e4' : Fin 4 ↪ Fin n := tup4 x y z w' hxy hxz hxw' hyz hyw' hzw'
  have v0 : e4 0 = x := rfl
  have v1 : e4 1 = y := rfl
  have v2 : e4 2 = z := rfl
  have v3 : e4 3 = w := rfl
  have w0 : e4' 0 = x := rfl
  have w1 : e4' 1 = y := rfl
  have w2 : e4' 2 = z := rfl
  have w3 : e4' 3 = w' := rfl
  have hclaim : (e4.trans a.toEmbedding).trans σ.toEmbedding = e4'.trans a.toEmbedding := by
    refine Function.Embedding.ext fun i => ?_
    fin_cases i
    · show σ (a (e4 0)) = a (e4' 0)
      rw [v0, w0]
      exact hx
    · show σ (a (e4 1)) = a (e4' 1)
      rw [v1, w1]
      exact hy
    · show σ (a (e4 2)) = a (e4' 2)
      rw [v2, w2]
      exact hz
    · show σ (a (e4 3)) = a (e4' 3)
      rw [v3, w3]
      simp [hw']
  obtain ⟨π, hπ, hπeq⟩ := (h e4 e4').2 ⟨σ, hσ, hclaim⟩
  have hfix : π w = w := hc π hπ
    (by
      have h := congrArg (fun e : Fin 4 ↪ Fin n => e 0) hπeq
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h
      rw [v0, w0] at h
      exact h)
    (by
      have h := congrArg (fun e : Fin 4 ↪ Fin n => e 1) hπeq
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h
      rw [v1, w1] at h
      exact h)
    (by
      have h := congrArg (fun e : Fin 4 ↪ Fin n => e 2) hπeq
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h
      rw [v2, w2] at h
      exact h)
  have hπw : π w = w' := by
    have h := congrArg (fun e : Fin 4 ↪ Fin n => e 3) hπeq
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h
    rw [v3, w3] at h
    exact h
  have hw'w : w' = w := hπw ▸ hfix
  have h1 : a w' = a w := by rw [hw'w]
  simpa [hw'] using h1

/-- **`IsComplG` is preserved by the orbit partition of `4`-tuples.** -/
theorem isComplG_map_iff {G : Subgroup (Perm (Fin n))} {a : Perm (Fin n)}
    (h : PreservesTupleOrbits' 4 G a) {x y z w : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    IsComplG G x y z w ↔ IsComplG G (a x) (a y) (a z) (a w) := by
  refine ⟨isComplG_map_of h hxy hxz hxw hyz hyw hzw, fun hc => ?_⟩
  have haxy : a x ≠ a y := fun e => hxy (a.injective e)
  have haxz : a x ≠ a z := fun e => hxz (a.injective e)
  have haxw : a x ≠ a w := fun e => hxw (a.injective e)
  have hayz : a y ≠ a z := fun e => hyz (a.injective e)
  have hayw : a y ≠ a w := fun e => hyw (a.injective e)
  have hazw : a z ≠ a w := fun e => hzw (a.injective e)
  have h' := isComplG_map_of (preservesTupleOrbits_symm h) (a := a.symm) haxy haxz haxw hayz hayw
    hazw hc
  simpa using h'

theorem map_quad (a : Perm (Fin n)) (x y z w : Fin n) :
    ({x, y, z, w} : Finset (Fin n)).map a.toEmbedding = {a x, a y, a z, a w} := by
  simp [Finset.map_insert, Finset.map_singleton]

/-- **The completions are preserved by the orbit partition of `4`-tuples.** -/
theorem compSets_map_of {G : Subgroup (Perm (Fin n))} {a : Perm (Fin n)}
    (h : PreservesTupleOrbits' 4 G a) {s : Finset (Fin n)} (hs : s ∈ CompSets G) :
    s.map a.toEmbedding ∈ CompSets G := by
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl, hc⟩ := hs
  exact ⟨a x, a y, a z, a w, fun e => hxy (a.injective e), fun e => hxz (a.injective e),
    fun e => hxw (a.injective e), fun e => hyz (a.injective e), fun e => hyw (a.injective e),
    fun e => hzw (a.injective e), map_quad a x y z w,
    isComplG_map_of h hxy hxz hxw hyz hyw hzw hc⟩

theorem compSets_map_iff {G : Subgroup (Perm (Fin n))} {a : Perm (Fin n)}
    (h : PreservesTupleOrbits' 4 G a) (s : Finset (Fin n)) :
    s.map a.toEmbedding ∈ CompSets G ↔ s ∈ CompSets G := by
  refine ⟨fun hs => ?_, compSets_map_of h⟩
  have h' := compSets_map_of (preservesTupleOrbits_symm h) hs
  rwa [map_symm_map] at h'

end Compl

/-- **(D), family (Y2).** -/
theorem autY2 (hW : WittSymplectic) : AutY2 hW := by
  intro p e m n hp he hm hK B hBa hBn G ψ hS hA a h3 h4
  classical
  haveI := hp
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hAG : AGammaSp (GaloisField p e) B = ASp (GaloisField p e) B :=
    AGammaSp_eq_ASp_two hK B
  have hG : tr ψ G = ASp (GaloisField p e) B := le_antisymm (hA.trans hAG.le) hS
  have h3' : PreservesTupleOrbits' 3 G a := (preservesTupleOrbits_iff 3 G a).1 h3
  have h4' : PreservesTupleOrbits' 4 G a := (preservesTupleOrbits_iff 4 G a).1 h4
  -- a preserves the completions, hence `ψ a ψ⁻¹` preserves the planes
  have hplanes : ∀ s : Finset (Fin m → GaloisField p e),
      s ∈ Planes (GaloisField p e) m →
      s.map (ψ.permCongr a).toEmbedding ∈ Planes (GaloisField p e) m := by
    intro s hs
    have hSs : (s.map ψ.symm.toEmbedding).map ψ.toEmbedding = s := by
      simpa using map_symm_map_equiv' s ψ
    have h1 : s.map ψ.symm.toEmbedding ∈ CompSets G := by
      rw [compSets_iff hK hBa hBn ψ hG]
      rw [hSs]
      exact hs
    have h2 := compSets_map_iff h4' (s.map ψ.symm.toEmbedding)
    have h3 : (s.map ψ.symm.toEmbedding).map a.toEmbedding ∈ CompSets G := h2.2 h1
    rw [compSets_iff hK hBa hBn ψ hG] at h3
    have hcomp : ((s.map ψ.symm.toEmbedding).map a.toEmbedding).map ψ.toEmbedding =
        s.map (ψ.permCongr a).toEmbedding := by
      rw [Finset.map_map, Finset.map_map]
      rfl
    rwa [hcomp] at h3
  have hAGL : ψ.permCongr a ∈ AGL (GaloisField p e) (Fin m → GaloisField p e) :=
    mem_AGL_of_planes hK hplanes
  -- the affine part is semilinear, and the orbit partition of triples makes it symplectic
  have hAGammaL : ψ.permCongr a ∈ AGammaL (GaloisField p e) (Fin m → GaloisField p e) :=
    affineImage_mono _ _ (GLV_le_GammaL (GaloisField p e) (Fin m → GaloisField p e)) hAGL
  have hpres3 : PreservesTupleOrbits' 3 (tr ψ G) (ψ.permCongr a) := preservesTupleOrbits_tr h3' ψ
  have hres := agammaSp_of_orbits hW hBa hBn hS hA hAGammaL hpres3
  exact hres

end GaloisGroups.E2E.OuterSubs

import GaloisGroups.E2E.OuterSubs.DecompFamilies

/-!
# Family (P): `PΓL_d(K) = ⟨PGL_d(K), z₀⟩` and the full decomposition

The last missing step of `PGammaLModelDecomp` (`DecompFamilies.lean`): the generation of `PΓL` by
`PGL` and the projective image `z₀` of the coordinatewise Frobenius.

Every `g ∈ ΓL(V)` is `coordAut (σ_g) · h` with linear `h` (`PGen1.GammaL_eq_closure` does exactly
this decomposition); `σ_g = frob^j` (`PGen1.ringAut_pow_frob`); and `z₀ = projPerm (coordAut frob)`,
so `projPerm g = z₀^j · (element of PGL)`. The minimality of `z₀` modulo `PGL` uses
`projHom_ker_le_GLV`: `z₀^j ∈ PGL` forces `frob^j ∈ GL`, hence `frob^j = 1`
(`gammaSigma_coordAut`), hence `orderOf (frob) ∣ j`.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

section FamilyP

variable {K : Type} [Field K] [Fintype K] {d : ℕ}

theorem PGL_le_PGammaL [NeZero d] : PGL K (Fin d → K) ≤ PGammaL K (Fin d → K) := by
  rw [PGL_eq_map, PGammaL_eq_range]
  exact Subgroup.map_le_range _ _

/-- **`PΓL_d(K) = ⟨PGL_d(K), z₀⟩`**, `z₀` the projective image of `coordAut d (frobAut K p)`. -/
theorem PGammaL_eq_closure [NeZero d] (h2 : 2 ≤ d) (p : ℕ) [Fact p.Prime] [CharP K p] :
    PGammaL K (Fin d → K) = Subgroup.closure
      ((PGL K (Fin d → K) : Set (Perm (ℙ K (Fin d → K)))) ∪
        {projPerm (⟨coordAut d (frobAut K p), coordAut_mem d _⟩ :
          GammaL K (Fin d → K))}) := by
  classical
  apply le_antisymm
  · -- `PΓL ≤ ⟨PGL, z₀⟩`
    rintro π hπ
    rw [PGammaL_eq_range] at hπ
    obtain ⟨g, rfl⟩ := hπ
    -- `σ_g = frob^j`
    obtain ⟨j, hj⟩ := ringAut_pow_frob K p (gammaSigma K (Fin d → K) g)
    have hσ : gammaSigma K (Fin d → K) g = frobAut K p ^ j :=
      RingEquiv.ext fun x => (hj x).trans (frobAut_pow_apply (K := K) p j x).symm
    -- the linear part
    set cA : GammaL K (Fin d → K) := ⟨coordAut d (gammaSigma K (Fin d → K) g), coordAut_mem d _⟩
      with hcAdef
    have hcAval : (cA : Perm (Fin d → K)) = coordAut d (frobAut K p ^ j) := by
      rw [hcAdef]
      exact congrArg (coordAut d) hσ
    have hcApow : cA = (⟨coordAut d (frobAut K p), coordAut_mem d _⟩ : GammaL K (Fin d → K)) ^ j := by
      apply Subtype.ext
      rw [hcAval, Subgroup.coe_pow, coordAut_pow]
    have hh : ((cA⁻¹ * g : GammaL K (Fin d → K)) : Perm (Fin d → K)) ∈ GLV K (Fin d → K) := by
      have hk : gammaSigma K (Fin d → K) (cA⁻¹ * g) = 1 := by
        rw [map_mul, map_inv]
        show (gammaSigma K (Fin d → K) cA)⁻¹ * gammaSigma K (Fin d → K) g = 1
        rw [show gammaSigma K (Fin d → K) cA = gammaSigma K (Fin d → K) g from gammaSigma_coordAut _]
        exact inv_mul_cancel _
      exact (mem_ker_gammaSigma _).1 hk
    have hmem : (projHom K (Fin d → K)) (cA⁻¹ * g) ∈ PGL K (Fin d → K) := by
      rw [PGL_eq_map]
      exact Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hh)
    have hprod : (projHom K (Fin d → K)) g =
        (projHom K (Fin d → K)) cA * (projHom K (Fin d → K)) (cA⁻¹ * g) := by
      rw [← map_mul, mul_inv_cancel_left]
    have hz0 : (projHom K (Fin d → K)) cA =
        (projPerm (⟨coordAut d (frobAut K p), coordAut_mem d _⟩ : GammaL K (Fin d → K))) ^ j := by
      conv_lhs => rw [hcApow]
      rw [map_pow]
      rfl
    rw [hprod, hz0]
    exact Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))) j)
      (Subgroup.subset_closure (Set.mem_union_left _ hmem))
  · -- `⟨PGL, z₀⟩ ≤ PΓL`
    rw [Subgroup.closure_le]
    intro x hx
    rw [Set.mem_union] at hx
    rcases hx with hx | hx
    · exact PGL_le_PGammaL hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, PGammaL_eq_range]
      exact ⟨⟨coordAut d (frobAut K p), coordAut_mem d _⟩, rfl⟩

/-- **`PGammaLModelDecomp`**: the decomposition of `PΓL` over `PSL`. -/
theorem hasCyclicDecomp_PGammaL (K : Type) [Field K] [Fintype K] (d : ℕ) [NeZero d]
    (h2 : 2 ≤ d) (p : ℕ) [Fact p.Prime] [CharP K p] :
    HasCyclicDecomp (PSL K (Fin d → K)) (PGammaL K (Fin d → K)) := by
  classical
  haveI : Nontrivial (Fin d → K) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  haveI hfin : Finite (RingAut K) :=
    Finite.of_injective (fun f : RingAut K => (f : K → K))
      (fun a b h => RingEquiv.ext (congrFun h))
  obtain ⟨ζ, hζ0⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hζ : ∀ a : Kˣ, ∃ m : ℤ, ζ ^ m = a := fun a =>
    Subgroup.mem_zpowers_iff.1 (hζ0 a)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, True := ⟨⟨0, by omega⟩, trivial⟩
  set z1 : Perm (ℙ K (Fin d → K)) :=
    projPerm (⟨dgPerm i₀ ζ, GLV_le_GammaL K (Fin d → K) ⟨dgLin i₀ ζ, rfl⟩⟩ :
      GammaL K (Fin d → K)) with hz1
  set z0 : Perm (ℙ K (Fin d → K)) :=
    projPerm (⟨coordAut d (frobAut K p), coordAut_mem d _⟩ : GammaL K (Fin d → K)) with hz0
  have hz1A : z1 ∈ PGammaL K (Fin d → K) := by
    rw [hz1, PGammaL_eq_range]
    exact ⟨_, rfl⟩
  have hz0A : z0 ∈ PGammaL K (Fin d → K) := by
    rw [hz0, PGammaL_eq_range]
    exact ⟨_, rfl⟩
  have hz0pow : ∀ j : ℕ, z0 ^ j = (projHom K (Fin d → K))
      (⟨coordAut d ((frobAut K p) ^ j), coordAut_mem d _⟩ : GammaL K (Fin d → K)) := by
    intro j
    rw [hz0]
    have h1 : (projPerm (⟨coordAut d (frobAut K p), coordAut_mem d _⟩ : GammaL K (Fin d → K))) ^ j
        = (projHom K (Fin d → K))
          ((⟨coordAut d (frobAut K p), coordAut_mem d _⟩ : GammaL K (Fin d → K)) ^ j) := by
      rw [map_pow]
      rfl
    rw [h1]
    congr 1
    apply Subtype.ext
    show (coordAut d (frobAut K p) : Perm (Fin d → K)) ^ j = coordAut d ((frobAut K p) ^ j)
    rw [coordAut_pow]
  have hpow : z0 ^ orderOf (frobAut K p) ∈
      Subgroup.closure ((PSL K (Fin d → K) : Set (Perm (ℙ K (Fin d → K)))) ∪ {z1}) := by
    rw [← PGL_eq_closure h2 i₀ hζ, hz0pow]
    have h1 : (⟨coordAut d ((frobAut K p) ^ orderOf (frobAut K p)), coordAut_mem d _⟩ :
        GammaL K (Fin d → K)) = 1 := by
      apply Subtype.ext
      show coordAut d ((frobAut K p) ^ orderOf (frobAut K p)) = 1
      rw [pow_orderOf_eq_one, coordAut_one]
    rw [h1, map_one]
    exact (PGL K (Fin d → K)).one_mem
  refine ⟨z1, z0, hz1A, hz0A, ?_, ?_, orderOf (frobAut K p), orderOf_pos _, hpow, ?_⟩
  · rw [← PGL_eq_closure h2 i₀ hζ]
    exact PGL_normal_PGammaL
  · rw [← PGL_eq_closure h2 i₀ hζ, ← PGammaL_eq_closure h2 p]
  · intro j hj hjlt hmem
    rw [← PGL_eq_closure h2 i₀ hζ] at hmem
    rw [hz0pow, PGL_eq_map] at hmem
    obtain ⟨g, hg, hgπ⟩ := Subgroup.mem_map.1 hmem
    -- `g ∈ GL` and `projHom g = projHom (coordAut (frob^j))`, so `coordAut (frob^j) ∈ GL`
    have hgl : ((⟨coordAut d ((frobAut K p) ^ j), coordAut_mem d _⟩ : GammaL K (Fin d → K)) :
        Perm (Fin d → K)) ∈ GLV K (Fin d → K) := by
      have hker : (g⁻¹ * ⟨coordAut d ((frobAut K p) ^ j), coordAut_mem d _⟩ : GammaL K (Fin d → K)) ∈
          (projHom K (Fin d → K)).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hgπ]
        exact inv_mul_cancel _
      have h2' : ((g⁻¹ * ⟨coordAut d ((frobAut K p) ^ j), coordAut_mem d _⟩ :
          GammaL K (Fin d → K)) : Perm (Fin d → K)) ∈ GLV K (Fin d → K) :=
        Subgroup.mem_subgroupOf.1 (projHom_ker_le_GLV h2 hker)
      have hgG : (g : Perm (Fin d → K)) ∈ GLV K (Fin d → K) := Subgroup.mem_subgroupOf.1 hg
      have hcoe : ((⟨coordAut d ((frobAut K p) ^ j), coordAut_mem d _⟩ : GammaL K (Fin d → K)) :
          Perm (Fin d → K)) =
          (g : Perm (Fin d → K)) * ((g⁻¹ * ⟨coordAut d ((frobAut K p) ^ j), coordAut_mem d _⟩ :
            GammaL K (Fin d → K)) : Perm (Fin d → K)) := by
        rw [← Subgroup.coe_mul, mul_inv_cancel_left]
      rw [hcoe]
      exact (GLV K (Fin d → K)).mul_mem hgG h2'
    -- hence `frob^j = 1`
    have hσ1 : (frobAut K p) ^ j = 1 := by
      have hk : gammaSigma K (Fin d → K)
          (⟨coordAut d ((frobAut K p) ^ j), coordAut_mem d _⟩ : GammaL K (Fin d → K)) = 1 :=
        (mem_ker_gammaSigma _).2 hgl
      rwa [gammaSigma_coordAut] at hk
    have hdvd : orderOf (frobAut K p) ∣ j := orderOf_dvd_iff_pow_eq_one.2 hσ1
    have := Nat.le_of_dvd hj hdvd
    omega

/-- **`PGammaLModelDecomp`, unconditionally.** -/
theorem PGammaLModelDecomp_proof : PGammaLModelDecomp := by
  intro K _ _ d _ hd
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨p, hp⟩ := CharP.exists K
  have hp0 : p ≠ 0 := CharP.char_ne_zero_of_finite K p
  haveI : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp0⟩
  haveI := hp
  exact hasCyclicDecomp_PGammaL K d (by omega) p

/-- **Family (P) in the labels `Fin n`, unconditionally.** -/
theorem decompP (p e d n : ℕ) [Fact p.Prime] (he : 1 ≤ e) (hd : 3 ≤ d)
    (ψ : Fin n ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e)) :
    HasCyclicDecomp (tr ψ.symm (PSL (GaloisField p e) (Fin d → GaloisField p e)))
      (tr ψ.symm (PGammaL (GaloisField p e) (Fin d → GaloisField p e))) :=
  decomp_P PGammaLModelDecomp_proof p e d n he hd ψ

end FamilyP

end GaloisGroups.E2E.OuterSubs

import GaloisGroups.E2E.Geometry.RecognizeP
import GaloisGroups.E2E.Geometry.CompFrame

/-!
# The coordinate data of the projective recognition (computable layer, step 6)

`coordMap_data`: for a frame, third points and a table isomorphism `σ` of the base line with a field
`F₀`, in `PG(d - 1, K)`: there are `ρ : K ≃+* F₀` and `g ∈ GL_d(K)` such that for every point `x`,
`σ ∘ coordWith x = ρ ∘ c` for a coordinate vector `c` of `(ψ x)` transported by `g⁻¹`, and every
coordinate `coordWith x i` lies on the base line. This is the statement of `coordMap_eq`
(RecognizeP) with the vectors exposed.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {K : Type} [Field K] [Finite K] {k : ℕ} {L : Ω → Ω → Ω → Prop}

theorem coordMap_data (ψ : Ω ≃ ℙ K (Fin (k + 3) → K)) (hψ : IsLineIso L OnLine ψ)
    {e u : Fin (k + 3) → Ω} (hfr : IsFrame L e u) {yf : Ω → Ω} (hyf : ThirdPts L e yf)
    {F₀ : Type} [Field F₀] {σ : Ω → F₀} (hσ : IsTableIso L e u σ) :
    ∃ ρ : K ≃+* F₀, ∃ g : (Fin (k + 3) → K) ≃ₗ[K] (Fin (k + 3) → K),
      (∀ x, ∃ c : Fin (k + 3) → K, ∃ hc : c ≠ 0,
        (fun i => σ (coordWith L e u yf x i)) = vmap ρ (k + 3) c ∧
          mk K c hc = (ψ.trans (projPerm g).symm) x) ∧
      (∀ x i, OnBase L e (coordWith L e u yf x i)) ∧ σ (e (i0 k)) = 0 ∧ σ (u (i1 k)) = 1 ∧
      (∀ s t, OnBase L e s → OnBase L e t → σ s = σ t → s = t) ∧
      (∀ a b, OnBase L e a → OnBase L e b →
        OnBase L e (vsAdd L e u a b) ∧ OnBase L e (vsMul L e u a b)) := by
  obtain ⟨ψ', hψ', ⟨g, hg⟩, hE, hU, hadd, hmul, hcoord⟩ := coord_complete ψ hψ hfr hyf
  set τ : K → Ω := fun t => ψ'.symm (stdP K k t) with hτ
  have hτB : ∀ t, OnBase L e (τ t) := fun t => (onBase_iff hψ' hE _).2 ⟨t, rfl⟩
  have hτinj : Function.Injective τ := fun s t h => stdP_injective (ψ'.symm.injective h)
  have hρbij : Function.Bijective (σ ∘ τ) := by
    constructor
    · intro s t h
      exact hτinj (hσ.bij.injOn (hτB s) (hτB t) h)
    · intro c
      obtain ⟨z, hz, hzc⟩ := hσ.bij.surjOn (Set.mem_univ c)
      obtain ⟨t, rfl⟩ := (onBase_iff hψ' hE z).1 hz
      exact ⟨t, hzc⟩
  let ρ : K ≃+* F₀ :=
    { Equiv.ofBijective _ hρbij with
      map_mul' := fun s t => by
        show σ (ψ'.symm (stdP K k (s * t))) = σ (ψ'.symm (stdP K k s)) * σ (ψ'.symm (stdP K k t))
        rw [← hmul, hσ.mul _ _ (hτB s) (hτB t)]
      map_add' := fun s t => by
        show σ (ψ'.symm (stdP K k (s + t))) = σ (ψ'.symm (stdP K k s)) + σ (ψ'.symm (stdP K k t))
        rw [← hadd, hσ.add _ _ (hτB s) (hτB t)] }
  have he0 : e (i0 k) = τ 0 := by
    apply ψ'.injective
    rw [hE, hτ]
    simp only [Equiv.apply_symm_apply]
    exact stdE0
  have hu1 : u (i1 k) = τ 1 := by
    apply ψ'.injective
    rw [hU, hτ]
    simp only [Equiv.apply_symm_apply]
    unfold stdU stdP pt
    congr 1
    simp [vec, ev, (i01 k).symm]
  refine ⟨ρ, g, fun x => ?_, fun x i => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hcx, hci⟩ := hcoord x
    refine ⟨c, hc, funext fun i => by rw [hci]; rfl, ?_⟩
    rw [← hg]
    exact hcx
  · obtain ⟨c, hc, hcx, hci⟩ := hcoord x
    rw [hci]
    exact hτB (c i)
  · rw [he0]
    exact ρ.map_zero
  · rw [hu1]
    exact ρ.map_one
  · intro s t hs ht hst
    exact hσ.bij.injOn hs ht hst
  · intro a b ha hb
    obtain ⟨s, rfl⟩ := (onBase_iff hψ' hE a).1 ha
    obtain ⟨t, rfl⟩ := (onBase_iff hψ' hE b).1 hb
    rw [hadd, hmul]
    exact ⟨hτB _, hτB _⟩

end GaloisGroups.E2E.Geometry

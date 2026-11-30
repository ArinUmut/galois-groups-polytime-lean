import GaloisGroups.E2E.Geometry.ContractBridge
import GaloisGroups.E2E.Classical.ContractsWP5
import GaloisGroups.E2E.Classical.Hyperplanes
import GaloisGroups.E2E.Classical.Transvections

/-!
# The WP-5 hypotheses of WP-6, proved from WP-5

Every statement of `Assumed.lean` follows from WP-5's results:

* `gammaLOrderBound` from `card_GammaL`, `card_GLV`, `card_ringAut_galoisField`;
* `pGammaL2OrderBound` from WP-5's `classicalOrders`;
* `hyperplanePointIso` from `hyperplane_action_iso`;
* `slTransIndepPairs`, `pslTransNoncollinear` from `classicalTransitivity'`;
* `spTransPairs_of_witt` from `Sp_orbits_pairs`, under the literature hypothesis `WittSymplectic`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

open scoped LinearAlgebra.Projectivization

theorem gammaLOrderBound : GammaLOrderBound := by
  intro p _ e a he
  letI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hq : Fintype.card (GaloisField p e) = p ^ e := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · -- `K^0` is a point
    have : Nat.card (GammaL (GaloisField p e) (Fin 0 → GaloisField p e)) ≤ 1 := by
      calc _ ≤ Nat.card (Perm (Fin 0 → GaloisField p e)) := Subgroup.card_le_card_group _
        _ = 1 := by simp
    simpa using this.trans (by omega)
  · haveI : NeZero a := ⟨by omega⟩
    rw [card_GammaL, card_GLV, card_ringAut_galoisField p (by omega : e ≠ 0), hq,
      ← Fin.prod_univ_eq_prod_range (fun i => (p ^ e) ^ a - (p ^ e) ^ i)]

theorem pGammaL2OrderBound : PGammaL2OrderBound := pGammaL2OrderBound_of_contract classicalOrders

theorem hyperplanePointIso : HyperplanePointIso := by
  intro p _ e d _ hd
  haveI : NeZero d := ⟨by omega⟩
  exact hyperplane_action_iso

/-- `ClassicalTransitivity'` (WP-5) in the form of `ClassicalTransitivity` used by the bridges. -/
theorem slTransIndepPairs : SLTransIndepPairs := by
  intro K _ _ a ha u₁ u₂ w₁ w₂ hu hw
  obtain ⟨p, hp, e, he, ⟨ρ⟩⟩ := exists_galoisField K
  have hind : ∀ {v₁ v₂ : Fin a → K}, LinearIndependent K ![v₁, v₂] →
      LinearIndependent (GaloisField p e) ![vmap ρ a v₁, vmap ρ a v₂] := by
    intro v₁ v₂ hv
    rw [LinearIndependent.pair_iff] at hv ⊢
    intro s t hst
    have h1 : ρ.symm s • v₁ + ρ.symm t • v₂ = 0 := funext fun i => by
      have := congrFun hst i
      simp only [Pi.add_apply, Pi.smul_apply, vmap_apply, smul_eq_mul, Pi.zero_apply] at this
      apply ρ.injective
      simp [map_add, map_mul, this]
    obtain ⟨hs, ht⟩ := hv _ _ h1
    exact ⟨by simpa using hs, by simpa using ht⟩
  obtain ⟨g, hg, h1, h2⟩ := (classicalTransitivity' p e he).2 a ha _ _ _ _ (hind hu) (hind hw)
  refine ⟨vconj ρ.symm a g, vconj_mem_SLV ρ.symm a hg, ?_, ?_⟩
  · funext i
    simp only [vconj_apply, vmap_apply]
    have : (vmap ρ.symm a).symm u₁ = vmap ρ a u₁ := funext fun j => by simp
    rw [this, h1]; simp
  · funext i
    simp only [vconj_apply, vmap_apply]
    have : (vmap ρ.symm a).symm u₂ = vmap ρ a u₂ := funext fun j => by simp
    rw [this, h2]; simp

theorem pslTransNoncollinear : PSLTransNoncollinear := by
  intro K _ _ d hd a b c a' b' c' hab habc hab' habc'
  obtain ⟨p, hp, e, he, ⟨ρ⟩⟩ := exists_galoisField K
  have hl := isLineIso_pmap ρ d
  have hn : ∀ {x y z : ℙ K (Fin d → K)}, x ≠ y → ¬ OnLine x y z →
      ¬ OnLine (pmap ρ d x) (pmap ρ d y) (pmap ρ d z) := fun hxy hxyz h' =>
    hxyz ((hl _ _ _ hxy).2 h')
  obtain ⟨g, hg, h1, h2, h3⟩ := (classicalTransitivity' p e he).1 d hd _ _ _ _ _ _
    ((pmap ρ d).injective.ne hab) (hn hab habc) ((pmap ρ d).injective.ne hab') (hn hab' habc')
  have hg' : g ∈ tr (pmap ρ d) (PSL K (Fin d → K)) := by rw [tr_pmap_PSL]; exact hg
  obtain ⟨g₀, hg₀, hgg₀⟩ := exists_of_mem_tr hg'
  refine ⟨g₀, hg₀, (pmap ρ d).injective ?_, (pmap ρ d).injective ?_, (pmap ρ d).injective ?_⟩
  · rw [← hgg₀, h1]
  · rw [← hgg₀, h2]
  · rw [← hgg₀, h3]

theorem spTransPairs_of_witt (hW : WittSymplectic) : SpTransPairs := by
  intro K _ _ m B hBa hBn u w u' w' h1 h2 hB
  letI : Fintype K := Fintype.ofFinite K
  exact Sp_orbits_pairs hW B hBa hBn u w u' w' h1 h2 hB

end GaloisGroups.E2E.Geometry

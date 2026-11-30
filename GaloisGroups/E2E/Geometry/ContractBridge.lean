import GaloisGroups.E2E.Geometry.RecognizeL
import GaloisGroups.E2E.Interface.Contracts

/-!
# WP-6's WP-5 hypotheses from the contracts

Three of the WP-5 facts stated in `Assumed.lean` follow from WP-0's `Contracts`:

* `pGammaL2OrderBound_of_contract`: `ClassicalOrders → PGammaL2OrderBound`;
* `slTransIndepPairs_of_contract`: `ClassicalTransitivity → SLTransIndepPairs` (the contract is
  stated for `GaloisField p e`; every finite field is isomorphic to one, and `SL` is carried along by
  `vconj`);
* `pslTransNoncollinear_of_contract`: `ClassicalTransitivity → PSLTransNoncollinear` (points and
  `PSL` carried along by `pmap`).

The remaining ones (`GammaLOrderBound`, `HyperplanePointIso`, `SpTransPairs`) have no contract yet.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

theorem pGammaL2OrderBound_of_contract (h : ClassicalOrders) : PGammaL2OrderBound := by
  intro p _ e he
  obtain ⟨-, -, h3⟩ := h p e 2 he (by norm_num)
  set q := p ^ e with hq
  have hq2 : 2 ≤ q := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one] at h3
  -- `(q² - 1)(q² - q) = (q + 1) q (q - 1)²`
  have hfac : (q ^ 2 - 1) * (q ^ 2 - q) = ((q + 1) * q * (q - 1)) * (q - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hr]
    simp only [Nat.add_sub_cancel]
    have e1 : (r + 1) ^ 2 - 1 = r * (r + 2) := by
      apply Nat.sub_eq_of_eq_add; ring
    have e2 : (r + 1) ^ 2 - (r + 1) = (r + 1) * r := by
      apply Nat.sub_eq_of_eq_add; ring
    rw [e1, e2]; ring
  rw [hfac, ← mul_assoc, mul_comm e] at h3
  calc Nat.card (PGammaL (GaloisField p e) (Fin 2 → GaloisField p e))
      ≤ (q + 1) * q * (q - 1) * e := by
        have h4 : Nat.card (PGammaL (GaloisField p e) (Fin 2 → GaloisField p e)) * (q - 1) ≤
            ((q + 1) * q * (q - 1) * e) * (q - 1) := by
          calc _ ≤ e * ((q + 1) * q * (q - 1) * (q - 1)) := h3.trans (le_of_eq (by ring))
            _ = ((q + 1) * q * (q - 1) * e) * (q - 1) := by ring
        exact Nat.le_of_mul_le_mul_right h4 (by omega)
    _ = (p ^ e + 1) * p ^ e * (p ^ e - 1) * e := rfl

/-- Every finite field is isomorphic to `GaloisField p e` for some prime `p` and `e ≥ 1`. -/
theorem exists_galoisField (K : Type) [Field K] [Finite K] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (e : ℕ), 1 ≤ e ∧ Nonempty (K ≃+* GaloisField p e) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' K
  have hpf : Fact p.Prime := ⟨hp⟩
  have : Fintype (GaloisField p n) := Fintype.ofFinite _
  refine ⟨p, hpf, n, n.2, ⟨FiniteField.ringEquivOfCardEq ?_⟩⟩
  rw [hcard, Fintype.card_eq_nat_card, GaloisField.card p n n.ne_zero]

theorem slTransIndepPairs_of_contract (h : ClassicalTransitivity) : SLTransIndepPairs := by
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
  obtain ⟨g, hg, h1, h2⟩ := (h p e he).2 a (by omega) _ _ _ _ (hind hu) (hind hw)
  refine ⟨vconj ρ.symm a g, vconj_mem_SLV ρ.symm a hg, ?_, ?_⟩
  · funext i
    simp only [vconj_apply, vmap_apply]
    have : (vmap ρ.symm a).symm u₁ = vmap ρ a u₁ := funext fun j => by simp
    rw [this, h1]; simp
  · funext i
    simp only [vconj_apply, vmap_apply]
    have : (vmap ρ.symm a).symm u₂ = vmap ρ a u₂ := funext fun j => by simp
    rw [this, h2]; simp

theorem pslTransNoncollinear_of_contract (h : ClassicalTransitivity) : PSLTransNoncollinear := by
  intro K _ _ d hd a b c a' b' c' hab habc hab' habc'
  obtain ⟨p, hp, e, he, ⟨ρ⟩⟩ := exists_galoisField K
  have hl := isLineIso_pmap ρ d
  have hn : ∀ {x y z : ℙ K (Fin d → K)}, x ≠ y → ¬ OnLine x y z →
      ¬ OnLine (pmap ρ d x) (pmap ρ d y) (pmap ρ d z) := fun hxy hxyz h' =>
    hxyz ((hl _ _ _ hxy).2 h')
  obtain ⟨g, hg, h1, h2, h3⟩ := (h p e he).1 d hd _ _ _ _ _ _ ((pmap ρ d).injective.ne hab)
    (hn hab habc) ((pmap ρ d).injective.ne hab') (hn hab' habc')
  have hg' : g ∈ tr (pmap ρ d) (PSL K (Fin d → K)) := by rw [tr_pmap_PSL]; exact hg
  obtain ⟨g₀, hg₀, hgg₀⟩ := exists_of_mem_tr hg'
  refine ⟨g₀, hg₀, (pmap ρ d).injective ?_, (pmap ρ d).injective ?_, (pmap ρ d).injective ?_⟩
  · rw [← hgg₀, h1]
  · rw [← hgg₀, h2]
  · rw [← hgg₀, h3]

end GaloisGroups.E2E.Geometry
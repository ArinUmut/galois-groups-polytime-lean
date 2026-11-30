import GaloisGroups.E2E.NumberTheoryProg.P12Correct2

/-!
# Proposition 1.2: correctness of the steps after the quintic

**`red12Tail_correct`**: for `GoodInput h a ℓ`, `k ≥ 2`, quintic data `QuinticData h` with
`A = toPoly Al`, `y`, every oracle meeting `Level0Spec` and every algorithm `primAlg` for primitive
Galois groups, `genGroup ((red12Tail primAlg h a Al y).run O) = GalLab h ℓ`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory

variable {O : GOracle}

theorem N_coeff_zero_ne {h : ℤ[X]} (ℓ : Labelling h) (Q : QuinticData h) {N : ℤ[X]}
    (hrootN : ∀ z, (N.map (Int.castRingHom ℂ)).IsRoot z ↔ ∃ i, (gC ℓ Q i).IsRoot z) :
    N.coeff 0 ≠ 0 := by
  intro h0
  have : (N.map (Int.castRingHom ℂ)).IsRoot 0 := by
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map, h0, map_zero]
  obtain ⟨i, hi⟩ := (hrootN 0).1 this
  exact root_ne_zero ℓ Q hi rfl

theorem card_coord_eq_five {h : ℤ[X]} (ℓ : Labelling h) (Q : QuinticData h) {N : ℤ[X]}
    (hNm : N.Monic) (ℓN : Labelling N)
    (hrootN : ∀ z, (N.map (Int.castRingHom ℂ)).IsRoot z ↔ ∃ i, (gC ℓ Q i).IsRoot z)
    (hdisj : ∀ i i' z, (gC ℓ Q i).IsRoot z → (gC ℓ Q i').IsRoot z → i = i')
    (hsepg : ∀ i, (gC ℓ Q i).Separable) (co : Fin N.natDegree → Fin h.natDegree)
    (hco : ∀ t, (gC ℓ Q (co t)).IsRoot (ℓN t)) (i : Fin h.natDegree) :
    (Finset.univ.filter fun t => co t = i).card = 5 := by
  classical
  have hmapC : N.map (Int.castRingHom ℂ) = (fQ N).map (algebraMap ℚ ℂ) := by
    rw [fQ, Polynomial.map_map]; rfl
  have hinj : Set.InjOn (fun t : Fin N.natDegree => (ℓN t : ℂ))
      (Finset.univ.filter fun t => co t = i) := fun t _ t' _ htt =>
    ℓN.injective (Subtype.ext htt)
  have himg : (Finset.univ.filter fun t => co t = i).image (fun t => (ℓN t : ℂ)) =
      (gC ℓ Q i).roots.toFinset := by
    ext z
    rw [Finset.mem_image, Multiset.mem_toFinset, mem_roots (gC_monic ℓ Q i).ne_zero]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_filter] at ht
      rw [← ht.2]; exact hco t
    · intro hz
      have hzN : (N.map (Int.castRingHom ℂ)).IsRoot z := (hrootN z).2 ⟨i, hz⟩
      have hzr : z ∈ (fQ N).rootSet ℂ := by
        rw [mem_rootSet]
        refine ⟨(hNm.map _).ne_zero, ?_⟩
        rw [aeval_def, eval₂_eq_eval_map, ← hmapC]; exact hzN
      obtain ⟨t, ht⟩ := ℓN.surjective ⟨z, hzr⟩
      refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by rw [ht]⟩
      apply hdisj _ _ z _ hz
      have := hco t
      rwa [ht] at this
  rw [← Finset.card_image_of_injOn hinj, himg, Multiset.toFinset_card_of_nodup
    (nodup_roots (hsepg i)), IsAlgClosed.card_roots_eq_natDegree, natDegree_gC]

end GaloisGroups.E2E.NumberTheoryProg

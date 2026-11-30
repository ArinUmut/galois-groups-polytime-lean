import GaloisGroups.E2E.NumberTheoryProg.P12Correct3

/-!
# Proposition 1.2: correctness of the steps after the quintic (main theorem)
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory

variable {O : GOracle}

/-- The polynomial `f` returned by the labelled resolvent and its labels: from
`F = ∏_m (X - v_m)` with distinct `v_m = Φ(decode m)`, a labelling `ℓ_F m = v_m`. -/
theorem f_labelling {k : ℕ} (F : ℤ[X]) (v : Fin (5 ^ k) → ℂ)
    (hF : F.map (Int.castRingHom ℂ) = ∏ m, (X - C (v m))) (hv : Function.Injective v) :
    ∃ (hn : F.natDegree = 5 ^ k) (ℓF : Labelling F), F.Monic ∧ (fQ F).Separable ∧
      (∀ m, (ℓF m : ℂ) = v (Fin.cast hn m)) := by
  classical
  have hmon : (F.map (Int.castRingHom ℂ)).Monic := by
    rw [hF]; exact monic_prod_of_monic _ _ fun m _ => monic_X_sub_C _
  have hFm : F.Monic := monic_of_injective (RingHom.injective_int _) hmon
  have hn : F.natDegree = 5 ^ k := by
    have := congrArg natDegree hF
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _),
      natDegree_prod_of_monic _ _ fun m _ => monic_X_sub_C _] at this
    simpa using this
  have hmapC : F.map (Int.castRingHom ℂ) = (fQ F).map (algebraMap ℚ ℂ) := by
    rw [fQ, Polynomial.map_map]; rfl
  have hsepC : (F.map (Int.castRingHom ℂ)).Separable := by
    rw [hF]
    exact (separable_prod_X_sub_C_iff' (s := Finset.univ) (f := v)).2
      (fun m _ m' _ hmm => hv hmm)
  have hsep : (fQ F).Separable := by
    rw [hmapC] at hsepC; exact (Polynomial.separable_map _).1 hsepC
  have hroot : ∀ m, v m ∈ (fQ F).rootSet ℂ := by
    intro m
    rw [mem_rootSet]
    refine ⟨(hFm.map _).ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, ← hmapC, hF, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
  let f0 : Fin F.natDegree → (fQ F).rootSet ℂ := fun m => ⟨v (Fin.cast hn m), hroot _⟩
  have hinj : Function.Injective f0 := fun m m' hmm =>
    Fin.cast_injective hn (hv (congrArg Subtype.val hmm))
  have hbij : Function.Bijective f0 := by
    refine (Fintype.bijective_iff_injective_and_card f0).2 ⟨hinj, ?_⟩
    rw [Fintype.card_fin, natCard_rootSet_eq hsep hFm]
  exact ⟨hn, Equiv.ofBijective f0 hbij, hFm, hsep, fun m => rfl⟩

end GaloisGroups.E2E.NumberTheoryProg

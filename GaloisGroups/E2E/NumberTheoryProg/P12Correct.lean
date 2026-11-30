import GaloisGroups.E2E.NumberTheoryProg.P12Run1

/-!
# Proposition 1.2: correctness of `red12`, part 1

* `intPoly_eq_toPoly`; `N_map_eq`: the computed `N = intPoly (normPoly …)` is `∏_i g_i` over `ℂ`.
* `exists_coordOf`: every root of `N` is a root of exactly one `g_i` (its coordinate).
* `card_coord_eq_five`: five labels of `N` have coordinate `i`.
* `groups_facts`: the `j`-th entry of the group `i` is a label `< n` with coordinate `i`, and the
  entries are distinct.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core

theorem intPoly_eq_toPoly (l : List ℤ) : intPoly l = toPoly l := by
  ext n; rw [coeff_intPoly, coeff_toPoly]

variable {h : ℤ[X]} (ℓ : Labelling h) (Q : QuinticData h)

theorem N_map_eq (hh : h.Monic) (hsep : (fQ h).Separable) {Al : List ℤ} (hAl : Q.A = toPoly Al)
    {y : ℤ} (hy : Q.y = y) :
    (intPoly (normPoly (coeffs h) Al y)).map (Int.castRingHom ℂ) = ∏ i, gC ℓ Q i := by
  rw [intPoly_eq_toPoly, normPoly_spec (fun i => (ℓ i : ℂ)) (map_eq_prod_labels hh hsep ℓ) Al y]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gC, hAl, hy]

theorem evalC_eq (Al : List ℤ) (hAl : Q.A = toPoly Al) (z : ℂ) :
    (Q.A.map (Int.castRingHom ℂ)).eval z = evalC Al z := by
  rw [hAl]; rfl

theorem gC_root_iff (Al : List ℤ) (hAl : Q.A = toPoly Al) (i : Fin h.natDegree) (z : ℂ) :
    (gC ℓ Q i).IsRoot z ↔ evalC Al z + Q.y * ℓ i * z = 0 := by
  rw [IsRoot.def, eval_gC, evalC_eq Q Al hAl]

section Groups

variable {k n : ℕ}

/-- The `j`-th entry of a group of labels with coordinate `i`. -/
theorem groups_facts (co : Fin n → Fin k) (i : Fin k)
    (h5 : (Finset.univ.filter fun t => co t = i).card = 5) (j : Fin 5) :
    let g := ((List.finRange n).filter fun t => co t = i).map Fin.val
    g.length = 5 ∧ ∃ t : Fin n, g.getD j 0 = t ∧ co t = i := by
  classical
  intro g
  have hlen : g.length = 5 := by
    rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
      List.toFinset_filter, List.toFinset_finRange]
    simpa using h5
  refine ⟨hlen, ?_⟩
  have hj : (j : ℕ) < (((List.finRange n).filter fun t => co t = i)).length := by
    rw [← List.length_map (f := Fin.val)]; change (j : ℕ) < g.length; rw [hlen]; exact j.2
  refine ⟨((List.finRange n).filter fun t => co t = i)[(j : ℕ)]'hj, ?_, ?_⟩
  · simp only [g]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map]
  · have := List.getElem_mem hj
    rw [List.mem_filter] at this
    simpa using this.2

theorem groups_inj (co : Fin n → Fin k) (i : Fin k)
    (h5 : (Finset.univ.filter fun t => co t = i).card = 5) {j j' : Fin 5}
    (hjj : (((List.finRange n).filter fun t => co t = i).map Fin.val).getD j 0 =
      (((List.finRange n).filter fun t => co t = i).map Fin.val).getD j' 0) : j = j' := by
  classical
  have hlen := (groups_facts co i h5 j).1
  have hnd : (((List.finRange n).filter fun t => co t = i).map Fin.val).Nodup :=
    ((List.nodup_finRange n).filter _).map Fin.val_injective
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact j.2),
    List.getD_eq_getElem _ _ (by rw [hlen]; exact j'.2)] at hjj
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hjj)

end Groups

end GaloisGroups.E2E.NumberTheoryProg

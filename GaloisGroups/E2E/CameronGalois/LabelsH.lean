import Mathlib
import GaloisGroups.E2E.CameronGalois.Steps
import GaloisGroups.E2E.CameronGalois.ExprsTop

/-!
# Labels of the roots of a resolvent from approximations

An integer polynomial `H` with `H = ∏_j (X - v_j)` over `ℂ` (`v` injective) is monic of degree `N`,
separable over `ℚ`, and its roots are labelled by `j ↦ v_j` (`labelOfProd`); approximations `b`
satisfying `ApproxLabels b v` label the roots in the sense of `LabelledBy` (`labelledBy_of_approx`),
so `H` with `b` is a valid input of the WP-1 contracts when `H` is irreducible.

* `univ_map_eq_finRange_map`; `thetaFun`, `etaFun`, `uFun` (the expression families as functions on
  `Fin N`) and their stability in the form of `LabelledResolventSpec` (`thetaFun_stable`, …).
-/

namespace GaloisGroups

open Polynomial Equiv

section ProdLabels

variable {H : ℤ[X]} {N : ℕ} {v : Fin N → ℂ}

theorem map_fQ_of_prod (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (v j))) :
    (E2E.fQ H).map (algebraMap ℚ ℂ) = ∏ j, (X - C (v j)) := by
  rw [E2E.fQ, Polynomial.map_map]
  convert hH
  exact RingHom.ext_int _ _

theorem natDegree_of_prod (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (v j))) :
    H.natDegree = N := by
  have h := congrArg natDegree hH
  rw [natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)),
    natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _] at h
  simpa using h

theorem monic_of_prod (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (v j))) : H.Monic := by
  have hm : (H.map (Int.castRingHom ℂ)).Monic := hH ▸ monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  exact monic_of_injective (RingHom.injective_int _) hm

theorem separable_of_prod (hv : Function.Injective v)
    (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (v j))) : (E2E.fQ H).Separable :=
  (separable_map (algebraMap ℚ ℂ)).1 (by rw [map_fQ_of_prod hH]; exact separable_prod_X_sub_C_iff.2 hv)

/-- The labelling `j ↦ v_j` of the roots of `H`. -/
noncomputable def labelOfProd (hv : Function.Injective v)
    (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (v j))) : E2E.Labelling H :=
  (finCongr (natDegree_of_prod hH)).trans (prodLabel (E2E.fQ H) v hv (map_fQ_of_prod hH))

theorem labelOfProd_apply (hv : Function.Injective v)
    (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (v j))) (i : Fin H.natDegree) :
    (labelOfProd hv hH i : ℂ) = v (finCongr (natDegree_of_prod hH) i) :=
  rfl

theorem labelledBy_of_approx (hv : Function.Injective v)
    (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (v j))) {b : List (ℚ × ℚ)}
    (hb : E2E.ApproxLabels b v) : E2E.LabelledBy (E2E.fQ H) b (labelOfProd hv hH) := by
  refine ⟨hb.1.trans (natDegree_of_prod hH).symm, fun i j hij => ?_⟩
  rw [labelOfProd_apply, labelOfProd_apply]
  exact hb.2 _ _ fun h => hij ((finCongr (natDegree_of_prod hH)).injective h)

end ProdLabels

theorem univ_map_eq_finRange_map {N : ℕ} {β : Type*} (g : Fin N → β) :
    (Finset.univ : Finset (Fin N)).val.map g = ((List.finRange N).map g : Multiset β) := by
  rw [Fin.univ_val_map, List.ofFn_eq_map]

variable {f : ℤ[X]} (ℓ : E2E.Labelling f) {Γ : SimpleGraph (Fin f.natDegree)}
  (S : ProductStructure Γ)

/-- `j ↦ θ̂_{e(j)}`. -/
noncomputable def thetaFun (c₀ : ℕ) (j : Fin (S.r * S.m)) : MvPolynomial (Fin f.natDegree) ℤ :=
  thetaExpr S c₀ (blockEnum S j)

/-- `c ↦ η̂_c`. -/
noncomputable def etaFun (c₀ c₁ : ℕ) (c : Fin S.r) : MvPolynomial (Fin f.natDegree) ℤ :=
  etaExpr S c₀ c₁ c

/-- `j ↦ û_{e(j)}`. -/
noncomputable def uFun (c₀ c₁ : ℕ) (l : ℤ) (j : Fin (S.r * 2)) : MvPolynomial (Fin f.natDegree) ℤ :=
  uExpr S c₀ c₁ l (uEnum S.r j)

variable (hinj : Function.Injective S.toPerm)
  (hle : galPermGroup (E2E.fQ f) ℂ ℓ ≤ S.toPerm.range)

include hinj hle in
theorem thetaFun_stable (c₀ : ℕ) : ∀ π ∈ E2E.GalLab f ℓ,
    (Finset.univ.val.map fun j => E2E.exprVal ℓ (MvPolynomial.rename π (thetaFun S c₀ j))) =
      Finset.univ.val.map fun j => E2E.exprVal ℓ (thetaFun S c₀ j) := by
  intro π hπ
  have h := thetaList_stable ℓ S hinj hle c₀ π hπ
  simp only [thetaList, List.map_map] at h
  rw [univ_map_eq_finRange_map, univ_map_eq_finRange_map]
  exact h

variable {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf (E2E.fQ f) ℂ ℓ S c₀))
  (hc₁ : Function.Injective (etaOf (E2E.fQ f) ℂ ℓ S c₀ c₁))

include hinj hle hc₀ in
theorem etaFun_stable : ∀ π ∈ E2E.GalLab f ℓ,
    (Finset.univ.val.map fun j => E2E.exprVal ℓ (MvPolynomial.rename π (etaFun S c₀ c₁ j))) =
      Finset.univ.val.map fun j => E2E.exprVal ℓ (etaFun S c₀ c₁ j) := by
  intro π hπ
  have h := etaList_stable (c₁ := c₁) ℓ S hinj hle hc₀ π hπ
  simp only [etaList, List.map_map] at h
  rw [univ_map_eq_finRange_map, univ_map_eq_finRange_map]
  exact h

include hinj hle hc₀ hc₁ in
theorem uFun_stable (l : ℤ) : ∀ π ∈ E2E.GalLab f ℓ,
    (Finset.univ.val.map fun j => E2E.exprVal ℓ (MvPolynomial.rename π (uFun S c₀ c₁ l j))) =
      Finset.univ.val.map fun j => E2E.exprVal ℓ (uFun S c₀ c₁ l j) := by
  intro π hπ
  have h := uList_stable ℓ S hinj hle hc₀ hc₁ l π hπ
  simp only [uList, List.map_map] at h
  rw [univ_map_eq_finRange_map, univ_map_eq_finRange_map]
  exact h

end GaloisGroups

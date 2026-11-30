import Mathlib
import GaloisGroups.E2E.CameronGalois.Exprs
import GaloisGroups.E2E.CameronGalois.TopGalois

/-!
# Integral expressions for `η_c` and `u_{c,±}` (§3.3, Lemma 3.6)

* `etaExpr c = ∑_x ∑_{j=1}^{2m} c₁^j θ̂_{c,x}^j`, with value `η_c` (`aeval_etaExpr`); `etaList`;
  `etaList_stable`.
* `sqrtDExpr c = ∏_{x<y} (θ̂_{c,y} - θ̂_{c,x})`, with value `√D_c`;
  `uExpr l (c, ε) = η̂_c + ε λ √D̂_c`, with value `u_{c,ε}` (`aeval_uExpr`); `signEnum`, `uEnum`
  (an enumeration of `[r] × {±1}`), `uList`, `uList_stable`.
-/

namespace GaloisGroups

open Polynomial Finset Equiv

variable {f : ℤ[X]} (ℓ : E2E.Labelling f) {Γ : SimpleGraph (Fin f.natDegree)}
  (S : ProductStructure Γ)

/-- `η̂_c = ∑_x ∑_{j=1}^{2m} c₁^j θ̂_{c,x}^j`. -/
noncomputable def etaExpr (c₀ c₁ : ℕ) (c : Fin S.r) : MvPolynomial (Fin f.natDegree) ℤ :=
  ∑ x : Fin S.m, ∑ j ∈ Icc 1 (2 * S.m), MvPolynomial.C ((c₁ : ℤ) ^ j) * thetaExpr S c₀ (c, x) ^ j

open Classical in
theorem aeval_etaExpr {c₀ : ℕ} (hc₀ : Function.Injective (thetaOf (E2E.fQ f) ℂ ℓ S c₀)) (c₁ : ℕ)
    (c : Fin S.r) : valL ℓ (etaExpr S c₀ c₁ c) = etaOf (E2E.fQ f) ℂ ℓ S c₀ c₁ c := by
  rw [valL, etaExpr, etaOf, phi, ThetaOf,
    Finset.sum_image fun a _ b _ h => (Prod.ext_iff.1 (hc₀ h)).2, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := aeval_thetaExpr ℓ S c₀ (c, x)
  simp only [valL] at h
  simp [h]

/-- The list `(η̂_c)_c`. -/
noncomputable def etaList (c₀ c₁ : ℕ) : List (MvPolynomial (Fin f.natDegree) ℤ) :=
  (List.finRange S.r).map (etaExpr S c₀ c₁)

/-- `√D̂_c = ∏_{x<y} (θ̂_{c,y} - θ̂_{c,x})`. -/
noncomputable def sqrtDExpr (c₀ : ℕ) (c : Fin S.r) : MvPolynomial (Fin f.natDegree) ℤ :=
  sqrtD fun x => thetaExpr S c₀ (c, x)

/-- `u_{c,ε} = η̂_c + ε λ √D̂_c`. -/
noncomputable def uExpr (c₀ c₁ : ℕ) (l : ℤ) (p : Fin S.r × ℤˣ) : MvPolynomial (Fin f.natDegree) ℤ :=
  etaExpr S c₀ c₁ p.1 + MvPolynomial.C ((p.2 : ℤ) * l) * sqrtDExpr S c₀ p.1

/-- The two signs. -/
def signEnum : Fin 2 ≃ ℤˣ where
  toFun i := if i = 0 then 1 else -1
  invFun u := if u = 1 then 0 else 1
  left_inv i := by fin_cases i <;> simp
  right_inv u := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- The enumeration of the `2r` symbols `[r] × {±1}`. -/
def uEnum (r : ℕ) : Fin (r * 2) ≃ Fin r × ℤˣ :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) signEnum)

/-- The list `(û_{e(i)})_{i < 2r}`. -/
noncomputable def uList (c₀ c₁ : ℕ) (l : ℤ) : List (MvPolynomial (Fin f.natDegree) ℤ) :=
  (List.finRange (S.r * 2)).map fun i => uExpr S c₀ c₁ l (uEnum S.r i)

variable (hinj : Function.Injective S.toPerm)
  (hle : galPermGroup (E2E.fQ f) ℂ ℓ ≤ S.toPerm.range)
  {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf (E2E.fQ f) ℂ ℓ S c₀))
  (hc₁ : Function.Injective (etaOf (E2E.fQ f) ℂ ℓ S c₀ c₁))

theorem aeval_sqrtDExpr (c : Fin S.r) :
    valL ℓ (sqrtDExpr S c₀ c) = (coordSetting (E2E.fQ f) ℂ ℓ S hinj hle hc₀ hc₁).sqrtDc c := by
  rw [valL, sqrtDExpr, CoordSetting.sqrtDc, sqrtD, sqrtD, map_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [map_sub, ← valL, ← valL, aeval_thetaExpr, aeval_thetaExpr]
  rfl

theorem aeval_uExpr (l : ℤ) (p : Fin S.r × ℤˣ) :
    valL ℓ (uExpr S c₀ c₁ l p) = (coordSetting (E2E.fQ f) ℂ ℓ S hinj hle hc₀ hc₁).u l p := by
  rw [valL, uExpr, map_add, map_mul, MvPolynomial.aeval_C,
    show MvPolynomial.aeval (labelRoot (E2E.fQ f) ℂ ℓ) (etaExpr S c₀ c₁ p.1) =
      valL ℓ (etaExpr S c₀ c₁ p.1) from rfl,
    show MvPolynomial.aeval (labelRoot (E2E.fQ f) ℂ ℓ) (sqrtDExpr S c₀ p.1) =
      valL ℓ (sqrtDExpr S c₀ p.1) from rfl,
    aeval_etaExpr ℓ S hc₀, aeval_sqrtDExpr ℓ S hinj hle hc₀ hc₁, CoordSetting.u]
  simp only [eq_intCast, Int.cast_mul]
  rfl

include hinj hle hc₀ in
/-- The values of `η̂` are permuted by `G`. -/
theorem etaList_stable :
    ∀ π ∈ E2E.GalLab f ℓ,
      ((etaList S c₀ c₁).map fun Ej => E2E.exprVal ℓ (MvPolynomial.rename π Ej) : Multiset ℂ) =
        ((etaList S c₀ c₁).map (E2E.exprVal ℓ) : Multiset ℂ) := by
  rintro _ ⟨σ, rfl⟩
  simp only [etaList, List.map_map]
  have key : ((fun Ej => E2E.exprVal ℓ (MvPolynomial.rename (galPerm (E2E.fQ f) ℂ ℓ σ) Ej)) ∘
      etaExpr S c₀ c₁) =
      (E2E.exprVal ℓ ∘ etaExpr S c₀ c₁) ∘ (rhoOf (E2E.fQ f) ℂ ℓ S hinj hle σ).right := by
    funext c
    simp only [Function.comp_apply]
    rw [exprVal_eq, aeval_rename_galPerm, aeval_etaExpr ℓ S hc₀, exprVal_eq,
      aeval_etaExpr ℓ S hc₀]
    congr 1
    exact (etaOf_smul (E2E.fQ f) ℂ ℓ S hinj hle c₀ c₁ σ c).symm
  rw [key, multiset_map_comp_perm]

include hinj hle hc₀ hc₁ in
/-- The values of `û` are permuted by `G`. -/
theorem uList_stable (l : ℤ) :
    ∀ π ∈ E2E.GalLab f ℓ,
      ((uList S c₀ c₁ l).map fun Ej => E2E.exprVal ℓ (MvPolynomial.rename π Ej) : Multiset ℂ) =
        ((uList S c₀ c₁ l).map (E2E.exprVal ℓ) : Multiset ℂ) := by
  rintro _ ⟨σ, rfl⟩
  set D := coordSetting (E2E.fQ f) ℂ ℓ S hinj hle hc₀ hc₁
  set e : Perm (Fin (S.r * 2)) :=
    (uEnum S.r).trans ((SWr.symHom S.r (Wr.signHom S.m S.r (D.ρ σ))).trans (uEnum S.r).symm)
  simp only [uList, List.map_map]
  have key : ((fun Ej => E2E.exprVal ℓ (MvPolynomial.rename (galPerm (E2E.fQ f) ℂ ℓ σ) Ej)) ∘
      fun i => uExpr S c₀ c₁ l (uEnum S.r i)) =
      (E2E.exprVal ℓ ∘ fun i => uExpr S c₀ c₁ l (uEnum S.r i)) ∘ e := by
    funext i
    simp only [Function.comp_apply]
    rw [exprVal_eq, aeval_rename_galPerm, aeval_uExpr ℓ S hinj hle hc₀ hc₁, exprVal_eq,
      aeval_uExpr ℓ S hinj hle hc₀ hc₁]
    congr 1
    refine (D.u_smul l σ _).trans ?_
    congr 1
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, SWr.symHom_apply]
  rw [key, multiset_map_comp_perm]

end GaloisGroups

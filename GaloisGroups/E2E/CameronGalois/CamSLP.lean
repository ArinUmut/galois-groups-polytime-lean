import Mathlib
import GaloisGroups.E2E.CameronGalois.SLPBuild
import GaloisGroups.E2E.Interface.Contracts2
import GaloisGroups.E2E.CameronGalois.LabelsH

/-!
# The expressions of Algorithm 3.7 as straight-line programs

The coordinate numbers `θ_{c,x}`, `η_c`, `√D_c`, `u_{c,±}` (§3.3, Lemma 3.6) as expression trees
compiled to straight-line programs, built along their formulas from the structure `S`:

* `wList S q`: the members of `W_q` (`mem_wList`, `wList_nodup`);
* `thetaT`, `etaT`, `sqrtDT`, `uT` and `thetaSLP`, `etaSLP`, `uSLP` (indexed as `thetaFun`, `etaFun`,
  `uFun`);
* `toMvPolynomial_thetaSLP`, `toMvPolynomial_etaSLP`, `toMvPolynomial_uSLP`: their polynomials are
  `thetaFun`, `etaFun`, `uFun`, so the value lemmas of `Exprs`, `ExprsTop`, `LabelsH` apply
  (`slpVal_thetaSLP`, …, `slpVal_relabel_thetaSLP`, …).
-/

namespace GaloisGroups

open Polynomial Finset E2E

variable {f : ℤ[X]} {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)

/-- The members of `W_q`, in increasing order. -/
def wList (q : Fin S.r × Fin S.m) : List (Fin f.natDegree) :=
  (List.finRange f.natDegree).filter fun ω => decide (q.2 ∈ (S.ι ω q.1).1)

theorem mem_wList {q : Fin S.r × Fin S.m} {ω : Fin f.natDegree} : ω ∈ wList S q ↔ ω ∈ S.Wf q := by
  rw [wList, List.mem_filter, ProductStructure.mem_Wf]
  simp only [List.mem_finRange, true_and, decide_eq_true_eq]
  rfl

theorem wList_nodup (q : Fin S.r × Fin S.m) : (wList S q).Nodup :=
  (List.nodup_finRange _).filter _

theorem toFinset_wList (q : Fin S.r × Fin S.m) : (wList S q).toFinset = S.Wf q := by
  ext ω
  rw [List.mem_toFinset, mem_wList]

theorem sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ → M) :
    ∑ j ∈ Icc 1 N, g j = ((List.range N).map fun j => g (j + 1)).sum := by
  have h1 : ∑ j ∈ Icc 1 N, g j = ∑ j ∈ range N, g (j + 1) := by
    refine (Finset.sum_nbij' (fun j => j + 1) (fun j => j - 1) (fun j hj => ?_) (fun j hj => ?_)
      (fun j _ => by simp) (fun j hj => ?_) (fun _ _ => rfl)).symm
    · simp only [mem_range, mem_Icc] at hj ⊢
      omega
    · simp only [mem_range, mem_Icc] at hj ⊢
      omega
    · simp only [mem_Icc] at hj ⊢
      omega
  rw [h1, Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

theorem sum_univ_eq_sum_finRange {M : Type*} [AddCommMonoid M] (m : ℕ) (g : Fin m → M) :
    ∑ x, g x = ((List.finRange m).map g).sum := by
  rw [Finset.sum_eq_multiset_sum, Fin.univ_val_map, List.ofFn_eq_map, Multiset.sum_coe]

theorem prod_univ_eq_prod_finRange {M : Type*} [CommMonoid M] (m : ℕ) (g : Fin m → M) :
    ∏ x, g x = ((List.finRange m).map g).prod := by
  rw [Finset.prod_eq_multiset_prod, Fin.univ_val_map, List.ofFn_eq_map, Multiset.prod_coe]

/-- `θ̂_{c,x} = ∑_{ω ∈ W_{c,x}} ∑_{j=1}^{2n} c₀^j X_ω^j`. -/
def thetaT (c₀ : ℕ) (q : Fin S.r × Fin S.m) : SExpr f.natDegree :=
  SExpr.sumE ((wList S q).map fun ω => SExpr.sumE ((List.range (2 * f.natDegree)).map fun j =>
    .mul (.const ((c₀ : ℤ) ^ (j + 1))) (SExpr.powE (.var ω) (j + 1))))

theorem eval_thetaT (c₀ : ℕ) (q : Fin S.r × Fin S.m) :
    (thetaT S c₀ q).eval MvPolynomial.X = thetaExpr S c₀ q := by
  rw [thetaExpr, ← toFinset_wList, List.sum_toFinset _ (wList_nodup S q), thetaT,
    SExpr.eval_sumE, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun ω _ => ?_
  simp only [Function.comp_apply, SExpr.eval_sumE, List.map_map]
  rw [sum_Icc_eq_sum_range]
  apply congrArg List.sum
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, SExpr.eval, SExpr.eval_powE, eq_intCast]

/-- `η̂_c = ∑_x ∑_{j=1}^{2m} c₁^j θ̂_{c,x}^j`. -/
def etaT (c₀ c₁ : ℕ) (c : Fin S.r) : SExpr f.natDegree :=
  SExpr.sumE ((List.finRange S.m).map fun x => SExpr.sumE ((List.range (2 * S.m)).map fun j =>
    .mul (.const ((c₁ : ℤ) ^ (j + 1))) (SExpr.powE (thetaT S c₀ (c, x)) (j + 1))))

theorem eval_etaT (c₀ c₁ : ℕ) (c : Fin S.r) :
    (etaT S c₀ c₁ c).eval MvPolynomial.X = etaExpr S c₀ c₁ c := by
  rw [etaExpr, sum_univ_eq_sum_finRange, etaT, SExpr.eval_sumE, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, SExpr.eval_sumE, List.map_map]
  rw [sum_Icc_eq_sum_range]
  apply congrArg List.sum
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, SExpr.eval, SExpr.eval_powE, eq_intCast, eval_thetaT]

/-- `√D̂_c = ∏_{x<y} (θ̂_{c,y} - θ̂_{c,x})`. -/
def sqrtDT (c₀ : ℕ) (c : Fin S.r) : SExpr f.natDegree :=
  SExpr.prodE ((List.finRange S.m).map fun i =>
    SExpr.prodE (((List.finRange S.m).filter fun j => decide (i < j)).map fun j =>
      .sub (thetaT S c₀ (c, j)) (thetaT S c₀ (c, i))))

theorem eval_sqrtDT (c₀ : ℕ) (c : Fin S.r) :
    (sqrtDT S c₀ c).eval MvPolynomial.X = sqrtDExpr S c₀ c := by
  rw [sqrtDExpr, sqrtD, prod_univ_eq_prod_finRange, sqrtDT, SExpr.eval_prodE, List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, SExpr.eval_prodE, List.map_map]
  have hIoi : Ioi i = ((List.finRange S.m).filter fun j => decide (i < j)).toFinset := by
    ext j
    simp
  rw [hIoi, List.prod_toFinset _ ((List.nodup_finRange _).filter _)]
  apply congrArg List.prod
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, SExpr.eval, eval_thetaT]

/-- `û_{c,ε} = η̂_c + ε λ √D̂_c`. -/
def uT (c₀ c₁ : ℕ) (l : ℤ) (p : Fin S.r × ℤˣ) : SExpr f.natDegree :=
  .add (etaT S c₀ c₁ p.1) (.mul (.const ((p.2 : ℤ) * l)) (sqrtDT S c₀ p.1))

theorem eval_uT (c₀ c₁ : ℕ) (l : ℤ) (p : Fin S.r × ℤˣ) :
    (uT S c₀ c₁ l p).eval MvPolynomial.X = uExpr S c₀ c₁ l p := by
  simp [uT, uExpr, SExpr.eval, eval_etaT, eval_sqrtDT, eq_intCast]

/-- The program of `θ̂_{e(j)}`. -/
def thetaSLP (c₀ : ℕ) (j : Fin (S.r * S.m)) : SLP f.natDegree := (thetaT S c₀ (blockEnum S j)).toSLP

/-- The program of `η̂_c`. -/
def etaSLP (c₀ c₁ : ℕ) (c : Fin S.r) : SLP f.natDegree := (etaT S c₀ c₁ c).toSLP

/-- The program of `û_{e(j)}`. -/
def uSLP (c₀ c₁ : ℕ) (l : ℤ) (j : Fin (S.r * 2)) : SLP f.natDegree :=
  (uT S c₀ c₁ l (uEnum S.r j)).toSLP

theorem toMvPolynomial_thetaSLP (c₀ : ℕ) (j : Fin (S.r * S.m)) :
    (thetaSLP S c₀ j).toMvPolynomial = thetaFun S c₀ j := by
  rw [thetaSLP, SExpr.toMvPolynomial_toSLP, eval_thetaT]
  rfl

theorem toMvPolynomial_etaSLP (c₀ c₁ : ℕ) (c : Fin S.r) :
    (etaSLP S c₀ c₁ c).toMvPolynomial = etaFun S c₀ c₁ c := by
  rw [etaSLP, SExpr.toMvPolynomial_toSLP, eval_etaT]
  rfl

theorem toMvPolynomial_uSLP (c₀ c₁ : ℕ) (l : ℤ) (j : Fin (S.r * 2)) :
    (uSLP S c₀ c₁ l j).toMvPolynomial = uFun S c₀ c₁ l j := by
  rw [uSLP, SExpr.toMvPolynomial_toSLP, eval_uT]
  rfl

variable (ℓ : Labelling f)

theorem slpVal_thetaSLP (c₀ : ℕ) (j : Fin (S.r * S.m)) :
    slpVal ℓ (thetaSLP S c₀ j) = exprVal ℓ (thetaFun S c₀ j) := by
  rw [slpVal_eq_exprVal, toMvPolynomial_thetaSLP]

theorem slpVal_etaSLP (c₀ c₁ : ℕ) (c : Fin S.r) :
    slpVal ℓ (etaSLP S c₀ c₁ c) = exprVal ℓ (etaFun S c₀ c₁ c) := by
  rw [slpVal_eq_exprVal, toMvPolynomial_etaSLP]

theorem slpVal_uSLP (c₀ c₁ : ℕ) (l : ℤ) (j : Fin (S.r * 2)) :
    slpVal ℓ (uSLP S c₀ c₁ l j) = exprVal ℓ (uFun S c₀ c₁ l j) := by
  rw [slpVal_eq_exprVal, toMvPolynomial_uSLP]

theorem slpVal_relabel_thetaSLP (c₀ : ℕ) (j : Fin (S.r * S.m)) (π : Equiv.Perm (Fin f.natDegree)) :
    slpVal ℓ ((thetaSLP S c₀ j).relabel π) = exprVal ℓ (MvPolynomial.rename π (thetaFun S c₀ j)) := by
  rw [slpVal_relabel_eq_exprVal_rename, toMvPolynomial_thetaSLP]

theorem slpVal_relabel_etaSLP (c₀ c₁ : ℕ) (c : Fin S.r) (π : Equiv.Perm (Fin f.natDegree)) :
    slpVal ℓ ((etaSLP S c₀ c₁ c).relabel π) =
      exprVal ℓ (MvPolynomial.rename π (etaFun S c₀ c₁ c)) := by
  rw [slpVal_relabel_eq_exprVal_rename, toMvPolynomial_etaSLP]

theorem slpVal_relabel_uSLP (c₀ c₁ : ℕ) (l : ℤ) (j : Fin (S.r * 2))
    (π : Equiv.Perm (Fin f.natDegree)) :
    slpVal ℓ ((uSLP S c₀ c₁ l j).relabel π) =
      exprVal ℓ (MvPolynomial.rename π (uFun S c₀ c₁ l j)) := by
  rw [slpVal_relabel_eq_exprVal_rename, toMvPolynomial_uSLP]

end GaloisGroups

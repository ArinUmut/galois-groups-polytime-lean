import Mathlib
import GaloisGroups.E2E.Interface.Contracts
import GaloisGroups.E2E.CameronGalois.Instance
import GaloisGroups.E2E.CameronGalois.CoordResolvents

/-!
# Integral expressions for the coordinate numbers (§3.3, inventory C.9)

The algorithm computes `θ_{c,x}` as the value at the labelled roots of the integral polynomial
expression `θ̂_{c,x} = ∑_{ω ∈ W_{c,x}} ∑_{j=1}^{2n} c₀^j X_ω^j ∈ ℤ[X_1, …, X_n]` (`thetaExpr`), and
passes such expressions to the contracts `SymPolySpec` and `ResolventOrbitsSpec` of WP-1. Here:

* `exprVal_eq`: the value of an expression at the complex labels is the image of its value at the
  roots in the splitting field `L`;
* `aeval_rename_galPerm`: for `π = galPerm σ ∈ G`, renaming the variables by `π` applies `σ`;
* `aeval_thetaExpr`, `exprVal_thetaExpr`: `θ̂_{c,x}` evaluates to `θ_{c,x}`;
* `thetaList`: the list `(θ̂_{e(i)})_{i < rm}` for the enumeration `e = finProdFinEquiv.symm` of
  `[r] × [m]`; `thetaList_stable`: its multiset of values is `G`-stable, the hypothesis of
  `SymPolySpec`.
-/

namespace GaloisGroups

open Polynomial Finset Equiv

/-- A ring homomorphism commutes with evaluating an integral expression. -/
theorem ringHom_aeval_int {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B) {ι : Type*} (v : ι → A) (E : MvPolynomial ι ℤ) :
    φ (MvPolynomial.aeval v E) = MvPolynomial.aeval (fun i => φ (v i)) E := by
  induction E using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, eq_intCast, map_intCast]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {f : ℤ[X]} (ℓ : E2E.Labelling f)

/-- The value of an integral expression at the roots in the splitting field. -/
noncomputable def valL (E : MvPolynomial (Fin f.natDegree) ℤ) : (E2E.fQ f).SplittingField :=
  MvPolynomial.aeval (labelRoot (E2E.fQ f) ℂ ℓ) E

theorem exprVal_eq (E : MvPolynomial (Fin f.natDegree) ℤ) :
    E2E.exprVal ℓ E = algebraMap (E2E.fQ f).SplittingField ℂ (valL ℓ E) := by
  rw [valL, ringHom_aeval_int]
  unfold E2E.exprVal
  congr 2
  funext i
  exact (algebraMap_splittingFieldLabel (E2E.fQ f) ℂ ℓ i).symm

theorem aeval_rename_galPerm (σ : (E2E.fQ f).Gal) (E : MvPolynomial (Fin f.natDegree) ℤ) :
    valL ℓ (MvPolynomial.rename (galPerm (E2E.fQ f) ℂ ℓ σ) E) = σ (valL ℓ E) := by
  rw [valL, valL, MvPolynomial.aeval_rename]
  change _ = (σ : (E2E.fQ f).SplittingField →+* (E2E.fQ f).SplittingField)
    (MvPolynomial.aeval (labelRoot (E2E.fQ f) ℂ ℓ) E)
  rw [ringHom_aeval_int]
  congr 2
  funext i
  exact splittingFieldLabel_galPerm (E2E.fQ f) ℂ ℓ σ i

variable {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)

/-- `θ̂_{c,x} = ∑_{ω ∈ W_{c,x}} ∑_{j=1}^{2n} c₀^j X_ω^j`. -/
noncomputable def thetaExpr (c₀ : ℕ) (q : Fin S.r × Fin S.m) : MvPolynomial (Fin f.natDegree) ℤ :=
  ∑ i ∈ S.Wf q, ∑ j ∈ Icc 1 (2 * f.natDegree),
    MvPolynomial.C ((c₀ : ℤ) ^ j) * MvPolynomial.X i ^ j

open Classical in
theorem aeval_thetaExpr (c₀ : ℕ) (q : Fin S.r × Fin S.m) :
    valL ℓ (thetaExpr S c₀ q) = thetaOf (E2E.fQ f) ℂ ℓ S c₀ q := by
  rw [valL, thetaExpr, thetaOf, phi, WL,
    Finset.sum_image fun a _ b _ h => labelRoot_injective (E2E.fQ f) ℂ ℓ h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem exprVal_thetaExpr (c₀ : ℕ) (q : Fin S.r × Fin S.m) :
    E2E.exprVal ℓ (thetaExpr S c₀ q) =
      algebraMap (E2E.fQ f).SplittingField ℂ (thetaOf (E2E.fQ f) ℂ ℓ S c₀ q) := by
  rw [exprVal_eq, aeval_thetaExpr]

/-- The enumeration of `[r] × [m]` used for lists. -/
def blockEnum (S : ProductStructure Γ) : Fin (S.r * S.m) ≃ Fin S.r × Fin S.m :=
  finProdFinEquiv.symm

/-- The list `(θ̂_{e(i)})_{i < rm}`. -/
noncomputable def thetaList (c₀ : ℕ) : List (MvPolynomial (Fin f.natDegree) ℤ) :=
  (List.finRange (S.r * S.m)).map fun i => thetaExpr S c₀ (blockEnum S i)

theorem multiset_map_comp_perm {N : ℕ} {β : Type*} (g : Fin N → β) (e : Perm (Fin N)) :
    ((List.finRange N).map (g ∘ e) : Multiset β) = ((List.finRange N).map g : Multiset β) := by
  have h : ∀ h' : Fin N → β, ((List.finRange N).map h' : Multiset β) =
      (Finset.univ : Finset (Fin N)).val.map h' := fun h' => by
    rw [Fin.univ_val_map, List.ofFn_eq_map]
  rw [h, h, ← Multiset.map_map]
  congr 1
  have h2 := Finset.map_val e.toEmbedding (Finset.univ : Finset (Fin N))
  rw [Finset.map_univ_equiv] at h2
  exact h2.symm

variable (hinj : Function.Injective S.toPerm) (hle : galPermGroup (E2E.fQ f) ℂ ℓ ≤ S.toPerm.range)

include hinj hle in
/-- **The values of `θ̂` are permuted by `G`**: the hypothesis of `SymPolySpec` for `thetaList`. -/
theorem thetaList_stable (c₀ : ℕ) :
    ∀ π ∈ E2E.GalLab f ℓ,
      ((thetaList S c₀).map fun Ej => E2E.exprVal ℓ (MvPolynomial.rename π Ej) : Multiset ℂ) =
        ((thetaList S c₀).map (E2E.exprVal ℓ) : Multiset ℂ) := by
  rintro _ ⟨σ, rfl⟩
  set w := rhoOf (E2E.fQ f) ℂ ℓ S hinj hle σ
  set e : Perm (Fin (S.r * S.m)) :=
    (blockEnum S).trans ((Wr.blockHom S.m S.r w).trans (blockEnum S).symm)
  simp only [thetaList, List.map_map]
  have key : ((fun Ej => E2E.exprVal ℓ (MvPolynomial.rename (galPerm (E2E.fQ f) ℂ ℓ σ) Ej)) ∘
      fun i => thetaExpr S c₀ (blockEnum S i)) =
      (E2E.exprVal ℓ ∘ fun i => thetaExpr S c₀ (blockEnum S i)) ∘ e := by
    funext i
    simp only [Function.comp_apply]
    rw [exprVal_eq, aeval_rename_galPerm, aeval_thetaExpr,
      ← thetaOf_smul (E2E.fQ f) ℂ ℓ S hinj hle, exprVal_thetaExpr]
    congr 2
    simp [e, w, Wr.blockHom_apply]
  rw [key, multiset_map_comp_perm]

end GaloisGroups

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.MellinSemiInv
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.IncidenceDistinct

/-!
# The three-piece `V`-stabilizer and squarefree resolvent separation

`GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.ThreePieceStab`

This module formalizes `prop:three-piece` of `research/paper_m8/sec_levi.tex` together with the
squarefree resolvent separation of Route I (`research/m8_closure/M8_Primitive_FP_Closure.md`,
Lemma 1.2 and Theorem 1.3).

The three pieces are

* `Θ_af`, the degree-1 antiflag / non-isotropic separator (`thetaAf` in the linear and `AS G3`
  cases, `thetaAfUni` in the unitary case),
* `J_η`, the degree-3 Frobenius separator (`jPoly`), and
* `P_1^{(m)}`, the Levi–Mellin diagonal separator (`p1m`, from `MellinSemiInv`).

## Main results

* `permRename`, `stabSubgroup`: the permutation action of `Equiv.Perm ι` on `MvPolynomial ι R`
  and the stabilizer of a polynomial.
* `mem_stabSubgroup_thetaAf_iff`: `Stab(Θ_af) = U⁺` at the level of the antisymmetric pair
  `(P₀, H₀)`: a permutation fixes `Θ_af = X_{P₀} + 2∑_{P∈H₀} X_P` iff it fixes `P₀` and
  permutes `H₀`.
* `mem_stabSubgroup_thetaAfUni_iff`: `Stab(Θ_af) = U⁺` for the non-isotropic separator
  `Θ_af = ∑_{Q∈S₀} X_Q`: a permutation fixes it iff it permutes `S₀`.
* `map_sum_submodule`, `sum_map_eq_of_mem_iff`: the bridge from point sets to the subspaces
  they span: a linear equivalence permuting a family of subspaces fixes their sum.
* `jMonomial`, `jPoly`: the monomials and the polynomial `J_ξ = ∑_{v,λ} X_{[e₀+λv]} X_{[e₀+ξλv]}²`.
* `isHomogeneous_jPoly`: `J_ξ` is homogeneous of degree `3`.
* `rename_leviVar_jPoly`, `rename_frobVar_jPoly`: `U`-invariance and
  `φ · J_ξ = J_{φ ξ}`.
* `jMonomial_injective`, `support_jPoly_disjoint`, `jPoly_ne_of_ne`: the monomials of `J_ξ` are
  indexed injectively by `R × C`, and `J_ξ`, `J_ξ'` have disjoint supports for `ξ ≠ ξ'`.
* `not_dvd_pow_sub_one_linear`, `not_dvd_pow_sub_one_unitary`: the order arithmetic
  `|C| ∤ p^j - 1` in the linear (`|C| = p^f - 1`) and unitary (`|C| = q₀ + 1`) settings.
* `linePoly_smul_ne`: distinct `θ^κ` have no proportional linear factors when `θ` has exact
  order `m` and `m ∤ κ - 1` (`prop:three-piece`(c2)).
* `pow_pow_injective_of_coprime`, `beta_ne`: injectivity of `z ↦ z^{p^r}` on `m`-th roots of
  unity, hence `β₁ ≠ β₂` for distinct Levi cosets (`prop:three-piece`(c3)).
* `prod_X_sub_C_ne`, `p1m_root_separation`, `exists_separating_assignment`: the root
  separation and the existence of a separating assignment (`prop:three-piece`(c4)).
* `eq_coset_iff_fixes`: a general group lemma: the stabilizer of a tuple is a subgroup `V`, and
  two elements give the same tuple exactly on the same left coset of `V`.
* `threePiece_stabilizer`: `prop:three-piece`(d): the three pieces together separate exactly the
  cosets of `V = U⁺ ∩ U ∩ ⋂ V_m`.
* `resolvent`, `separable_resolvent_iff`, `separable_resolvent_of_coset_reps`: the resolvent
  `R_V(X) = ∏_{aV} (X - (a·Θ_V)(α))` is squarefree precisely when the values separate the
  cosets of `V`.

## References

* `research/paper_m8/sec_levi.tex`, `prop:three-piece`.
* `research/m8_closure/M8_Primitive_FP_Closure.md`, Lemma 1.2 and Theorem 1.3 (Stage 4).
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.LeviMellin

open Finset
open scoped BigOperators Pointwise

/-! ## 1. The permutation action on multivariate polynomials -/

section PermAction

variable {ι : Type*} {R : Type*} [CommSemiring R]

/-- The action of a permutation of the variable set on multivariate polynomials. -/
def permRename (e : Equiv.Perm ι) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  MvPolynomial.rename e

@[simp]
theorem permRename_apply (e : Equiv.Perm ι) (p : MvPolynomial ι R) :
    permRename e p = MvPolynomial.rename e p := rfl

theorem permRename_one (p : MvPolynomial ι R) : permRename (1 : Equiv.Perm ι) p = p := by
  simp [permRename]

theorem permRename_mul (e d : Equiv.Perm ι) (p : MvPolynomial ι R) :
    permRename (e * d) p = permRename e (permRename d p) := by
  simp only [permRename_apply]
  rw [MvPolynomial.rename_rename d e p]
  congr 1

theorem permRename_inv (e : Equiv.Perm ι) (p : MvPolynomial ι R) :
    permRename e⁻¹ (permRename e p) = p := by
  rw [← permRename_mul, inv_mul_cancel, permRename_one]

/-- The stabilizer of a multivariate polynomial under permutations of its variables. -/
def stabSubgroup (p : MvPolynomial ι R) : Subgroup (Equiv.Perm ι) where
  carrier := {e | permRename e p = p}
  one_mem' := permRename_one p
  mul_mem' := by
    intro e d he hd
    exact (permRename_mul e d p).trans (by rw [hd, he])
  inv_mem' := by
    intro e he
    have h := congrArg (permRename (R := R) e⁻¹) he
    rw [← permRename_mul, inv_mul_cancel, permRename_one] at h
    exact h.symm

@[simp]
theorem mem_stabSubgroup {p : MvPolynomial ι R} {e : Equiv.Perm ι} :
    e ∈ stabSubgroup p ↔ permRename e p = p := Iff.rfl

end PermAction

/-! ## 2. Piece 1: the antiflag and non-isotropic separators `Θ_af` -/

section Theta

variable {ι : Type*} [DecidableEq ι]

/-- `Θ_af = X_{P₀} + 2 ∑_{P ∈ H₀} X_P` in the linear and `AS G3` cases. -/
def thetaAf (P0 : ι) (H0 : Finset ι) : MvPolynomial ι ℤ :=
  MvPolynomial.X P0 + 2 * ∑ P ∈ H0, MvPolynomial.X P

theorem thetaAf_rename (e : Equiv.Perm ι) (P0 : ι) (H0 : Finset ι) :
    permRename e (thetaAf P0 H0)
      = MvPolynomial.X (e P0) + 2 * ∑ P ∈ H0, MvPolynomial.X (e P) := by
  have h2 : permRename e (2 : MvPolynomial ι ℤ) = 2 := by
    simpa using MvPolynomial.rename_C (R := ℤ) e (2 : ℤ)
  rw [thetaAf, map_add, map_mul, map_sum, h2]
  simp

theorem eval_thetaAf (x : ι → ℤ) (P0 : ι) (H0 : Finset ι) :
    MvPolynomial.eval x (thetaAf P0 H0) = x P0 + 2 * ∑ P ∈ H0, x P := by
  rw [thetaAf, map_add, map_mul, map_sum]
  simp

theorem eval_indicator_thetaAf (Q : ι) (P0 : ι) (H0 : Finset ι) :
    MvPolynomial.eval (fun P => if P = Q then (1 : ℤ) else 0) (thetaAf P0 H0)
      = (if P0 = Q then 1 else 0) + 2 * (if Q ∈ H0 then 1 else 0) := by
  rw [eval_thetaAf]
  rw [show (∑ P ∈ H0, (if P = Q then (1 : ℤ) else 0)) = if Q ∈ H0 then 1 else 0 from
    Finset.sum_ite_eq' H0 Q fun _ => 1]

/-- The stabilizer of `Θ_af` in the antiflag setting: a permutation fixes `Θ_af` exactly when
it fixes `P₀` and permutes `H₀`.  This is the polynomial core of `prop:three-piece`(a). -/
theorem mem_stabSubgroup_thetaAf_iff (P0 : ι) (H0 : Finset ι) (hP0 : P0 ∉ H0)
    (e : Equiv.Perm ι) :
    e ∈ stabSubgroup (thetaAf P0 H0) ↔ e P0 = P0 ∧ ∀ P, P ∈ H0 ↔ e P ∈ H0 := by
  constructor
  · intro he
    have heq : permRename e (thetaAf P0 H0) = thetaAf P0 H0 := he
    have hinv : ∀ Q : ι,
        MvPolynomial.eval (fun P => if P = Q then (1 : ℤ) else 0) (thetaAf P0 H0)
          = MvPolynomial.eval (fun P => if P = e Q then (1 : ℤ) else 0) (thetaAf P0 H0) := by
      intro Q
      have h := congrArg (MvPolynomial.eval (fun P => if P = e Q then (1 : ℤ) else 0)) heq
      rw [permRename_apply, MvPolynomial.eval_rename] at h
      rw [show ((fun P => if P = e Q then (1 : ℤ) else 0) ∘ e)
          = fun P => if P = Q then 1 else 0 from
        funext fun P => by simp only [Function.comp_apply, e.injective.eq_iff]] at h
      exact h
    have hA : e P0 = P0 := by
      have h0 := hinv P0
      rw [eval_indicator_thetaAf, eval_indicator_thetaAf, if_pos rfl, if_neg hP0] at h0
      by_cases h1 : P0 = e P0
      · exact h1.symm
      · rw [if_neg h1] at h0
        by_cases h2 : e P0 ∈ H0
        · rw [if_pos h2] at h0
          omega
        · rw [if_neg h2] at h0
          omega
    have hB : H0.image e = H0 := by
      have hsub : H0.image e ⊆ H0 := by
        intro Q hQ
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        have h1 := hinv P
        rw [eval_indicator_thetaAf, eval_indicator_thetaAf, if_pos hP] at h1
        have hPne : P0 ≠ P := fun h => hP0 (h ▸ hP)
        rw [if_neg hPne] at h1
        have heP : P0 ≠ e P := by
          intro h
          apply hPne
          have hs : e.symm P0 = P0 := by
            have h2 := e.symm_apply_apply P0
            rwa [hA] at h2
          have h' : P0 = P := by
            have h2 := congrArg e.symm h
            rwa [hs, e.symm_apply_apply] at h2
          exact h'
        rw [if_neg heP] at h1
        by_cases h2 : e P ∈ H0
        · exact h2
        · rw [if_neg h2] at h1
          omega
      refine Finset.eq_of_subset_of_card_le hsub ?_
      exact (Finset.card_image_of_injective _ e.injective).ge
    refine ⟨hA, fun P => ⟨?_, ?_⟩⟩
    · intro hP
      rw [← hB]
      exact Finset.mem_image.mpr ⟨P, hP, rfl⟩
    · intro hP
      rw [← hB] at hP
      obtain ⟨Q, hQ, hQe⟩ := Finset.mem_image.mp hP
      rwa [e.injective hQe] at hQ
  · rintro ⟨hP, hH⟩
    show permRename e (thetaAf P0 H0) = thetaAf P0 H0
    have himg : H0.image e = H0 := by
      refine Finset.eq_of_subset_of_card_le ?_
        (le_of_eq (Finset.card_image_of_injective _ e.injective).symm)
      intro Q hQ
      obtain ⟨P, hP', rfl⟩ := Finset.mem_image.mp hQ
      exact (hH P).mp hP'
    rw [thetaAf_rename, hP,
      ← Finset.sum_image (g := e) (fun x _ y _ hxy => e.injective hxy), himg, thetaAf]

/-- `Θ_af = ∑_{Q ∈ S₀} X_Q` in the unitary case (`S₀ = S ∩ H₀`). -/
def thetaAfUni (S0 : Finset ι) : MvPolynomial ι ℤ :=
  ∑ Q ∈ S0, MvPolynomial.X Q

theorem thetaAfUni_rename (e : Equiv.Perm ι) (S0 : Finset ι) :
    permRename e (thetaAfUni S0) = ∑ Q ∈ S0, MvPolynomial.X (e Q) := by
  rw [thetaAfUni, map_sum]
  simp

theorem eval_thetaAfUni (x : ι → ℤ) (S0 : Finset ι) :
    MvPolynomial.eval x (thetaAfUni S0) = ∑ Q ∈ S0, x Q := by
  rw [thetaAfUni, map_sum]
  simp

theorem eval_indicator_thetaAfUni (Q : ι) (S0 : Finset ι) :
    MvPolynomial.eval (fun P => if P = Q then (1 : ℤ) else 0) (thetaAfUni S0)
      = if Q ∈ S0 then 1 else 0 := by
  rw [eval_thetaAfUni]
  rw [show (∑ P ∈ S0, (if P = Q then (1 : ℤ) else 0)) = if Q ∈ S0 then 1 else 0 from
    Finset.sum_ite_eq' S0 Q fun _ => 1]

/-- The stabilizer of the non-isotropic separator: a permutation fixes `Θ_af = ∑_{Q∈S₀} X_Q`
exactly when it permutes `S₀`.  Together with `map_sum_submodule` this gives
`Stab(Θ_af) = U⁺` in the unitary case. -/
theorem mem_stabSubgroup_thetaAfUni_iff (S0 : Finset ι) (e : Equiv.Perm ι) :
    e ∈ stabSubgroup (thetaAfUni S0) ↔ ∀ Q, Q ∈ S0 ↔ e Q ∈ S0 := by
  constructor
  · intro he Q
    have h := congrArg (MvPolynomial.eval (fun P => if P = e Q then (1 : ℤ) else 0)) he
    rw [permRename_apply, MvPolynomial.eval_rename] at h
    rw [show ((fun P => if P = e Q then (1 : ℤ) else 0) ∘ e)
        = fun P => if P = Q then 1 else 0 from
      funext fun P => by simp only [Function.comp_apply, e.injective.eq_iff],
      eval_indicator_thetaAfUni, eval_indicator_thetaAfUni] at h
    by_cases h1 : Q ∈ S0 <;> by_cases h2 : e Q ∈ S0 <;> simp_all
  · intro h
    show permRename e (thetaAfUni S0) = thetaAfUni S0
    have himg : S0.image e = S0 := by
      refine Finset.eq_of_subset_of_card_le ?_
        (le_of_eq (Finset.card_image_of_injective _ e.injective).symm)
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
      exact (h P).mp hP
    rw [thetaAfUni_rename, ← Finset.sum_image (g := e) (fun x _ y _ hxy => e.injective hxy),
      himg, thetaAfUni]

end Theta

/-! ## 3. From point sets to the subspaces they span -/

section SpanBridge

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The sum of a finite family of subspaces is carried to the sum of the images. -/
theorem map_sum_submodule (S0 : Finset (Submodule K V)) (a : V ≃ₗ[K] V) :
    (∑ Q ∈ S0, Q).map (a : V →ₗ[K] V) = ∑ Q ∈ S0, Q.map (a : V →ₗ[K] V) := by
  classical
  induction S0 using Finset.induction with
  | empty => simp
  | insert Q s hQ ih =>
      rw [Finset.sum_insert hQ, Finset.sum_insert hQ, Submodule.add_eq_sup,
        Submodule.add_eq_sup, Submodule.map_sup, ih]

/-- If a finite family of subspaces is permuted by a linear equivalence, the sum of the images is
the original sum. -/
theorem sum_map_eq_of_mem_iff (S0 : Finset (Submodule K V)) (a : V ≃ₗ[K] V)
    (h : ∀ Q, Q ∈ S0 ↔ Q.map (a : V →ₗ[K] V) ∈ S0) :
    ∑ Q ∈ S0, Q.map (a : V →ₗ[K] V) = ∑ Q ∈ S0, Q := by
  have himg : S0.image (fun Q => Q.map (a : V →ₗ[K] V)) = S0 := by
    refine Finset.eq_of_subset_of_card_le ?_
      (le_of_eq (Finset.card_image_of_injective _
        (Submodule.map_injective_of_injective a.injective)).symm)
    intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
    exact (h Q).mp hQ
  have h1 : (∑ x ∈ S0.image (fun Q => Q.map (a : V →ₗ[K] V)), id x)
      = ∑ x ∈ S0, x.map (a : V →ₗ[K] V) :=
    Finset.sum_image (f := id) (g := fun Q => Q.map (a : V →ₗ[K] V))
      (fun x _ y _ hxy => Submodule.map_injective_of_injective a.injective hxy)
  rw [himg] at h1
  exact h1.symm

/-- If a family of subspaces is permuted by `a` and sums to `H₀`, then `a` fixes `H₀`. -/
theorem map_sum_eq_of_mem_iff' (S0 : Finset (Submodule K V)) (a : V ≃ₗ[K] V)
    (h : ∀ Q, Q ∈ S0 ↔ Q.map (a : V →ₗ[K] V) ∈ S0) :
    (∑ Q ∈ S0, Q).map (a : V →ₗ[K] V) = ∑ Q ∈ S0, Q := by
  rw [map_sum_submodule, sum_map_eq_of_mem_iff S0 a h]

end SpanBridge

/-! ## 4. Piece 2: the degree-3 Frobenius separator `J_ξ` -/

section JPoly

variable {C R : Type*} [CommGroup C] [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]

/-- The exponent vector of the monomial `X_{[e₀+λv]} X_{[e₀+ξλv]}²`. -/
def jMonomial (ξ : C) (q : R × C) : R × C →₀ ℕ :=
  Finsupp.single q 1 + Finsupp.single (q.1, ξ * q.2) 2

/-- `J_ξ = ∑_{v,λ} X_{[e₀+λv]} X_{[e₀+ξλv]}²` of `prop:three-piece`(b). -/
def jPoly (ξ : C) : MvPolynomial (R × C) ℤ :=
  ∑ v : R, ∑ μ : C, MvPolynomial.X (v, μ) * MvPolynomial.X (v, ξ * μ) ^ 2

/-- `J_ξ` as a sum of its monomials. -/
theorem jPoly_eq_sum_monomial (ξ : C) :
    jPoly (R := R) ξ = ∑ q : R × C, MvPolynomial.monomial (jMonomial ξ q) 1 := by
  rw [jPoly, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ _ => ?_
  have hX : ∀ a : R × C, (MvPolynomial.X a : MvPolynomial (R × C) ℤ)
      = MvPolynomial.monomial (Finsupp.single a 1) 1 := by
    intro a
    simpa using MvPolynomial.X_pow_eq_monomial (R := ℤ) (n := a) (e := 1)
  rw [hX (v, μ), MvPolynomial.X_pow_eq_monomial (R := ℤ) (n := (v, ξ * μ)) (e := 2),
    MvPolynomial.monomial_mul_monomial, mul_one]
  rfl

/-- `J_ξ` is homogeneous of degree `3`. -/
theorem isHomogeneous_jPoly (ξ : C) : (jPoly (R := R) ξ).IsHomogeneous 3 := by
  rw [jPoly]
  refine MvPolynomial.IsHomogeneous.sum (Finset.univ : Finset R) _ _ fun v _ =>
    MvPolynomial.IsHomogeneous.sum (Finset.univ : Finset C) _ _ fun μ _ => ?_
  have h1 : (MvPolynomial.X (v, μ) : MvPolynomial (R × C) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X (R := ℤ) (v, μ)
  have h2 : (MvPolynomial.X (v, ξ * μ) : MvPolynomial (R × C) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X (R := ℤ) (v, ξ * μ)
  simpa using h1.mul (h2.pow 2)

/-- `J_ξ ≠ 0`. -/
theorem jPoly_ne_zero [Nonempty R] (ξ : C) : jPoly (R := R) ξ ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) h
  rw [jPoly] at h1
  simp at h1

/-- The monomial `X_{[e₀+λv]} X_{[e₀+ξλv]}²` determines both `ξ` and `(v, λ)`. -/
theorem jMonomial_eq_iff (ξ ξ' : C) (q q' : R × C) :
    jMonomial ξ q = jMonomial ξ' q' ↔ ξ = ξ' ∧ q = q' := by
  have hB : ∀ (ξ : C) (q : R × C), q = (q.1, ξ * q.2) ↔ ξ = 1 := by
    intro ξ q
    constructor
    · intro h
      have h2 : q.2 = ξ * q.2 := by simpa using congrArg Prod.snd h
      have h3 : (1 : C) * q.2 = ξ * q.2 := (one_mul q.2).trans h2
      exact (mul_right_cancel h3).symm
    · intro h
      ext
      · rfl
      · simp [h]
  constructor
  · intro h
    have h1 : (jMonomial ξ q) q = (jMonomial ξ' q') q := by rw [h]
    simp only [jMonomial, Finsupp.add_apply] at h1
    rw [Finsupp.single_eq_same] at h1
    rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply] at h1
    have hqq' : q = q' := by
      by_cases hξ : ξ = 1
      · rw [if_pos ((hB ξ q).mpr hξ).symm] at h1
        by_cases hb : q' = q
        · exact hb.symm
        · rw [if_neg hb] at h1
          by_cases hc : (q'.1, ξ' * q'.2) = q
          · rw [if_pos hc] at h1
            omega
          · rw [if_neg hc] at h1
            omega
      · rw [if_neg (fun hh => hξ ((hB ξ q).mp hh.symm))] at h1
        by_cases hb : q' = q
        · rw [if_pos hb] at h1
          by_cases hc : (q'.1, ξ' * q'.2) = q
          · rw [if_pos hc] at h1
            omega
          · rw [if_neg hc] at h1
            exact hb.symm
        · rw [if_neg hb] at h1
          split_ifs at h1 <;> omega
    have hq's : q' = q := hqq'.symm
    rw [hq's] at h1
    rw [if_pos rfl] at h1
    have hiff : (q.1, ξ * q.2) = q ↔ (q.1, ξ' * q.2) = q := by
      constructor <;> intro hh
      · by_cases hc : (q.1, ξ' * q.2) = q
        · exact hc
        · rw [if_pos hh, if_neg hc] at h1
          omega
      · by_cases hc : (q.1, ξ * q.2) = q
        · rw [if_pos hc, if_pos hh] at h1
          exact hc
        · rw [if_neg hc, if_pos hh] at h1
          omega
    by_cases hξ : ξ = 1
    · have hBq : (q.1, ξ * q.2) = q := ((hB ξ q).mpr hξ).symm
      have hB' : (q.1, ξ' * q.2) = q := hiff.mp hBq
      have hξ' : ξ' = 1 := (hB ξ' q).mp hB'.symm
      exact ⟨by rw [hξ, hξ'], hqq'⟩
    · have hBq : ¬ (q.1, ξ * q.2) = q := fun hh => hξ ((hB ξ q).mp hh.symm)
      have h' : jMonomial ξ q = jMonomial ξ' q := by rwa [hq's] at h
      have h2 : (jMonomial ξ q) (q.1, ξ * q.2) = (jMonomial ξ' q) (q.1, ξ * q.2) := by
        rw [h']
      rw [jMonomial, jMonomial, Finsupp.add_apply, Finsupp.add_apply] at h2
      simp only [Finsupp.single_eq_of_ne hBq, Finsupp.single_eq_same] at h2
      rw [Finsupp.single_apply] at h2
      simp only [zero_add] at h2
      have hBB : (q.1, ξ' * q.2) = (q.1, ξ * q.2) := by
        by_cases hh : (q.1, ξ' * q.2) = (q.1, ξ * q.2)
        · exact hh
        · rw [if_neg hh] at h2
          omega
      have h12 : ξ' * q.2 = ξ * q.2 := congrArg Prod.snd hBB
      exact ⟨mul_right_cancel h12.symm, hqq'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The monomials of `J_ξ` are indexed injectively by `R × C`. -/
theorem jMonomial_injective (ξ : C) : Function.Injective (jMonomial (R := R) ξ) := by
  intro q q' h
  exact (jMonomial_eq_iff ξ ξ q q').mp h |>.2

/-- The support of `J_ξ` is contained in the monomials `jMonomial ξ q`. -/
theorem support_jPoly_subset (ξ : C) :
    (jPoly (R := R) ξ).support ⊆ Finset.univ.image (jMonomial (R := R) ξ) := by
  intro M hM
  rw [jPoly_eq_sum_monomial] at hM
  obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.mp
    (MvPolynomial.support_sum (s := Finset.univ)
      (f := fun q : R × C => MvPolynomial.monomial (jMonomial ξ q) 1) hM)
  refine Finset.mem_image.mpr ⟨q, Finset.mem_univ q, ?_⟩
  have h2 : (MvPolynomial.monomial (jMonomial ξ q) (1 : ℤ)).support = {jMonomial ξ q} := by
    rw [MvPolynomial.support_monomial]
    simp
  rw [h2, Finset.mem_singleton] at hq
  exact hq.symm

/-- `J_ξ` and `J_ξ'` have disjoint monomial supports for `ξ ≠ ξ'`. -/
theorem support_jPoly_disjoint {ξ ξ' : C} (h : ξ ≠ ξ') :
    Disjoint (jPoly (R := R) ξ).support (jPoly (R := R) ξ').support := by
  rw [Finset.disjoint_left]
  intro M hM hM'
  obtain ⟨q, -, hq⟩ := Finset.mem_image.mp (support_jPoly_subset ξ hM)
  obtain ⟨q', -, hq'⟩ := Finset.mem_image.mp (support_jPoly_subset ξ' hM')
  exact h ((jMonomial_eq_iff ξ ξ' q q').mp (hq.trans hq'.symm)).1

/-- The support of a sum of monomials with pairwise distinct exponent vectors is the set of
those exponent vectors. -/
theorem support_sum_monomial {α : Type*} {s : Finset α} {f : α → R × C →₀ ℕ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    (∑ x ∈ s, MvPolynomial.monomial (f x) (1 : ℤ)).support = s.image f := by
  classical
  apply Finset.Subset.antisymm
  · intro M hM
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hM
    by_contra hnot
    apply hM
    apply Finset.sum_eq_zero
    intro x hx
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro hEq
    exact hnot (Finset.mem_image.mpr ⟨x, hx, hEq⟩)
  · intro M hM
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hM
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum]
    have hsum : (∑ y ∈ s, (MvPolynomial.monomial (f y) (1 : ℤ)).coeff (f x)) = 1 := by
      rw [Finset.sum_eq_single x]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro y hy hyx
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro hEq
        exact hyx (hf x hx y hy hEq.symm).symm
      · intro hx'
        exact absurd hx hx'
    rw [hsum]
    exact one_ne_zero

/-- The monomial index sets of `J_ξ` and `J_ξ'` are disjoint for `ξ ≠ ξ'`. -/
theorem jMonomial_image_disjoint {ξ ξ' : C} (h : ξ ≠ ξ') :
    Disjoint (Finset.univ.image (jMonomial (R := R) ξ))
      (Finset.univ.image (jMonomial (R := R) ξ')) := by
  rw [Finset.disjoint_left]
  intro M hM hM'
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hM
  obtain ⟨q', -, hq'⟩ := Finset.mem_image.mp hM'
  exact h ((jMonomial_eq_iff ξ ξ' q q').mp hq'.symm).1

set_option maxHeartbeats 1000000 in
/-- `J_ξ ≠ J_ξ'` for `ξ ≠ ξ'`. -/
theorem jPoly_ne_of_ne [Nonempty R] {ξ ξ' : C} (h : ξ ≠ ξ') :
    jPoly (R := R) ξ ≠ jPoly (R := R) ξ' := by
  intro heq
  have h1 : (jPoly (R := R) ξ).support = (jPoly (R := R) ξ').support :=
    congrArg MvPolynomial.support heq
  rw [jPoly_eq_sum_monomial, jPoly_eq_sum_monomial] at h1
  rw [support_sum_monomial (fun x _ y _ hxy => jMonomial_injective ξ hxy),
    support_sum_monomial (fun x _ y _ hxy => jMonomial_injective ξ' hxy)] at h1
  have hne : (Finset.univ.image (jMonomial (R := R) ξ)).Nonempty :=
    ⟨jMonomial ξ (Classical.arbitrary R, 1),
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨M, hM⟩ := hne
  have hM' : M ∈ Finset.univ.image (jMonomial (R := R) ξ') := h1 ▸ hM
  have hinter : M ∈ Finset.univ.image (jMonomial (R := R) ξ)
      ∩ Finset.univ.image (jMonomial (R := R) ξ') :=
    Finset.mem_inter.mpr ⟨hM, hM'⟩
  rw [Finset.disjoint_iff_inter_eq_empty.mp (jMonomial_image_disjoint h)] at hinter
  exact Finset.notMem_empty M hinter

/-- The degree-3 separator is invariant under the Levi action `(v, λ) ↦ (ρ v, λ c v)`. -/
theorem rename_leviVar_jPoly (ξ : C) (ρ : Equiv.Perm R) (c : R → C) :
    MvPolynomial.rename (leviVar ρ c) (jPoly (R := R) ξ) = jPoly (R := R) ξ := by
  conv_lhs => rw [jPoly_eq_sum_monomial]
  conv_rhs => rw [jPoly_eq_sum_monomial]
  rw [map_sum]
  have h : ∀ q : R × C,
      MvPolynomial.rename (leviVar ρ c)
          (MvPolynomial.monomial (jMonomial ξ q) (1 : ℤ))
        = MvPolynomial.monomial (jMonomial ξ (leviVar ρ c q)) (1 : ℤ) := by
    rintro ⟨v, μ⟩
    rw [MvPolynomial.rename_monomial]
    refine congrArg (fun s => (MvPolynomial.monomial s (1 : ℤ) : MvPolynomial (R × C) ℤ)) ?_
    rw [jMonomial, jMonomial, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single]
    simp only [leviVar_apply, Prod.fst, Prod.snd]
    rw [mul_assoc]
  simp only [h]
  exact Equiv.sum_comp (leviVar ρ c)
    (fun q => MvPolynomial.monomial (jMonomial ξ q) (1 : ℤ))

/-- Frobenius acts on the degree-3 separator by `ξ ↦ φ ξ`. -/
theorem rename_frobVar_jPoly (ξ : C) (ρ : Equiv.Perm R) (φ : C ≃* C) (c : R → C) :
    MvPolynomial.rename (frobVar ρ φ c) (jPoly (R := R) ξ) = jPoly (R := R) (φ ξ) := by
  conv_lhs => rw [jPoly_eq_sum_monomial]
  conv_rhs => rw [jPoly_eq_sum_monomial]
  rw [map_sum]
  have h : ∀ q : R × C,
      MvPolynomial.rename (frobVar ρ φ c)
          (MvPolynomial.monomial (jMonomial ξ q) (1 : ℤ))
        = MvPolynomial.monomial (jMonomial (φ ξ) (frobVar ρ φ c q)) (1 : ℤ) := by
    rintro ⟨v, μ⟩
    rw [MvPolynomial.rename_monomial]
    refine congrArg (fun s => (MvPolynomial.monomial s (1 : ℤ) : MvPolynomial (R × C) ℤ)) ?_
    rw [jMonomial, jMonomial, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single]
    simp only [frobVar_apply, Prod.fst, Prod.snd]
    rw [map_mul, mul_assoc]
  simp only [h]
  exact Equiv.sum_comp (frobVar ρ φ c)
    (fun q => MvPolynomial.monomial (jMonomial (φ ξ) q) (1 : ℤ))

/-- Iterated Frobenius acts by `ξ ↦ φ^[j] ξ` on `J_ξ`. -/
theorem rename_frobVar_iterate_jPoly (ξ : C) (ρ : Equiv.Perm R) (φ : C ≃* C)
    (c : R → C) (j : ℕ) :
    MvPolynomial.rename (((frobVar ρ φ c) : (R × C) → (R × C))^[j]) (jPoly (R := R) ξ)
      = jPoly (R := R) (φ^[j] ξ) := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
      have hcomp : ((frobVar ρ φ c : (R × C) → (R × C))^[j+1])
          = ((frobVar ρ φ c : (R × C) → (R × C))^[j]) ∘ (frobVar ρ φ c) :=
        Function.iterate_succ _ _
      rw [hcomp, ← MvPolynomial.rename_rename, rename_frobVar_jPoly,
        Function.iterate_succ_apply]
      exact ih (φ ξ)

end JPoly

/-! ## 5. Order arithmetic for the Frobenius orbit of `η` -/

section OrderArith

/-- In a group, `η ^ n = η` for `n ≥ 1` exactly when the order of `η` divides `n - 1`. -/
theorem eta_pow_eq_self_iff {C : Type*} [Group C] (η : C) {n : ℕ} (hn : 1 ≤ n) :
    η ^ n = η ↔ orderOf η ∣ n - 1 := by
  constructor
  · intro h
    have hp : η ^ n = η ^ (n - 1) * η := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hp] at h
    have h1 : η ^ (n - 1) = 1 := mul_right_cancel (h.trans (one_mul η).symm)
    exact orderOf_dvd_iff_pow_eq_one.mpr h1
  · intro h
    have h1 : η ^ (n - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [show n = (n - 1) + 1 by omega, pow_succ, h1, one_mul]

/-- `p ^ f - 1` never divides `p ^ j - 1` for `0 < j < f` (linear setting, `|C| = p ^ f - 1`). -/
theorem not_dvd_pow_sub_one_linear {p f j : ℕ} (hp : 1 < p) (hj : 0 < j) (hj' : j < f) :
    ¬ (p ^ f - 1) ∣ p ^ j - 1 := by
  intro h
  have hlt : p ^ j - 1 < p ^ f - 1 := by
    have h1 : p ^ j < p ^ f := (Nat.pow_lt_pow_iff_right hp).2 hj'
    have h2 : 0 < p ^ j := pow_pos (Nat.zero_lt_of_lt hp) j
    omega
  have hpos : 0 < p ^ j - 1 := by
    have h2 : 1 < p ^ j := Nat.one_lt_pow (by omega) hp
    omega
  have := Nat.le_of_dvd hpos h
  omega

/-- `q₀ + 1` never divides `p ^ r - 1` for `0 < r < 2 e₀` with `q₀ = p ^ e₀` (unitary setting,
`|C| = q₀ + 1`). -/
theorem not_dvd_pow_sub_one_unitary {p e0 r : ℕ} (hp : p.Prime) (he0 : 0 < e0)
    (hr : 0 < r) (hr' : r < 2 * e0) :
    ¬ (p ^ e0 + 1) ∣ p ^ r - 1 := by
  intro h
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ p ^ e0 := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e0 := Nat.pow_le_pow_right (by omega) (by omega)
  rcases lt_trichotomy r e0 with hrlt | hreq | hrgt
  · have hlt : p ^ r - 1 < p ^ e0 + 1 := by
      have h2 : p ^ r < p ^ e0 := (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).2 hrlt
      have h3 : 0 < p ^ r := pow_pos (by omega) r
      omega
    have hpos : 0 < p ^ r - 1 := by
      have h3 : 1 < p ^ r := Nat.one_lt_pow (by omega) (by omega : 1 < p)
      omega
    have := Nat.le_of_dvd hpos h
    omega
  · rw [hreq] at h
    have h2 : p ^ e0 + 1 ∣ 2 := by
      have h3 : p ^ e0 + 1 ∣ (p ^ e0 + 1) - (p ^ e0 - 1) :=
        Nat.dvd_sub (dvd_refl _) h
      rwa [show p ^ e0 + 1 - (p ^ e0 - 1) = 2 by omega] at h3
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  · obtain ⟨t, ht⟩ : ∃ t, r = e0 + t := ⟨r - e0, by omega⟩
    have ht0 : 0 < t := by omega
    have hte : t < e0 := by omega
    have h1 : p ^ t * (p ^ e0 + 1) - (p ^ t + 1) = p ^ r - 1 := by
      rw [ht, pow_add, mul_add, mul_one, mul_comm (p ^ t) (p ^ e0)]
      have hpos : 1 ≤ p ^ e0 * p ^ t :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
          (pow_ne_zero _ hp.ne_zero))
      omega
    have h2 : p ^ e0 + 1 ∣ p ^ t + 1 := by
      have hle : p ^ t + 1 ≤ p ^ t * (p ^ e0 + 1) := by
        calc p ^ t + 1 ≤ 2 * p ^ t := by
                have h3 : 1 ≤ p ^ t :=
                  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
                omega
            _ ≤ p ^ e0 * p ^ t := Nat.mul_le_mul_right _ hq2
            _ ≤ p ^ t * (p ^ e0 + 1) := by
                rw [mul_comm (p ^ e0) (p ^ t)]
                exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hsum : p ^ r - 1 + (p ^ t + 1) = p ^ t * (p ^ e0 + 1) := by omega
      have hd : p ^ e0 + 1 ∣ p ^ r - 1 + (p ^ t + 1) := by
        rw [hsum]
        exact dvd_mul_left _ _
      exact (Nat.dvd_add_iff_right h).mpr hd
    have hle : p ^ e0 + 1 ≤ p ^ t + 1 := Nat.le_of_dvd (by positivity) h2
    have hlt : p ^ t < p ^ e0 := (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).2 hte
    omega

/-- A generator of a finite abelian group has order the cardinality: `orderOf η = |C|` when
`η` generates `C`. -/
theorem orderOf_eq_card_of_generator {C : Type*} [CommGroup C] [Fintype C] {η : C}
    (h : ∀ z : C, z ∈ Subgroup.zpowers η) : orderOf η = Fintype.card C := by
  rw [← Nat.card_eq_fintype_card]
  exact orderOf_eq_card_of_forall_mem_zpowers h

/-- `η ^ p ^ j ≠ η` when `|C|` does not divide `p ^ j - 1` and `η` has order `|C|`. -/
theorem eta_pow_ne_of_not_dvd {C : Type*} [Group C] (η : C) {p j : ℕ} (hp : 0 < p)
    (hndvd : ¬ orderOf η ∣ p ^ j - 1) : η ^ p ^ j ≠ η := by
  intro h
  exact hndvd ((eta_pow_eq_self_iff η (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero j (by omega)))).mp h)

/-- Iterating `φ : z ↦ z ^ p` gives `φ^[j] z = z ^ p ^ j`. -/
theorem iterate_eq_pow {C : Type*} [Group C] (φ : C ≃* C) {p : ℕ}
    (hφ : ∀ z, φ z = z ^ p) (j : ℕ) (z : C) : φ^[j] z = z ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      have h1 : φ (φ^[j] z) = (φ^[j] z) ^ p := hφ _
      rw [h1, ih, ← pow_mul, pow_succ]

end OrderArith

/-! ## 6. The Frobenius orbit of `η` is nontrivial -/

section EtaOrbit

/-- In the linear setting (`|C| = p ^ f - 1`) the Frobenius orbit of a generator of `C` has no
repetition in `0 < j < f`. -/
theorem eta_pow_ne_linear {p f j : ℕ} (hp : 1 < p) (hj : 0 < j) (hj' : j < f)
    {C : Type*} [Group C] (η : C) (hη : orderOf η = p ^ f - 1) :
    η ^ p ^ j ≠ η := by
  apply eta_pow_ne_of_not_dvd η (by omega)
  rw [hη]
  exact not_dvd_pow_sub_one_linear hp hj hj'

/-- In the unitary setting (`|C| = q₀ + 1`, `q₀ = p ^ e₀`) the Frobenius orbit of a generator of
`C` has no repetition in `0 < r < 2 e₀`. -/
theorem eta_pow_ne_unitary {p e0 r : ℕ} (hp : p.Prime) (he0 : 0 < e0) (hr : 0 < r)
    (hr' : r < 2 * e0) {C : Type*} [Group C] (η : C) (hη : orderOf η = p ^ e0 + 1) :
    η ^ p ^ r ≠ η := by
  apply eta_pow_ne_of_not_dvd η hp.pos
  rw [hη]
  exact not_dvd_pow_sub_one_unitary hp he0 hr hr'

end EtaOrbit

/-! ## 7. Piece 3: linear factors of `F_θ` (`prop:three-piece`(c2)) -/

section LineFactors

variable {C R : Type*} [CommGroup C] [Fintype C] [Fintype R]

/-- The coefficient of a line form `L_{θ,v}` at one of its own points `(v, a)`. -/
theorem coeff_linePoly_single (θ : C →* ℂˣ) (v : R) (a : C) :
    (linePoly θ v).coeff (Finsupp.single (v, a) 1) = (((θ a : ℂˣ)) : ℂ)⁻¹ := by
  classical
  rw [linePoly, MvPolynomial.coeff_sum, Finset.sum_eq_single a]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_pos rfl, mul_one]
  · intro b _ hba
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_neg, mul_zero]
    intro hEq
    have h2 := congrArg (fun s : R × C →₀ ℕ => s (v, b)) hEq
    rw [Finsupp.single_eq_same, Finsupp.single_apply] at h2
    have h3 : (v, a) = (v, b) := by
      by_cases hh : (v, a) = (v, b)
      · exact hh
      · rw [if_neg hh] at h2
        exact absurd h2 one_ne_zero
    exact hba (Prod.ext_iff.mp h3).2.symm
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- A line form `L_{θ,v'}` has zero coefficient at points of a different line. -/
theorem coeff_linePoly_single_of_ne (θ : C →* ℂˣ) {v v' : R} (h : v ≠ v') (a : C) :
    (linePoly θ v').coeff (Finsupp.single (v, a) 1) = 0 := by
  classical
  rw [linePoly, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_neg, mul_zero]
  intro hEq
  have h2 := congrArg (fun s : R × C →₀ ℕ => s (v, a)) hEq
  rw [Finsupp.single_eq_same, Finsupp.single_apply] at h2
  have h3 : (v', b) = (v, a) := by
    by_cases hh : (v', b) = (v, a)
    · exact hh
    · rw [if_neg hh] at h2
      exact absurd h2.symm one_ne_zero
  exact h (Prod.ext_iff.mp h3).1.symm

/-- No linear factor of `F_θ` is a scalar multiple of a linear factor of `F_{θ^κ}` when `θ` has
exact order `m` at `η` and `m ∤ κ - 1`.  This is `prop:three-piece`(c2). -/
theorem linePoly_smul_ne {θ : C →* ℂˣ} {η : C} {m κ : ℕ} (hη : orderOf (θ η) = m)
    (hκ : ¬ m ∣ κ - 1) (v v' : R) (c : ℂ) :
    linePoly θ v ≠ MvPolynomial.C c * linePoly (θ ^ κ) v' := by
  intro h
  by_cases hv : v = v'
  · subst hv
    have h1 := congrArg (fun q : MvPolynomial (R × C) ℂ => q.coeff (Finsupp.single (v, 1) 1)) h
    rw [MvPolynomial.coeff_C_mul, coeff_linePoly_single, coeff_linePoly_single] at h1
    have hc : c = 1 := by
      have h1 := congrArg (fun q : MvPolynomial (R × C) ℂ => q.coeff (Finsupp.single (v, 1) 1)) h
      rw [MvPolynomial.coeff_C_mul, coeff_linePoly_single, coeff_linePoly_single] at h1
      simpa using h1.symm
    have h2 := congrArg (fun q : MvPolynomial (R × C) ℂ => q.coeff (Finsupp.single (v, η) 1)) h
    rw [MvPolynomial.coeff_C_mul, coeff_linePoly_single, coeff_linePoly_single, hc,
      one_mul] at h2
    have h3 : θ η = (θ η) ^ κ := by
      have h4 : ((θ η : ℂˣ) : ℂ) = (((θ ^ κ) η : ℂˣ) : ℂ) := inv_inj.mp h2
      have h5 : θ η = (θ ^ κ) η := Units.ext h4
      rwa [MonoidHom.pow_apply] at h5
    have h4 : (θ η) ^ (κ - 1) = 1 := by
      rcases Nat.eq_zero_or_pos κ with h0 | hpos
      · subst h0
        have h1 : θ η = 1 := by simpa using h3
        have h2 : orderOf (θ η) = 1 := by rw [h1]; exact orderOf_one
        rw [hη] at h2
        exfalso
        apply hκ
        rw [h2]
        exact one_dvd 0
      · have hsplit : (θ η) ^ κ = (θ η) ^ (κ - 1) * θ η := by
          rw [show κ = κ - 1 + 1 by omega]
          exact pow_succ _ _
        rw [hsplit] at h3
        exact mul_right_cancel (h3.symm.trans (one_mul _).symm)
    have h5 : orderOf (θ η) ∣ κ - 1 := orderOf_dvd_iff_pow_eq_one.mpr h4
    rw [hη] at h5
    exact hκ h5
  · have h1 := congrArg (fun q : MvPolynomial (R × C) ℂ => q.coeff (Finsupp.single (v, 1) 1)) h
    rw [MvPolynomial.coeff_C_mul, coeff_linePoly_single,
      coeff_linePoly_single_of_ne (θ ^ κ) hv 1, mul_zero] at h1
    exact (inv_ne_zero (Units.ne_zero (θ 1))) h1

end LineFactors

/-! ## 8. Piece 3: the scalar `β` and its injectivity (`prop:three-piece`(c3)) -/

section Beta

/-- On `m`-th roots of unity, `z ↦ z ^ p ^ r` is injective when `p` is coprime to `m`. -/
theorem pow_pow_injective_of_coprime {z w : ℂˣ} {m p r : ℕ} (hz : z ^ m = 1)
    (hw : w ^ m = 1) (hcop : Nat.Coprime p m) (h : z ^ p ^ r = w ^ p ^ r) : z = w := by
  have h1 : (z * w⁻¹) ^ (p ^ r) = 1 := by
    rw [mul_pow, h, inv_pow, mul_inv_cancel]
  have h2 : (z * w⁻¹) ^ m = 1 := by
    rw [mul_pow, hz, inv_pow, hw, inv_one, mul_one]
  have h3 : z * w⁻¹ = 1 :=
    GaloisGroups.E2E.Primitive.PaperCore.eq_one_of_pow_eq_one_of_coprime h2 h1
      (Nat.Coprime.pow_left _ hcop)
  rwa [mul_inv_eq_one] at h3

/-- `β₁ ≠ β₂` for `α₁ ≠ α₂`: the map `α ↦ (α C_r)^{p^r}` is injective on `m`-th roots of unity
when `p` is coprime to `m`.  This is the scalar statement behind `prop:three-piece`(c3). -/
theorem beta_ne {α₁ α₂ Cr : ℂˣ} {m p r : ℕ} (hα₁ : α₁ ^ m = 1) (hα₂ : α₂ ^ m = 1)
    (hCr : Cr ^ m = 1) (hcop : Nat.Coprime p m) (hα : α₁ ≠ α₂) :
    (α₁ * Cr) ^ p ^ r ≠ (α₂ * Cr) ^ p ^ r := by
  intro h
  have h1 : (α₁ * Cr) ^ m = 1 := by rw [mul_pow, hα₁, hCr, one_mul]
  have h2 : (α₂ * Cr) ^ m = 1 := by rw [mul_pow, hα₂, hCr, one_mul]
  have h' : α₁ * Cr = α₂ * Cr := pow_pow_injective_of_coprime h1 h2 hcop h
  exact hα (mul_right_cancel h')

end Beta

/-! ## 9. Piece 3: root separation (`prop:three-piece`(c4)) -/

section RootSeparation

/-- Two monic products of linear factors with different root sets are different: if `a i` is not
among the `b j`, then the product over `a` has a root that the product over `b` does not. -/
theorem prod_X_sub_C_ne {ι : Type*} [Fintype ι] (a b : ι → ℂ) (i : ι)
    (h : ∀ j, a i ≠ b j) :
    (∏ j, (Polynomial.X - Polynomial.C (a j))) ≠
      ∏ j, (Polynomial.X - Polynomial.C (b j)) := by
  intro heq
  have h1 : (∏ j, (Polynomial.X - Polynomial.C (a j))).eval (a i) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [heq, Polynomial.eval_prod] at h1
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h1
  exact h j (sub_eq_zero.mp hj)

/-- Root separation for the third piece: the `T`-polynomials of two distinct cosets have
different root multisets. -/
theorem p1m_root_separation {m : ℕ} [NeZero m] (β₁ β₂ : ℂˣ) (G : (ZMod m)ˣ → ℂ)
    (hβ₁ : β₁ ^ m = 1) (hβ₂ : β₂ ^ m = 1) (hβ : β₁ ≠ β₂)
    (h1 : G 1 ≠ 0) (hm : ∀ j, j ≠ 1 → G 1 ^ m ≠ G j ^ m) :
    (∏ j : (ZMod m)ˣ,
        (Polynomial.X - Polynomial.C (((β₁ : ℂ) ^ (j : ZMod m).val) * G j)))
      ≠ ∏ j : (ZMod m)ˣ,
        (Polynomial.X - Polynomial.C (((β₂ : ℂ) ^ (j : ZMod m).val) * G j)) := by
  apply prod_X_sub_C_ne
    (a := fun j : (ZMod m)ˣ => ((β₁ : ℂ) ^ (j : ZMod m).val) * G j)
    (b := fun j : (ZMod m)ˣ => ((β₂ : ℂ) ^ (j : ZMod m).val) * G j) 1
  have hval1 : ((1 : (ZMod m)ˣ) : ZMod m).val = 1 := by
    rw [Units.val_one]
    exact ZMod.val_one'' (by
      intro h
      apply hβ
      rw [h, pow_one] at hβ₁ hβ₂
      rw [hβ₁, hβ₂])
  intro j hij
  by_cases hj : j = 1
  · subst hj
    simp only [hval1, pow_one] at hij
    have hβ' : (β₁ : ℂ) = (β₂ : ℂ) := mul_right_cancel₀ (by exact_mod_cast h1) hij
    exact hβ (Units.ext hβ')
  · have hb1 : ((β₁ : ℂ)) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, hβ₁, Units.val_one]
    have hb2 : ((β₂ : ℂ)) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, hβ₂, Units.val_one]
    apply hm j hj
    have h3 := congrArg (fun x : ℂ => x ^ m) hij
    simp only [mul_pow] at h3
    rw [hval1, pow_one] at h3
    rw [hb1] at h3
    rw [← pow_mul, mul_comm ((j : ZMod m).val) m, pow_mul, hb2, one_pow] at h3
    simpa using h3

/-- A nonzero multivariate polynomial over `ℂ` has a nonzero value. -/
theorem exists_eval_ne_zero {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ x : σ → ℂ, MvPolynomial.eval x p ≠ 0 := by
  by_contra h
  apply hp
  rw [MvPolynomial.funext_iff]
  intro x
  have hx : ¬ MvPolynomial.eval x p ≠ 0 := by
    intro hne
    exact h ⟨x, hne⟩
  simpa using hx

/-- Existence of the separating assignment of `prop:three-piece`(c4): some `x` with
`G 1(x) ≠ 0` and `G 1(x)^m ≠ G j(x)^m` for all `j ≠ 1`. -/
theorem exists_separating_assignment {m : ℕ} [NeZero m] {σ : Type*} (G : (ZMod m)ˣ → MvPolynomial σ ℂ)
    (hG1 : G 1 ≠ 0) (hne : ∀ j, j ≠ 1 → G 1 ^ m ≠ G j ^ m) :
    ∃ x : σ → ℂ, MvPolynomial.eval x (G 1) ≠ 0 ∧
      ∀ j, j ≠ 1 →
        MvPolynomial.eval x (G 1) ^ m ≠ MvPolynomial.eval x (G j) ^ m := by
  classical
  have hH : G 1 * ∏ j ∈ Finset.univ.erase (1 : (ZMod m)ˣ), (G 1 ^ m - G j ^ m) ≠ 0 := by
    apply mul_ne_zero hG1
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (hne j (Finset.ne_of_mem_erase hj))
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hH
  rw [map_mul, map_prod] at hx
  refine ⟨x, left_ne_zero_of_mul hx, ?_⟩
  intro j hj
  have hmem : j ∈ Finset.univ.erase (1 : (ZMod m)ˣ) :=
    Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have h2 := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)) j hmem
  rw [map_sub, map_pow, map_pow] at h2
  exact sub_ne_zero.mp h2

end RootSeparation

/-! ## 10. The three pieces separate the cosets of `V` (`prop:three-piece`(d)) -/

section Assembly

/-- A general group lemma: if `V` is the stabilizer of `p₀`, then `a₁` and `a₂` give the same
image of `p₀` exactly when they lie in the same left coset of `V`. -/
theorem eq_coset_iff_act_eq {A : Type*} [Group A] {P : Type*} (act : A → P → P)
    (hact_mul : ∀ a b p, act (a * b) p = act a (act b p)) (hact_one : ∀ p, act 1 p = p)
    {V : Subgroup A} {p0 : P} (hstab : ∀ a, act a p0 = p0 ↔ a ∈ V) :
    ∀ a1 a2 : A, act a1 p0 = act a2 p0 ↔ a1 • (V : Set A) = a2 • (V : Set A) := by
  intro a1 a2
  constructor
  · intro h
    have h1 : act (a1⁻¹ * a2) p0 = p0 := by
      rw [hact_mul, ← h, ← hact_mul, inv_mul_cancel, hact_one]
    exact Iff.mpr (leftCoset_eq_iff V) ((hstab _).mp h1)
  · intro h
    have h1 : a1⁻¹ * a2 ∈ V := Iff.mp (leftCoset_eq_iff V) h
    have h2 : act (a1⁻¹ * a2) p0 = p0 := (hstab _).mpr h1
    calc act a1 p0 = act a1 (act (a1⁻¹ * a2) p0) := by rw [h2]
      _ = act (a1 * (a1⁻¹ * a2)) p0 := (hact_mul _ _ _).symm
      _ = act a2 p0 := by rw [show a1 * (a1⁻¹ * a2) = a2 from by group]

/-- `prop:three-piece`(d) in abstract form: if the pieces have stabilizers `S i` and
`V = ⋂ i, S i`, then an element fixes all pieces exactly when it lies in `V`, and two elements
give the same tuple exactly when they lie in the same coset of `V`. -/
theorem threePiece_stabilizer {A : Type*} [Group A] {P ι : Type*} (act : A → P → P)
    (hact_mul : ∀ a b p, act (a * b) p = act a (act b p)) (hact_one : ∀ p, act 1 p = p)
    (f : ι → P) (S : ι → Subgroup A) {V : Subgroup A}
    (hstab : ∀ a i, act a (f i) = f i ↔ a ∈ S i) (hV : V = ⨅ i, S i) :
    (∀ a, (∀ i, act a (f i) = f i) ↔ a ∈ V) ∧
      ∀ a1 a2, (∀ i, act a1 (f i) = act a2 (f i)) ↔
        a1 • (V : Set A) = a2 • (V : Set A) := by
  have htuple : ∀ a, (∀ i, act a (f i) = f i) ↔ a ∈ V := by
    intro a
    rw [hV, Subgroup.mem_iInf]
    exact ⟨fun h i => (hstab a i).mp (h i), fun h i => (hstab a i).mpr (h i)⟩
  have htuple' : ∀ a, (fun i => act a (f i)) = f ↔ a ∈ V := by
    intro a
    rw [funext_iff]
    exact htuple a
  refine ⟨htuple, ?_⟩
  have hfun := eq_coset_iff_act_eq
    (act := fun (a : A) (g : ι → P) (i : ι) => act a (g i))
    (fun a b g => by funext i; exact hact_mul a b (g i))
    (fun g => by funext i; exact hact_one (g i)) htuple'
  intro a1 a2
  exact ⟨fun h => (hfun a1 a2).mp (funext h), fun h i => congrFun ((hfun a1 a2).mpr h) i⟩

end Assembly

/-! ## 11. The squarefree resolvent `R_V(X)` -/

section Resolvent

/-- The resolvent `R_f(X) = ∏_{i ∈ s} (X - f i)`. -/
def resolvent {ι : Type*} (s : Finset ι) (f : ι → ℂ) : Polynomial ℂ :=
  ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))

theorem resolvent_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ) : resolvent s f ≠ 0 := by
  rw [resolvent]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

/-- The resolvent is separable exactly when the values are distinct on `s`. -/
theorem separable_resolvent_iff {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (resolvent s f).Separable ↔ ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j := by
  rw [resolvent]
  exact Polynomial.separable_prod_X_sub_C_iff'

/-- The resolvent has no repeated roots exactly when the values are distinct on `s`. -/
theorem roots_nodup_resolvent_iff {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (resolvent s f).roots.Nodup ↔ ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j := by
  rw [← separable_resolvent_iff,
    ← Polynomial.nodup_roots_iff_of_splits (resolvent_ne_zero s f) (IsAlgClosed.splits _)]

/-- If a value function on a set of coset representatives is constant on cosets and separates
distinct cosets, then the resolvent over the representatives is squarefree.  This is the `R_V(X)`
separation of Route I: distinct cosets of `V` give distinct roots. -/
theorem separable_resolvent_of_coset_reps {A : Type*} [Group A] {κ : Type*} [Fintype κ]
    (V : Subgroup A) (rep : κ → A) (hrep : ∀ i j : κ, rep i • (V : Set A) = rep j • V ↔ i = j)
    (Θ : A → ℂ) (hΘ : ∀ a b : A, Θ a = Θ b ↔ a • (V : Set A) = b • V) :
    (∏ i : κ, (Polynomial.X - Polynomial.C (Θ (rep i)))).Separable := by
  rw [Polynomial.separable_prod_X_sub_C_iff]
  intro i j hij
  exact (hrep i j).mp ((hΘ _ _).mp hij)

end Resolvent

end GaloisGroups.E2E.Primitive.PaperCore.LeviMellin

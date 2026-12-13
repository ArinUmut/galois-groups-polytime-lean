import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.LabelTransfer

/-!
# Generalized coset invariant transport and R3–R5 complexity bounds

`GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.CosetTransportAndBounds`

This module formalizes the algebraic core of `app_transfer.tex`
(`lem:tr-eval`, `lem:tr-cert`, `lem:tr-relation`, `lem:tr-match`, `lem:tr-invariance`,
`thm:tr-case3`, `lem:tr-align`) together with the R3–R5 numerical exponent bounds from
`app_frontend.tex` (`thm:fe-constructinv`, `prop:fe-engine`) and `app_classical.tex`
(`lem:cl-polar-pairs`):

1. **Rational expression & relation transport** (`lem:tr-eval`, `lem:tr-invariance`):
   Given a `K`-algebra embedding `ι : L →ₐ[K] L'` and an index relabeling bijection
   `ρ : Ω ≃ Ω'` (NOT assumed to be a field automorphism — resolving the V2 `B-02`
   distinction cleanly in Lean) with `β (ρ i) = ι (α i)`, we prove:
   * `tr_eval_rename`: `aeval β Θ = ι (aeval α (rename ρ.symm Θ))`;
   * `tr_eval_transported`: for any combinatorial isomorphism `φ : Ω ≃ Ω'` with
     `a₀ = φ⁻¹ ∘ ρ`, `aeval β (rename (φ a φ⁻¹) (rename φ Θ)) = ι (aeval α (rename (a₀⁻¹ * a) Θ))`;
   * `tr_relation_exact` and `tr_relation_stabilizer_iff`: exact transport of polynomial
     relations and their stabilizers;
   * `tr_invariance_poly` and `tr_invariance_pow`: invariance of polynomial identities and
     `p`-th power membership under `ι`.
2. **Exact certification modulo `p₀`** (`lem:tr-cert`, `lem:tr-relation`):
   Under a ring homomorphism `red : R →+* k` into an integral domain where the constant
   term `∏_{z ∈ E*} z` and discriminant `∏_{z ≠ z' ∈ E*} (z - z')` have nonzero images in `k`,
   `red` is injective on `E = {0} ∪ E*` with `red x = 0 ↔ x = 0`, and for any factor
   `R₀ = ∏_{u ∈ E₀} (X - C u)` with `E₀ ⊆ E` and any `v ∈ E`,
   `eval (red v) (R₀.map red) = 0 ↔ eval v R₀ = 0`.
3. **Minimal-polynomial Galois characterization & coset transport** (`lem:tr-match`,
   resolving V2 `B-02`):
   * `galois_eq_minpoly_rootSet`: in a normal extension `L / K`, if `G = Gal(L/K)` permutes
     `α : Ω → L`, `S ≤ G ≤ A`, and `Θ ∈ K[X_Ω]` separates `A / S` numerically at `α`, then
     `{a ∈ A | aeval (aeval α (rename a Θ)) (minpoly K (aeval α Θ)) = 0} = G`.
   * `coset_transport_general`: for any `φ : Ω ≃ Ω'` with `φ⁻¹ ∘ ρ ∈ A`, the coset test
     `C = {a' ∈ φ A φ⁻¹ | R₀(Θ_φ^{a'}(β)) = 0}` equals the nonempty left coset `ρ G φ⁻¹`,
     and for every `c₀ ∈ C`, `C c₀⁻¹ = ρ G ρ⁻¹` (`G_{p₀}`) and `c₀ ∘ φ ∈ ρ G`.
   * `coset_transport_minpoly_exact`: specializing to `φ = ρ` recovers `ρ G ρ⁻¹` directly
     from `R₀ = minpoly K (aeval α Θ)` and `Θ' = rename ρ Θ`, without ever assuming `ρ` is
     a field automorphism.
   * `coset_transport_mod_p0`: the residue-certified form of `lem:tr-match` modulo `p₀`.
4. **Verified R3–R5 numerical exponent inequalities**:
   * `prop:fe-engine`: `16.836829 + 2 * 19.673658 = 56.184145 < 57`, nonabelian exponents
     `10.524 + 2 * 19.9 < 51`, `15.7733 + 32 + 4 < 51.78`, log-base-3 integer bounds,
     and factorization dominance `57 < 12 * 8.836829 + 3 * 9.836829 = 135.552435 < 144`.
   * `lem:tr-align` (`thm:pa-small`): `2 * (8 + 2 * 8.836829 + 9.836829) = 71.020974 < 72`.
   * `thm:tr-case3`: sieve `X Λ log X` dominance over `n^8`, `p₀^{1/2} n^5`, `p₀ n^6`,
     `X n^{13/3}` and `X log² X`, plus log-base-12 integer bounds.
   * `lem:cl-polar-pairs`: `6 * 2 + 27 = 39 < 48 = 12 * 4`.
   * `thm:fe-constructinv`: `6 * ρ^2 * 36^ρ ≤ ρ * 144^ρ` for `ρ ≥ 5` and
     `2 * (ρ - 1) + (2 * m + 2) ≤ 2 * ρ * m` for `ρ, m ≥ 2`.

## References

* `research/paper_m8/app_transfer.tex`, `lem:tr-eval`, `lem:tr-cert`, `lem:tr-relation`,
  `lem:tr-match`, `lem:tr-invariance`, `thm:tr-case3`, `lem:tr-align`.
* `research/paper_m8/app_frontend.tex`, `thm:fe-constructinv`, `prop:fe-engine`.
* `research/paper_m8/app_classical.tex`, `lem:cl-polar-pairs`, `thm:as-polar`.
-/

set_option autoImplicit false

noncomputable section

open Finset
open scoped BigOperators
open GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer

namespace GaloisGroups.E2E.Primitive.PaperCore.DeepProofs

/-! ## 1. Transport of rational expressions, relations and field predicates (`lem:tr-eval`) -/

section RationalTransport

variable {K L L' Ω Ω' : Type*} [CommRing K] [CommRing L] [CommRing L']
  [Algebra K L] [Algebra K L']

/-- **`lem:tr-eval` (first identity)**: for a `K`-algebra map `ι : L →ₐ[K] L'` and an
index relabeling bijection `ρ : Ω ≃ Ω'` relating `α : Ω → L` and `β : Ω' → L'` by
`β j = ι (α (ρ⁻¹ j))`, evaluating `Θ ∈ K[X_{Ω'}]` at `β` equals
`ι (Θ^{ρ⁻¹}(α))`. Here `ρ` is purely a bijection of indices, not a field automorphism. -/
theorem tr_eval_rename (ι : L →ₐ[K] L') (ρ : Ω ≃ Ω') (α : Ω → L) (β : Ω' → L')
    (hβ : ∀ j : Ω', β j = ι (α (ρ.symm j))) (Θ : MvPolynomial Ω' K) :
    MvPolynomial.aeval β Θ =
      ι (MvPolynomial.aeval α (MvPolynomial.rename ρ.symm Θ)) := by
  rw [MvPolynomial.aeval_rename]
  have hcomp : β = fun j => ι ((α ∘ ρ.symm) j) := by
    funext j
    exact hβ j
  rw [hcomp, ← MvPolynomial.comp_aeval]
  rfl

/-- Equivalent forward form of `lem:tr-eval`: for `Θ ∈ K[X_Ω]`,
`aeval β (rename ρ Θ) = ι (aeval α Θ)`. -/
theorem tr_eval_rename_fwd (ι : L →ₐ[K] L') (ρ : Ω ≃ Ω') (α : Ω → L) (β : Ω' → L')
    (hβ : ∀ i : Ω, β (ρ i) = ι (α i)) (Θ : MvPolynomial Ω K) :
    MvPolynomial.aeval β (MvPolynomial.rename ρ Θ) = ι (MvPolynomial.aeval α Θ) := by
  rw [MvPolynomial.aeval_rename]
  have hcomp : β ∘ ρ = fun i => ι (α i) := by
    funext i
    exact hβ i
  rw [hcomp, ← MvPolynomial.comp_aeval]
  rfl

/-- **`lem:tr-match` evaluation identity** (`app_transfer.tex`, line 220):
for any combinatorial isomorphism `φ : Ω ≃ Ω'`, let `a₀ := ρ.trans φ.symm ∈ Perm Ω`
(representing `φ⁻¹ ∘ ρ`). For any `a : Perm Ω` and `a' := conjPerm φ a = φ a φ⁻¹`,
`Θ_φ^{a'}(β) = ι (Θ^{a₀⁻¹ * a}(α))`, where `Θ_φ = rename φ Θ`. -/
theorem tr_eval_transported (ι : L →ₐ[K] L') (ρ φ : Ω ≃ Ω') (α : Ω → L) (β : Ω' → L')
    (hβ : ∀ j : Ω', β j = ι (α (ρ.symm j))) (Θ : MvPolynomial Ω K) (a : Equiv.Perm Ω) :
    let a₀ : Equiv.Perm Ω := ρ.trans φ.symm
    MvPolynomial.aeval β (MvPolynomial.rename (conjPerm φ a) (MvPolynomial.rename φ Θ)) =
      ι (MvPolynomial.aeval α (MvPolynomial.rename (a₀⁻¹ * a) Θ)) := by
  intro a₀
  rw [MvPolynomial.rename_rename, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
  have hcomp : β ∘ (⇑(conjPerm φ a) ∘ ⇑φ) = fun i => ι ((α ∘ ⇑(a₀⁻¹ * a)) i) := by
    funext i
    simp only [Function.comp_apply, conjPerm_apply_apply, hβ]
    rfl
  rw [hcomp, ← MvPolynomial.comp_aeval]
  rfl

/-- Zero-set relation on `s`-tuples cut out by a family of polynomials `Φ : ι_r → K[X_s]`. -/
def polyRelation {s : ℕ} {ι_r : Type*} (α : Ω → L)
    (Φ : ι_r → MvPolynomial (Fin s) K) : Set (Fin s → Ω) :=
  {τ | ∀ u : ι_r, MvPolynomial.aeval (α ∘ τ) (Φ u) = 0}

/-- **`lem:tr-eval` (second identity)**: when `ι : L →ₐ[K] L'` is injective, the
polynomial relation on `β` is the exact `ρ`-image of the polynomial relation on `α`. -/
theorem tr_relation_exact {s : ℕ} {ι_r : Type*} (ι : L →ₐ[K] L')
    (hι : Function.Injective ι) (ρ : Ω ≃ Ω') (α : Ω → L) (β : Ω' → L')
    (hβ : ∀ j : Ω', β j = ι (α (ρ.symm j))) (Φ : ι_r → MvPolynomial (Fin s) K)
    (τ' : Fin s → Ω') :
    τ' ∈ polyRelation β Φ ↔ (ρ.symm ∘ τ') ∈ polyRelation α Φ := by
  simp only [polyRelation, Set.mem_ofPred_eq]
  refine forall_congr' fun u => ?_
  have hcomp : β ∘ τ' = fun i => ι ((α ∘ (ρ.symm ∘ τ')) i) := by
    funext i
    exact hβ (τ' i)
  rw [hcomp, ← MvPolynomial.comp_aeval]
  change ι (MvPolynomial.aeval (α ∘ (ρ.symm ∘ τ')) (Φ u)) = 0 ↔ _
  exact map_eq_zero_iff ι hι

/-- **`lem:tr-eval` (stabilizer identity)**: `σ ∈ Perm Ω` stabilizes `polyRelation α Φ`
iff `conjPerm ρ σ` stabilizes `polyRelation β Φ`. -/
theorem tr_relation_stabilizer_iff {s : ℕ} {ι_r : Type*} (ι : L →ₐ[K] L')
    (hι : Function.Injective ι) (ρ : Ω ≃ Ω') (α : Ω → L) (β : Ω' → L')
    (hβ : ∀ j : Ω', β j = ι (α (ρ.symm j))) (Φ : ι_r → MvPolynomial (Fin s) K)
    (σ : Equiv.Perm Ω) :
    (∀ τ : Fin s → Ω, (σ ∘ τ) ∈ polyRelation α Φ ↔ τ ∈ polyRelation α Φ) ↔
      (∀ τ' : Fin s → Ω', ((conjPerm ρ σ) ∘ τ') ∈ polyRelation β Φ ↔
        τ' ∈ polyRelation β Φ) := by
  constructor
  · intro hσ τ'
    rw [tr_relation_exact ι hι ρ α β hβ Φ, tr_relation_exact ι hι ρ α β hβ Φ]
    have hcomp : ρ.symm ∘ (⇑(conjPerm ρ σ) ∘ τ') = σ ∘ (ρ.symm ∘ τ') := by
      funext i
      simp [conjPerm_apply]
    rw [hcomp]
    exact hσ (ρ.symm ∘ τ')
  · intro hσ' τ
    have h := hσ' (ρ ∘ τ)
    rw [tr_relation_exact ι hι ρ α β hβ Φ, tr_relation_exact ι hι ρ α β hβ Φ] at h
    have h1 : ρ.symm ∘ (⇑(conjPerm ρ σ) ∘ (ρ ∘ τ)) = σ ∘ τ := by
      funext i
      simp [conjPerm_apply]
    have h2 : ρ.symm ∘ (ρ ∘ τ) = τ := by
      funext i
      simp
    rwa [h1, h2] at h

/-- **`lem:tr-invariance` (polynomial identities)**: an injective `K`-algebra map `ι`
preserves and reflects all polynomial identities over `K`. -/
theorem tr_invariance_poly {m : ℕ} (ι : L →ₐ[K] L') (hι : Function.Injective ι)
    (x : Fin m → L) (F G : MvPolynomial (Fin m) K) :
    MvPolynomial.aeval x F = MvPolynomial.aeval x G ↔
      MvPolynomial.aeval (ι ∘ x) F = MvPolynomial.aeval (ι ∘ x) G := by
  have hF : MvPolynomial.aeval (ι ∘ x) F = ι (MvPolynomial.aeval x F) := by
    change MvPolynomial.aeval (fun i => ι (x i)) F = _
    rw [← MvPolynomial.comp_aeval]
    rfl
  have hG : MvPolynomial.aeval (ι ∘ x) G = ι (MvPolynomial.aeval x G) := by
    change MvPolynomial.aeval (fun i => ι (x i)) G = _
    rw [← MvPolynomial.comp_aeval]
    rfl
  rw [hF, hG]
  exact hι.eq_iff.symm

/-- **`lem:tr-invariance` (`p`-th power membership)**: an injective `K`-algebra map `ι`
preserves and reflects `p`-th power membership in any `K`-subalgebra `E` of `L`. -/
theorem tr_invariance_pow (ι : L →ₐ[K] L') (hι : Function.Injective ι)
    (E : Subalgebra K L) (p : ℕ) {γ : L} (hγ : γ ∈ E) :
    (∃ ξ ∈ E, ξ ^ p = γ) ↔ (∃ η ∈ E.map ι, η ^ p = ι γ) := by
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨ι ξ, ⟨ξ, hξ, rfl⟩, (map_pow ι ξ p).symm⟩
  · rintro ⟨_, ⟨ξ, hξ, rfl⟩, hpow⟩
    refine ⟨ξ, hξ, hι ?_⟩
    rwa [map_pow]

end RationalTransport

/-! ## 2. Exact certification modulo `p₀` (`lem:tr-cert`, `lem:tr-relation`) -/

section ModP0Certification

variable {R k : Type*} [CommRing R] [CommRing k] [IsDomain k] [DecidableEq R]

omit [IsDomain k] in
/-- **`lem:tr-cert` (exact certification modulo `p₀`)**:
let `red : R →+* k` be a ring homomorphism into an integral domain `k` (modelling
reduction modulo `\mathfrak p₀`), and let `E_nz : Finset R` be a finite set of nonzero
roots of `Q*` whose constant term `∏_{z ∈ E_nz} z` and discriminant
`∏_{z ∈ E_nz} ∏_{z' ∈ E_nz.erase z} (z - z')` have nonzero images under `red`. Then:
1. every `z ∈ E_nz` has `red z ≠ 0`;
2. `red` is injective on `E_nz`;
3. on `E := insert 0 E_nz` (the full root set of `Q = X^e Q*`), `red x = 0 ↔ x = 0` and
   `red` is injective on `E`. -/
theorem tr_cert_mod_p0 (red : R →+* k) (E_nz : Finset R)
    (hconst : red (∏ z ∈ E_nz, z) ≠ 0)
    (hdisc : red (∏ z ∈ E_nz, ∏ z' ∈ E_nz.erase z, (z - z')) ≠ 0) :
    (∀ z ∈ E_nz, red z ≠ 0) ∧
    (∀ z ∈ E_nz, ∀ z' ∈ E_nz, red z = red z' → z = z') ∧
    (∀ x ∈ insert (0 : R) E_nz, red x = 0 ↔ x = 0) ∧
    (∀ x ∈ insert (0 : R) E_nz, ∀ y ∈ insert (0 : R) E_nz, red x = red y → x = y) := by
  have hnz : ∀ z ∈ E_nz, red z ≠ 0 := by
    intro z hz h0
    apply hconst
    rw [map_prod]
    exact Finset.prod_eq_zero hz h0
  have hinj_nz : ∀ z ∈ E_nz, ∀ z' ∈ E_nz, red z = red z' → z = z' := by
    intro z hz z' hz' heq
    by_contra hne
    apply hdisc
    rw [map_prod]
    refine Finset.prod_eq_zero hz ?_
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, hz'⟩) ?_
    rw [map_sub, heq, sub_self]
  have hzero_iff : ∀ x ∈ insert (0 : R) E_nz, red x = 0 ↔ x = 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_nz
    · simp
    · constructor
      · intro h0
        exact absurd h0 (hnz x hx_nz)
      · rintro rfl
        exact map_zero red
  have hinj_all : ∀ x ∈ insert (0 : R) E_nz, ∀ y ∈ insert (0 : R) E_nz,
      red x = red y → x = y := by
    intro x hx y hy heq
    rcases Finset.mem_insert.mp hx with rfl | hx_nz <;>
      rcases Finset.mem_insert.mp hy with rfl | hy_nz
    · rfl
    · rw [map_zero] at heq
      exact absurd heq.symm (hnz y hy_nz)
    · rw [map_zero] at heq
      exact absurd heq (hnz x hx_nz)
    · exact hinj_nz x hx_nz y hy_nz heq
  exact ⟨hnz, hinj_nz, hzero_iff, hinj_all⟩

omit [DecidableEq R] in
/-- **Exact lifting of certificate vanishing modulo `p₀`** (`lem:tr-relation`, `lem:tr-match`):
if `R₀ = ∏_{u ∈ E₀} (X - C u)` splits over `R` with roots `E₀ ⊆ E` and `red : R →+* k`
is injective on `E` (as guaranteed by `tr_cert_mod_p0`), then for every `v ∈ E`,
`eval (red v) (R₀.map red) = 0 ↔ eval v R₀ = 0`. -/
theorem tr_cert_root_lift (red : R →+* k) {E E₀ : Finset R} (hsub : E₀ ⊆ E)
    (hinj : ∀ x ∈ E, ∀ y ∈ E, red x = red y → x = y) {v : R} (hv : v ∈ E) :
    let R₀ : Polynomial R := ∏ u ∈ E₀, (Polynomial.X - Polynomial.C u)
    Polynomial.eval (red v) (R₀.map red) = 0 ↔ Polynomial.eval v R₀ = 0 := by
  intro R₀
  constructor
  · intro hbar
    have hprod : ∏ u ∈ E₀, (red v - red u) = 0 := by
      have hm : R₀.map red = ∏ u ∈ E₀, (Polynomial.X - Polynomial.C (red u)) := by
        simp [R₀, Polynomial.map_prod]
      rw [hm, Polynomial.eval_prod] at hbar
      simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hbar
    obtain ⟨u, hu, hvu⟩ := Finset.prod_eq_zero_iff.mp hprod
    have hvu_eq : v = u := hinj v hv u (hsub hu) (sub_eq_zero.mp hvu)
    rw [hvu_eq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hu (by simp)
  · intro h0
    have hhom := Polynomial.hom_eval₂ R₀ (RingHom.id R) red v
    simp only [RingHom.comp_id, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] at hhom
    rw [← hhom, h0, map_zero]

end ModP0Certification

/-! ## 3. Minimal-polynomial Galois characterization & coset transport (`lem:tr-match`, B-02) -/

section CosetTransport

variable {K L L' Ω Ω' : Type*} [Field K] [Field L] [Field L']
  [Algebra K L] [Algebra K L']

/-- **Minimal-polynomial characterization of `G` in `A`** (combining `Normal K L`,
`minpoly`, and `A / S` numerical separation):
suppose `L / K` is normal, `Gal(L/K)` acts on the roots `α : Ω → L` via
`actG : (L ≃ₐ[K] L) →* Perm Ω` (`σ (α i) = α (actG σ i)`), `G = actG.range`,
`S ≤ G ≤ A`, and `Θ ∈ K[X_Ω]` separates `A / S` numerically at `α`.
If `aeval α Θ` is algebraic over `K` with minimal polynomial `R₀ = minpoly K (aeval α Θ)`,
then for every `a ∈ A`,
`R₀(Θ^a(α)) = 0 ↔ a ∈ G`. -/
theorem galois_eq_minpoly_rootSet [Normal K L]
    (actG : (L ≃ₐ[K] L) →* Equiv.Perm Ω) (α : Ω → L)
    (hact : ∀ (σ : L ≃ₐ[K] L) (i : Ω), σ (α i) = α (actG σ i))
    (A S : Subgroup (Equiv.Perm Ω))
    (hSG : S ≤ actG.range) (hGA : actG.range ≤ A)
    (Θ : MvPolynomial Ω K) (halg : IsAlgebraic K (MvPolynomial.aeval α Θ))
    (hsep : ∀ a ∈ A, ∀ b ∈ A,
      MvPolynomial.aeval α (MvPolynomial.rename a Θ) =
        MvPolynomial.aeval α (MvPolynomial.rename b Θ) →
      b⁻¹ * a ∈ S) :
    ∀ a ∈ A,
      Polynomial.aeval (MvPolynomial.aeval α (MvPolynomial.rename a Θ))
        (minpoly K (MvPolynomial.aeval α Θ)) = 0 ↔ a ∈ actG.range := by
  intro a ha
  have hact_eval : ∀ σ : L ≃ₐ[K] L,
      MvPolynomial.aeval α (MvPolynomial.rename (actG σ) Θ) =
        σ (MvPolynomial.aeval α Θ) := by
    intro σ
    rw [MvPolynomial.aeval_rename]
    have hcomp : α ∘ ⇑(actG σ) = fun i => σ.toAlgHom (α i) := by
      funext i
      exact (hact σ i).symm
    rw [hcomp, ← MvPolynomial.comp_aeval]
    rfl
  constructor
  · intro hroot
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' halg hroot
    have hval : MvPolynomial.aeval α (MvPolynomial.rename a Θ) =
        MvPolynomial.aeval α (MvPolynomial.rename (actG σ) Θ) := by
      rw [hact_eval σ, hσ]
    have hgG : actG σ ∈ actG.range := ⟨σ, rfl⟩
    have hmemS : (actG σ)⁻¹ * a ∈ S := hsep a ha (actG σ) (hGA hgG) hval
    have hmemG : (actG σ)⁻¹ * a ∈ actG.range := hSG hmemS
    have ha_eq : a = actG σ * ((actG σ)⁻¹ * a) := by group
    rw [ha_eq]
    exact actG.range.mul_mem hgG hmemG
  · rintro ⟨σ, rfl⟩
    rw [hact_eval σ]
    have hcomp := Polynomial.aeval_algHom_apply σ.toAlgHom (MvPolynomial.aeval α Θ)
      (minpoly K (MvPolynomial.aeval α Θ))
    simpa [minpoly.aeval] using hcomp

/-- **`lem:tr-match` (general coset-transport theorem with combinatorial isomorphism `φ`)**:
given:
- a `K`-algebra embedding `ι : L →ₐ[K] L'`,
- an index relabeling bijection `ρ : Ω ≃ Ω'` with `β j = ι (α (ρ⁻¹ j))` (NOT assumed to be
  a field automorphism),
- an explicit combinatorial isomorphism `φ : Ω ≃ Ω'` with `a₀ := φ⁻¹ ∘ ρ ∈ A`,
- subgroups `G ≤ A ≤ Perm Ω`, conjugated overgroup `A' = φ A φ⁻¹`,
- a polynomial `R₀ ∈ K[X]` and formal invariant `Θ ∈ K[X_Ω]` characterizing `G` in `A`:
  `∀ a ∈ A, R₀(Θ^a(α)) = 0 ↔ a ∈ G`.

Define the transported coset test set
`C := {a' ∈ A' | R₀(Θ_φ^{a'}(β)) = 0}`, where `Θ_φ = rename φ Θ`.
Then:
1. `C = {a' | ∃ g ∈ G, a' = φ⁻¹ ∘ g ∘ ρ}` (i.e., the left coset `ρ G φ⁻¹`);
2. `C` is nonempty (`φ⁻¹ ∘ ρ ∈ C`);
3. for every `c₀ ∈ C`:
   * `∃ g₀ ∈ G, c₀ ∘ φ = ρ ∘ g₀` (i.e., `c₀ ∘ φ ∈ ρ G`), and
   * `C c₀⁻¹ = ρ G ρ⁻¹` (`G_{p₀}` as an exact subgroup of `Perm Ω'`). -/
theorem coset_transport_general (ι : L →ₐ[K] L') (ρ φ : Ω ≃ Ω')
    (α : Ω → L) (β : Ω' → L') (hβ : ∀ j : Ω', β j = ι (α (ρ.symm j)))
    (A G : Subgroup (Equiv.Perm Ω)) (hGA : G ≤ A)
    (ha₀ : ρ.trans φ.symm ∈ A)
    (Θ : MvPolynomial Ω K) (R₀ : Polynomial K)
    (hG_char : ∀ a ∈ A,
      Polynomial.aeval (MvPolynomial.aeval α (MvPolynomial.rename a Θ)) R₀ = 0 ↔ a ∈ G) :
    let A' : Subgroup (Equiv.Perm Ω') := A.map (conjPerm φ).toMonoidHom
    let C : Set (Equiv.Perm Ω') :=
      {a' | a' ∈ A' ∧
        Polynomial.aeval
          (MvPolynomial.aeval β (MvPolynomial.rename a' (MvPolynomial.rename φ Θ))) R₀ = 0}
    (∀ a' : Equiv.Perm Ω', a' ∈ C ↔ ∃ g ∈ G, a' = φ.symm.trans (g.trans ρ)) ∧
    C.Nonempty ∧
    ∀ c₀ ∈ C,
      (∃ g₀ ∈ G, φ.trans c₀ = g₀.trans ρ) ∧
      ∀ τ : Equiv.Perm Ω', (∃ a' ∈ C, τ = a' * c₀⁻¹) ↔
        τ ∈ G.map (conjPerm ρ).toMonoidHom := by
  intro A' C
  let a₀ : Equiv.Perm Ω := ρ.trans φ.symm
  have hC_iff : ∀ a' : Equiv.Perm Ω', a' ∈ C ↔ ∃ g ∈ G, a' = φ.symm.trans (g.trans ρ) := by
    intro a'
    constructor
    · rintro ⟨ha'A, hroot⟩
      rcases Subgroup.mem_map.mp ha'A with ⟨a, haA, rfl⟩
      rw [MulEquiv.coe_toMonoidHom] at hroot ⊢
      have heval := tr_eval_transported ι ρ φ α β hβ Θ a
      change MvPolynomial.aeval β
          (MvPolynomial.rename (conjPerm φ a) (MvPolynomial.rename φ Θ)) =
        ι (MvPolynomial.aeval α (MvPolynomial.rename (a₀⁻¹ * a) Θ)) at heval
      rw [heval] at hroot
      have hrootL : Polynomial.aeval
          (MvPolynomial.aeval α (MvPolynomial.rename (a₀⁻¹ * a) Θ)) R₀ = 0 := by
        have hmap := Polynomial.aeval_algHom_apply ι
          (MvPolynomial.aeval α (MvPolynomial.rename (a₀⁻¹ * a) Θ)) R₀
        rw [hroot] at hmap
        exact (map_eq_zero_iff ι ι.injective).mp hmap.symm
      have hmemG : a₀⁻¹ * a ∈ G :=
        (hG_char (a₀⁻¹ * a) (A.mul_mem (A.inv_mem ha₀) haA)).mp hrootL
      refine ⟨a₀⁻¹ * a, hmemG, ?_⟩
      ext y
      simp only [conjPerm_apply, Equiv.trans_apply, Equiv.Perm.mul_apply, a₀,
        Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    · rintro ⟨g, hgG, rfl⟩
      have haA : a₀ * g ∈ A := A.mul_mem ha₀ (hGA hgG)
      have hconj : conjPerm φ (a₀ * g) = φ.symm.trans (g.trans ρ) := by
        ext y
        simp only [conjPerm_apply, Equiv.trans_apply, Equiv.Perm.mul_apply, a₀,
          Equiv.apply_symm_apply]
      refine ⟨?_, ?_⟩
      · rw [← hconj]
        exact Subgroup.mem_map.mpr ⟨a₀ * g, haA, rfl⟩
      · rw [← hconj]
        have heval := tr_eval_transported ι ρ φ α β hβ Θ (a₀ * g)
        change MvPolynomial.aeval β
            (MvPolynomial.rename (conjPerm φ (a₀ * g)) (MvPolynomial.rename φ Θ)) =
          ι (MvPolynomial.aeval α (MvPolynomial.rename (a₀⁻¹ * (a₀ * g)) Θ)) at heval
        rw [heval, inv_mul_cancel_left]
        have hrootL : Polynomial.aeval (MvPolynomial.aeval α (MvPolynomial.rename g Θ)) R₀ = 0 :=
          (hG_char g (hGA hgG)).mpr hgG
        have hmap := Polynomial.aeval_algHom_apply ι
          (MvPolynomial.aeval α (MvPolynomial.rename g Θ)) R₀
        rw [hrootL, map_zero] at hmap
        exact hmap
  have hC_nonempty : C.Nonempty :=
    ⟨φ.symm.trans ((1 : Equiv.Perm Ω).trans ρ), (hC_iff _).mpr ⟨1, G.one_mem, rfl⟩⟩
  refine ⟨hC_iff, hC_nonempty, fun c₀ hc₀ => ?_⟩
  obtain ⟨g₀, hg₀, rfl⟩ := (hC_iff c₀).mp hc₀
  constructor
  · refine ⟨g₀, hg₀, ?_⟩
    ext x
    simp
  · intro τ
    constructor
    · rintro ⟨a', ha', rfl⟩
      obtain ⟨g, hg, rfl⟩ := (hC_iff a').mp ha'
      refine Subgroup.mem_map.mpr ⟨g * g₀⁻¹, G.mul_mem hg (G.inv_mem hg₀), ?_⟩
      ext y
      simp only [MulEquiv.coe_toMonoidHom, conjPerm_apply, Equiv.trans_apply,
        Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply]
    · intro hτ
      rcases Subgroup.mem_map.mp hτ with ⟨h, hhG, rfl⟩
      refine ⟨φ.symm.trans ((h * g₀).trans ρ),
        (hC_iff _).mpr ⟨h * g₀, G.mul_mem hhG hg₀, rfl⟩, ?_⟩
      ext y
      simp only [MulEquiv.coe_toMonoidHom, conjPerm_apply, Equiv.trans_apply,
        Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- **Exact coset-transport theorem for `φ = ρ` with `minpoly`** (resolving V2 `B-02`):
given a normal extension `L / K` with Galois action `actG : Gal(L/K) →* Perm Ω` on `α`,
`G = actG.range`, `S ≤ G ≤ A`, `Θ ∈ K[X_Ω]` separating `A / S` numerically at `α`,
a `K`-algebra embedding `ι : L →ₐ[K] L'`, and a relabeling bijection `ρ : Ω ≃ Ω'`
(NOT a field automorphism!) with `β j = ι (α (ρ⁻¹ j))`, the coset test
`{a' ∈ ρ A ρ⁻¹ | (minpoly K (Θ(α)))( (a' · Θ_ρ)(β) ) = 0}` recovers **exactly**
`ρ G ρ⁻¹`. -/
theorem coset_transport_minpoly_exact [Normal K L]
    (actG : (L ≃ₐ[K] L) →* Equiv.Perm Ω) (α : Ω → L)
    (hact : ∀ (σ : L ≃ₐ[K] L) (i : Ω), σ (α i) = α (actG σ i))
    (A S : Subgroup (Equiv.Perm Ω))
    (hSG : S ≤ actG.range) (hGA : actG.range ≤ A)
    (Θ : MvPolynomial Ω K) (halg : IsAlgebraic K (MvPolynomial.aeval α Θ))
    (hsep : ∀ a ∈ A, ∀ b ∈ A,
      MvPolynomial.aeval α (MvPolynomial.rename a Θ) =
        MvPolynomial.aeval α (MvPolynomial.rename b Θ) →
      b⁻¹ * a ∈ S)
    (ι : L →ₐ[K] L') (ρ : Ω ≃ Ω') (β : Ω' → L')
    (hβ : ∀ j : Ω', β j = ι (α (ρ.symm j))) :
    let A' : Subgroup (Equiv.Perm Ω') := A.map (conjPerm ρ).toMonoidHom
    let G' : Subgroup (Equiv.Perm Ω') := actG.range.map (conjPerm ρ).toMonoidHom
    let R₀ : Polynomial K := minpoly K (MvPolynomial.aeval α Θ)
    ∀ a' : Equiv.Perm Ω',
      (a' ∈ A' ∧
        Polynomial.aeval
          (MvPolynomial.aeval β (MvPolynomial.rename a' (MvPolynomial.rename ρ Θ))) R₀ = 0) ↔
      a' ∈ G' := by
  intro A' G' R₀ a'
  have hchar := galois_eq_minpoly_rootSet actG α hact A S hSG hGA Θ halg hsep
  have ha₀ : ρ.trans ρ.symm ∈ A := by
    have : ρ.trans ρ.symm = (1 : Equiv.Perm Ω) := Equiv.self_trans_symm ρ
    rw [this]
    exact A.one_mem
  have hgen := (coset_transport_general ι ρ ρ α β hβ A actG.range hGA ha₀ Θ R₀ hchar).1 a'
  change (a' ∈ A' ∧ Polynomial.aeval
      (MvPolynomial.aeval β (MvPolynomial.rename a' (MvPolynomial.rename ρ Θ))) R₀ = 0) ↔
    ∃ g ∈ actG.range, a' = ρ.symm.trans (g.trans ρ) at hgen
  rw [hgen]
  simp only [G', Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩

/-- **Exact coset transport modulo `p₀`** (`lem:tr-match` combined with `lem:tr-cert`):
when the transported values `Θ_φ^{a'}(β)` (`a' ∈ A'`) lie in a valuation ring `O_L' ⊆ L'`
and form part of a root set `E` on which the reduction `red : O_L' →+* k` is injective,
the modulo-`p₀` coset test `{a' ∈ A' | R₀(Θ_φ^{a'}(β)) ≡ 0 (mod p₀)}` recovers the exact
same coset `ρ G φ⁻¹` and hence `C c₀⁻¹ = ρ G ρ⁻¹`. -/
theorem coset_transport_mod_p0 {O_L' k : Type*} [CommRing O_L'] [DecidableEq O_L']
    [Algebra K O_L'] [CommRing k] [IsDomain k]
    (emb : O_L' →ₐ[K] L') (hemb : Function.Injective emb)
    (red : O_L' →+* k)
    (ι : L →ₐ[K] L') (ρ φ : Ω ≃ Ω')
    (α : Ω → L) (β : Ω' → L') (hβ : ∀ j : Ω', β j = ι (α (ρ.symm j)))
    (A G : Subgroup (Equiv.Perm Ω)) (hGA : G ≤ A)
    (ha₀ : ρ.trans φ.symm ∈ A)
    (Θ : MvPolynomial Ω K) (R₀ : Polynomial K)
    (hG_char : ∀ a ∈ A,
      Polynomial.aeval (MvPolynomial.aeval α (MvPolynomial.rename a Θ)) R₀ = 0 ↔ a ∈ G)
    (valInt : Equiv.Perm Ω' → O_L')
    (hvalInt : ∀ a' ∈ A.map (conjPerm φ).toMonoidHom,
      emb (valInt a') =
        MvPolynomial.aeval β (MvPolynomial.rename a' (MvPolynomial.rename φ Θ)))
    (E E₀ : Finset O_L') (hsub : E₀ ⊆ E)
    (hinj_red : ∀ x ∈ E, ∀ y ∈ E, red x = red y → x = y)
    (hmemE : ∀ a' ∈ A.map (conjPerm φ).toMonoidHom, valInt a' ∈ E)
    (hR₀_split : R₀.map (algebraMap K O_L') = ∏ u ∈ E₀, (Polynomial.X - Polynomial.C u)) :
    let A' : Subgroup (Equiv.Perm Ω') := A.map (conjPerm φ).toMonoidHom
    let C_mod : Set (Equiv.Perm Ω') :=
      {a' | a' ∈ A' ∧
        Polynomial.eval (red (valInt a')) ((R₀.map (algebraMap K O_L')).map red) = 0}
    (∀ a' : Equiv.Perm Ω', a' ∈ C_mod ↔ ∃ g ∈ G, a' = φ.symm.trans (g.trans ρ)) ∧
    ∀ c₀ ∈ C_mod, ∀ τ : Equiv.Perm Ω',
      (∃ a' ∈ C_mod, τ = a' * c₀⁻¹) ↔ τ ∈ G.map (conjPerm ρ).toMonoidHom := by
  intro A' C_mod
  have hgen := coset_transport_general ι ρ φ α β hβ A G hGA ha₀ Θ R₀ hG_char
  have hC_eq : ∀ a' : Equiv.Perm Ω', a' ∈ C_mod ↔
      (a' ∈ A' ∧
        Polynomial.aeval
          (MvPolynomial.aeval β (MvPolynomial.rename a' (MvPolynomial.rename φ Θ))) R₀ = 0) := by
    intro a'
    constructor
    · rintro ⟨ha', hmod⟩
      refine ⟨ha', ?_⟩
      rw [hR₀_split] at hmod
      have h0 := (tr_cert_root_lift red hsub hinj_red (hmemE a' ha')).mp hmod
      rw [← hR₀_split] at h0
      rw [← hvalInt a' ha']
      have hmap := Polynomial.aeval_algHom_apply emb (valInt a') R₀
      have h0' : Polynomial.aeval (valInt a') R₀ = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using h0
      rw [h0', map_zero] at hmap
      exact hmap
    · rintro ⟨ha', hexact⟩
      refine ⟨ha', ?_⟩
      rw [← hvalInt a' ha'] at hexact
      have hmap := Polynomial.aeval_algHom_apply emb (valInt a') R₀
      rw [hexact] at hmap
      have h0' : Polynomial.aeval (valInt a') R₀ = 0 :=
        (map_eq_zero_iff emb hemb).mp hmap.symm
      have h0 : Polynomial.eval (valInt a') (R₀.map (algebraMap K O_L')) = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using h0'
      rw [hR₀_split] at h0 ⊢
      exact (tr_cert_root_lift red hsub hinj_red (hmemE a' ha')).mpr h0
  constructor
  · intro a'
    rw [hC_eq a']
    exact hgen.1 a'
  · intro c₀ hc₀ τ
    have hc₀' := (hC_eq c₀).mp hc₀
    have hres := (hgen.2.2 c₀ hc₀').2 τ
    rw [← hres]
    exact exists_congr fun a' => and_congr_left' (hC_eq a')

end CosetTransport

/-! ## 4. Verified R3–R5 numerical exponent inequalities -/

section ExponentBounds

/-- **`prop:fe-engine`(b) — elementary abelian precision/operation exponent**:
with `D_v < n^{8.836829 + o(1)}`, `|Q_j|^l ≤ n^8`, and `h_0 ≤ n^2 (s + log n)`,
the operation count exponent is `8 + 8.836829 = 16.836829`, the precision exponent is
`2 * 8.836829 + 2 = 19.673658`, and the bit-operation exponent satisfies
`16.836829 + 2 * 19.673658 = 56.184145 < 57`. -/
theorem fe_engine_abelian_exponent_lt_57 :
    let d_v : ℚ := 8836829 / 1000000
    (8 + d_v) = 16836829 / 1000000 ∧
    (2 * d_v + 2) = 19673658 / 1000000 ∧
    (8 + d_v) + 2 * (2 * d_v + 2) = 56184145 / 1000000 ∧
    (16836829 / 1000000 : ℚ) + 2 * (19673658 / 1000000 : ℚ) < 57 := by
  norm_num

/-- **`prop:fe-engine`(b) — nonabelian step exponents and log-base-3 bounds**:
* `log_3 16 < 2.524` (exact integer form `16^1000 < 3^2524`),
* `log_3 8 < 1.893` (exact integer form `8^1000 < 3^1893`),
* `25 * log_3 2 < 15.774` (exact integer form `2^25000 < 3^15774`),
* evaluation cost `10.524 + 2 * 19.9 = 50.324 < 51`,
* `lem:fe-nsi` cost `15.7733 + 32 + 4 = 51.7733 < 51.78`.
All power comparisons are derived cleanly from the convergent `2^84 < 3^53`. -/
theorem fe_engine_nonabelian_exponents :
    (10524 / 1000 : ℚ) + 2 * (199 / 10 : ℚ) < 51 ∧
    (157733 / 10000 : ℚ) + 32 + 4 < (5178 / 100 : ℚ) ∧
    (16 : ℕ) ^ 1000 < 3 ^ 2524 ∧
    (8 : ℕ) ^ 1000 < 3 ^ 1893 ∧
    (2 : ℕ) ^ 25000 < 3 ^ 15774 := by
  have h84 : (2 : ℕ) ^ 84 < 3 ^ 53 := by norm_num
  have h52 : (2 : ℕ) ^ 52 < 3 ^ 33 := by norm_num
  have h60 : (2 : ℕ) ^ 60 < 3 ^ 38 := by norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · calc (16 : ℕ) ^ 1000
        = (2 ^ 84) ^ 47 * 2 ^ 52 := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      _ < (3 ^ 53) ^ 47 * 3 ^ 33 :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left h84 (by norm_num)) h52
      _ = 3 ^ 2524 := by rw [← pow_mul, ← pow_add]
  · calc (8 : ℕ) ^ 1000
        = (2 ^ 84) ^ 35 * 2 ^ 60 := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      _ < (3 ^ 53) ^ 35 * 3 ^ 38 :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left h84 (by norm_num)) h60
      _ = 3 ^ 1893 := by rw [← pow_mul, ← pow_add]
  · have h99 : (2 ^ 84 : ℕ) ^ 99 < (3 ^ 53) ^ 99 := Nat.pow_lt_pow_left h84 (by norm_num)
    have h297 : ((2 ^ 84 : ℕ) ^ 99) ^ 3 < ((3 ^ 53) ^ 99) ^ 3 :=
      Nat.pow_lt_pow_left h99 (by norm_num)
    calc (2 : ℕ) ^ 25000
        = ((2 ^ 84) ^ 99) ^ 3 * 2 ^ 52 := by rw [← pow_mul, ← pow_mul, ← pow_add]
      _ < ((3 ^ 53) ^ 99) ^ 3 * 3 ^ 33 := Nat.mul_lt_mul_of_lt_of_lt h297 h52
      _ = 3 ^ 15774 := by rw [← pow_mul, ← pow_mul, ← pow_add]

/-- **`prop:fe-engine`(c) — abelian worst-case factorization dominance**:
`12 * 8.836829 + 3 * 9.836829 = 135.552435`, which dominates `57` and sits strictly
below `144`. -/
theorem fe_engine_factorization_dominance :
    let d_v : ℚ := 8836829 / 1000000
    (12 * d_v + 3 * (d_v + 1)) = 135552435 / 1000000 ∧
    (57 : ℚ) < 12 * d_v + 3 * (d_v + 1) ∧
    12 * d_v + 3 * (d_v + 1) < 144 := by
  norm_num

/-- **`lem:tr-align` (`thm:pa-small`) — exclusion modulus & sieve exponent**:
`8 + 2 * 8.836829 + 9.836829 = 35.510487` and `2 * 35.510487 = 71.020974 < 72`. -/
theorem tr_align_pa_small_sieve_lt_72 :
    let d_v : ℚ := 8836829 / 1000000
    8 + 2 * d_v + (d_v + 1) = 35510487 / 1000000 ∧
    2 * (8 + 2 * d_v + (d_v + 1)) < 72 := by
  norm_num

/-- **`thm:tr-case3` — sieve `X Λ log X` dominance**:
in the Case 3 Cameron-type transfer (`app_transfer.tex`, lines 378–381, 400), where
`Λ ≥ n^6`, `X ≥ Λ`, `p₀ ≤ X`, and `L ≥ 1` represents `log₂ X`:
1. `n^8 ≤ X * Λ`;
2. `p₀ * n^6 ≤ X * Λ`;
3. `p₀ * n^10 ≤ (X * Λ)^2` (exact integer form of `p₀^{1/2} n^5 ≤ X Λ`);
4. `X^3 * n^13 ≤ (X * Λ)^3` (exact integer form of `X n^{13/3} ≤ X Λ`);
5. whenever `L ≤ Λ`, the sieve term `X * Λ * L` dominates `X * L^2` (matching
   `O(X Λ log X + X log² X) = O(X Λ log X)`). -/
theorem tr_case3_sieve_dominance {n p₀ X Λ L : ℕ}
    (hn : 1 ≤ n) (hΛ : n ^ 6 ≤ Λ) (hX : Λ ≤ X) (hp₀ : p₀ ≤ X) :
    n ^ 8 ≤ X * Λ ∧
    p₀ * n ^ 6 ≤ X * Λ ∧
    p₀ * n ^ 10 ≤ (X * Λ) ^ 2 ∧
    X ^ 3 * n ^ 13 ≤ (X * Λ) ^ 3 ∧
    (L ≤ Λ → X * L ^ 2 ≤ X * Λ * L) := by
  have h1 : n ^ 8 ≤ X * Λ := by
    have hpow : n ^ 8 ≤ n ^ 12 := Nat.pow_le_pow_right hn (by norm_num)
    calc n ^ 8 ≤ n ^ 12 := hpow
      _ = n ^ 6 * n ^ 6 := by ring
      _ ≤ Λ * Λ := Nat.mul_le_mul hΛ hΛ
      _ ≤ X * Λ := Nat.mul_le_mul_right Λ hX
  have h2 : p₀ * n ^ 6 ≤ X * Λ := Nat.mul_le_mul hp₀ hΛ
  have h3 : p₀ * n ^ 10 ≤ (X * Λ) ^ 2 := by
    have hX1 : 1 ≤ X := by
      have : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n hn
      omega
    have hpow : n ^ 10 ≤ n ^ 12 := Nat.pow_le_pow_right hn (by norm_num)
    calc p₀ * n ^ 10 ≤ X * n ^ 12 := Nat.mul_le_mul hp₀ hpow
      _ ≤ X ^ 2 * n ^ 12 := by
        have hX2 : X ≤ X ^ 2 := by nlinarith
        exact Nat.mul_le_mul_right _ hX2
      _ = (X * n ^ 6) ^ 2 := by ring
      _ ≤ (X * Λ) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left X hΛ) 2
  have h4 : X ^ 3 * n ^ 13 ≤ (X * Λ) ^ 3 := by
    have hpow : n ^ 13 ≤ n ^ 18 := Nat.pow_le_pow_right hn (by norm_num)
    calc X ^ 3 * n ^ 13 ≤ X ^ 3 * n ^ 18 := Nat.mul_le_mul_left _ hpow
      _ = (X * n ^ 6) ^ 3 := by ring
      _ ≤ (X * Λ) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left X hΛ) 3
  have h5 : L ≤ Λ → X * L ^ 2 ≤ X * Λ * L := by
    intro hL
    calc X * L ^ 2 = X * L * L := by ring
      _ ≤ X * Λ * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left X hL)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **`thm:tr-case3` log-base-12 sub-exponent bounds** (`app_transfer.tex`, line 400):
* `13.5 / log₂ 12 < 3.77` (`2^1350 < 12^377`) and `3.77 + 1.5 < 5.3`;
* `8 / log₂ 12 < 2.24` (`2^800 < 12^224`) and `2.24 + 2.25 < 4.5`;
* `log₂ 36 / log₂ 12 < 1.45` (`36^100 < 12^145`) and `1.45 + 1.5 < 3`. -/
theorem tr_case3_log12_exponents :
    (2 : ℕ) ^ 1350 < 12 ^ 377 ∧ (377 / 100 : ℚ) + (3 / 2 : ℚ) < (53 / 10 : ℚ) ∧
    (2 : ℕ) ^ 800 < 12 ^ 224 ∧ (224 / 100 : ℚ) + (9 / 4 : ℚ) < (9 / 2 : ℚ) ∧
    (36 : ℕ) ^ 100 < 12 ^ 145 ∧ (145 / 100 : ℚ) + (3 / 2 : ℚ) < 3 := by
  have h84 : (2 : ℕ) ^ 84 < 3 ^ 53 := by norm_num
  have h8 : (2 : ℕ) ^ 8 < 3 ^ 6 := by norm_num
  have h16 : (2 : ℕ) ^ 16 < 3 ^ 12 := by norm_num
  have h55 : (3 : ℕ) ^ 55 < 2 ^ 90 := by norm_num
  refine ⟨?_, by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · have h596 : (2 : ℕ) ^ 596 < 3 ^ 377 := by
      calc (2 : ℕ) ^ 596 = (2 ^ 84) ^ 7 * 2 ^ 8 := by rw [← pow_mul, ← pow_add]
        _ < (3 ^ 53) ^ 7 * 3 ^ 6 :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left h84 (by norm_num)) h8
        _ = 3 ^ 377 := by rw [← pow_mul, ← pow_add]
    calc (2 : ℕ) ^ 1350 = 2 ^ 754 * 2 ^ 596 := by rw [← pow_add]
      _ < 2 ^ 754 * 3 ^ 377 := Nat.mul_lt_mul_of_pos_left h596 (by positivity)
      _ = 12 ^ 377 := by rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, mul_pow, ← pow_mul]
  · have h352 : (2 : ℕ) ^ 352 < 3 ^ 224 := by
      calc (2 : ℕ) ^ 352 = (2 ^ 84) ^ 4 * 2 ^ 16 := by rw [← pow_mul, ← pow_add]
        _ < (3 ^ 53) ^ 4 * 3 ^ 12 :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left h84 (by norm_num)) h16
        _ = 3 ^ 224 := by rw [← pow_mul, ← pow_add]
    calc (2 : ℕ) ^ 800 = 2 ^ 448 * 2 ^ 352 := by rw [← pow_add]
      _ < 2 ^ 448 * 3 ^ 224 := Nat.mul_lt_mul_of_pos_left h352 (by positivity)
      _ = 12 ^ 224 := by rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, mul_pow, ← pow_mul]
  · calc (36 : ℕ) ^ 100
        = 2 ^ 200 * 3 ^ 145 * 3 ^ 55 := by
          rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, mul_pow, ← pow_mul, ← pow_mul,
            mul_assoc, ← pow_add]
      _ < 2 ^ 200 * 3 ^ 145 * 2 ^ 90 := Nat.mul_lt_mul_of_pos_left h55 (by positivity)
      _ = 12 ^ 145 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, mul_pow, ← pow_mul]
        rw [mul_right_comm, ← pow_add]

/-- **`lem:cl-polar-pairs` exponent inequality** (`app_classical.tex`, lines 349 & 418):
the candidate block enumeration `D_ω^6 ≤ n^12` times the per-candidate primitivity test
`O(n^27 (s + log n)^3)` gives exponent `12 + 27 = 39 < 48`, strictly dominated by the
`O(n^48 (s + log n)^3)` Trager-norm factorization of degree `D_ω^2 ≤ n^4` (`12 * 4 = 48`). -/
theorem polarPairs_exponent_39_lt_48 :
    6 * 2 + 27 = 39 ∧ 12 * 4 = 48 ∧ 6 * 2 + 27 < 12 * 4 := by
  norm_num

/-- **`thm:fe-constructinv` circuit bound** (`app_frontend.tex`, lines 621 & 629):
for `ρ ≥ 5`, `6 * ρ^2 * 36^ρ ≤ ρ * 144^ρ` (via `6 * ρ ≤ 4^ρ`). -/
theorem six_mul_le_four_pow {ρ : ℕ} (hρ : 5 ≤ ρ) : 6 * ρ ≤ 4 ^ ρ := by
  induction ρ, hρ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 6 * (k + 1) = 6 * k + 6 := by ring
      _ ≤ 4 ^ k + 4 ^ k := by
        have h6 : 6 ≤ 4 ^ k := by
          calc 6 ≤ 4 ^ 5 := by norm_num
            _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        omega
      _ ≤ 4 * 4 ^ k := by omega
      _ = 4 ^ (k + 1) := by ring

theorem fe_constructinv_circuit_bound {ρ : ℕ} (hρ : 5 ≤ ρ) :
    6 * ρ ^ 2 * 36 ^ ρ ≤ ρ * 144 ^ ρ := by
  have h6 := six_mul_le_four_pow hρ
  calc 6 * ρ ^ 2 * 36 ^ ρ = ρ * (6 * ρ) * 36 ^ ρ := by ring
    _ ≤ ρ * 4 ^ ρ * 36 ^ ρ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left ρ h6)
    _ = ρ * (4 * 36) ^ ρ := by rw [mul_assoc, ← mul_pow]
    _ = ρ * 144 ^ ρ := by norm_num

/-- **`app_frontend.tex` line 644 (`D^{12} ≤ 2^{24 r}` arithmetic core)**:
for `ρ ≥ 2` and `m ≥ 2`, `2 * (ρ - 1) + (2 * m + 2) = 2 * (ρ + m) ≤ 2 * ρ * m`. -/
theorem fe_linking_degree_exponent {ρ m : ℕ} (hρ : 2 ≤ ρ) (hm : 2 ≤ m) :
    2 * (ρ - 1) + (2 * m + 2) = 2 * (ρ + m) ∧ 2 * (ρ + m) ≤ 2 * (ρ * m) := by
  constructor
  · omega
  · nlinarith

end ExponentBounds

end GaloisGroups.E2E.Primitive.PaperCore.DeepProofs

import GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.PrimeSelect
import GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.LabelTransfer
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.ThreePieceStab
import Mathlib.Tactic

/-!
# The transfer bridge: Levi–Mellin separation on the literal `ℓ_{p₀}` labels

`GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.TransferBridge`

This module combines the three `PaperCore` ingredients of the `p₀`-adic transfer:

* `pt01` (`PrimeSelect`) selects the odd prime `p₀` with `p₀ ∤ a` and
  `p₀ ∤ D`, so the `p₀`-adic labelling `ℓ_{p₀}` of `def:galab` is defined and
  unramified;
* `pt02` (`LabelTransfer`) shows that the labelled Galois group on `ℓ_{p₀}` is
  the exact conjugate `ρ GalLab(G, ℓ_ℂ) ρ⁻¹` of the complex-labelled group, and
  that semi-invariants and stabilizers transfer verbatim;
* `lm05` (`ThreePieceStab`) shows that the three pieces `Θ_af`, `J_η`,
  `P_1^{(m)}` separate the left cosets of `V = U⁺ ∩ U ∩ ⋂ V_m`.

The bridge is transport invariance. Separation of cosets is a statement about
the left-coset partition `a • V`, and conjugating by a group isomorphism `ψ` sends
this partition to the partition of `ψ V`. Hence the three-piece separation,
proved on the complex labels, holds verbatim for the literal `ℓ_{p₀}` labels, and
the squarefree resolvent `R_V(X)` inherits it.

## Main results

* `PadicLabelPrime`, `exists_padicLabelPrime`: the `p₀`-adic prime and its bound.
* `leftCoset_map_iff`: conjugation by a group isomorphism preserves left cosets.
* `SeparatesCosets`, `SeparatesCosets.map`: separation of cosets and its transport.
* `rename_permRename`, `separatesCosets_rename`: transport of the polynomial action
  and of separation from `Ω` to any labelling `ρ : Ω ≃ Fin n`.
* `separatesCosets_of_threePiece`: `prop:three-piece`(d) read as separation.
* `separable_resolvent_of_transported_separation`: the resolvent is squarefree on
  the transported side.
* `padic_threePiece_separation`, `padic_threePiece_resolvent`: the combined
  statements on `ℓ_{p₀}`.

## References

* `research/paper_m8/sec_prelim.tex`, `def:galab`, `lem:galab-indep`,
  `lem:prime-select`.
* `research/paper_m8/app_transfer.tex`, `eq:transport`.
* `research/paper_m8/sec_levi.tex`, `prop:three-piece`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer

open GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents
open GaloisGroups.E2E.Primitive.PaperCore.LeviMellin
open scoped Pointwise

/-! ## 1. The prime of the `p₀`-adic labelling -/

section Prime

/-- The prime `p₀` of the `p₀`-adic model of `def:galab`: it is odd and divides
neither `a` nor `D`. For a number field with `disc f₀ ∣ D` this makes `p₀`
unramified. -/
structure PadicLabelPrime (a D : ℤ) (p0 : ℕ) : Prop where
  prime : Nat.Prime p0
  odd : Odd p0
  not_dvd_a : ¬ (p0 : ℤ) ∣ a
  not_dvd_D : ¬ (p0 : ℤ) ∣ D

/-- An odd prime is at least `3`. -/
theorem PadicLabelPrime.three_le {a D : ℤ} {p0 : ℕ} (h : PadicLabelPrime a D p0) :
    3 ≤ p0 := by
  obtain ⟨k, hk⟩ := h.odd
  have h2 := h.prime.two_le
  omega

/-- An odd prime is not `2`. -/
theorem PadicLabelPrime.ne_two {a D : ℤ} {p0 : ℕ} (h : PadicLabelPrime a D p0) :
    p0 ≠ 2 := by
  have := h.three_le
  omega

/-- `lem:prime-select` in the form needed for the `p₀`-adic labelling: for
`a, D ≠ 0` there is a prime `p₀` that is odd, divides neither `a` nor `D`, and
satisfies the explicit bound `p₀ ≤ 101 + ⌈1.21 y⌉ + Λ` once `(2 a D)` has bit
length at most `Λ`.  No factorization of `2 a D` is used. -/
theorem exists_padicLabelPrime {a D : ℤ} (ha : a ≠ 0) (hD : D ≠ 0) {y Λ : ℕ}
    (hy : 2 ≤ y) (hQΛ : (2 * a * D).natAbs < 2 ^ Λ) (hRS : RosserSchoenfeld) :
    ∃ p0, PadicLabelPrime a D p0 ∧ p0 ≤ primeBound y Λ := by
  obtain ⟨p, hp, hodd, hle, hpa, hpD⟩ := primeSelect_discriminant ha hD hy hQΛ hRS
  exact ⟨p, ⟨hp, hodd, hpa, hpD⟩, hle⟩

end Prime

/-! ## 2. Transport of left cosets and of separation -/

section CosetTransport

/-- Conjugating a subgroup by a group isomorphism preserves the left-coset
partition: `ψ a₁ • ψ V = ψ a₂ • ψ V` iff `a₁ • V = a₂ • V`. -/
theorem leftCoset_map_iff {A B : Type*} [Group A] [Group B] (ψ : A ≃* B)
    (V : Subgroup A) (a1 a2 : A) :
    (ψ a1) • ((V.map ψ.toMonoidHom : Subgroup B) : Set B) =
        (ψ a2) • ((V.map ψ.toMonoidHom : Subgroup B) : Set B) ↔
      a1 • (V : Set A) = a2 • (V : Set A) := by
  rw [leftCoset_eq_iff (V.map ψ.toMonoidHom), leftCoset_eq_iff V, Subgroup.mem_map_equiv]
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]

/-- A tuple `f : ι → P` separates the left cosets of `V ≤ A` under an action
`act` of `A` on `P` if two elements give the same tuple exactly when they lie in
the same left coset of `V`. -/
def SeparatesCosets {A P ι : Type*} [Group A] (act : A → P → P) (f : ι → P)
    (V : Subgroup A) : Prop :=
  ∀ a1 a2 : A, (∀ i, act a1 (f i) = act a2 (f i)) ↔
    a1 • (V : Set A) = a2 • (V : Set A)

/-- Separation transports along a group isomorphism: the same tuple separates
the transported cosets for the conjugated action. -/
theorem SeparatesCosets.map {A B P ι : Type*} [Group A] [Group B]
    {act : A → P → P} {f : ι → P} {V : Subgroup A}
    (h : SeparatesCosets act f V) (ψ : A ≃* B) :
    SeparatesCosets (fun b p => act (ψ.symm b) p) f (V.map ψ.toMonoidHom) := by
  intro b1 b2
  have hcos : b1 • ((V.map ψ.toMonoidHom : Subgroup B) : Set B) =
      b2 • ((V.map ψ.toMonoidHom : Subgroup B) : Set B) ↔
      (ψ.symm b1) • (V : Set A) = (ψ.symm b2) • (V : Set A) := by
    have h := leftCoset_map_iff ψ V (ψ.symm b1) (ψ.symm b2)
    rwa [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h
  rw [hcos]
  exact h _ _

end CosetTransport

/-! ## 3. Transport of the permutation action on polynomials -/

section PolynomialTransport

/-- Renaming variables along a bijection `ρ` intertwines the permutation
actions: `ρ · (a · p) = (ρ a ρ⁻¹) · (ρ · p)`. -/
theorem rename_permRename {σ τ R : Type*} [CommSemiring R] (ρ : σ ≃ τ)
    (a : Equiv.Perm σ) (p : MvPolynomial σ R) :
    MvPolynomial.rename ρ (permRename a p) =
      permRename (conjPerm ρ a) (MvPolynomial.rename ρ p) := by
  rw [permRename_apply, permRename_apply, MvPolynomial.rename_rename,
    MvPolynomial.rename_rename]
  have h : (⇑ρ ∘ ⇑a) = ⇑(conjPerm ρ a) ∘ ⇑ρ := by
    funext x
    simp [conjPerm_apply]
  rw [h]

/-- Separation transfers from `σ` to any labelling `ρ : σ ≃ τ`: the renamed
tuple separates the cosets of the conjugated subgroup under the renamed action. -/
theorem separatesCosets_rename {σ τ R J : Type*} [CommSemiring R] (ρ : σ ≃ τ)
    (f : J → MvPolynomial σ R) (V : Subgroup (Equiv.Perm σ))
    (h : SeparatesCosets (fun a p => permRename a p) f V) :
    SeparatesCosets (fun b p => permRename b p) (fun j => MvPolynomial.rename ρ (f j))
      (V.map (conjPerm ρ).toMonoidHom) := by
  intro b1 b2
  have hcos : b1 • ((V.map (conjPerm ρ).toMonoidHom : Subgroup (Equiv.Perm τ)) :
        Set (Equiv.Perm τ)) =
      b2 • ((V.map (conjPerm ρ).toMonoidHom : Subgroup (Equiv.Perm τ)) :
        Set (Equiv.Perm τ)) ↔
      (conjPerm ρ.symm b1) • (V : Set (Equiv.Perm σ)) =
        (conjPerm ρ.symm b2) • (V : Set (Equiv.Perm σ)) := by
    have h := leftCoset_map_iff (conjPerm ρ) V (conjPerm ρ.symm b1) (conjPerm ρ.symm b2)
    rwa [conjPerm_apply_symm_apply, conjPerm_apply_symm_apply] at h
  rw [hcos]
  have hL : (∀ j, permRename b1 (MvPolynomial.rename ρ (f j)) =
      permRename b2 (MvPolynomial.rename ρ (f j))) ↔
      ∀ j, permRename (conjPerm ρ.symm b1) (f j) =
        permRename (conjPerm ρ.symm b2) (f j) := by
    constructor
    · intro hb j
      have hb' : MvPolynomial.rename ρ (permRename (conjPerm ρ.symm b1) (f j)) =
          MvPolynomial.rename ρ (permRename (conjPerm ρ.symm b2) (f j)) := by
        rw [rename_permRename, rename_permRename, conjPerm_apply_symm_apply,
          conjPerm_apply_symm_apply]
        exact hb j
      exact (MvPolynomial.rename_injective ρ ρ.injective) hb'
    · intro hb j
      have hb' := congrArg (MvPolynomial.rename ρ) (hb j)
      rwa [rename_permRename, rename_permRename, conjPerm_apply_symm_apply,
        conjPerm_apply_symm_apply] at hb'
  exact hL.trans (h _ _)

end PolynomialTransport

/-! ## 4. The three-piece separation -/

section ThreePiece

/-- `prop:three-piece`(d) read as separation of cosets: if the pieces `f i` have
stabilizers `S i` and `V = ⨅ i, S i`, then the tuple of pieces separates the left
cosets of `V`. -/
theorem separatesCosets_of_threePiece {A P ι : Type*} [Group A]
    (act : A → P → P) (hact_mul : ∀ a b p, act (a * b) p = act a (act b p))
    (hact_one : ∀ p, act 1 p = p)
    (f : ι → P) (S : ι → Subgroup A) {V : Subgroup A}
    (hstab : ∀ a i, act a (f i) = f i ↔ a ∈ S i) (hV : V = ⨅ i, S i) :
    SeparatesCosets act f V := by
  intro a1 a2
  exact (threePiece_stabilizer act hact_mul hact_one f S hstab hV).2 a1 a2

end ThreePiece

/-! ## 5. Concrete pieces: the antiflag separators -/

section ConcretePieces

/-- The antiflag separator `Θ_af` separates the left cosets of its own stabilizer
`Stab(Θ_af) = U⁺` (`prop:three-piece`(a)). -/
theorem separatesCosets_thetaAf {ι : Type*} (P0 : ι) (H0 : Finset ι) :
    SeparatesCosets (fun a p => permRename a p) (fun _ : Unit => thetaAf P0 H0)
      (stabSubgroup (thetaAf P0 H0)) := by
  intro a1 a2
  have h := eq_coset_iff_act_eq (act := fun a p => permRename a p) permRename_mul
    permRename_one (V := stabSubgroup (thetaAf P0 H0)) (p0 := thetaAf P0 H0)
    (fun a => (mem_stabSubgroup (p := thetaAf P0 H0) (e := a)).symm) a1 a2
  simpa using h

/-- The non-isotropic separator `Θ_af = ∑_{Q ∈ S₀} X_Q` separates the left cosets
of its stabilizer (`prop:three-piece`(a), unitary case). -/
theorem separatesCosets_thetaAfUni {ι : Type*} (S0 : Finset ι) :
    SeparatesCosets (fun a p => permRename a p) (fun _ : Unit => thetaAfUni S0)
      (stabSubgroup (thetaAfUni S0)) := by
  intro a1 a2
  have h := eq_coset_iff_act_eq (act := fun a p => permRename a p) permRename_mul
    permRename_one (V := stabSubgroup (thetaAfUni S0)) (p0 := thetaAfUni S0)
    (fun a => (mem_stabSubgroup (p := thetaAfUni S0) (e := a)).symm) a1 a2
  simpa using h

/-- On any labelling `ρ : ι ≃ κ` the renamed antiflag separator separates the
transported stabilizer: the concrete form of the bridge for `lm05` piece 1. -/
theorem separatesCosets_thetaAf_labelled {ι κ : Type*} (ρ : ι ≃ κ) (P0 : ι)
    (H0 : Finset ι) :
    SeparatesCosets (fun b p => permRename b p)
      (fun _ : Unit => MvPolynomial.rename ρ (thetaAf P0 H0))
      ((stabSubgroup (thetaAf P0 H0)).map (conjPerm ρ).toMonoidHom) :=
  separatesCosets_rename ρ (fun _ : Unit => thetaAf P0 H0) _ (separatesCosets_thetaAf P0 H0)

/-- On any labelling `ρ : ι ≃ κ` the renamed non-isotropic separator separates the
transported stabilizer (unitary case). -/
theorem separatesCosets_thetaAfUni_labelled {ι κ : Type*} (ρ : ι ≃ κ) (S0 : Finset ι) :
    SeparatesCosets (fun b p => permRename b p)
      (fun _ : Unit => MvPolynomial.rename ρ (thetaAfUni S0))
      ((stabSubgroup (thetaAfUni S0)).map (conjPerm ρ).toMonoidHom) :=
  separatesCosets_rename ρ (fun _ : Unit => thetaAfUni S0) _ (separatesCosets_thetaAfUni S0)

end ConcretePieces

/-! ## 6. The squarefree resolvent on the transported side -/

section ResolventTransport

/-- The squarefree resolvent separates cosets on the transported side: if `Θ`
separates the cosets of `V` in `A`, then `Θ ∘ ψ⁻¹` separates the cosets of `ψ V`
in `B`, so the resolvent over representatives of the `B`-cosets is separable. -/
theorem separable_resolvent_of_transported_separation {A B : Type*} [Group A] [Group B]
    (ψ : A ≃* B) (V : Subgroup A) {κ : Type*} [Fintype κ] (rep : κ → B)
    (hrep : ∀ i j : κ, rep i • ((V.map ψ.toMonoidHom : Subgroup B) : Set B) =
      rep j • ((V.map ψ.toMonoidHom : Subgroup B) : Set B) ↔ i = j)
    (Θ : A → ℂ)
    (hΘ : ∀ a b : A, Θ a = Θ b ↔ a • (V : Set A) = b • (V : Set A)) :
    (∏ i : κ, (Polynomial.X - Polynomial.C (Θ (ψ.symm (rep i))))).Separable := by
  refine separable_resolvent_of_coset_reps (V.map ψ.toMonoidHom) rep hrep
    (fun b => Θ (ψ.symm b)) ?_
  intro b1 b2
  rw [hΘ (ψ.symm b1) (ψ.symm b2)]
  have hcos := leftCoset_map_iff ψ V (ψ.symm b1) (ψ.symm b2)
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at hcos
  exact hcos.symm

end ResolventTransport

/-! ## 7. The Levi–Mellin character on the literal labels -/

section Mellin

/-- The Levi–Mellin character transfers verbatim to the literal `ℓ_{p₀}` labels:
a semi-invariant on `Ω` with character `θ` becomes a semi-invariant on `Fin n`
with the transported character `transferChar θ ρ`. -/
theorem isSemiInvariant_padic_transfer {Ω : Type*} {n : ℕ} {M : Type*} [Monoid M]
    {G : Subgroup (Equiv.Perm Ω)} {θ : G →* Mˣ} {F : Ω → M}
    (hF : IsSemiInvariant G θ F) (ρ : Ω ≃ Fin n) :
    IsSemiInvariant (galLab G ρ) (transferChar θ ρ) (fun y : Fin n => F (ρ.symm y)) :=
  isSemiInvariant_transfer hF ρ

/-- The literal `ℓ_{p₀}`-labelled Galois group is the exact conjugate of the
complex-labelled one: `GalLab(G, ℓ_{p₀}) = ρ GalLab(G, ℓ_ℂ) ρ⁻¹`, an equality of
subgroups of `S_n` (`eq:transport`). -/
theorem galLab_padic_eq_conj {Ω : Type*} {n : ℕ} (G : Subgroup (Equiv.Perm Ω))
    (lC lp : Ω ≃ Fin n) :
    galLab G lp = (galLab G lC).map (conjPerm (lC.symm.trans lp)).toMonoidHom :=
  galLab_transport G lC lp

end Mellin

/-! ## 8. Combined transfer theorem -/

section Combined

/-- The transfer bridge in combined form.  The three pieces `f i` have
stabilizers `S i` with joint stabilizer `V`; on every labelling `ρp : σ ≃ Fin n`
the renamed tuple separates the transported cosets of `V`, and a `p₀` of the
`p₀`-adic model exists with the explicit bound `p₀ ≤ 101 + ⌈1.21 y⌉ + Λ`. -/
theorem padic_threePiece_separation {σ R J : Type*} [CommSemiring R] {n : ℕ}
    (ρp : σ ≃ Fin n)
    (f : J → MvPolynomial σ R) (S : J → Subgroup (Equiv.Perm σ))
    {V : Subgroup (Equiv.Perm σ)}
    (hstab : ∀ a i, permRename a (f i) = f i ↔ a ∈ S i) (hV : V = ⨅ i, S i)
    {a D : ℤ} (ha : a ≠ 0) (hD : D ≠ 0) {y Λ : ℕ} (hy : 2 ≤ y)
    (hQΛ : (2 * a * D).natAbs < 2 ^ Λ) (hRS : RosserSchoenfeld) :
    ∃ p0 : ℕ, PadicLabelPrime a D p0 ∧ p0 ≤ primeBound y Λ ∧
      SeparatesCosets (fun b p => permRename b p)
        (fun i => MvPolynomial.rename ρp (f i)) (V.map (conjPerm ρp).toMonoidHom) := by
  obtain ⟨p0, hp, hle⟩ := exists_padicLabelPrime ha hD hy hQΛ hRS
  exact ⟨p0, hp, hle, separatesCosets_rename ρp f V
    (separatesCosets_of_threePiece _ permRename_mul permRename_one f S hstab hV)⟩

/-- The transfer bridge with the resolvent.  A function `Θ` separating the
cosets of `V` gives, on the literal labels, a squarefree resolvent over coset
representatives, and the `p₀`-adic prime exists with the explicit bound. -/
theorem padic_threePiece_resolvent {σ : Type*} {n : ℕ}
    (ρp : σ ≃ Fin n) {V : Subgroup (Equiv.Perm σ)} {κ : Type*} [Fintype κ]
    (rep : κ → Equiv.Perm (Fin n))
    (hrep : ∀ i j : κ,
      rep i • ((V.map (conjPerm ρp).toMonoidHom : Subgroup (Equiv.Perm (Fin n))) :
          Set (Equiv.Perm (Fin n))) =
        rep j • ((V.map (conjPerm ρp).toMonoidHom : Subgroup (Equiv.Perm (Fin n))) :
          Set (Equiv.Perm (Fin n)))
      ↔ i = j)
    (Θ : Equiv.Perm σ → ℂ)
    (hΘ : ∀ a b, Θ a = Θ b ↔
      a • (V : Set (Equiv.Perm σ)) = b • (V : Set (Equiv.Perm σ)))
    {a D : ℤ} (ha : a ≠ 0) (hD : D ≠ 0) {y Λ : ℕ} (hy : 2 ≤ y)
    (hQΛ : (2 * a * D).natAbs < 2 ^ Λ) (hRS : RosserSchoenfeld) :
    ∃ p0 : ℕ, PadicLabelPrime a D p0 ∧ p0 ≤ primeBound y Λ ∧
      (∏ i : κ,
        (Polynomial.X - Polynomial.C (Θ ((conjPerm ρp).symm (rep i))))).Separable := by
  obtain ⟨p0, hp, hle⟩ := exists_padicLabelPrime ha hD hy hQΛ hRS
  exact ⟨p0, hp, hle,
    separable_resolvent_of_transported_separation (conjPerm ρp) V rep hrep Θ hΘ⟩

end Combined

end GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer

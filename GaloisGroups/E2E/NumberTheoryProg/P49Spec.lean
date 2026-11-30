import GaloisGroups.E2E.NumberTheoryProg.P49Group
import GaloisGroups.E2E.NumberTheoryProg.P49Res2

/-!
# Proposition 4.9: the contract of the WP-6 subroutines

`model` and `coord` are the geometric steps of Theorem A4 (Propositions 4.5, 4.8, Lemma 4.7). The
contract `OuterSubsSpec` states what Proposition 4.9 uses of them, in the paper's terms:

* the model group `A ≤ Sym(n)` acting on coordinates, the normal subgroup `S ⊴ A` given by generators,
  the field part `ψ : A → ℤ/e` (additive, `S ≤ A₁ = ker ψ`), `A₁/S` cyclic, element orders `≤ n²`
  (Proposition 4.9, proof: `κ` at most the largest element order of `A`), `|A : S| ≤ n`;
* a coordinatization `ι₀` of the complex labels with `S ≤ ι₀ G ι₀⁻¹ ≤ A`;
* for every prime `p ∤ disc f` and residue roots `R` of `f` in `𝔽_p[x]/(m)`, a coordinatization
  `ι_p` of `R` with `ι_p ε ι₀⁻¹ ∈ A` whenever `R` are residue labels of `ℓ'` (`ε` the change of
  labels from `ℓ` to `ℓ'`): in the paper, `ι ρ_𝔓⁻¹ ι_p⁻¹ ∈ A` (D.22).

Costs: `model` and `coord` run in polynomial time.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

/-- `ι H ι⁻¹`. -/
def conjSub {n : ℕ} (ι : Perm (Fin n)) (H : Subgroup (Perm (Fin n))) : Subgroup (Perm (Fin n)) :=
  H.map (MulAut.conj ι).toMonoidHom

theorem mem_conjSub {n : ℕ} {ι x : Perm (Fin n)} {H : Subgroup (Perm (Fin n))} :
    x ∈ conjSub ι H ↔ ι⁻¹ * x * ι ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨ι⁻¹ * x * ι, h, by simp [mul_assoc]⟩

/-- The change of labels from `ℓ` to `ℓ'`: `GalLab f ℓ' = ε (GalLab f ℓ) ε⁻¹`. -/
def relab {f : ℤ[X]} (ℓ ℓ' : Labelling f) : Perm (Fin f.natDegree) := ℓ.trans ℓ'.symm

theorem galLab_eq_conjSub {f : ℤ[X]} (ℓ ℓ' : Labelling f) :
    GalLab f ℓ' = conjSub (relab ℓ ℓ') (GalLab f ℓ) := by
  rw [galLab_relabel ℓ ℓ', conjSub]
  congr 1

/-- **What Proposition 4.9 uses of the model data and the coordinatization.** -/
def ModelOK (f : ℤ[X]) (ℓ : Labelling f) (M : OuterModel f.natDegree)
    (co : ℕ → ℤ[X] → List ℤ[X] → Option (Perm (Fin f.natDegree))) : Prop :=
  ∃ (A : Subgroup (Perm (Fin f.natDegree))) (ι₀ : Perm (Fin f.natDegree)),
    1 ≤ M.e ∧ genGroup M.sGens ≤ A ∧
    (∀ g ∈ A, ∀ s ∈ genGroup M.sGens, g * s * g⁻¹ ∈ genGroup M.sGens) ∧
    (∀ x ∈ A, ∀ y ∈ A, M.psi (x * y) = M.psi x + M.psi y) ∧
    (∀ s ∈ genGroup M.sGens, M.psi s = 0) ∧
    (∃ z ∈ A, M.psi z = 0 ∧ ∀ x ∈ A, M.psi x = 0 → ∃ j : ℤ, x * (z ^ j)⁻¹ ∈ genGroup M.sGens) ∧
    (∀ x ∈ A, orderOf x ≤ f.natDegree ^ 2) ∧
    (genGroup M.sGens).relIndex A ≤ f.natDegree ∧
    genGroup M.sGens ≤ conjSub ι₀ (GalLab f ℓ) ∧ conjSub ι₀ (GalLab f ℓ) ≤ A ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, co p m R = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * ι₀⁻¹ ∈ A

/-- **The contract of the WP-6 subroutines used by Proposition 4.9.** -/
def OuterSubsSpec (model : ModelProg) (coord : CoordProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → ∀ f a ℓ, GoodInput f a ℓ → Prop45Hyp f ℓ →
      ∃ M, (model f a).run O = some M ∧ ModelOK f ℓ M fun p m R => (coord f a M p m R).run O) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (model f a).cost O ≤ K * (inSize f a + 2) ^ K ∧
      ∀ M p m R, (coord f a M p m R).cost O ≤
        K * (inSize f a + p + polySize m + (R.map polySize).sum + 2) ^ K)

end GaloisGroups.E2E.NumberTheoryProg

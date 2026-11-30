import GaloisGroups.E2E.NumberTheoryProg.P12Correct

/-!
# Proposition 1.2: correctness of `red12`, part 2 (the steps after the quintic)

**`red12Tail_correct`**: for `GoodInput h a ℓ`, `k ≥ 2`, and the quintic data of `QuinticData h`,
`genGroup ((red12Tail primAlg h a Al y).run O) = GalLab h ℓ` for every oracle meeting `Level0Spec`
and every algorithm `primAlg` for primitive groups.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory

variable {O : GOracle}

/-- The value of `Φ_c` at the labelled roots, for the program's expression. -/
theorem slpVal_phiSLP {N : ℤ[X]} (ℓN : Labelling N) {k : ℕ} (hM : 0 < N.natDegree)
    (grp : Fin k → List ℕ) (d c : ℕ) (m : Fin (5 ^ k)) :
    slpVal ℓN (phiSLP hM grp d c m) =
      PhiC (fun i j => (ℓN (varOf hM grp i j) : ℂ)) d c (decode (rfl : 5 ^ k = 5 ^ k) m) := by
  rw [slpVal, phiSLP, SExpr.eval_toSLP, eval_phiE]; rfl

/-- The value of the relabelled expression. -/
theorem slpVal_relabel_phiSLP {N : ℤ[X]} (ℓN : Labelling N) {k : ℕ} (hM : 0 < N.natDegree)
    (grp : Fin k → List ℕ) (d c : ℕ) (m : Fin (5 ^ k)) (π : Perm (Fin N.natDegree)) :
    slpVal ℓN ((phiSLP hM grp d c m).relabel π) =
      PhiC (fun i j => (ℓN (π (varOf hM grp i j)) : ℂ)) d c (decode (rfl : 5 ^ k = 5 ^ k) m) := by
  rw [slpVal_relabel, phiSLP, SExpr.eval_toSLP, eval_phiE]; rfl

/-- `Φ_c` commutes with an automorphism acting in product form. -/
theorem phiC_act {L : IntermediateField ℚ ℂ} {k : ℕ} (B : Blocks (L ≃ₐ[ℚ] L) L k)
    (ξ : Fin k → Fin 5 → ℂ) (hBξ : ∀ i j, (B.ξ i j : ℂ) = ξ i j) (ρ : L ≃ₐ[ℚ] L) (d c : ℕ)
    (w : Fin k → Fin 5) :
    PhiC (fun i j => ((ρ (B.ξ i j) : L) : ℂ)) d c w = PhiC ξ d c (B.actFun ρ w) := by
  classical
  have h1 : ∀ w', PhiC ξ d c w' = ((B.Phi d c w' : L) : ℂ) := fun w' => by
    simp only [Blocks.Phi, PhiC]; push_cast; simp only [hBξ]
  have h2 : PhiC (fun i j => ((ρ (B.ξ i j) : L) : ℂ)) d c w = ((ρ (B.Phi d c w) : L) : ℂ) := by
    simp only [Blocks.Phi, PhiC, map_sum, map_mul, map_pow, map_natCast]; push_cast; rfl
  rw [h2, h1]
  exact congrArg (fun x : L => (x : ℂ)) (B.Phi_smul d c ρ w)

end GaloisGroups.E2E.NumberTheoryProg

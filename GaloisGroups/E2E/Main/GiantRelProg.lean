import Mathlib
import GaloisGroups.E2E.Interface.Contracts2
import GaloisGroups.E2E.Main.Poly

/-!
# The relative giant test (Theorem 2.4 over a number field): the program and its cost

`chainTest stage k K g` runs the stabilizer chain of length `k` of `g` over `K` (Lemma 2.3): it asks
the level-0 oracle `factorNF` [Len83, Lan85] for the irreducible factors of `g` over `K`, adjoins a
root of the first factor and divides it out (`stage`, the cited computation of the number field
`K(α)` and of the cofactor `g/(X - α)`), and continues. The answer is `true` iff each of the `k`
polynomials is irreducible over its field. `giantRelP stage` is the chain of length `6`.

* `IsRootStageAlg stage` is the cited computation (H. Cohen, *A Course in Computational Algebraic
  Number Theory*, GTM 138, Springer 1993: primitive elements, minimal polynomials by resultants,
  coordinates), on top of the factorization [Len83, Lan85] that is level-0.
* `chainTest_cost`: the cost is `C (size K + size g + 2)^C`.
-/

namespace GaloisGroups.E2E

open Polynomial

/-- Programs adjoining a root of an irreducible factor `h` of `g` to the number field `K`:
the output is the new presentation `K'` and the cofactor `g'` of `g` over `K'`. -/
abbrev RootStageProg : Type := NFData → NFPoly → NFPoly → GProg (NFData × NFPoly)

/-- **Cited computation: adjoining a root to a number field** (H. Cohen, *A Course in Computational
Algebraic Number Theory*, GTM 138, Springer 1993: primitive elements and minimal polynomials by
resultants; the factorization of `g` over `K` is [Len83, Lan85]). For a valid
presentation of `K`, monic `g` over `K` and a monic irreducible factor `h` of `g` over `K`, the
output `(K', g')` consists of a valid presentation `K'` of `K(α)` for a root `α` of `h` and a
polynomial `g'` over `K'` with `g' (X - α) = g`; the cost and the output size are polynomial in the
size of the input. -/
def IsRootStageAlg (stage : RootStageProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ (K : NFData) (g h : NFPoly), K.Valid → (g.toK K).Monic → (h.toK K).Monic →
        Irreducible (h.toK K) → h.toK K ∣ g.toK K →
      ((stage K g h).run O).1.Valid ∧
        ∃ α ∈ (h.toK K).rootSet ℂ,
          ((stage K g h).run O).1.field =
              (IntermediateField.adjoin K.field ({α} : Set ℂ)).restrictScalars ℚ ∧
            NFPoly.toC ((stage K g h).run O).1 ((stage K g h).run O).2 * (X - C α) =
              NFPoly.toC K g) ∧
    (AnsSizeBound O → ∃ C : ℕ, ∀ (K : NFData) (g h : NFPoly),
      (stage K g h).cost O ≤ C * (K.size + g.size + h.size + 2) ^ C ∧
      ((stage K g h).run O).1.size + ((stage K g h).run O).2.size ≤
        C * (K.size + g.size + h.size + 2) ^ C)

/-- The query `factorNF K g` [Len83, Lan85], with its answer typed as a list of polynomials. -/
def askFactorNF (K : NFData) (g : NFPoly) : GProg (List NFPoly) := ask (.factorNF K g)

@[simp] theorem run_askFactorNF (O : GOracle) (K : NFData) (g : NFPoly) :
    (askFactorNF K g).run O = ansFactorNF O K g := rfl

theorem cost_askFactorNF (O : GOracle) (K : NFData) (g : NFPoly) :
    (askFactorNF K g).cost O = O.cost (.factorNF K g) := Prog.cost_ask O _

/-- **The stabilizer chain of length `k`.**

Uncharged local steps: the comparison `fs.length = 1`, taking the head of the answer and the Boolean
conjunction: constant. -/
def chainTest (stage : RootStageProg) : ℕ → NFData → NFPoly → GProg Bool
  | 0, _, _ => pure true
  | k + 1, K, g => do
      let fs ← askFactorNF K g
      let p ← stage K g (fs.headD [])
      let b ← chainTest stage k p.1 p.2
      pure (decide (fs.length = 1) && b)

/-- **The relative giant test**: the stabilizer chain of length `6`. -/
def giantRelP (stage : RootStageProg) (K : NFData) (g : NFPoly) : GProg Bool :=
  chainTest stage 6 K g

theorem run_chainTest_succ (stage : RootStageProg) (O : GOracle) (k : ℕ) (K : NFData)
    (g : NFPoly) :
    (chainTest stage (k + 1) K g).run O =
      (decide ((ansFactorNF O K g).length = 1) &&
        (chainTest stage k ((stage K g ((ansFactorNF O K g).headD [])).run O).1
          ((stage K g ((ansFactorNF O K g).headD [])).run O).2).run O) := by
  simp only [chainTest, Prog.run_bind, run_askFactorNF, Prog.run_pure']
  rfl

/-! ### Cost -/

theorem le_form {a K E X : ℕ} (h : a ≤ K * (X + 2) ^ E) : a ≤ (K + E) * (X + 2) ^ (K + E) :=
  h.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (pow_add_two_mono X (Nat.le_add_left _ _)))

theorem headD_size_le (l : List NFPoly) : (l.headD []).size ≤ (l.map NFPoly.size).sum + 1 := by
  cases l with
  | nil => simp [NFPoly.size]
  | cons a t => simp only [List.headD_cons, List.map_cons, List.sum_cons]; omega

/-- The arithmetic of one step of the chain. -/
theorem chain_arith (Kq Ka Cs Ck : ℕ) :
    ∃ C : ℕ, ∀ X cf hs cs so cc : ℕ, cf ≤ Kq * (X + 2) ^ Kq → hs ≤ Ka * (X + 2) ^ Ka + 1 →
      cs ≤ Cs * (X + hs + 2) ^ Cs → so ≤ Cs * (X + hs + 2) ^ Cs → cc ≤ Ck * (so + 2) ^ Ck →
      cf + (cs + cc) ≤ C * (X + 2) ^ C := by
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = (2 * (Ka + 2) + 2) * Cs := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = Cs + E2 := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ E3, E3 = (2 * K2 + 2) * Ck := ⟨_, rfl⟩
  refine ⟨Kq + Cs + Ck + Kq + E2 + E3, fun X cf hs cs so cc hcf hhs hcs hso hcc => ?_⟩
  have hY : X + hs ≤ (Ka + 2) * (X + 2) ^ (Ka + 2) := by
    have h1 : X + 2 ≤ (X + 2) ^ (Ka + 2) := Nat.le_self_pow (by omega) _
    have h2 : (X + 2) ^ Ka ≤ (X + 2) ^ (Ka + 2) := pow_add_two_mono X (by omega)
    have h3 : Ka * (X + 2) ^ Ka ≤ Ka * (X + 2) ^ (Ka + 2) := Nat.mul_le_mul_left _ h2
    have h4 : (Ka + 2) * (X + 2) ^ (Ka + 2) = Ka * (X + 2) ^ (Ka + 2) + 2 * (X + 2) ^ (Ka + 2) := by
      ring
    omega
  have e1 : (X + hs + 2) ^ Cs ≤ (X + 2) ^ E2 := by
    rw [hE2]; exact pow_comp_le Cs hY
  have h2 : cs ≤ Cs * (X + 2) ^ E2 := hcs.trans (Nat.mul_le_mul_left _ e1)
  have h3 : so ≤ K2 * (X + 2) ^ K2 := by
    rw [hK2]; exact le_form (hso.trans (Nat.mul_le_mul_left _ e1))
  have e2 : (so + 2) ^ Ck ≤ (X + 2) ^ E3 := by
    rw [hE3]; exact pow_comp_le Ck h3
  have h4 : cc ≤ Ck * (X + 2) ^ E3 := hcc.trans (Nat.mul_le_mul_left _ e2)
  have s := poly_add_le X Kq Cs Kq E2
  have s2 := poly_add_le X (Kq + Cs) Ck (Kq + E2) E3
  have hm : (Kq + Cs + Ck) * (X + 2) ^ (Kq + E2 + E3) ≤
      (Kq + Cs + Ck + Kq + E2 + E3) * (X + 2) ^ (Kq + Cs + Ck + Kq + E2 + E3) :=
    Nat.mul_le_mul (by omega) (pow_add_two_mono X (by omega))
  linarith

theorem chainTest_cost {stage : RootStageProg} (hS : IsRootStageAlg stage) {O : GOracle}
    (hO : Level0Spec O) (k : ℕ) :
    ∃ C : ℕ, ∀ (K : NFData) (g : NFPoly),
      (chainTest stage k K g).cost O ≤ C * (K.size + g.size + 2) ^ C := by
  induction k with
  | zero => exact ⟨0, fun K g => by simp [chainTest]⟩
  | succ k ih =>
    obtain ⟨Ck, hCk⟩ := ih
    obtain ⟨Kq, hKq⟩ := hO.cost
    obtain ⟨Ka, hKa⟩ := hO.ansBound
    obtain ⟨Cs, hCs⟩ := (hS O hO).2 hO.ansBound
    obtain ⟨C, hC⟩ := chain_arith Kq Ka Cs Ck
    refine ⟨C, fun K g => ?_⟩
    have hcost : (chainTest stage (k + 1) K g).cost O = O.cost (.factorNF K g) +
        ((stage K g ((ansFactorNF O K g).headD [])).cost O +
          (chainTest stage k ((stage K g ((ansFactorNF O K g).headD [])).run O).1
            ((stage K g ((ansFactorNF O K g).headD [])).run O).2).cost O) := by
      simp only [chainTest, Prog.cost_bind, cost_askFactorNF, run_askFactorNF, Prog.cost_pure',
        Nat.add_zero]
    rw [hcost]
    have hfac : O.cost (.factorNF K g) ≤ Kq * (K.size + g.size + 2) ^ Kq := hKq _
    have hq : ((ansFactorNF O K g).map NFPoly.size).sum + 1 ≤
        Ka * (K.size + g.size + 2) ^ Ka := hKa (.factorNF K g)
    have hhs := headD_size_le (ansFactorNF O K g)
    generalize ansFactorNF O K g = fs at hq hhs ⊢
    generalize fs.headD [] = h at hhs ⊢
    have hstage := hCs K g h
    have hck := hCk
    generalize (stage K g h).run O = p at hstage ⊢
    exact hC (K.size + g.size) _ h.size _ _ _ hfac (by omega) hstage.1 hstage.2 (hck p.1 p.2)

end GaloisGroups.E2E

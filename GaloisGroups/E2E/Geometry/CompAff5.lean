import GaloisGroups.E2E.Geometry.CompAff4
import GaloisGroups.E2E.Geometry.CompP5

/-!
# Label permutations of affine maps (affine step 8)

In the affine space with coordinate data (`exists_adata`), `κ x = σ ∘ acoord x` is a bijection of the
labels with `K^{k+2}`. Computable maps of affine coordinate vectors (`opElemA`, `opTransA`, `opDiagA`,
`opPowA`) induce label permutations `permA Op` (`labelOfA` finds the label with given affine
coordinates). `permA_eq`: if `σ ∘ Op v = M (σ ∘ v)` for a perm `M` of `K^{k+2}`, then
`permA Op = κ⁻¹ ∘ M ∘ κ`.

Uncharged local work: `labelOfA`: `n` comparisons of coordinate vectors; `permA`: `n` calls.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) {k : ℕ}

/-- The label with the given affine coordinates. -/
def labelOfA (w : Fin (k + 2) → Fin (hatN Lb (affO bs))) : Fin n :=
  ((List.finRange n).find? fun y => decide (acoord (k := k) Lb bs y = w)).getD dflt

/-- The permutation of the labels induced by a map of affine coordinate vectors. -/
def permA (Op : (Fin (k + 2) → Fin (hatN Lb (affO bs))) → (Fin (k + 2) → Fin (hatN Lb (affO bs)))) :
    Perm (Fin n) :=
  permOfFun fun x => labelOfA Lb bs (Op (acoord (k := k) Lb bs x))

/-- `x_i ↦ x_i + a x_j`. -/
def opElemA (i j : Fin (k + 2)) (a : Fin (hatN Lb (affO bs)))
    (v : Fin (k + 2) → Fin (hatN Lb (affO bs))) : Fin (k + 2) → Fin (hatN Lb (affO bs)) :=
  Function.update v i (addP (LHatB Lb (affO bs)) (affFrame Lb bs k) (v i)
    (mulP (LHatB Lb (affO bs)) (affFrame Lb bs k) a (v j)))

/-- `x_i ↦ x_i + a`. -/
def opTransA (i : Fin (k + 2)) (a : Fin (hatN Lb (affO bs)))
    (v : Fin (k + 2) → Fin (hatN Lb (affO bs))) : Fin (k + 2) → Fin (hatN Lb (affO bs)) :=
  Function.update v i (addP (LHatB Lb (affO bs)) (affFrame Lb bs k) (v i) a)

/-- `x_i ↦ a x_i`. -/
def opDiagA (i : Fin (k + 2)) (a : Fin (hatN Lb (affO bs)))
    (v : Fin (k + 2) → Fin (hatN Lb (affO bs))) : Fin (k + 2) → Fin (hatN Lb (affO bs)) :=
  Function.update v i (mulP (LHatB Lb (affO bs)) (affFrame Lb bs k) a (v i))

/-- `x ↦ x^m` coordinatewise. -/
def opPowA (m : ℕ) (v : Fin (k + 2) → Fin (hatN Lb (affO bs))) :
    Fin (k + 2) → Fin (hatN Lb (affO bs)) :=
  fun i => powP (LHatB Lb (affO bs)) (affFrame Lb bs k) (v i) m

variable {Lb} {bs}

section Model

variable {K : Type} [Field K] [Finite K] {σ : Fin (hatN Lb (affO bs)) → K}
  {ιp : Fin (hatN Lb (affO bs)) ≃ ℙ K (Fin (k + 3) → K)}

/-- `σ ∘ ·` of an affine coordinate vector. -/
def sva (σ : Fin (hatN Lb (affO bs)) → K) (v : Fin (k + 2) → Fin (hatN Lb (affO bs))) :
    Fin (k + 2) → K := fun j => σ (v j)

theorem permA_eq (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    (κ : Fin n ≃ (Fin (k + 2) → K)) (hκ : ∀ x, κ x = sva σ (acoord Lb bs x))
    (M : Perm (Fin (k + 2) → K))
    (Op : (Fin (k + 2) → Fin (hatN Lb (affO bs))) → (Fin (k + 2) → Fin (hatN Lb (affO bs))))
    (hOp : ∀ x, (∀ j, OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (Op (acoord Lb bs x) j)) ∧
      sva σ (Op (acoord Lb bs x)) = M (sva σ (acoord Lb bs x))) :
    permA Lb bs Op = κ.symm.permCongr M := by
  have hbase : ∀ x j, OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (acoord Lb bs x j) :=
    fun x j => D.base _ _
  have hacinj : ∀ x y, acoord Lb bs x = acoord (k := k) Lb bs y → x = y := fun x y h => by
    apply κ.injective
    rw [hκ, hκ, h]
  have hf : ∀ x, labelOfA Lb bs (Op (acoord Lb bs x)) = κ.symm (M (κ x)) := by
    intro x
    set y₀ := κ.symm (M (κ x)) with hy₀
    have hy : acoord (k := k) Lb bs y₀ = Op (acoord Lb bs x) := by
      funext j
      apply D.inj _ _ (hbase _ _) ((hOp x).1 j)
      have h1 : sva σ (acoord Lb bs y₀) = M (κ x) := by
        rw [← hκ y₀, hy₀, Equiv.apply_symm_apply]
      have h2 : sva σ (Op (acoord Lb bs x)) = M (κ x) := by rw [(hOp x).2, hκ x]
      exact (congrFun h1 j).trans (congrFun h2 j).symm
    unfold labelOfA
    rcases hf : (List.finRange n).find? fun y => decide (acoord (k := k) Lb bs y = Op (acoord Lb bs x))
      with _ | y
    · exfalso
      have := List.find?_eq_none.1 hf y₀ (List.mem_finRange y₀)
      simp [hy] at this
    · have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      show y = y₀
      exact hacinj _ _ (this.trans hy.symm)
  have hinj : Function.Injective fun x => labelOfA Lb bs (Op (acoord (k := k) Lb bs x)) := fun x y h => by
    simp only [hf] at h
    exact κ.injective (M.injective (κ.symm.injective h))
  refine Equiv.ext fun x => ?_
  unfold permA
  rw [permOfFun_apply hinj]
  simp only [hf, Equiv.permCongr_apply, Equiv.symm_symm]

end Model

end GaloisGroups.E2E.Geometry

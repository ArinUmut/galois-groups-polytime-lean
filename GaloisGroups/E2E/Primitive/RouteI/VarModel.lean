import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterQRHFreeSLPs
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Interface.Contracts2

/-!
# Route I variable models (`GaloisGroups.E2E.Primitive.RouteI.VarModel`)

A variable model presents the root values through `N` point variables. Each point variable `y_j`
is the value of a straight-line expression `yE j` in the roots, and a permutation `π` of the roots
acts on the variables by `σ π`. A model is valid for a labelling `ℓ` and a group `A` when the point
values are pairwise distinct, every `π ∈ A` relabels `yE j` to `yE (σ π j)` at all points, and `σ`
is a homomorphism on `A` with `σ 1 = 1`.

Contents:
* `permOnSubsetFamily_mul_of_mem`, `permOnSubsetFamily_one`: the induced permutation of a
  `G`-stable subset family is multiplicative on `G` and fixes `1`.
* `VarModel`, `VarModel.Valid`.
* `yPowBase`, `eval_yPowBase`, `yPowBase_relabel_eval`: the power bases `(y_j^d)_{d < N}` and
  their relabelling.
* `vmOfSubsetFamily`, `vmOfSubsetFamily_valid`: the `G3` subset-product model.
* `vmOfPoints`, `vmOfPoints_valid`: the point model `yE j = X_j`, `σ = id`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.RouteI

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E

/-! ## 1. Permutations of a `G`-stable subset family -/

section SubsetFamilyPerm

variable {n M : ℕ}

/-- On a `G`-stable subset family, the induced permutation of `π * ρ` is the product of the induced
permutations of `π` and `ρ` when `π, ρ ∈ G`. -/
theorem permOnSubsetFamily_mul_of_mem {G : Subgroup (Perm (Fin n))} {B : Fin M → List (Fin n)}
    (hB : IsSubsetFamily G B) {π ρ : Perm (Fin n)} (hπ : π ∈ G) (hρ : ρ ∈ G) :
    permOnSubsetFamily B (π * ρ) = permOnSubsetFamily B π * permOnSubsetFamily B ρ := by
  ext k
  refine congrArg Fin.val (hB.1 ?_)
  have h12 := permOnSubsetFamily_apply hB (G.mul_mem hπ hρ) k
  have h2 := permOnSubsetFamily_apply hB hρ k
  have h1 := permOnSubsetFamily_apply hB hπ (permOnSubsetFamily B ρ k)
  have hcomp : (B k).toFinset.map (π * ρ).toEmbedding =
      ((B k).toFinset.map ρ.toEmbedding).map π.toEmbedding := by
    rw [Finset.map_map]; rfl
  rw [h2, h1] at hcomp
  exact h12.symm.trans hcomp

/-- On a `G`-stable subset family, the induced permutation of `1` is `1`. -/
theorem permOnSubsetFamily_one {G : Subgroup (Perm (Fin n))} {B : Fin M → List (Fin n)}
    (hB : IsSubsetFamily G B) : permOnSubsetFamily B 1 = 1 := by
  ext k
  refine congrArg Fin.val (hB.1 ?_)
  have h := permOnSubsetFamily_apply hB G.one_mem k
  have h1 : (B k).toFinset.map (1 : Perm (Fin n)).toEmbedding = (B k).toFinset := by
    ext z
    simp [Equiv.Perm.one_def]
  exact h.symm.trans h1

end SubsetFamilyPerm

/-! ## 2. Variable models and validity -/

/-- A variable model over `n` roots: `N` point variables `yE j`, given by expression trees in the
roots, and the induced action `σ` of permutations of the roots on the point variables. -/
structure VarModel (n : ℕ) where
  /-- The number of point variables. -/
  N : ℕ
  /-- The expression of the `j`-th point variable. -/
  yE : Fin N → SExpr n
  /-- The permutation of the point variables induced by a permutation of the roots. -/
  σ : Perm (Fin n) → Perm (Fin N)

/-- `vm` is valid for `ℓ` and `A` when:
* the point values `slpVal ℓ (yE j)` are pairwise distinct;
* every `π ∈ A` relabels `yE j` to `yE (σ π j)`, at every point `x : Fin f.natDegree → ℂ`;
* `σ` is multiplicative on `A` and `σ 1 = 1`. -/
def VarModel.Valid {f : ℤ[X]} (vm : VarModel f.natDegree) (ℓ : Labelling f)
    (A : Subgroup (Perm (Fin f.natDegree))) : Prop :=
  Function.Injective (fun j => slpVal ℓ (vm.yE j).toSLP) ∧
  (∀ π ∈ A, ∀ (j : Fin vm.N) (x : Fin f.natDegree → ℂ),
    ((vm.yE j).toSLP.relabel π).eval x = ((vm.yE (vm.σ π j)).toSLP).eval x) ∧
  (∀ π ∈ A, ∀ ρ ∈ A, vm.σ (π * ρ) = vm.σ π * vm.σ ρ) ∧
  vm.σ 1 = 1

/-! ## 3. Power bases -/

section PowerBases

variable {n : ℕ}

/-- The list `[y_j^0, y_j^1, …, y_j^{N-1}]` of straight-line programs of the `j`-th point variable. -/
def yPowBase (vm : VarModel n) (j : Fin vm.N) : List (SLP n) :=
  (List.range vm.N).map fun d => (SExpr.powE (vm.yE j) d).toSLP

/-- Evaluating the power base of `yE j` at `x` gives the powers of the value of `yE j`. -/
theorem eval_yPowBase {R : Type*} [CommRing R] (vm : VarModel n) (j : Fin vm.N)
    (x : Fin n → R) :
    (yPowBase vm j).map (fun P => P.eval x) =
      (List.range vm.N).map fun d => (vm.yE j).eval x ^ d := by
  simp [yPowBase, List.map_map, SExpr.eval_toSLP, SExpr.eval_powE]

/-- Relabelling the power base of `yE j` by `π ∈ A` evaluates as the power base of
`yE (σ π j)`, at every point. -/
theorem yPowBase_relabel_eval {f : ℤ[X]} {ℓ : Labelling f}
    {A : Subgroup (Perm (Fin f.natDegree))} {vm : VarModel f.natDegree}
    (hV : vm.Valid ℓ A) {π : Perm (Fin f.natDegree)} (hπ : π ∈ A)
    (j : Fin vm.N) (x : Fin f.natDegree → ℂ) :
    ((yPowBase vm j).map fun P => P.relabel π).map (fun P => P.eval x) =
      (yPowBase vm (vm.σ π j)).map fun P => P.eval x := by
  have hrel : (vm.yE j).eval (fun i => x (π i)) = (vm.yE (vm.σ π j)).eval x := by
    have h := hV.2.1 π hπ j x
    simpa only [eval_relabel_eq, SExpr.eval_toSLP] using h
  simp only [yPowBase, List.map_map, Function.comp_def, eval_relabel_eq, SExpr.eval_toSLP,
    SExpr.eval_powE, hrel]

end PowerBases

/-! ## 4. Concrete variable models -/

/-- The `G3` variable model of a subset family `B` at the constant `c`: the point variables are the
subset products `yE k = ∏_{i ∈ B k} (c - X_i)` and `σ` is the induced permutation of `B`. -/
def vmOfSubsetFamily {n M : ℕ} (c : ℤ) (B : Fin M → List (Fin n)) : VarModel n :=
  ⟨M, fun k => subsetProdE c (B k), fun π => permOnSubsetFamily B π⟩

/-- The subset-product model is valid for `A` when `B` is an `A`-stable subset family and the
subset products at `c` have pairwise distinct values under the labelling `ℓ`. -/
theorem vmOfSubsetFamily_valid {f : ℤ[X]} {ℓ : Labelling f}
    {A : Subgroup (Perm (Fin f.natDegree))} {M : ℕ} {c : ℤ}
    {B : Fin M → List (Fin f.natDegree)} (hB : IsSubsetFamily A B)
    (hinj : Function.Injective fun k : Fin M => slpVal ℓ (subsetProdSLP c (B k))) :
    (vmOfSubsetFamily c B : VarModel f.natDegree).Valid ℓ A := by
  unfold VarModel.Valid
  exact ⟨hinj, fun π hπ j x => eval_relabel_subsetProdSLP_all hB hπ c j x,
    fun _ hπ _ hρ => permOnSubsetFamily_mul_of_mem hB hπ hρ, permOnSubsetFamily_one hB⟩

/-- The point model on `n` variables: `yE j = X_j` and `σ` is the identity. -/
def vmOfPoints (n : ℕ) : VarModel n :=
  ⟨n, fun j => SExpr.var j, fun π => π⟩

/-- The point model is valid for every labelling `ℓ` and every group `A`: the values `ℓ j` are
pairwise distinct because `ℓ` is a bijection, and relabelling by `π` permutes the variables. -/
theorem vmOfPoints_valid {f : ℤ[X]} (ℓ : Labelling f)
    (A : Subgroup (Perm (Fin f.natDegree))) :
    (vmOfPoints f.natDegree).Valid ℓ A := by
  unfold VarModel.Valid
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro a b hab
    have h : (ℓ a : ℂ) = (ℓ b : ℂ) := by
      simpa [vmOfPoints, slpVal, SExpr.eval_toSLP, SExpr.eval] using hab
    exact ℓ.injective (Subtype.val_injective h)
  · intro π _ j x
    simp only [vmOfPoints]
    rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP]
    rfl
  · intro π _ ρ _
    rfl

end GaloisGroups.E2E.Primitive.RouteI

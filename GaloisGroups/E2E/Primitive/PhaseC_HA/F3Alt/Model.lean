import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Interface.Contracts2
import GaloisGroups.E2E.CameronGalois.JohnsonComp
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.PhaseC_HA.SharedK0

set_option autoImplicit false

/-!
# `F3.alt` finite coordinate model, canonical orbital graphs, and rigidity (`PhaseC_HA/F3Alt/Model.lean`)

Provides the shared coordinate, matrix, permutation, and graph model for both `b = 1` and `b ≥ 2`
`F3.alt` affine branches:
1. Computable vector/tensor representation `Fin (altDim p c * b) → ZMod p`, `rootVecA`, `permActA`,
   `tensorActVec`, `modelTransPerm`, `modelLinPerm`, `modelLinPermB1`, and `modelGraphOfGenList`.
2. Computable `heavyAdj` / `heavySliceComps`, `primePowerDecomp`, and `allGLB`.
3. Algebraic bridge `altVecEquivDeletedPerm : (Fin (altDim p c) → ZMod p) ≃ₗ[ZMod p] DeletedPermModule (ZMod p) c`.
4. Four-root literal lift (`rootVecA_four_sum_zero`), exact `C(0, z)` and `heavyAdj` characterization,
   `Rook(c)` / `J(c, 2)` slice rigidity (`whitneyLineGraph_proved`), parallelogram additivity
   (`aut_model_linear`), `Aut(Γ_model)` rigidity for `b = 1` and `b ≥ 2`, and `aut_alternating_of_linear`
   (normalizer of `A_c ⊗ 1` in `GL(A ⊗ B)` via `GaloisGroups.johnson_aut_induced` on `J(c, 3)`).
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable coordinate, matrix, permutation, and graph primitives -/

/-- Canonical dimension of `DeletedPermModule (ZMod p) c`: `c - 2` if `p ∣ c`, else `c - 1`. -/
def altDim (p c : ℕ) : ℕ := if p ∣ c then c - 2 else c - 1

/-- Lift `u : Fin (altDim p c) → ZMod p` canonically to `sumZeroSubmodule (ZMod p) c`. -/
def liftAltVec (p c : ℕ) (u : Fin (altDim p c) → ZMod p) : Fin c → ZMod p :=
  if _hdiv : p ∣ c then
    fun i =>
      if _h0 : i.1 = 0 then 0
      else if hlt : i.1 - 1 < altDim p c then u ⟨i.1 - 1, hlt⟩
      else - ∑ j : Fin (altDim p c), u j
  else
    fun i =>
      if hlt : i.1 < altDim p c then u ⟨i.1, hlt⟩
      else - ∑ j : Fin (altDim p c), u j

/-- Project `v : Fin c → ZMod p` canonically onto `Fin (altDim p c) → ZMod p`. -/
def projAltVec (p c : ℕ) (v : Fin c → ZMod p) : Fin (altDim p c) → ZMod p :=
  if hdiv : p ∣ c then
    fun j =>
      let i0 : Fin c := ⟨0, by
        have hj := j.isLt; unfold altDim at hj; split_ifs at hj <;> omega⟩
      let i1 : Fin c := ⟨j.1 + 1, by
        have hj := j.isLt; simp only [altDim, hdiv, ↓reduceIte] at hj; omega⟩
      v i1 - v i0
  else
    fun j =>
      let i : Fin c := ⟨j.1, by
        have hj := j.isLt; simp only [altDim, hdiv, ↓reduceIte] at hj; omega⟩
      v i

/-- Canonical `e_i - e_j` root vector inside `Fin (altDim p c) → ZMod p`. -/
def rootVecA (p c : ℕ) (i j : Fin c) : Fin (altDim p c) → ZMod p :=
  projAltVec p c (fun k => (if k = i then (1 : ZMod p) else 0) - if k = j then 1 else 0)

/-- Flatten `Fin a → Fin b → ZMod p` to `Fin (a * b) → ZMod p`. -/
def matToVec (p a b : ℕ) (M : Fin a → Fin b → ZMod p) : Fin (a * b) → ZMod p :=
  fun k => M ⟨k.1 / b, Nat.div_lt_of_lt_mul (by rw [mul_comm b a]; exact k.isLt)⟩
    ⟨k.1 % b, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hb0 => by
      subst hb0; exact Nat.not_lt_zero k.1 (by simpa using k.isLt))⟩

/-- Unflatten `Fin (a * b) → ZMod p` to `Fin a → Fin b → ZMod p`. -/
def vecToMat (p a b : ℕ) (v : Fin (a * b) → ZMod p) : Fin a → Fin b → ZMod p :=
  fun i j => v ⟨i.1 * b + j.1, by
    have hi : i.1 + 1 ≤ a := i.2
    have h1 : i.1 * b + j.1 < i.1 * b + b := Nat.add_lt_add_left j.2 _
    have h2 : i.1 * b + b = (i.1 + 1) * b := by ring
    have h3 : (i.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
    omega⟩

/-- Rank-1 tensor `u ⊗ w` in `Fin (a * b) → ZMod p`. -/
def tensorVec (p a b : ℕ) (u : Fin a → ZMod p) (w : Fin b → ZMod p) : Fin (a * b) → ZMod p :=
  matToVec p a b fun i j => u i * w j

/-- Action of `σ : Perm (Fin c)` on `Fin (altDim p c) → ZMod p`. -/
def permActA (p c : ℕ) (σ : Perm (Fin c)) (u : Fin (altDim p c) → ZMod p) :
    Fin (altDim p c) → ZMod p :=
  projAltVec p c (fun i => liftAltVec p c u (σ⁻¹ i))

/-- Action of `(σ, T)` on `Fin (altDim p c * b) → ZMod p`. -/
def tensorActVec (p c b : ℕ) (σ : Perm (Fin c)) (T : Fin b → Fin b → ZMod p)
    (v : Fin (altDim p c * b) → ZMod p) : Fin (altDim p c * b) → ZMod p :=
  let M := vecToMat p (altDim p c) b v
  let M' : Fin (altDim p c) → Fin b → ZMod p := fun i j =>
    ∑ k : Fin b, (permActA p c σ (fun i' => M i' k) i) * T j k
  matToVec p (altDim p c) b M'

/-- Translation permutation `x ↦ x + v` on `Fin n` (`n = p ^ m`). -/
def modelTransPerm (p m n : ℕ) (hp : 2 ≤ p) (hn : n = p ^ m) (v : Fin m → ZMod p) :
    Perm (Fin n) :=
  (Equiv.permCongr (finCongr hn.symm))
    ((Equiv.permCongr (zvecEquivFin p m hp)) (Equiv.addLeft v))

/-- Linear-model permutation on `Fin n` induced by `(σ, T)` with inverse `(σ⁻¹, Tinv)`. -/
def modelLinPerm (p c b n : ℕ) (hp : 2 ≤ p) (hn : n = p ^ (altDim p c * b))
    (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p) : Perm (Fin n) :=
  let e := (zvecEquivFin p (altDim p c * b) hp).trans (finCongr hn.symm)
  permOfTables n (fun x => e (tensorActVec p c b σ T (e.symm x)))
    (fun x => e (tensorActVec p c b σ⁻¹ Tinv (e.symm x)))

/-- Scalar-times-`S_c` permutation on `Fin n` for `b = 1`. -/
def modelLinPermB1 (p c n : ℕ) (hp : 2 ≤ p) (hn : n = p ^ altDim p c)
    (σ : Perm (Fin c)) (r : ZMod p) : Perm (Fin n) :=
  modelLinPerm p c 1 n hp (by simpa using hn) σ (fun _ _ => r) (fun _ _ => r⁻¹)

/-- Conjugate a permutation `π` on `Fin N` to `Fin n` along inverse tables `φ, φ_inv`. -/
def conjPermVia {n N : ℕ} (φ : Fin n → Fin N) (φ_inv : Fin N → Fin n)
    (π : Perm (Fin N)) : Perm (Fin n) :=
  permOfTables n (fun u => φ_inv (π (φ u))) (fun u => φ_inv (π⁻¹ (φ u)))

/-- Symmetrized Boolean adjacency of `Γ : GraphData` (loopless). -/
def gAdj (Γ : GraphData) (u v : Fin Γ.N) : Bool :=
  (u != v) && (Γ.adj u v || Γ.adj v u)

/-- Check that `φ, φ_inv` define inverse graph isomorphisms `Γ₁ ≃g Γ₂`. -/
def checkGraphIso (Γ₁ Γ₂ : GraphData) (φ : Fin Γ₁.N → Fin Γ₂.N)
    (φ_inv : Fin Γ₂.N → Fin Γ₁.N) : Bool :=
  let bij1 := (List.finRange Γ₁.N).all fun u => decide (φ_inv (φ u) = u)
  let bij2 := (List.finRange Γ₂.N).all fun x => decide (φ (φ_inv x) = x)
  let adjOk := (List.finRange Γ₁.N).all fun u =>
    (List.finRange Γ₁.N).all fun v => decide (gAdj Γ₁ u v = gAdj Γ₂ (φ u) (φ v))
  bij1 && bij2 && adjOk

/-- Common neighbours of `u, v` in `Γ`. -/
def commonNbrs (Γ : GraphData) (u v : Fin Γ.N) : List (Fin Γ.N) :=
  (List.finRange Γ.N).filter fun w => gAdj Γ u w && gAdj Γ v w

/-- Neighbours of `u` in `Γ`. -/
def nbrList (Γ : GraphData) (u : Fin Γ.N) : List (Fin Γ.N) :=
  (List.finRange Γ.N).filter fun w => gAdj Γ u w

/-- Heavy-codegree adjacency inside `N_Γ(base)`: `u ~ v` and `|N(base) ∩ N(u) ∩ N(v)| ≥ c - 3`. -/
def heavyAdj (Γ : GraphData) (base : Fin Γ.N) (c : ℕ) (u v : Fin Γ.N) : Bool :=
  gAdj Γ base u && gAdj Γ base v && gAdj Γ u v &&
    decide (c - 3 ≤ ((commonNbrs Γ u v).filter fun w => gAdj Γ base w).length)

/-- BFS connected components of `heavyAdj Γ base c` on a vertex list `verts`. -/
def heavySliceCompsFrom (Γ : GraphData) (base : Fin Γ.N) (c : ℕ)
    (verts : List (Fin Γ.N)) : List (List (Fin Γ.N)) :=
  let rec bfs (fuel : ℕ) (queue vis : List (Fin Γ.N)) : List (Fin Γ.N) :=
    match fuel, queue with
    | 0, _ => vis
    | _, [] => vis
    | fuel + 1, u :: qs =>
      let news := verts.filter fun w => !(w ∈ vis) && heavyAdj Γ base c u w
      bfs fuel (qs ++ news) (vis ++ news)
  let rec go (fuel : ℕ) (rem : List (Fin Γ.N)) (acc : List (List (Fin Γ.N))) :
      List (List (Fin Γ.N)) :=
    match fuel, rem with
    | 0, _ => acc.reverse
    | _, [] => acc.reverse
    | fuel + 1, v :: _ =>
      let comp := bfs (verts.length + 1) [v] [v]
      go fuel (rem.filter fun w => !(w ∈ comp)) (comp :: acc)
  go (verts.length + 1) verts []

/-- Heavy-codegree slice components inside `N_Γ(0)`. -/
def heavySliceComps (Γ : GraphData) (N0 : List (Fin Γ.N)) (c : ℕ) : List (List (Fin Γ.N)) :=
  if h0 : 0 < Γ.N then heavySliceCompsFrom Γ ⟨0, h0⟩ c N0 else []

/-- Canonical Cayley graph on `Fin (p ^ (altDim p c * b))` generated by a list `W` of vectors. -/
def modelGraphOfGenList (p c b : ℕ) (hp : 2 ≤ p)
    (W : List (Fin (altDim p c * b) → ZMod p)) : GraphData :=
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let Widx : List (Fin (p ^ m)) := W.map e
  ⟨p ^ m, fun x y =>
    if x == y then false
    else
      let d := e (e.symm y - e.symm x)
      let d' := e (e.symm x - e.symm y)
      (d ∈ Widx) || (d' ∈ Widx)⟩

/-- Generating list `{r_{ij} ⊗ w | i ≠ j, w ∈ OB}` for general `p, c, b`. -/
def genW2Tensor (p c b : ℕ) (OB : List (Fin b → ZMod p)) :
    List (Fin (altDim p c * b) → ZMod p) :=
  OB.flatMap fun w =>
    (List.finRange c).flatMap fun i =>
      (List.finRange c).filterMap fun j =>
        if i = j then none else some (tensorVec p (altDim p c) b (rootVecA p c i j) w)

/-- Generating list for `b = 1`, `p = 2`. -/
def genW2P2 (c : ℕ) : List (Fin (altDim 2 c * 1) → ZMod 2) :=
  genW2Tensor 2 c 1 [fun _ => 1]

/-- Generating list for `b = 1`, odd `p`, scalar list `H0`. -/
def genW2Odd (p c : ℕ) (H0 : List (ZMod p)) : List (Fin (altDim p c * 1) → ZMod p) :=
  genW2Tensor p c 1 (H0.map fun r _ => r)

/-- Smallest divisor `≥ d` of `n` within `fuel` steps. -/
def findDivAux (n d fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => n
  | fuel + 1 => if n % d == 0 then d else findDivAux n (d + 1) fuel

/-- Divide `cur` by `p` repeatedly until `cur = 1`. -/
def divOutAux (p cur acc fuel : ℕ) : Option ℕ :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if cur == 1 then some acc
    else if cur % p == 0 then divOutAux p (cur / p) (acc + 1) fuel
    else none

/-- Exact prime-power decomposition `n = p ^ m` (`p` prime, `1 ≤ m`). -/
def primePowerDecomp (n : ℕ) : Option (ℕ × ℕ) :=
  if n < 2 then none
  else
    let p := findDivAux n 2 n
    match divOutAux p n 0 (n + 1) with
    | some m => if 1 ≤ m && decide (p.Prime) then some (p, m) else none
    | none => none

/-- Matrix multiplication over `ZMod p`. -/
def matMulZMod (p b : ℕ) (A B : Fin b → Fin b → ZMod p) : Fin b → Fin b → ZMod p :=
  fun i j => ∑ k : Fin b, A i k * B k j

/-- Check `A = I_b` over `ZMod p`. -/
def isIdMatZMod (p b : ℕ) (A : Fin b → Fin b → ZMod p) : Bool :=
  (List.finRange b).all fun i =>
    (List.finRange b).all fun j => decide (A i j = if i = j then 1 else 0)

/-- Matrix corresponding to index `idx : Fin (p ^ (b * b))`. -/
def finToMatZMod (p b : ℕ) (hp : 2 ≤ p) (idx : Fin (p ^ (b * b))) : Fin b → Fin b → ZMod p :=
  vecToMat p b b (finToZvec p (b * b) hp idx)

/-- Enumerate all invertible `b × b` matrices `(M, M⁻¹)` over `ZMod p` (used when `p^(2*b^2) < n`). -/
def allGLB (p b : ℕ) (hp : 2 ≤ p) :
    List ((Fin b → Fin b → ZMod p) × (Fin b → Fin b → ZMod p)) :=
  let allM := (List.finRange (p ^ (b * b))).map (finToMatZMod p b hp)
  allM.filterMap fun M =>
    match allM.find? fun N => isIdMatZMod p b (matMulZMod p b M N) &&
        isIdMatZMod p b (matMulZMod p b N M) with
    | some N => some (M, N)
    | none => none

/-- Check whether `b` vectors `ws : Fin b → Fin b → ZMod p` form a basis (matrix is invertible). -/
def isBasisMatZMod (p b : ℕ) (hp : 2 ≤ p) (M : Fin b → Fin b → ZMod p) : Bool :=
  ((List.finRange (p ^ (b * b))).map (finToMatZMod p b hp)).any fun N =>
    isIdMatZMod p b (matMulZMod p b M N) && isIdMatZMod p b (matMulZMod p b N M)

/-- Vertex lookup in an association list. -/
def lookupVertex {N : ℕ} {α : Type*} (pairs : List (Fin N × α)) (u : Fin N) : Option α :=
  (pairs.find? fun pr => pr.1 == u).map Prod.snd

section ComputabilityChecksModel
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.altDim
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.liftAltVec
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.projAltVec
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.rootVecA
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.matToVec
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.vecToMat
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.tensorVec
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.permActA
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.tensorActVec
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.modelTransPerm
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.modelLinPerm
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.modelLinPermB1
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.conjPermVia
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.gAdj
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.checkGraphIso
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.commonNbrs
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.nbrList
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.heavyAdj
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.heavySliceCompsFrom
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.heavySliceComps
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.modelGraphOfGenList
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.genW2Tensor
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.genW2P2
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.genW2Odd
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.primePowerDecomp
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.matMulZMod
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.isIdMatZMod
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.allGLB
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.isBasisMatZMod
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.lookupVertex
end ComputabilityChecksModel

/-! ### Section 2: Algebraic bridge and linear/permutation action lemmas -/

noncomputable section ModelAlgebra

lemma modelTransPerm_zero (p m : ℕ) (hp : 2 ≤ p) :
    modelTransPerm p m (p ^ m) hp rfl 0 = 1 := by
  ext x; simp [modelTransPerm]

lemma modelTransPerm_add (p m : ℕ) (hp : 2 ≤ p) (v w : Fin m → ZMod p) :
    modelTransPerm p m (p ^ m) hp rfl (v + w) =
      modelTransPerm p m (p ^ m) hp rfl v * modelTransPerm p m (p ^ m) hp rfl w := by
  ext x; simp [modelTransPerm, add_assoc]

lemma modelTransPerm_apply (p m n : ℕ) (hp : 2 ≤ p) (hn : n = p ^ m)
    (v w : Fin m → ZMod p) :
    modelTransPerm p m n hp hn v ((finCongr hn.symm) (zvecEquivFin p m hp w)) =
      (finCongr hn.symm) (zvecEquivFin p m hp (v + w)) := by
  simp [modelTransPerm]

lemma modelTransPerm_inj (p m : ℕ) (hp : 2 ≤ p) :
    Function.Injective (modelTransPerm p m (p ^ m) hp rfl) := by
  intro v w h
  have h0 := congrArg (fun π : Perm (Fin (p ^ m)) => (zvecEquivFin p m hp).symm (π (zvecEquivFin p m hp 0))) h
  simpa [modelTransPerm] using h0

lemma matToVec_vecToMat {p a b : ℕ} (hb : 1 ≤ b) (v : Fin (a * b) → ZMod p) :
    matToVec p a b (vecToMat p a b v) = v := by
  funext k; dsimp only [matToVec, vecToMat]; congr 1; apply Fin.ext
  have := Nat.div_add_mod k.1 b; rw [mul_comm] at this; exact this

lemma vecToMat_matToVec {p a b : ℕ} (hb : 1 ≤ b) (M : Fin a → Fin b → ZMod p) :
    vecToMat p a b (matToVec p a b M) = M := by
  funext i j; dsimp only [vecToMat, matToVec]
  have h1 : (i.1 * b + j.1) / b = i.1 := by
    rw [mul_comm i.1 b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
  have h2 : (i.1 * b + j.1) % b = j.1 := by
    rw [mul_comm i.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

lemma liftAltVec_sum_zero {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (u : Fin (altDim p c) → ZMod p) :
    ∑ i : Fin c, liftAltVec p c u i = 0 := by
  unfold liftAltVec
  by_cases hdiv : p ∣ c
  · simp only [hdiv, ↓reduceDIte]
    have ha : altDim p c = c - 2 := by simp [altDim, hdiv]
    have hsplit : ∑ i : Fin c, (if _ : i.1 = 0 then (0 : ZMod p)
        else if hlt : i.1 - 1 < altDim p c then u ⟨i.1 - 1, hlt⟩ else - ∑ j, u j) =
        (∑ j : Fin (altDim p c), u j) + (- ∑ j : Fin (altDim p c), u j) := by
      let last : Fin c := ⟨c - 1, by omega⟩
      have hlast : (∑ i : Fin c, (if _ : i.1 = 0 then (0 : ZMod p)
          else if hlt : i.1 - 1 < altDim p c then u ⟨i.1 - 1, hlt⟩ else - ∑ j, u j)) =
          (∑ i ∈ Finset.univ.erase last, (if _ : i.1 = 0 then (0 : ZMod p)
            else if hlt : i.1 - 1 < altDim p c then u ⟨i.1 - 1, hlt⟩ else - ∑ j, u j)) +
          (- ∑ j : Fin (altDim p c), u j) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
        congr 1
        have hne0 : last.1 ≠ 0 := by dsimp [last]; omega
        have hnlt : ¬ last.1 - 1 < altDim p c := by dsimp [last]; omega
        simp [hne0, hnlt]
      rw [hlast]; congr 1
      let i0 : Fin c := ⟨0, by omega⟩
      have hi0 : i0 ∈ Finset.univ.erase last :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff, i0, last]; omega, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hi0, dite_eq_left (rfl : i0.1 = 0), zero_add]
      refine Finset.sum_bij (fun i hi => ⟨i.1 - 1, by
        have hne0 : i ≠ i0 := (Finset.mem_erase.1 hi).1
        have hnel : i ≠ last := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
        have h1 : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
        have h2 : i.1 ≠ c - 1 := fun h => hnel (Fin.ext h)
        have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have hne1 : i₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.1 hi₁).1 (Fin.ext h0)
        have hne2 : i₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.1 hi₂).1 (Fin.ext h0)
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨j.1 + 1, by omega⟩, ?_, Fin.ext rfl⟩
        refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩⟩
        · have hv := congrArg Fin.val h; dsimp [i0] at hv; omega
        · have hv := congrArg Fin.val h; dsimp [last] at hv; have := j.isLt; omega
      · intro i hi
        have hne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
        have hnel : i.1 ≠ c - 1 := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (Fin.ext h)
        have hlt : i.1 - 1 < altDim p c := by have := i.isLt; omega
        simp only [hne0, ↓reduceDIte, hlt]
    rw [hsplit, add_neg_cancel]
  · simp only [hdiv, ↓reduceDIte]
    have ha : altDim p c = c - 1 := by simp [altDim, hdiv]
    let last : Fin c := ⟨c - 1, by omega⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
    have hlast : (if hlt : last.1 < altDim p c then u ⟨last.1, hlt⟩ else - ∑ j, u j) =
        - ∑ j : Fin (altDim p c), u j := by simp [last, ha]
    rw [hlast]
    have hsum : (∑ i ∈ Finset.univ.erase last, if hlt : i.1 < altDim p c then u ⟨i.1, hlt⟩ else - ∑ j, u j) =
        ∑ j : Fin (altDim p c), u j := by
      refine Finset.sum_bij (fun i hi => ⟨i.1, by
        have hnel : i.1 ≠ c - 1 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
        have := i.isLt; omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ _ i₂ _ h
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
      · intro j _
        refine ⟨⟨j.1, by have := j.isLt; omega⟩,
          Finset.mem_erase.2 ⟨fun h => by have hv := congrArg Fin.val h; dsimp [last] at hv; have := j.isLt; omega,
            Finset.mem_univ _⟩,
          Fin.ext rfl⟩
      · intro i hi
        have hnel : i.1 ≠ c - 1 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
        have hlt : i.1 < altDim p c := by have := i.isLt; omega
        simp only [hlt, ↓reduceDIte]
    rw [hsum, add_neg_cancel]

lemma projAltVec_add {p c : ℕ} (v w : Fin c → ZMod p) :
    projAltVec p c (v + w) = projAltVec p c v + projAltVec p c w := by
  funext j; unfold projAltVec; split_ifs <;> simp [Pi.add_apply] <;> ring

lemma projAltVec_smul {p c : ℕ} (r : ZMod p) (v : Fin c → ZMod p) :
    projAltVec p c (r • v) = r • projAltVec p c v := by
  funext j; unfold projAltVec; split_ifs <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

lemma projAltVec_const {p c : ℕ} (hc : 3 ≤ c) (r : ZMod p) :
    projAltVec p c (fun _ => r) = 0 ↔ (p ∣ c ∨ r = 0) := by
  unfold projAltVec
  by_cases hdiv : p ∣ c
  · simp [hdiv]; rfl
  · simp only [hdiv, ↓reduceDIte, false_or]
    constructor
    · intro h
      have h0 : 0 < altDim p c := by simp [altDim, hdiv]; omega
      exact congrFun h ⟨0, h0⟩
    · intro hr; subst hr; rfl

lemma projAltVec_liftAltVec {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (u : Fin (altDim p c) → ZMod p) :
    projAltVec p c (liftAltVec p c u) = u := by
  funext j; unfold projAltVec liftAltVec
  by_cases hdiv : p ∣ c
  · simp only [hdiv, ↓reduceDIte]
    have hne : j.1 + 1 ≠ 0 := by omega
    have hlt : j.1 + 1 - 1 < altDim p c := by simpa using j.isLt
    simp [hne, hlt]
  · simp only [hdiv, ↓reduceDIte, j.isLt, Fin.eta]

lemma liftAltVec_projAltVec_add_const {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c)
    (v : Fin c → ZMod p) (hv : ∑ i : Fin c, v i = 0) :
    ∃ r : ZMod p, liftAltVec p c (projAltVec p c v) = v + fun _ => r := by
  by_cases hdiv : p ∣ c
  · have ha : altDim p c = c - 2 := by simp [altDim, hdiv]
    refine ⟨-v ⟨0, by omega⟩, funext fun i => ?_⟩
    unfold liftAltVec projAltVec; simp only [hdiv, ↓reduceDIte, Pi.add_apply]
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [dite_eq_left h0, hi0]; ring
    · by_cases hlt : i.1 - 1 < altDim p c
      · simp only [h0, ↓reduceDIte, hlt]
        have heq : (⟨i.1 - 1 + 1, by have := i.isLt; omega⟩ : Fin c) = i :=
          Fin.ext (by dsimp; omega)
        rw [heq]; ring
      · simp only [h0, ↓reduceDIte, hlt]
        have hi_last : i = ⟨c - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        have hsum_eq : ∑ j : Fin (altDim p c), (v ⟨j.1 + 1, by omega⟩ - v ⟨0, by omega⟩) =
            (∑ k : Fin c, v k) - v ⟨0, by omega⟩ - v i - (altDim p c : ZMod p) * v ⟨0, by omega⟩ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have h1 : ∑ j : Fin (altDim p c), v ⟨j.1 + 1, by omega⟩ =
              (∑ k : Fin c, v k) - v ⟨0, by omega⟩ - v i := by
            have he0 : (⟨0, by omega⟩ : Fin c) ≠ i := by simp [Fin.ext_iff, hi_last]; omega
            have hbi : ∑ k ∈ (Finset.univ.erase i).erase ⟨0, by omega⟩, v k =
                ∑ j : Fin (altDim p c), v ⟨j.1 + 1, by omega⟩ := by
              refine (Finset.sum_nbij (fun j : Fin (altDim p c) => (⟨j.1 + 1, by omega⟩ : Fin c))
                ?_ ?_ ?_ (fun _ _ => rfl)).symm
              · intro j _; simp [Finset.mem_erase, Fin.ext_iff, hi_last]; omega
              · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro k hk; simp [Fin.ext_iff, hi_last] at hk
                have := k.isLt
                exact ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
            have hsum1 := Finset.sum_erase_add (Finset.univ.erase i) v (Finset.mem_erase.2 ⟨he0, Finset.mem_univ _⟩)
            have hsum2 := Finset.sum_erase_add Finset.univ v (Finset.mem_univ i)
            linear_combination -hbi + hsum1 + hsum2
          rw [h1]
        have hc0 : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).2 hdiv
        have had : (altDim p c : ZMod p) = -2 := by
          have : altDim p c + 2 = c := by omega
          have hcast := congrArg (fun n : ℕ => (n : ZMod p)) this
          push_cast at hcast; rw [hc0] at hcast; linear_combination hcast
        rw [hsum_eq, hv, had]; ring
  · have ha : altDim p c = c - 1 := by simp [altDim, hdiv]
    refine ⟨0, funext fun i => ?_⟩
    unfold liftAltVec projAltVec; simp only [hdiv, ↓reduceDIte, Pi.add_apply, add_zero]
    by_cases hlt : i.1 < altDim p c
    · simp [hlt]
    · simp only [hlt, ↓reduceDIte]
      have hi_last : i = ⟨c - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      have hbi : ∑ j : Fin (altDim p c), v ⟨j.1, by omega⟩ = (∑ k : Fin c, v k) - v i := by
        have h1 : ∑ k ∈ Finset.univ.erase i, v k = ∑ j : Fin (altDim p c), v ⟨j.1, by omega⟩ := by
          refine (Finset.sum_nbij (fun j : Fin (altDim p c) => (⟨j.1, by omega⟩ : Fin c))
            ?_ ?_ ?_ (fun _ _ => rfl)).symm
          · intro j _; simp [Finset.mem_erase, Fin.ext_iff, hi_last]; omega
          · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro k hk; simp [Fin.ext_iff, hi_last] at hk
            have := k.isLt
            exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have hsum2 := Finset.sum_erase_add Finset.univ v (Finset.mem_univ i)
        linear_combination -h1 + hsum2
      rw [hbi, hv]; ring

/-- Canonical `ZMod p`-linear equivalence `(Fin (altDim p c) → ZMod p) ≃ₗ[ZMod p] DeletedPermModule (ZMod p) c`. -/
def altVecEquivDeletedPerm (p c : ℕ) [Fact p.Prime] (hc : 3 ≤ c) :
    (Fin (altDim p c) → ZMod p) ≃ₗ[ZMod p] DeletedPermModule (ZMod p) c :=
  { toFun := fun u => Submodule.Quotient.mk ⟨liftAltVec p c u, liftAltVec_sum_zero hc u⟩
    map_add' := fun u w => by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      refine ⟨0, ?_⟩
      ext i
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_subtype,
        Pi.sub_apply, Pi.add_apply]
      unfold liftAltVec
      by_cases hdiv : p ∣ c
      · simp only [hdiv, ↓reduceDIte]
        by_cases h0 : i.1 = 0
        · simp [h0]
        · by_cases hlt : i.1 - 1 < altDim p c <;> simp [h0, hlt, Finset.sum_add_distrib] <;> ring
      · simp only [hdiv, ↓reduceDIte]
        by_cases hlt : i.1 < altDim p c <;> simp [hlt, Finset.sum_add_distrib] <;> ring
    map_smul' := fun r u => by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      refine ⟨0, ?_⟩
      ext i
      simp only [Submodule.coe_sub, SetLike.val_smul, Submodule.coe_subtype,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      unfold liftAltVec
      by_cases hdiv : p ∣ c
      · simp only [hdiv, ↓reduceDIte]
        by_cases h0 : i.1 = 0
        · simp [h0]
        · by_cases hlt : i.1 - 1 < altDim p c <;> simp [h0, hlt, Finset.mul_sum]
      · simp only [hdiv, ↓reduceDIte]
        by_cases hlt : i.1 < altDim p c <;> simp [hlt, Finset.mul_sum]
    invFun := Submodule.liftQ _
      ({ toFun := fun v => projAltVec p c v.1
         map_add' := fun v w => projAltVec_add v.1 w.1
         map_smul' := fun r v => projAltVec_smul r v.1 } :
        sumZeroSubmodule (ZMod p) c →ₗ[ZMod p] (Fin (altDim p c) → ZMod p))
      (by
        rintro ⟨v, hv⟩ ⟨r, hr⟩
        change projAltVec p c v = 0
        have hr' : v = fun _ => r := hr
        rw [hr', projAltVec_const hc r]
        by_cases hdiv : p ∣ c
        · exact Or.inl hdiv
        · right
          change ∑ i : Fin c, v i = 0 at hv
          rw [hr', Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hv
          have hc0 : (c : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff c p).1 hdiv
          exact (mul_eq_zero.1 hv).resolve_left hc0)
    left_inv := fun u => projAltVec_liftAltVec hc u
    right_inv := fun q => by
      induction q using Submodule.Quotient.induction_on with | H v =>
      change Submodule.Quotient.mk ⟨liftAltVec p c (projAltVec p c v.1), _⟩ = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      obtain ⟨r, hr⟩ := liftAltVec_projAltVec_add_const hc v.1 v.2
      exact ⟨r, funext fun i => by simp [hr]⟩ }

lemma altVecEquivDeletedPerm_rootVecA {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (i j : Fin c) :
    altVecEquivDeletedPerm p c hc (rootVecA p c i j) = delBasisElt p c i j := by
  apply (altVecEquivDeletedPerm p c hc).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma permActA_eq_equiv {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (σ : Perm (Fin c))
    (u : Fin (altDim p c) → ZMod p) :
    altVecEquivDeletedPerm p c hc (permActA p c σ u) =
      deletedPermLinear (ZMod p) c σ (altVecEquivDeletedPerm p c hc u) := by
  apply (altVecEquivDeletedPerm p c hc).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma permActA_one {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (u : Fin (altDim p c) → ZMod p) :
    permActA p c 1 u = u := by
  apply (altVecEquivDeletedPerm p c hc).injective
  rw [permActA_eq_equiv, map_one]; rfl

lemma permActA_mul {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (σ τ : Perm (Fin c))
    (u : Fin (altDim p c) → ZMod p) :
    permActA p c (σ * τ) u = permActA p c σ (permActA p c τ u) := by
  apply (altVecEquivDeletedPerm p c hc).injective
  rw [permActA_eq_equiv, permActA_eq_equiv, permActA_eq_equiv, map_mul]; rfl

lemma permActA_add {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (σ : Perm (Fin c))
    (u v : Fin (altDim p c) → ZMod p) :
    permActA p c σ (u + v) = permActA p c σ u + permActA p c σ v := by
  apply (altVecEquivDeletedPerm p c hc).injective
  simp [permActA_eq_equiv, map_add]

lemma permActA_smul {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (σ : Perm (Fin c))
    (r : ZMod p) (u : Fin (altDim p c) → ZMod p) :
    permActA p c σ (r • u) = r • permActA p c σ u := by
  apply (altVecEquivDeletedPerm p c hc).injective
  simp [permActA_eq_equiv, map_smul]

lemma permActA_rootVecA {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (σ : Perm (Fin c)) (i j : Fin c) :
    permActA p c σ (rootVecA p c i j) = rootVecA p c (σ i) (σ j) := by
  apply (altVecEquivDeletedPerm p c hc).injective
  rw [permActA_eq_equiv, altVecEquivDeletedPerm_rootVecA, altVecEquivDeletedPerm_rootVecA,
    deletedPermLinear_delBasisElt]

lemma rootVecA_neg {p c : ℕ} (i j : Fin c) : rootVecA p c j i = -rootVecA p c i j := by
  funext k; unfold rootVecA projAltVec; split_ifs <;> simp <;> ring

lemma rootVecA_add_chain {p c : ℕ} (i j k : Fin c) :
    rootVecA p c i j + rootVecA p c j k = rootVecA p c i k := by
  unfold rootVecA; rw [← projAltVec_add]; congr 1; ext m; simp [Pi.add_apply]

lemma tensorVec_add_left {p a b : ℕ} (u₁ u₂ : Fin a → ZMod p) (w : Fin b → ZMod p) :
    tensorVec p a b (u₁ + u₂) w = tensorVec p a b u₁ w + tensorVec p a b u₂ w := by
  funext k; simp [tensorVec, matToVec, add_mul]

lemma tensorVec_add_right {p a b : ℕ} (u : Fin a → ZMod p) (w₁ w₂ : Fin b → ZMod p) :
    tensorVec p a b u (w₁ + w₂) = tensorVec p a b u w₁ + tensorVec p a b u w₂ := by
  funext k; simp [tensorVec, matToVec, mul_add]

lemma tensorVec_smul_left {p a b : ℕ} (r : ZMod p) (u : Fin a → ZMod p) (w : Fin b → ZMod p) :
    tensorVec p a b (r • u) w = r • tensorVec p a b u w := by
  funext k; simp [tensorVec, matToVec, mul_assoc]

lemma tensorVec_smul_right {p a b : ℕ} (r : ZMod p) (u : Fin a → ZMod p) (w : Fin b → ZMod p) :
    tensorVec p a b u (r • w) = r • tensorVec p a b u w := by
  funext k; simp [tensorVec, matToVec]; ring

lemma tensorActVec_add {p c b : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (σ : Perm (Fin c))
    (T : Fin b → Fin b → ZMod p) (v₁ v₂ : Fin (altDim p c * b) → ZMod p) :
    tensorActVec p c b σ T (v₁ + v₂) = tensorActVec p c b σ T v₁ + tensorActVec p c b σ T v₂ := by
  funext k
  simp only [tensorActVec, matToVec, Pi.add_apply]
  have hpa : ∀ j : Fin b,
      permActA p c σ (fun i' => vecToMat p (altDim p c) b (v₁ + v₂) i' j) =
      permActA p c σ (fun i' => vecToMat p (altDim p c) b v₁ i' j) +
      permActA p c σ (fun i' => vecToMat p (altDim p c) b v₂ i' j) := fun j => by
    have hv : (fun i' => vecToMat p (altDim p c) b (v₁ + v₂) i' j) =
        (fun i' => vecToMat p (altDim p c) b v₁ i' j) +
        (fun i' => vecToMat p (altDim p c) b v₂ i' j) := rfl
    rw [hv, permActA_add hc]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq := congrFun (hpa j) ⟨k.1 / b, Nat.div_lt_of_lt_mul (by rw [mul_comm b]; exact k.isLt)⟩
  simp only [Pi.add_apply] at hq
  rw [hq, add_mul]

lemma tensorActVec_one {p c b : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (hb : 1 ≤ b)
    (v : Fin (altDim p c * b) → ZMod p) :
    tensorActVec p c b 1 (fun i j => if i = j then 1 else 0) v = v := by
  have hM : (fun i j => ∑ k : Fin b, (permActA p c 1 (fun i' => vecToMat p (altDim p c) b v i' k) i) *
      (if j = k then (1 : ZMod p) else 0)) = vecToMat p (altDim p c) b v := by
    funext i j; simp [permActA_one hc]
  unfold tensorActVec; dsimp only; rw [hM, matToVec_vecToMat hb]

lemma tensorActVec_mul {p c b : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (hb : 1 ≤ b)
    (σ τ : Perm (Fin c)) (S T : Fin b → Fin b → ZMod p) (v : Fin (altDim p c * b) → ZMod p) :
    tensorActVec p c b (σ * τ) (matMulZMod p b S T) v =
      tensorActVec p c b σ S (tensorActVec p c b τ T v) := by
  unfold tensorActVec; dsimp only
  rw [vecToMat_matToVec hb]
  apply congrArg (matToVec p (altDim p c) b); funext i j
  have hlin : ∀ (f : Fin b → Fin (altDim p c) → ZMod p) (c' : Fin b → ZMod p),
      permActA p c σ (fun i' => ∑ k : Fin b, f k i' * c' k) i =
        ∑ k : Fin b, permActA p c σ (f k) i * c' k := by
    intro f c'
    have hsum : (fun i' => ∑ k : Fin b, f k i' * c' k) = ∑ k : Fin b, c' k • f k := by
      funext i'; simp [Finset.sum_apply, mul_comm]
    rw [hsum]
    have key : ∀ s : Finset (Fin b),
        permActA p c σ (∑ k ∈ s, c' k • f k) = ∑ k ∈ s, c' k • permActA p c σ (f k) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [permActA, liftAltVec, projAltVec]; rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, permActA_add hc, permActA_smul hc, ih]
    rw [key Finset.univ, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  simp only [matMulZMod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hlin (fun k i' => permActA p c τ (fun i'' => vecToMat p (altDim p c) b v i'' k) i') (fun k => T l k),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [permActA_mul hc]; ring

lemma tensorActVec_tensorVec {p c b : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (hb : 1 ≤ b)
    (σ : Perm (Fin c)) (T : Fin b → Fin b → ZMod p)
    (u : Fin (altDim p c) → ZMod p) (w : Fin b → ZMod p) :
    tensorActVec p c b σ T (tensorVec p (altDim p c) b u w) =
      tensorVec p (altDim p c) b (permActA p c σ u) (fun j => ∑ k : Fin b, T j k * w k) := by
  unfold tensorActVec tensorVec; dsimp only; rw [vecToMat_matToVec hb]
  apply congrArg (matToVec p (altDim p c) b); funext i j
  have hsm : ∀ k : Fin b, permActA p c σ (fun i' => u i' * w k) = w k • permActA p c σ u := fun k => by
    have : (fun i' => u i' * w k) = w k • u := funext fun i' => mul_comm _ _
    rw [this, permActA_smul hc]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [congrFun (hsm k) i]; simp [smul_eq_mul]; ring

lemma modelLinPerm_apply_vec {p c b N : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (hb : 1 ≤ b)
    (hp : 2 ≤ p) (hN : N = p ^ (altDim p c * b)) (σ : Perm (Fin c))
    (T Tinv : Fin b → Fin b → ZMod p)
    (h1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true)
    (h2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true)
    (v : Fin (altDim p c * b) → ZMod p) :
    modelLinPerm p c b N hp hN σ T Tinv ((finCongr hN.symm) (zvecEquivFin p (altDim p c * b) hp v)) =
      (finCongr hN.symm) (zvecEquivFin p (altDim p c * b) hp (tensorActVec p c b σ T v)) := by
  have hm1 : matMulZMod p b T Tinv = fun i j => if i = j then 1 else 0 := by
    funext i j; have h := List.all_eq_true.1 (List.all_eq_true.1 h1 i (List.mem_finRange i)) j (List.mem_finRange j)
    simpa using h
  have hm2 : matMulZMod p b Tinv T = fun i j => if i = j then 1 else 0 := by
    funext i j; have h := List.all_eq_true.1 (List.all_eq_true.1 h2 i (List.mem_finRange i)) j (List.mem_finRange j)
    simpa using h
  unfold modelLinPerm
  let e := (zvecEquivFin p (altDim p c * b) hp).trans (finCongr hN.symm)
  have hl : ∀ x : Fin N, e (tensorActVec p c b σ⁻¹ Tinv (e.symm (e (tensorActVec p c b σ T (e.symm x))))) = x := fun x => by
    rw [e.symm_apply_apply, ← tensorActVec_mul hc hb, inv_mul_cancel, hm2, tensorActVec_one hc hb, e.apply_symm_apply]
  have hr : ∀ x : Fin N, e (tensorActVec p c b σ T (e.symm (e (tensorActVec p c b σ⁻¹ Tinv (e.symm x))))) = x := fun x => by
    rw [e.symm_apply_apply, ← tensorActVec_mul hc hb, mul_inv_cancel, hm1, tensorActVec_one hc hb, e.apply_symm_apply]
  change permOfTables N _ _ (e v) = e (tensorActVec p c b σ T v)
  rw [permOfTables_apply hl hr, e.symm_apply_apply]

lemma digitsToNat_eq_of_eq {p m₁ m₂ : ℕ} (hm : m₁ = m₂) (f : Fin m₁ → ℕ) (g : Fin m₂ → ℕ)
    (hfg : ∀ i : Fin m₁, f i = g ⟨i.1, hm ▸ i.2⟩) :
    digitsToNat p m₁ f = digitsToNat p m₂ g := by
  subst hm; congr 1; funext i; exact hfg i

lemma modelLinPermB1_apply_vec {p c N : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (hp : 2 ≤ p)
    (hN : N = p ^ altDim p c) (σ : Perm (Fin c)) {r : ZMod p} (hr : r ≠ 0)
    (v : Fin (altDim p c) → ZMod p) :
    modelLinPermB1 p c N hp hN σ r ((finCongr hN.symm) (zvecEquivFin p (altDim p c) hp v)) =
      (finCongr hN.symm) (zvecEquivFin p (altDim p c) hp (r • permActA p c σ v)) := by
  unfold modelLinPermB1
  have h1 : isIdMatZMod p 1 (matMulZMod p 1 (fun _ _ => r) (fun _ _ => r⁻¹)) = true := by
    simp [isIdMatZMod, matMulZMod, mul_inv_cancel₀ hr]
  have h2 : isIdMatZMod p 1 (matMulZMod p 1 (fun _ _ => r⁻¹) (fun _ _ => r)) = true := by
    simp [isIdMatZMod, matMulZMod, inv_mul_cancel₀ hr]
  let hn' : N = p ^ (altDim p c * 1) := by simpa using hN
  let v' : Fin (altDim p c * 1) → ZMod p := fun k => v ⟨k.1, by simpa using k.isLt⟩
  have heq_in : (finCongr hN.symm) (zvecEquivFin p (altDim p c) hp v) =
      (finCongr hn'.symm) (zvecEquivFin p (altDim p c * 1) hp v') := by
    apply Fin.ext; simp only [finCongr_apply, Fin.val_cast, zvecEquivFin, Equiv.coe_fn_mk, zvecToFin]
    exact digitsToNat_eq_of_eq (mul_one (altDim p c)).symm _ _ fun _ => rfl
  rw [heq_in, modelLinPerm_apply_vec hc le_rfl hp hn' σ _ _ h1 h2 v']
  apply Fin.ext; simp only [finCongr_apply, Fin.val_cast, zvecEquivFin, Equiv.coe_fn_mk, zvecToFin]
  have hvec : tensorActVec p c 1 σ (fun _ _ => r) v' =
      fun k => (r • permActA p c σ v) ⟨k.1, by simpa using k.isLt⟩ := by
    funext k; simp [tensorActVec, matToVec, vecToMat, v', mul_comm]
  rw [hvec]
  exact digitsToNat_eq_of_eq (mul_one (altDim p c)) _ _ fun _ => rfl

lemma modelTransPerm_conj_modelLinPerm {p c b N : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (hb : 1 ≤ b)
    (hp : 2 ≤ p) (hN : N = p ^ (altDim p c * b)) (σ : Perm (Fin c))
    (T Tinv : Fin b → Fin b → ZMod p)
    (h1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true)
    (h2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true)
    (v : Fin (altDim p c * b) → ZMod p) :
    modelLinPerm p c b N hp hN σ T Tinv * modelTransPerm p (altDim p c * b) N hp hN v *
      (modelLinPerm p c b N hp hN σ T Tinv)⁻¹ =
      modelTransPerm p (altDim p c * b) N hp hN (tensorActVec p c b σ T v) := by
  let e := (zvecEquivFin p (altDim p c * b) hp).trans (finCongr hN.symm)
  refine Equiv.ext fun x => ?_
  obtain ⟨w, rfl⟩ := e.surjective x
  have hlin := modelLinPerm_apply_vec hc hb hp hN σ T Tinv h1 h2
  have hinv_lin : (modelLinPerm p c b N hp hN σ T Tinv)⁻¹ (e w) =
      e (tensorActVec p c b σ⁻¹ Tinv w) := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    have hmul : tensorActVec p c b σ T (tensorActVec p c b σ⁻¹ Tinv w) = w := by
      rw [← tensorActVec_mul hc hb, mul_inv_cancel]
      have hm1 : matMulZMod p b T Tinv = fun i j => if i = j then 1 else 0 := by
        funext i j; simpa using List.all_eq_true.1 (List.all_eq_true.1 h1 i (List.mem_finRange i)) j (List.mem_finRange j)
      rw [hm1, tensorActVec_one hc hb]
    have := hlin (tensorActVec p c b σ⁻¹ Tinv w)
    rw [hmul] at this; exact this.symm
  simp only [Equiv.Perm.mul_apply, hinv_lin]
  change modelLinPerm p c b N hp hN σ T Tinv (modelTransPerm p (altDim p c * b) N hp hN v (e _)) =
    modelTransPerm p (altDim p c * b) N hp hN (tensorActVec p c b σ T v) (e w)
  dsimp only [e, Equiv.trans_apply]
  rw [modelTransPerm_apply, modelTransPerm_apply, hlin, tensorActVec_add hc]
  congr 2
  rw [← tensorActVec_mul hc hb, mul_inv_cancel]
  have hm1 : matMulZMod p b T Tinv = fun i j => if i = j then 1 else 0 := by
    funext i j; simpa using List.all_eq_true.1 (List.all_eq_true.1 h1 i (List.mem_finRange i)) j (List.mem_finRange j)
  rw [hm1, tensorActVec_one hc hb]

lemma modelGraphOfGenList_adj_iff {p c b : ℕ} (hp : 2 ≤ p)
    (W : List (Fin (altDim p c * b) → ZMod p)) (x y : Fin (p ^ (altDim p c * b))) :
    gAdj (modelGraphOfGenList p c b hp W) x y = true ↔
      x ≠ y ∧
        ((zvecEquivFin p (altDim p c * b) hp).symm y - (zvecEquivFin p (altDim p c * b) hp).symm x ∈ W ∨
         (zvecEquivFin p (altDim p c * b) hp).symm x - (zvecEquivFin p (altDim p c * b) hp).symm y ∈ W) := by
  by_cases hxy : x = y
  · subst hxy; simp [gAdj, modelGraphOfGenList]
  · have hyx : y ≠ x := Ne.symm hxy
    have hbne : (x != y) = true := by simp [hxy]
    simp only [gAdj, modelGraphOfGenList, hxy, hyx, hbne, beq_iff_eq, ↓reduceIte,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_map, (zvecEquivFin p (altDim p c * b) hp).injective.eq_iff, exists_eq_right]
    tauto

lemma checkGraphIso_spec {Γ₁ Γ₂ : GraphData} {φ : Fin Γ₁.N → Fin Γ₂.N} {φ_inv : Fin Γ₂.N → Fin Γ₁.N}
    (h : checkGraphIso Γ₁ Γ₂ φ φ_inv = true) :
    (∀ u, φ_inv (φ u) = u) ∧ (∀ x, φ (φ_inv x) = x) ∧
    (∀ u v, gAdj Γ₁ u v = gAdj Γ₂ (φ u) (φ v)) := by
  unfold checkGraphIso at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun u => h.1.1 u (List.mem_finRange u),
    fun x => h.1.2 x (List.mem_finRange x),
    fun u v => h.2 u (List.mem_finRange u) v (List.mem_finRange v)⟩

lemma mem_allGLB_iff {p b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hb : 1 ≤ b)
    (M : Fin b → Fin b → ZMod p) :
    (∃ N, (M, N) ∈ allGLB p b hp) ↔
      ∃ N, isIdMatZMod p b (matMulZMod p b M N) = true ∧
           isIdMatZMod p b (matMulZMod p b N M) = true := by
  have hall : ∀ A : Fin b → Fin b → ZMod p,
      A ∈ (List.finRange (p ^ (b * b))).map (finToMatZMod p b hp) := fun A => by
    rw [List.mem_map]
    refine ⟨zvecToFin p (b * b) hp (matToVec p b b A), List.mem_finRange _, ?_⟩
    simp [finToMatZMod, finToZvec_zvecToFin, vecToMat_matToVec hb]
  constructor
  · rintro ⟨N, hN⟩
    simp only [allGLB, List.mem_filterMap] at hN
    obtain ⟨M', _, hfind⟩ := hN
    cases hf : ((List.finRange (p ^ (b * b))).map (finToMatZMod p b hp)).find?
        (fun N' => isIdMatZMod p b (matMulZMod p b M' N') &&
          isIdMatZMod p b (matMulZMod p b N' M')) with
    | none => rw [hf] at hfind; simp at hfind
    | some N' =>
      rw [hf] at hfind; simp only [Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl⟩
      have hs := List.find?_some hf; simp only [Bool.and_eq_true] at hs
      exact ⟨N', hs⟩
  · rintro ⟨N, h1, h2⟩
    have his : (((List.finRange (p ^ (b * b))).map (finToMatZMod p b hp)).find?
        (fun N' => isIdMatZMod p b (matMulZMod p b M N') &&
          isIdMatZMod p b (matMulZMod p b N' M))).isSome = true :=
      List.find?_isSome.2 ⟨N, hall N, by simp [h1, h2]⟩
    cases hf : ((List.finRange (p ^ (b * b))).map (finToMatZMod p b hp)).find?
        (fun N' => isIdMatZMod p b (matMulZMod p b M N') &&
          isIdMatZMod p b (matMulZMod p b N' M)) with
    | none => simp [hf] at his
    | some N' =>
      refine ⟨N', ?_⟩
      simp only [allGLB, List.mem_filterMap]
      exact ⟨M, hall M, by rw [hf]⟩

lemma divOutAux_spec (p m : ℕ) :
    ∀ fuel cur acc, divOutAux p cur acc fuel = some m → cur * p ^ acc = p ^ m := by
  intro fuel; induction fuel with
  | zero => intro _ _ hc; simp [divOutAux] at hc
  | succ fuel ih =>
    intro cur acc hc
    unfold divOutAux at hc
    split_ifs at hc with h1 h2
    · simp only [beq_iff_eq] at h1; simp only [Option.some.injEq] at hc
      subst h1; subst hc; simp
    · simp only [beq_iff_eq] at h2
      have := ih (cur / p) (acc + 1) hc
      rw [pow_succ', ← mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)] at this
      exact this

lemma primePowerDecomp_spec {n p m : ℕ} (h : primePowerDecomp n = some (p, m)) :
    p.Prime ∧ 1 ≤ m ∧ n = p ^ m := by
  unfold primePowerDecomp at h
  by_cases hn : n < 2
  · simp [hn] at h
  · simp only [hn, ↓reduceIte] at h
    set p0 := findDivAux n 2 n
    cases hd : divOutAux p0 n 0 (n + 1) with
    | none => rw [hd] at h; simp at h
    | some m0 =>
      rw [hd] at h
      by_cases hok : (1 ≤ m0 && decide (p0.Prime)) = true
      · simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have heq := divOutAux_spec p0 m0 (n + 1) n 0 hd
        simp only [pow_zero, mul_one] at heq
        exact ⟨hok.2, hok.1, heq⟩
      · simp [hok] at h

lemma primePowerDecomp_complete {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    primePowerDecomp (p ^ m) = some (p, m) := by
  have hn2 : ¬ p ^ m < 2 := by
    have : 2 ≤ p ^ m := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    omega
  unfold primePowerDecomp; simp only [hn2, ↓reduceIte]
  have hfind : ∀ fuel d, 2 ≤ d → d ≤ p → (∀ q, 2 ≤ q → q < d → ¬ q ∣ p ^ m) →
      p - d < fuel → findDivAux (p ^ m) d fuel = p := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ hlt; omega
    | succ fuel ih =>
      intro d hd2 hdp hno hlt
      unfold findDivAux
      by_cases hdp_eq : d = p
      · rw [hdp_eq]
        have hdvd : p ∣ p ^ m := dvd_pow_self p (by omega)
        simp [Nat.mod_eq_zero_of_dvd hdvd]
      · have hnd : ¬ d ∣ p ^ m := by
          intro hdvd
          have h1 : d.minFac ∣ d := Nat.minFac_dvd d
          have h2 : d.minFac.Prime := Nat.minFac_prime (by omega)
          have h3 : d.minFac ∣ p := h2.dvd_of_dvd_pow (dvd_trans h1 hdvd)
          have h4 : d.minFac = p := ((Nat.dvd_prime hp).1 h3).resolve_left h2.ne_one
          have := Nat.minFac_le (by omega : 0 < d)
          omega
        have hmod_ne : (p ^ m % d == 0) = false := by
          simp only [beq_eq_false_iff_ne]
          exact mt Nat.dvd_of_mod_eq_zero hnd
        simp only [hmod_ne, Bool.false_eq_true, ↓reduceIte]
        exact ih (d + 1) (by omega) (by omega) (fun q hq2 hqlt => by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hqlt) with rfl | hq'
          · exact hnd
          · exact hno q hq2 hq') (by omega)
  have hp_lt_pm : p - 2 < p ^ m := by
    have : p ≤ p ^ m := Nat.le_self_pow (by omega) p
    omega
  have hfp : findDivAux (p ^ m) 2 (p ^ m) = p :=
    hfind (p ^ m) 2 le_rfl hp.two_le (fun _ h1 h2 => by omega) hp_lt_pm
  rw [hfp]
  have hdiv : ∀ k acc fuel, k < fuel → divOutAux p (p ^ k) acc fuel = some (acc + k) := by
    intro k; induction k with
    | zero => intro acc fuel hlt; cases fuel with | zero => omega | succ fuel => simp [divOutAux]
    | succ k ih =>
      intro acc fuel hlt
      cases fuel with
      | zero => omega
      | succ fuel =>
        unfold divOutAux
        have hne1 : p ^ (k + 1) ≠ 1 := by
          have : 2 ≤ p ^ (k + 1) := hp.two_le.trans (Nat.le_self_pow (by omega) p)
          omega
        have hmod : p ^ (k + 1) % p = 0 := by rw [pow_succ, Nat.mul_mod_left]
        have hq : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
        simp only [beq_iff_eq, hne1, ↓reduceIte, hmod, hq]
        rw [ih (acc + 1) fuel (by omega)]; congr 1; omega
  have hm_lt : m < p ^ m + 1 := Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt))
  rw [hdiv m 0 (p ^ m + 1) hm_lt]
  simp [hm, hp]


end ModelAlgebra

end GaloisGroups.E2E.Primitive.PhaseC_HA

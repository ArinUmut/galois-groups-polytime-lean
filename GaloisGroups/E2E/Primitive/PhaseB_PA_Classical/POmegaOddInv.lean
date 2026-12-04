import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.Omega2fSLP.O6Minus

set_option autoImplicit false

/-!
# Product-Action Orthogonal `PΩ_d^ε(q)` (`q` Odd) Outer Invariants (`PhaseB_PA_Classical.POmegaOddInv`)

Tier 0 outer-quotient invariants for `PA` components with odd-`q` orthogonal socle `PΩ_d^ε(q)` (`d ≥ 10`):
1. `paPOmegaOddDimSignInvP`: odd dimension `d = 2m₀ + 1 ≥ 11`, Vandermonde `sgn_S` on singular points `S`
   separating `PSO_{2m₀+1}(q) \ PΩ_{2m₀+1}(q)` (`oddDim_refl_fix_diff_odd`), trivial on `PΩ` via
   `commutator_OmegaV_eq_self`.
2. `paPOmegaEvenDimSpinorInvP`: even dimension `d = 2m₀ ≥ 10`, bundling `vdmS`, `vdmNPlus`, `vdmNMinus`,
   linear `N_+` vs `N_-` separator `similDiff` (`PGO \ PO`), and elliptic 2-space cubic product `ellProd`
   (`F_E = ∏ l_E`), reusing `Omega2fSLP.orth_even_spinor_fix_parity` and `Omega2fSLP.orth_minus_ell2_flip_odd`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open scoped LinearAlgebra.Projectivization

section ComputableDefs

/-- Deduplicated valid indices `Fin n` extracted from a raw index list. -/
def dedupFinIndices (n : ℕ) (idxs : List ℕ) : List (Fin n) :=
  dedupFirst <| idxs.filterMap fun k => if h : k < n then some ⟨k, h⟩ else none

/-- Ordered Vandermonde expression `∏_{i < j} (X_{idxs[j]} - X_{idxs[i]})` matching `Matrix.det_vandermonde`. -/
def vdmSubsetExpr {n : ℕ} (idxs : List (Fin n)) : SExpr n :=
  SExpr.prodE <| (List.finRange idxs.length).flatMap fun i =>
    ((List.finRange idxs.length).filter fun j => decide (i.1 < j.1)).map fun j => SExpr.sub (.var idxs[j]) (.var idxs[i])

/-- Vandermonde SLP `∏_{i < j} (pts[idxs[j]] - pts[idxs[i]])` via `OuterShared.composeSLPs`. -/
def vdmSubsetSLP {n : ℕ} (pts : List (SLP n)) (idxs : List (Fin n)) : SLP n :=
  OuterShared.composeSLPs pts (vdmSubsetExpr idxs).toSLP

/-- Cyclic cubic expression `∑_{j=0}^{r-1} (X_{p_j} X_{p_{j+1}}^2 - X_{p_{j+1}} X_{p_j}^2)` on an
elliptic 2-space cycle `cyc`, invariant under cyclic shift and negated under reversal. -/
def ellCyclicCubicE (n : ℕ) (cyc : List (Fin n)) : SExpr n :=
  SExpr.sumE <| (List.finRange cyc.length).map fun j =>
    let nxt : Fin cyc.length := ⟨(j.1 + 1) % cyc.length, Nat.mod_lt _ j.pos⟩
    let x := cyc[j]; let y := cyc[nxt]
    SExpr.sub (SExpr.mul (.var x) (SExpr.mul (.var y) (.var y))) (SExpr.mul (.var y) (SExpr.mul (.var x) (.var x)))

/-- Elliptic-line cyclic cubic product `F_E = ∏_{cyc ∈ ellLines} l_E(t(pts[cyc]))` using
`OuterShared.hornerPolyExpr` and `OuterShared.composeSLPs`. -/
def ellProdSLP {n : ℕ} (pts : List (SLP n)) (tCoeffs : List ℤ) (ellLines : List (List (Fin n))) : SLP n :=
  let tExpr := (OuterShared.hornerPolyExpr tCoeffs).toSLP
  let tPts := (List.finRange n).map fun i => OuterShared.composeSLPs [pts.getD i.1 ⟨[]⟩] tExpr
  OuterShared.composeSLPs tPts (SExpr.prodE (ellLines.map fun cyc => ellCyclicCubicE n cyc)).toSLP

private def orthSubSLP {n : ℕ} (P Q : SLP n) : SLP n :=
  OuterShared.composeSLPs [P, Q] (SExpr.sub (.var (0 : Fin 2)) (.var (1 : Fin 2))).toSLP

/-- Invariant bundle returned by `paPOmegaEvenDimSpinorInvP`. -/
structure POmegaEvenInvBundle (n : ℕ) where
  vdmS : SLP n
  vdmNPlus : SLP n
  vdmNMinus : SLP n
  similDiff : Option (SLP n)
  ellProd : Option (SLP n)

/-- **Odd-dimensional `PΩ_{2m₀+1}(q)` (`q` odd) sign invariant (`paPOmegaOddDimSignInvP`)**. -/
def paPOmegaOddDimSignInvP (f : ℤ[X]) (_a : List (ℚ × ℚ)) (pts : List (SLP f.natDegree)) (sPts : List ℕ) : GProg (SLP f.natDegree) := do
  let idxs := dedupFinIndices f.natDegree sPts; let ptsSz := (pts.map SLP.size).sum
  stepsLinP (sPts.length * (sPts.length + 1) + idxs.length * idxs.length + ptsSz + 1)
  pure (vdmSubsetSLP pts idxs)

/-- **Even-dimensional `PΩ^±_{2m₀}(q)` (`q` odd) spinor & similarity bundle (`paPOmegaEvenDimSpinorInvP`)**. -/
def paPOmegaEvenDimSpinorInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) (pts : List (SLP f.natDegree))
    (sPts npPts nmPts : List ℕ) (ellLines : List (List ℕ)) (tCoeffs : List ℤ) : GProg (Option (POmegaEvenInvBundle f.natDegree)) := do
  let sIdxs := dedupFinIndices f.natDegree sPts; let npIdxs := dedupFinIndices f.natDegree npPts
  let nmIdxs := dedupFinIndices f.natDegree nmPts; let ellIdxs := ellLines.map (dedupFinIndices f.natDegree)
  let ptsSz := (pts.map SLP.size).sum; let ellSz := (ellIdxs.map List.length).sum
  stepsLinP (sPts.length * (sPts.length + 1) + npPts.length * (npPts.length + 1) + nmPts.length * (nmPts.length + 1) +
    sIdxs.length * sIdxs.length + npIdxs.length * npIdxs.length + nmIdxs.length * nmIdxs.length + ellSz * (tCoeffs.length + 1) + ptsSz + 1)
  let vdmS := vdmSubsetSLP pts sIdxs; let vdmNP := vdmSubsetSLP pts npIdxs; let vdmNM := vdmSubsetSLP pts nmIdxs
  let ellOpt := if ellIdxs.isEmpty then none else some (ellProdSLP pts tCoeffs ellIdxs)
  let np1 : List (Fin 1 → Fin f.natDegree) := npIdxs.map fun i _ => i; let nm1 : List (Fin 1 → Fin f.natDegree) := nmIdxs.map fun i _ => i
  if np1.isEmpty || nm1.isEmpty || !(listSetNe np1 nm1) then pure (some ⟨vdmS, vdmNP, vdmNM, none, ellOpt⟩)
  else
    match ← multilinearSepFamilyP f a 1 3 [(np1, nm1), (np1, [])] with
    | none => pure none
    | some ws => do
      let ws' := ws.take 2
      stepsLinP (ws'.length * (np1.length + nm1.length + 1) + ptsSz + 1)
      let jP := OuterShared.composeSLPs pts (comboMultilinearSLP f.natDegree 1 ws' np1)
      let jM := OuterShared.composeSLPs pts (comboMultilinearSLP f.natDegree 1 ws' nm1)
      pure (some ⟨vdmS, vdmNP, vdmNM, some (orthSubSLP jP jM), ellOpt⟩)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.dedupFinIndices
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.vdmSubsetExpr
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.vdmSubsetSLP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.ellCyclicCubicE
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.ellProdSLP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmegaOddDimSignInvP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmegaEvenDimSpinorInvP

end ComputableDefs

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first | assumption | exact polyB_id | exact polyB_const _ | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

section VandermondeAndCubicEval

private lemma list_prod_map_toFinset {α R : Type*} [DecidableEq α] [CommMonoid R] (l : List α) (hnd : l.Nodup) (g : α → R) :
    (l.map g).prod = ∏ a ∈ l.toFinset, g a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2, List.toFinset_cons, Finset.prod_insert (by simpa using hnd.1)]

/-- Exact Vandermonde determinant evaluation of `vdmSubsetSLP` over any commutative ring `R`. -/
theorem vdmSubsetSLP_eval {n : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n)) (idxs : List (Fin n)) (x : Fin n → R) :
    (vdmSubsetSLP pts idxs).eval x = (Matrix.vandermonde fun i : Fin idxs.length => (pts.getD (idxs[i]).1 ⟨[]⟩).eval x).det := by
  unfold vdmSubsetSLP vdmSubsetExpr; rw [OuterShared.composeSLPs_eval, SExpr.eval_toSLP, SExpr.eval_prodE, Matrix.det_vandermonde]
  set y : Fin n → R := fun i => (pts.getD i ⟨[]⟩).eval x; let m := idxs.length
  let ps := (List.finRange m).flatMap fun i => ((List.finRange m).filter fun j => decide (i.1 < j.1)).map fun j => (i, j)
  have hnd : ps.Nodup := List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_finRange m |>.filter _).map fun _ _ h => (Prod.mk.inj h).2,
    (List.nodup_finRange m).imp fun {i j} hij p hpi hpj => by
      obtain ⟨_, _, ha⟩ := List.mem_map.1 hpi; obtain ⟨_, _, hb⟩ := List.mem_map.1 hpj
      exact hij ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)⟩
  have hmem : ∀ p : Fin m × Fin m, p ∈ ps ↔ p.1 < p.2 := fun p => by
    simp only [ps, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨i, j, hlt, heq⟩ => heq ▸ hlt, fun hlt => ⟨p.1, p.2, hlt, rfl⟩⟩
  have hflat : ((List.finRange m).flatMap fun i => ((List.finRange m).filter fun j => decide (i.1 < j.1)).map fun j => SExpr.sub (.var idxs[j]) (.var idxs[i])) =
      ps.map fun p => SExpr.sub (.var idxs[p.2]) (.var idxs[p.1]) := by simp [ps, List.map_flatMap, List.map_map]; rfl
  change (List.map (SExpr.eval y) ((List.finRange m).flatMap _)).prod = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (y idxs[j] - y idxs[i])
  rw [hflat, List.map_map, show ((SExpr.eval y) ∘ fun p : Fin m × Fin m => SExpr.sub (.var idxs[p.2]) (.var idxs[p.1])) =
    fun p => y idxs[p.2] - y idxs[p.1] by rfl, list_prod_map_toFinset ps hnd]
  have hfilt : ∏ p ∈ ps.toFinset, (y idxs[p.2] - y idxs[p.1]) = ∏ p ∈ (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2), (y idxs[p.2] - y idxs[p.1]) :=
    Finset.prod_congr (Finset.ext fun p => by simp [hmem]) fun _ _ => rfl
  rw [hfilt]
  have hsig : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (y idxs[j] - y idxs[i])) = ∏ s ∈ (Finset.univ.sigma fun i : Fin m => Finset.Ioi i), (y idxs[s.2] - y idxs[s.1]) :=
    Finset.prod_sigma' Finset.univ (fun i : Fin m => Finset.Ioi i) (fun i j => y idxs[j] - y idxs[i])
  rw [hsig]; symm
  refine Finset.prod_bij (fun s _ => (s.1, s.2)) (fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_Ioi.1 (Finset.mem_sigma.1 hs).2⟩)
    (fun _ _ _ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
    (fun p hp => ⟨⟨p.1, p.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_Ioi.2 (Finset.mem_filter.1 hp).2⟩, rfl⟩) (fun _ _ => rfl)

/-- Sign equivariance of `vdmSubsetSLP` under any permutation `πp` inducing `σ` on `idxs`. -/
theorem vdmSubsetSLP_relabel_sign {n : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n)) (idxs : List (Fin n)) (x : Fin n → R)
    (π πp : Perm (Fin n)) (σ : Perm (Fin idxs.length))
    (hpts : ∀ i : Fin n, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x)
    (hidx : ∀ i : Fin idxs.length, πp idxs[i] = idxs[σ i]) :
    (vdmSubsetSLP pts idxs).eval (fun k => x (π k)) = (Perm.sign σ : R) * (vdmSubsetSLP pts idxs).eval x := by
  rw [vdmSubsetSLP_eval, vdmSubsetSLP_eval]
  have hmat : (Matrix.vandermonde fun i : Fin idxs.length => (pts.getD (idxs[i]).1 ⟨[]⟩).eval (fun k => x (π k))) =
      (Matrix.vandermonde fun i : Fin idxs.length => (pts.getD (idxs[i]).1 ⟨[]⟩).eval x).submatrix σ id := by
    ext i j; simp only [Matrix.vandermonde_apply, Matrix.submatrix_apply, id_eq, hpts, hidx]
  rw [hmat, Matrix.det_permute]

/-- Nonvanishing of `vdmSubsetSLP` over a field when `pts[idxs]` are pairwise distinct. -/
theorem vdmSubsetSLP_ne_zero {n : ℕ} {K : Type*} [Field K] (pts : List (SLP n)) (idxs : List (Fin n)) (x : Fin n → K)
    (hinj : Function.Injective fun i : Fin idxs.length => (pts.getD (idxs[i]).1 ⟨[]⟩).eval x) : (vdmSubsetSLP pts idxs).eval x ≠ 0 := by
  rw [vdmSubsetSLP_eval, Matrix.det_vandermonde]
  exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun heq => (Finset.mem_Ioi.1 hj).ne (hinj heq).symm

/-- Evaluation of `ellCyclicCubicE`. -/
theorem ellCyclicCubicE_eval {n : ℕ} {R : Type*} [CommRing R] (cyc : List (Fin n)) (y : Fin n → R) :
    (ellCyclicCubicE n cyc).eval y = ∑ j : Fin cyc.length, let nxt : Fin cyc.length := ⟨(j.1 + 1) % cyc.length, Nat.mod_lt _ j.pos⟩
      y cyc[j] * y cyc[nxt] ^ 2 - y cyc[nxt] * y cyc[j] ^ 2 := by
  unfold ellCyclicCubicE; rw [SExpr.eval_sumE, ← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [SExpr.eval, sq]

private lemma ellCyclicCubicE_map_perm {n : ℕ} {R : Type*} [CommRing R] (cyc : List (Fin n)) (πp : Perm (Fin n)) (y : Fin n → R) :
    (ellCyclicCubicE n (cyc.map πp)).eval y = (ellCyclicCubicE n cyc).eval (fun i => y (πp i)) := by
  rw [ellCyclicCubicE_eval, ellCyclicCubicE_eval]
  refine Fintype.sum_equiv (Fin.castOrderIso (List.length_map πp)).toEquiv _ _ fun j => ?_
  simp [List.length_map]

/-- Cyclic-shift invariance of `ellCyclicCubicE`. -/
theorem ellCyclicCubicE_cyclic_shift {n : ℕ} {R : Type*} [CommRing R] (cyc₁ cyc₂ : List (Fin n)) (hlen : cyc₁.length = cyc₂.length) (k : ℕ)
    (hshift : ∀ i : Fin cyc₁.length, cyc₁[i] = cyc₂[(i.1 + k) % cyc₂.length]'(Nat.mod_lt _ (hlen ▸ i.pos))) (y : Fin n → R) :
    (ellCyclicCubicE n cyc₁).eval y = (ellCyclicCubicE n cyc₂).eval y := by
  rw [ellCyclicCubicE_eval, ellCyclicCubicE_eval]
  by_cases h0 : cyc₁.length = 0
  · have : IsEmpty (Fin cyc₁.length) := ⟨fun j => by have := j.isLt; omega⟩; have : IsEmpty (Fin cyc₂.length) := ⟨fun j => by have := j.isLt; omega⟩; simp
  · have : NeZero cyc₁.length := ⟨h0⟩; have : NeZero cyc₂.length := ⟨hlen ▸ h0⟩
    let φ : Fin cyc₁.length ≃ Fin cyc₂.length := (Fin.castOrderIso hlen).toEquiv.trans (Equiv.addRight (Fin.ofNat cyc₂.length k))
    refine Fintype.sum_equiv φ _ _ fun j => ?_
    have hφ : ∀ a : Fin cyc₁.length, (φ a).1 = (a.1 + k) % cyc₂.length := fun a => by
      change (Fin.cast hlen a + Fin.ofNat cyc₂.length k).1 = _
      rw [Fin.val_add, Fin.val_cast, show (Fin.ofNat cyc₂.length k).1 = k % cyc₂.length from rfl, Nat.add_mod_mod]
    have hget : ∀ {u v : ℕ} (hu : u < cyc₂.length) (hv : v < cyc₂.length), u = v → cyc₂[u] = cyc₂[v] := fun _ _ h => by subst h; rfl
    have hidx : ∀ a : Fin cyc₁.length, cyc₁[a] = cyc₂[φ a] := fun a =>
      (hshift a).trans (hget _ (φ a).isLt (hφ a).symm)
    have hnxt : φ ⟨(j.1 + 1) % cyc₁.length, Nat.mod_lt _ j.pos⟩ = ⟨((φ j).1 + 1) % cyc₂.length, Nat.mod_lt _ (φ j).pos⟩ := by
      ext; rw [hφ, hφ]; simp only [hlen, Nat.mod_add_mod]; congr 1; omega
    have h2 : cyc₁[(⟨(j.1 + 1) % cyc₁.length, Nat.mod_lt _ j.pos⟩ : Fin cyc₁.length)] = cyc₂[(⟨((φ j).1 + 1) % cyc₂.length, Nat.mod_lt _ (φ j).pos⟩ : Fin cyc₂.length)] := by
      have hnxt_idx := hidx ⟨(j.1 + 1) % cyc₁.length, Nat.mod_lt _ j.pos⟩
      exact hnxt_idx.trans (hget _ (Nat.mod_lt _ (φ j).pos) (congrArg Fin.val hnxt))
    dsimp only; exact congrArg₂ (fun u v => y u * y v ^ 2 - y v * y u ^ 2) (hidx j) h2

/-- Dihedral reversal anti-invariance of `ellCyclicCubicE`: reversing a cycle negates `l_E`. -/
theorem ellCyclicCubicE_reverse {n : ℕ} {R : Type*} [CommRing R] (cyc₁ cyc₂ : List (Fin n)) (hlen : cyc₁.length = cyc₂.length) (k : ℕ)
    (hrev : ∀ i : Fin cyc₁.length, cyc₁[i] = cyc₂[cyc₂.length - 1 - (i.1 + k) % cyc₂.length]'(by have := Nat.mod_lt (i.1 + k) (hlen ▸ i.pos); omega))
    (y : Fin n → R) : (ellCyclicCubicE n cyc₁).eval y = - (ellCyclicCubicE n cyc₂).eval y := by
  rw [ellCyclicCubicE_eval, ellCyclicCubicE_eval, ← Finset.sum_neg_distrib]
  by_cases h0 : cyc₁.length = 0
  · have : IsEmpty (Fin cyc₁.length) := ⟨fun j => by have := j.isLt; omega⟩; have : IsEmpty (Fin cyc₂.length) := ⟨fun j => by have := j.isLt; omega⟩; simp
  · have : NeZero cyc₁.length := ⟨h0⟩; have : NeZero cyc₂.length := ⟨hlen ▸ h0⟩
    let a : Fin cyc₂.length := Fin.ofNat cyc₂.length k
    let ψ : Fin cyc₁.length ≃ Fin cyc₂.length := ((Fin.castOrderIso hlen).toEquiv.trans (Equiv.addRight (1 + a))).trans Fin.revPerm
    refine Fintype.sum_equiv ψ _ _ fun j => ?_
    have hpos : 0 < cyc₂.length := Fin.pos (ψ j)
    have hψ : (ψ j).1 = cyc₂.length - 1 - (j.1 + 1 + k) % cyc₂.length := by
      rw [show (ψ j).1 = (Fin.rev (Fin.cast hlen j + (1 + a))).1 from rfl, Fin.val_rev, Fin.val_add, Fin.val_cast, Fin.val_add,
        show (1 : Fin cyc₂.length).1 = 1 % cyc₂.length from Fin.val_one' cyc₂.length, show a.1 = k % cyc₂.length from rfl,
        Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_mod_mod]
      have hlt : (j.1 + 1 + k) % cyc₂.length < cyc₂.length := Nat.mod_lt _ hpos; omega
    have hget : ∀ {u v : ℕ} (hu : u < cyc₂.length) (hv : v < cyc₂.length), u = v → cyc₂[u] = cyc₂[v] := fun _ _ h => by subst h; rfl
    have hj_eq : cyc₁[j] = cyc₂[(⟨((ψ j).1 + 1) % cyc₂.length, Nat.mod_lt _ (ψ j).pos⟩ : Fin cyc₂.length)] := by
      have h1 : cyc₂.length - 1 - (j.1 + k) % cyc₂.length = ((ψ j).1 + 1) % cyc₂.length := by
        rw [hψ]
        set r := (j.1 + k) % cyc₂.length
        have hr : r < cyc₂.length := Nat.mod_lt _ hpos
        have hm : (j.1 + 1 + k) % cyc₂.length = (r + 1) % cyc₂.length := by rw [Nat.add_right_comm, Nat.mod_add_mod]
        rw [hm]; by_cases htop : r + 1 = cyc₂.length
        · rw [htop, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel hpos, Nat.mod_self]; omega
        · have hmod1 : (r + 1) % cyc₂.length = r + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod1, Nat.mod_eq_of_lt (by omega)]; omega
      exact (hrev j).trans (hget _ _ h1)
    have hnxt_eq : cyc₁[(⟨(j.1 + 1) % cyc₁.length, Nat.mod_lt _ j.pos⟩ : Fin cyc₁.length)] = cyc₂[ψ j] := by
      have h1 : cyc₂.length - 1 - ((j.1 + 1) % cyc₁.length + k) % cyc₂.length = (ψ j).1 := by
        rw [hψ]; simp only [hlen, Nat.mod_add_mod]
      exact (hrev ⟨(j.1 + 1) % cyc₁.length, Nat.mod_lt _ j.pos⟩).trans (hget _ _ h1)
    dsimp only; rw [hj_eq, hnxt_eq]; ring

/-- Exact evaluation of `ellProdSLP` over any commutative ring `R`. -/
theorem ellProdSLP_eval {n : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n)) (tCoeffs : List ℤ) (ellLines : List (List (Fin n))) (x : Fin n → R) :
    (ellProdSLP pts tCoeffs ellLines).eval x = (ellLines.map fun cyc => (ellCyclicCubicE n cyc).eval
        (fun i => (OuterShared.hornerPolyExpr tCoeffs).eval (fun _ : Fin 1 => (pts.getD i.1 ⟨[]⟩).eval x))).prod := by
  unfold ellProdSLP; rw [OuterShared.composeSLPs_eval, SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map]
  have hpts : (fun i : Fin n => (((List.finRange n).map fun j => OuterShared.composeSLPs [pts.getD j.1 ⟨[]⟩] (OuterShared.hornerPolyExpr tCoeffs).toSLP).getD i.1 ⟨[]⟩).eval x) =
      fun i : Fin n => (OuterShared.hornerPolyExpr tCoeffs).eval (fun _ : Fin 1 => (pts.getD i.1 ⟨[]⟩).eval x) := by
    funext i; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange, OuterShared.composeSLPs_eval, SExpr.eval_toSLP]
    congr 1; funext j; simp [Fin.eq_zero j]
  rw [hpts]; rfl

/-- Sign transformation of `ellProdSLP` when `πp` permutes `ellLines` by cyclic shifts and reversals. -/
theorem ellProdSLP_perm_sign {n : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n)) (tCoeffs : List ℤ) (ellLines : List (List (Fin n))) (x : Fin n → R)
    (π πp : Perm (Fin n)) (τ : Perm (Fin ellLines.length)) (rev : Fin ellLines.length → Bool)
    (hpts : ∀ i : Fin n, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x)
    (hlines : ∀ k : Fin ellLines.length, ∃ hlen : (ellLines[k]).length = (ellLines[τ k]).length,
        (rev k = false → ∃ s : ℕ, ∀ i : Fin (ellLines[k]).length, πp (ellLines[k])[i] = (ellLines[τ k])[(i.1 + s) % (ellLines[τ k]).length]'(Nat.mod_lt _ (hlen ▸ i.pos))) ∧
        (rev k = true → ∃ s : ℕ, ∀ i : Fin (ellLines[k]).length, πp (ellLines[k])[i] = (ellLines[τ k])[(ellLines[τ k]).length - 1 - (i.1 + s) % (ellLines[τ k]).length]'(by have := Nat.mod_lt (i.1 + s) (hlen ▸ i.pos); omega))) :
    (ellProdSLP pts tCoeffs ellLines).eval (fun k => x (π k)) = (-1 : R) ^ ((Finset.univ.filter (fun k => rev k = true)).card) * (ellProdSLP pts tCoeffs ellLines).eval x := by
  classical
  let y : Fin n → R := fun i => (OuterShared.hornerPolyExpr tCoeffs).eval (fun _ : Fin 1 => (pts.getD i.1 ⟨[]⟩).eval x)
  have hy : (fun i : Fin n => (OuterShared.hornerPolyExpr tCoeffs).eval (fun _ : Fin 1 => (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)))) = fun i => y (πp i) := by funext i; simp only [y, hpts]
  have hofn (z : Fin n → R) : (ellLines.map fun cyc => (ellCyclicCubicE n cyc).eval z).prod = ∏ k : Fin ellLines.length, (ellCyclicCubicE n ellLines[k]).eval z := by
    rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
  rw [ellProdSLP_eval, ellProdSLP_eval, hy, hofn (fun i => y (πp i)), hofn y]
  have hprod_eq : (∏ k : Fin ellLines.length, (ellCyclicCubicE n ellLines[k]).eval (fun i => y (πp i))) =
      ∏ k : Fin ellLines.length, (if rev k then (-1 : R) else 1) * (ellCyclicCubicE n ellLines[τ k]).eval y := by
    refine Finset.prod_congr rfl fun k _ => ?_; rw [← ellCyclicCubicE_map_perm]
    obtain ⟨hlen, hf, ht⟩ := hlines k
    cases hrv : rev k
    · obtain ⟨s, hs⟩ := hf hrv; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact ellCyclicCubicE_cyclic_shift _ _ (by simpa using hlen) s (fun i => by simpa using hs ⟨i.1, by simpa using i.2⟩) y
    · obtain ⟨s, hs⟩ := ht hrv; simp only [↓reduceIte, neg_mul, one_mul]; exact ellCyclicCubicE_reverse _ _ (by simpa using hlen) s (fun i => by simpa using hs ⟨i.1, by simpa using i.2⟩) y
  rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Fintype.prod_equiv τ _ (fun k => (ellCyclicCubicE n ellLines[k]).eval y) fun _ => rfl]

end VandermondeAndCubicEval

section OrthogonalParityAndSimplicity

/-- Because `POmega` equals its commutator subgroup via `commutator_OmegaV_eq_self`, any homomorphism into `ℤˣ` vanishes on `PΩ`. -/
theorem pomega_oddDim_sign_eq_one (hTrans : ClassicalPolarGeneration) {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 5 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e)) (hQn : (QuadraticMap.polarBilin Q).Nondegenerate)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))} (hle : POmega (GaloisField p e) (Fin d → GaloisField p e) Q ≤ H)
    (φ : H →* ℤˣ) (π : Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))) (hπ : π ∈ POmega (GaloisField p e) (Fin d → GaloisField p e) Q) :
    φ ⟨π, hle hπ⟩ = 1 := by
  let K := GaloisField p e; let V := Fin d → K
  have : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hS : OmegaV K V Q ≤ GammaL K V := (OmegaV_le_GLV K V Q).trans (GLV_le_GammaL K V)
  let φ' : POmega K V Q →* ℤˣ := φ.comp (Subgroup.inclusion hle)
  let N : Subgroup (Perm V) := ((φ'.ker.map (Subgroup.subtype (POmega K V Q))).comap (projHom K V)).map (Subgroup.subtype (GammaL K V))
  have hcomm_le : ⁅OmegaV K V Q, OmegaV K V Q⁆ ≤ N := by
    refine Subgroup.commutator_le.2 fun a ha b hb => ?_
    have hab : a * b * a⁻¹ * b⁻¹ ∈ GammaL K V := (GammaL K V).mul_mem ((GammaL K V).mul_mem ((GammaL K V).mul_mem (hS ha) (hS hb)) ((GammaL K V).inv_mem (hS ha))) ((GammaL K V).inv_mem (hS hb))
    rw [commutatorElement_def]; refine ⟨⟨a * b * a⁻¹ * b⁻¹, hab⟩, ?_, rfl⟩
    change projHom K V ⟨a * b * a⁻¹ * b⁻¹, hab⟩ ∈ Subgroup.map (Subgroup.subtype (POmega K V Q)) φ'.ker
    have hpa : projHom K V ⟨a, hS ha⟩ ∈ POmega K V Q := by rw [POmega, projImage_eq_map _ hS]; exact ⟨⟨a, hS ha⟩, ha, rfl⟩
    have hpb : projHom K V ⟨b, hS hb⟩ ∈ POmega K V Q := by rw [POmega, projImage_eq_map _ hS]; exact ⟨⟨b, hS hb⟩, hb, rfl⟩
    let pa : POmega K V Q := ⟨projHom K V ⟨a, hS ha⟩, hpa⟩; let pb : POmega K V Q := ⟨projHom K V ⟨b, hS hb⟩, hpb⟩
    refine ⟨pa * pb * pa⁻¹ * pb⁻¹, ?_, ?_⟩
    · show φ' (pa * pb * pa⁻¹ * pb⁻¹) = 1; simp only [map_mul, map_inv]; rw [mul_comm (φ' pa)]; group
    · have h1 : (⟨a * b * a⁻¹ * b⁻¹, hab⟩ : GammaL K V) = ⟨a, hS ha⟩ * ⟨b, hS hb⟩ * (⟨a, hS ha⟩)⁻¹ * (⟨b, hS hb⟩)⁻¹ := rfl
      simp only [h1, pa, pb, map_mul, map_inv]; rfl
  rw [POmega, projImage_eq_map _ hS] at hπ; obtain ⟨g, hg, rfl⟩ := hπ
  obtain ⟨g', hg', hgg'⟩ := hcomm_le ((commutator_OmegaV_eq_self hTrans he hd Q hQn).symm ▸ hg)
  obtain ⟨y, hy, hy_eq⟩ := (Subtype.ext hgg' : g' = g) ▸ hg'
  exact (show (⟨projHom K V g, hle (by rw [POmega, projImage_eq_map _ hS]; exact ⟨g, hg, rfl⟩)⟩ : H) = Subgroup.inclusion hle y from Subtype.ext hy_eq.symm) ▸ hy

/-- Odd-dimension orthogonal reflection parity: for odd `q`, one of `(q^{m₀} ± 1)/2` is odd, separating `PSO_{2m₀+1}(q)` from `PΩ`. -/
theorem oddDim_refl_fix_diff_odd {q m₀ : ℕ} (hq : q % 2 = 1) :
    q ^ (m₀ - 1) % 2 = 1 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - ε) / 2) % 2 = 1 := by
  have hqm1 : q ^ (m₀ - 1) % 2 = 1 := by simp [Nat.pow_mod, hq]
  have hqm0 : (q : ℤ) ^ m₀ % 2 = 1 := by exact_mod_cast (by simp [Nat.pow_mod, hq] : q ^ m₀ % 2 = 1)
  have hzq1 : (q : ℤ) ^ (m₀ - 1) % 2 = 1 := by exact_mod_cast hqm1
  refine ⟨hqm1, ?_⟩
  by_cases hmod4 : (q : ℤ) ^ m₀ % 4 = 1
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hdiv : ((q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - -1)) = 2 * ((q : ℤ) ^ (m₀ - 1) * (((q : ℤ) ^ m₀ + 1) / 2)) := by
      have : (q : ℤ) ^ m₀ + 1 = 2 * (((q : ℤ) ^ m₀ + 1) / 2) := by omega
      linear_combination (q : ℤ) ^ (m₀ - 1) * this
    rw [hdiv, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_emod, hzq1]; omega
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hmod4' : (q : ℤ) ^ m₀ % 4 = 3 := by omega
    have hdiv : ((q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - 1)) = 2 * ((q : ℤ) ^ (m₀ - 1) * (((q : ℤ) ^ m₀ - 1) / 2)) := by
      have : (q : ℤ) ^ m₀ - 1 = 2 * (((q : ℤ) ^ m₀ - 1) / 2) := by omega
      linear_combination (q : ℤ) ^ (m₀ - 1) * this
    rw [hdiv, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_emod, hzq1]; omega

/-- Spinor-norm / hyperplane sign parity in even dimension `2m₀`, wrapping `Omega2fSLP.orth_even_spinor_fix_parity`. -/
theorem evenDim_spinor_fix_parity_diff (q : ℤ) (hq : q % 2 = 1) (m₀ : ℕ) :
    let η : ℤ := if q % 4 = 1 then 1 else -1; (η * q) ^ (m₀ - 1) % 4 = 1 ∧ (1 + (η * q) ^ (m₀ - 1)) % 4 = 2 :=
  Omega2fSLP.orth_even_spinor_fix_parity q hq m₀

/-- For `O^-_{2m₀}(q)` (`q ≡ 1 (mod 4)`), a flip reverses an odd number of elliptic 2-spaces, negating `F_E`. -/
theorem evenDim_minus_ell2_flip_odd {q m₀ : ℕ} (hq : q % 4 = 1) :
    ((q ^ (2 * m₀ - 2) + q ^ (m₀ - 1)) / 2) % 2 = 1 ∧ (-1 : ℤ) ^ ((q ^ (2 * m₀ - 2) + q ^ (m₀ - 1)) / 2) = -1 :=
  ⟨Omega2fSLP.orth_minus_ell2_flip_odd (m₀ := m₀) hq, (Nat.odd_iff.2 (Omega2fSLP.orth_minus_ell2_flip_odd (m₀ := m₀) hq)).neg_one_pow⟩

/-- Hyperbolic `O^+_{2m₀}(q)` singular-point reflection parity (`q` odd). -/
theorem evenDim_plus_sing_parity {q m₀ : ℕ} (hq : q % 2 = 1) :
    q ^ (m₀ - 1) % 2 = 1 ∧ ((q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) - 1) / 2) % 2 ≠ ((q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + 1) / 2) % 2 := by
  have hqm1 : q ^ (m₀ - 1) % 2 = 1 := by simp [Nat.pow_mod, hq]
  have hq1 : (q : ℤ) ^ (m₀ - 1) % 2 = 1 := by exact_mod_cast hqm1
  refine ⟨hqm1, ?_⟩
  obtain ⟨a, ha⟩ : 2 ∣ (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) - 1) := dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _
  obtain ⟨b, hb⟩ : 2 ∣ (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + 1) := dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _
  rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  have : 2 * b - 2 * a = 2 * (q : ℤ) ^ (m₀ - 1) := by rw [← ha, ← hb]; ring
  omega

/-- For `q = 3`, `(3^{2m₀-2} + 3^{m₀-1})/2` and `(3^{2m₀-2} - 3^{m₀-1})/2` have opposite parities. -/
theorem evenDim_q3_pg_parity (m₀ : ℕ) :
    ((3 : ℤ) ^ (2 * m₀ - 2) + 3 ^ (m₀ - 1)) / 2 - ((3 : ℤ) ^ (2 * m₀ - 2) - 3 ^ (m₀ - 1)) / 2 = 3 ^ (m₀ - 1) ∧ (3 ^ (m₀ - 1) : ℤ) % 2 = 1 := by
  have h3a : (3 : ℤ) ^ (2 * m₀ - 2) % 2 = 1 := by exact_mod_cast (by simp [Nat.pow_mod] : 3 ^ (2 * m₀ - 2) % 2 = 1)
  have h3b : (3 : ℤ) ^ (m₀ - 1) % 2 = 1 := by exact_mod_cast (by simp [Nat.pow_mod] : 3 ^ (m₀ - 1) % 2 = 1)
  exact ⟨by omega, h3b⟩

end OrthogonalParityAndSimplicity

section OddEvenInvSpecs

variable {O : GOracle}

private lemma dedupFinIndices_nodup (n : ℕ) (idxs : List ℕ) : (dedupFinIndices n idxs).Nodup := nodup_dedupFirst _

private lemma dedupFinIndices_len_le (n : ℕ) (idxs : List ℕ) : (dedupFinIndices n idxs).length ≤ n := by
  have := (dedupFinIndices_nodup n idxs).length_le_card; simpa using this

/-- Soundness of `paPOmegaOddDimSignInvP`. -/
theorem paPOmegaOddDimSignInvP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) (pts : List (SLP f.natDegree)) (sPts : List ℕ) :
    let idxs := dedupFinIndices f.natDegree sPts; let J := (paPOmegaOddDimSignInvP f a pts sPts).run O
    J = vdmSubsetSLP pts idxs ∧ idxs.Nodup ∧
      (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R), J.eval x = (Matrix.vandermonde fun i : Fin idxs.length => (pts.getD (idxs[i]).1 ⟨[]⟩).eval x).det) ∧
      (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π πp : Perm (Fin f.natDegree)) (σ : Perm (Fin idxs.length)),
        (∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) → (∀ i : Fin idxs.length, πp idxs[i] = idxs[σ i]) →
        J.eval (fun k => x (π k)) = (Perm.sign σ : R) * J.eval x) ∧
      (∀ (ℓ : Labelling f), (Function.Injective fun i : Fin idxs.length => (pts.getD (idxs[i]).1 ⟨[]⟩).eval (fun j => (ℓ j : ℂ))) → slpVal ℓ J ≠ 0) := by
  intro idxs J; have hJ : J = vdmSubsetSLP pts idxs := by dsimp only [J, idxs]; unfold paPOmegaOddDimSignInvP; simp
  refine ⟨hJ, dedupFinIndices_nodup _ _, fun R _ x => hJ ▸ vdmSubsetSLP_eval pts idxs x,
    fun R _ x π πp σ hpts hidx => hJ ▸ vdmSubsetSLP_relabel_sign pts idxs x π πp σ hpts hidx,
    fun ℓ hinj => hJ ▸ vdmSubsetSLP_ne_zero pts idxs (fun j => (ℓ j : ℂ)) hinj⟩

/-- Uniform `PolyB` cost bound for `paPOmegaOddDimSignInvP`. -/
theorem paPOmegaOddDimSignInvP_cost (hO : Level0Spec O) {B_s B_pts : ℕ → ℕ} (hB_s : PolyB B_s) (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ f a (pts : List (SLP f.natDegree)) (sPts : List ℕ), sPts.length ≤ B_s (inSize f a) → (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (paPOmegaOddDimSignInvP f a pts sPts).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let G : ℕ → ℕ := fun X => (B_s X * (B_s X + 1) + X * X + B_pts X + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  dsimp only [G] at hK; refine ⟨K, fun f a pts sPts hs hpts => ?_⟩
  set X := inSize f a; have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hlen : (dedupFinIndices f.natDegree sPts).length ≤ X := (dedupFinIndices_len_le _ _).trans hdeg
  unfold paPOmegaOddDimSignInvP; simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
  have h1 := Nat.mul_le_mul hs (show sPts.length + 1 ≤ B_s X + 1 by omega); have h2 := Nat.mul_le_mul hlen hlen
  exact ((cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))).trans (hK X)

private lemma linCombo_eval_perm {n : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n)) (ws : List (ℤ × (Fin 1 → Fin n)))
    {S₁ S₂ : List (Fin 1 → Fin n)} (nd₁ : S₁.Nodup) (nd₂ : S₂.Nodup) (x : Fin n → R) (π πp : Perm (Fin n))
    (hpts : ∀ i, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x)
    (hmap : ∀ u, u ∈ S₁ ↔ (fun j => πp (u j)) ∈ S₂) :
    (comboMultilinearSLP n 1 ws S₁).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k))) =
      (comboMultilinearSLP n 1 ws S₂).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x) := by
  rw [funext hpts, eval_comboMultilinearSLP_nodup ws nd₁, eval_comboMultilinearSLP_nodup ws nd₂]
  congr 1; refine List.map_congr_left fun p _ => congrArg ((p.1 : R) * ·) ?_
  let eπ : (Fin 1 → Fin n) ≃ (Fin 1 → Fin n) := ⟨fun u j => πp (u j), fun u j => πp⁻¹ (u j), fun _ => funext fun _ => by simp, fun _ => funext fun _ => by simp⟩
  exact Finset.sum_bij (fun u _ => eπ u) (fun u hu => List.mem_toFinset.2 ((hmap u).1 (List.mem_toFinset.1 hu))) (fun _ _ _ _ h => eπ.injective h)
    (fun v hv => ⟨eπ.symm v, List.mem_toFinset.2 ((hmap (eπ.symm v)).2 (by convert List.mem_toFinset.1 hv using 1; ext j; simp [eπ])), eπ.apply_symm_apply v⟩) (fun _ _ => rfl)

private lemma orthSubSLP_eval {n : ℕ} {R : Type*} [CommRing R] (P Q : SLP n) (x : Fin n → R) : (orthSubSLP P Q).eval x = P.eval x - Q.eval x := by
  unfold orthSubSLP; rw [OuterShared.composeSLPs_eval, SExpr.eval_toSLP]; simp [SExpr.eval]

/-- Soundness of `paPOmegaEvenDimSpinorInvP`. -/
theorem paPOmegaEvenDimSpinorInvP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {pts : List (SLP f.natDegree)} {sPts npPts nmPts : List ℕ} {ellLines : List (List ℕ)} {tCoeffs : List ℤ} {bnd : POmegaEvenInvBundle f.natDegree}
    (hrun : (paPOmegaEvenDimSpinorInvP f a pts sPts npPts nmPts ellLines tCoeffs).run O = some bnd) :
    let sIdxs := dedupFinIndices f.natDegree sPts; let npIdxs := dedupFinIndices f.natDegree npPts
    let nmIdxs := dedupFinIndices f.natDegree nmPts; let ellIdxs := ellLines.map (dedupFinIndices f.natDegree)
    let np1 : List (Fin 1 → Fin f.natDegree) := npIdxs.map fun i _ => i; let nm1 : List (Fin 1 → Fin f.natDegree) := nmIdxs.map fun i _ => i
    bnd.vdmS = vdmSubsetSLP pts sIdxs ∧ bnd.vdmNPlus = vdmSubsetSLP pts npIdxs ∧ bnd.vdmNMinus = vdmSubsetSLP pts nmIdxs ∧
      bnd.ellProd = (if ellIdxs.isEmpty then none else some (ellProdSLP pts tCoeffs ellIdxs)) ∧
      ((np1 ≠ [] ∧ nm1 ≠ [] ∧ np1.toFinset ≠ nm1.toFinset) → ∃ jSim ws, bnd.similDiff = some jSim ∧
        (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R), jSim.eval x = (comboMultilinearSLP f.natDegree 1 ws np1).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x) - (comboMultilinearSLP f.natDegree 1 ws nm1).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x)) ∧
        (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π πp : Perm (Fin f.natDegree)), (∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) → TupleSetStable np1 πp → TupleSetStable nm1 πp → jSim.eval (fun k => x (π k)) = jSim.eval x) ∧
        (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π πp : Perm (Fin f.natDegree)), (∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) → (∀ u, u ∈ np1 ↔ (fun j => πp (u j)) ∈ nm1) → (∀ u, u ∈ nm1 ↔ (fun j => πp (u j)) ∈ np1) → jSim.eval (fun k => x (π k)) = -jSim.eval x) ∧
        slpVal ℓ (comboMultilinearSLP f.natDegree 1 ws np1) ≠ slpVal ℓ (comboMultilinearSLP f.natDegree 1 ws nm1) ∧ slpVal ℓ (comboMultilinearSLP f.natDegree 1 ws np1) ≠ 0) := by
  intro sIdxs npIdxs nmIdxs ellIdxs np1 nm1
  unfold paPOmegaEvenDimSpinorInvP at hrun; rw [Prog.run_bind] at hrun; dsimp only at hrun
  change (if (np1.isEmpty || nm1.isEmpty || !(listSetNe np1 nm1)) = true then pure (some ({ vdmS := vdmSubsetSLP pts sIdxs, vdmNPlus := vdmSubsetSLP pts npIdxs, vdmNMinus := vdmSubsetSLP pts nmIdxs, similDiff := none, ellProd := if ellIdxs.isEmpty then none else some (ellProdSLP pts tCoeffs ellIdxs) } : POmegaEvenInvBundle f.natDegree)) else do let ws ← multilinearSepFamilyP f a 1 3 [(np1, nm1), (np1, [])]; match ws with | none => pure (none : Option (POmegaEvenInvBundle f.natDegree)) | some ws => do stepsLinP ((ws.take 2).length * (np1.length + nm1.length + 1) + (pts.map SLP.size).sum + 1); pure (some ({ vdmS := vdmSubsetSLP pts sIdxs, vdmNPlus := vdmSubsetSLP pts npIdxs, vdmNMinus := vdmSubsetSLP pts nmIdxs, similDiff := some (orthSubSLP (OuterShared.composeSLPs pts (comboMultilinearSLP f.natDegree 1 (ws.take 2) np1)) (OuterShared.composeSLPs pts (comboMultilinearSLP f.natDegree 1 (ws.take 2) nm1))), ellProd := if ellIdxs.isEmpty then none else some (ellProdSLP pts tCoeffs ellIdxs) } : POmegaEvenInvBundle f.natDegree))).run O = some bnd at hrun
  by_cases hcond : (np1.isEmpty || nm1.isEmpty || !(listSetNe np1 nm1)) = true
  · simp only [hcond, ↓reduceIte, Prog.run_pure', Option.some.injEq] at hrun; subst hrun
    refine ⟨rfl, rfl, rfl, rfl, fun ⟨hp, hm, hne⟩ => False.elim ?_⟩
    have hp0 : np1.isEmpty = false := by cases h1 : np1 <;> simp_all
    have hm0 : nm1.isEmpty = false := by cases h2 : nm1 <;> simp_all
    simp only [hp0, hm0, Bool.false_or, Bool.not_eq_true'] at hcond
    exact hne (by by_contra hne'; have hln : listSetNe np1 nm1 = true := (by
      simp only [listSetNe, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra hc; push Not at hc; exact hne' (Finset.ext fun x => by simp only [List.mem_toFinset]; exact ⟨hc.1 x, hc.2 x⟩)); rw [hcond] at hln; simp at hln)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
    cases hm : (multilinearSepFamilyP f a 1 3 [(np1, nm1), (np1, [])]).run O with
    | none => rw [hm] at hrun; simp at hrun
    | some ws =>
      rw [hm] at hrun; simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun; subst hrun
      obtain ⟨hws_len, -, hsep⟩ := multilinearSepFamilyP_sound hO hg 1 3 [(np1, nm1), (np1, [])] ws hm
      have htake : ws.take 2 = ws := List.take_of_length_le hws_len.le
      have hnp_nd : np1.Nodup := (dedupFinIndices_nodup _ _).map fun _ _ h => congrFun h 0
      have hnm_nd : nm1.Nodup := (dedupFinIndices_nodup _ _).map fun _ _ h => congrFun h 0
      refine ⟨rfl, rfl, rfl, rfl, fun _ => ⟨_, ws, rfl,
        fun R _ x => by rw [htake, orthSubSLP_eval, OuterShared.composeSLPs_eval, OuterShared.composeSLPs_eval],
        fun R _ x π πp hpts hp hm => by rw [htake, orthSubSLP_eval, orthSubSLP_eval, OuterShared.composeSLPs_eval, OuterShared.composeSLPs_eval, OuterShared.composeSLPs_eval, OuterShared.composeSLPs_eval, linCombo_eval_perm pts ws hnp_nd hnp_nd x π πp hpts hp, linCombo_eval_perm pts ws hnm_nd hnm_nd x π πp hpts hm],
        fun R _ x π πp hpts hpm hmp => by rw [htake, orthSubSLP_eval, orthSubSLP_eval, OuterShared.composeSLPs_eval, OuterShared.composeSLPs_eval, OuterShared.composeSLPs_eval, OuterShared.composeSLPs_eval, linCombo_eval_perm pts ws hnp_nd hnm_nd x π πp hpts hpm, linCombo_eval_perm pts ws hnm_nd hnp_nd x π πp hpts hmp]; ring,
        hsep (np1, nm1) List.mem_cons_self, by simpa [slpVal, eval_comboMultilinearSLP] using hsep (np1, []) (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩

/-- Completeness of `paPOmegaEvenDimSpinorInvP`. -/
theorem paPOmegaEvenDimSpinorInvP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (pts : List (SLP f.natDegree)) (sPts npPts nmPts : List ℕ) (ellLines : List (List ℕ)) (tCoeffs : List ℤ)
    (hgal : let np1 : List (Fin 1 → Fin f.natDegree) := (dedupFinIndices f.natDegree npPts).map fun i _ => i
      let nm1 : List (Fin 1 → Fin f.natDegree) := (dedupFinIndices f.natDegree nmPts).map fun i _ => i
      np1 ≠ [] → nm1 ≠ [] → np1.toFinset ≠ nm1.toFinset → ∀ π ∈ GalLab f ℓ, TupleFamilyStable [np1, nm1, []] π) :
    ∃ bnd, (paPOmegaEvenDimSpinorInvP f a pts sPts npPts nmPts ellLines tCoeffs).run O = some bnd := by
  unfold paPOmegaEvenDimSpinorInvP; rw [Prog.run_bind]; dsimp only
  set np1 : List (Fin 1 → Fin f.natDegree) := (dedupFinIndices f.natDegree npPts).map fun i _ => i
  set nm1 : List (Fin 1 → Fin f.natDegree) := (dedupFinIndices f.natDegree nmPts).map fun i _ => i
  by_cases hcond : (np1.isEmpty || nm1.isEmpty || !(listSetNe np1 nm1)) = true
  · simp only [hcond, ↓reduceIte, Prog.run_pure']; exact ⟨_, rfl⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
    rw [Bool.not_eq_true] at hcond; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
    have hPne : np1 ≠ [] := fun h => by have := hcond.1.1; simp [h] at this
    have hMne : nm1 ≠ [] := fun h => by have := hcond.1.2; simp [h] at this
    have hne : np1.toFinset ≠ nm1.toFinset := fun heq => by
      have hf : listSetNe np1 nm1 = false := by
        simp only [listSetNe, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
        exact ⟨fun x hx => List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 hx), fun x hx => List.mem_toFinset.1 (heq.symm ▸ List.mem_toFinset.2 hx)⟩
      rw [hf] at hcond; simp at hcond
    have hndP : np1.Nodup := (dedupFinIndices_nodup _ _).map fun _ _ h => congrFun h 0
    have hndM : nm1.Nodup := (dedupFinIndices_nodup _ _).map fun _ _ h => congrFun h 0
    obtain ⟨ws, hws, -⟩ := multilinearSepFamilyP_complete hO hg 1 3 [np1, nm1, []] [(np1, nm1), (np1, [])] (by simp)
      (fun X hX => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hX; rcases hX with h | h | h; rw [h]; exact hndP; rw [h]; exact hndM; rw [h]; exact List.nodup_nil)
      (fun X hX => by have hp := maxPairLen_spec [(np1, nm1), (np1, [])]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hX; rcases hX with h | h | h; rw [h]; exact (hp (np1, nm1) List.mem_cons_self).1; rw [h]; exact (hp (np1, nm1) List.mem_cons_self).2; rw [h]; exact (hp (np1, []) (List.mem_cons_of_mem _ List.mem_cons_self)).2)
      (fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; simp; rw [List.mem_singleton.1 hp]; simp)
      (fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; exact hne; rw [List.mem_singleton.1 hp]; intro h0; obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil np1 hPne; have := List.mem_toFinset.2 hu; rw [h0] at this; simp at this)
      (hgal hPne hMne hne)
    rw [hws]
    exact ⟨({ vdmS := vdmSubsetSLP pts (dedupFinIndices f.natDegree sPts), vdmNPlus := vdmSubsetSLP pts (dedupFinIndices f.natDegree npPts), vdmNMinus := vdmSubsetSLP pts (dedupFinIndices f.natDegree nmPts), similDiff := some (orthSubSLP (OuterShared.composeSLPs pts (comboMultilinearSLP f.natDegree 1 (ws.take 2) np1)) (OuterShared.composeSLPs pts (comboMultilinearSLP f.natDegree 1 (ws.take 2) nm1))), ellProd := if (ellLines.map (dedupFinIndices f.natDegree)).isEmpty then none else some (ellProdSLP pts tCoeffs (ellLines.map (dedupFinIndices f.natDegree))) } : POmegaEvenInvBundle f.natDegree), by simp⟩

/-- Uniform `PolyB` cost bound for `paPOmegaEvenDimSpinorInvP`. -/
theorem paPOmegaEvenDimSpinorInvP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {B_s B_e B_t B_pts : ℕ → ℕ}
    (hB_s : PolyB B_s) (hB_e : PolyB B_e) (hB_t : PolyB B_t) (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ f a (pts : List (SLP f.natDegree)) (sPts npPts nmPts : List ℕ) (ellLines : List (List ℕ)) (tCoeffs : List ℤ),
      sPts.length ≤ B_s (inSize f a) → npPts.length ≤ B_s (inSize f a) → nmPts.length ≤ B_s (inSize f a) →
      ellLines.length ≤ B_e (inSize f a) → tCoeffs.length ≤ B_t (inSize f a) → (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (paPOmegaEvenDimSpinorInvP f a pts sPts npPts nmPts ellLines tCoeffs).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kfam, hKfam⟩ := cost_multilinearSepFamilyP hO hA; obtain ⟨K₀, hK₀⟩ := hO.cost
  let G : ℕ → ℕ := fun X => (3 * (B_s X * (B_s X + 1)) + 3 * (X * X) + (B_e X * X) * (B_t X + 1) + B_pts X + 1) * (K₀ * 3 ^ K₀) +
    Kfam * (X + X + 2 + X + 1 + 3 + 2) ^ Kfam + (2 * (X + X + 1) + B_pts X + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  dsimp only [G] at hK; refine ⟨K, fun f a pts sPts npPts nmPts ellLines tCoeffs hs hnp hnm hell ht hpts => ?_⟩
  set X := inSize f a with hX; have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  unfold paPOmegaEvenDimSpinorInvP; dsimp only; rw [Prog.cost_bind]
  set sIdxs := dedupFinIndices f.natDegree sPts; set npIdxs := dedupFinIndices f.natDegree npPts
  set nmIdxs := dedupFinIndices f.natDegree nmPts; set ellIdxs := ellLines.map (dedupFinIndices f.natDegree)
  have hs_le : sIdxs.length ≤ X := (dedupFinIndices_len_le _ _).trans hdeg
  have hnp_le : npIdxs.length ≤ X := (dedupFinIndices_len_le _ _).trans hdeg
  have hnm_le : nmIdxs.length ≤ X := (dedupFinIndices_len_le _ _).trans hdeg
  have hell_sum : (ellIdxs.map List.length).sum ≤ B_e X * X :=
    (List.sum_le_length_nsmul (ellIdxs.map List.length) X (fun m hm => by
      dsimp only [ellIdxs] at hm; obtain ⟨ll, hll, rfl⟩ := List.mem_map.1 hm; obtain ⟨l, _, rfl⟩ := List.mem_map.1 hll; exact (dedupFinIndices_len_le _ _).trans hdeg)).trans
      (by simpa [ellIdxs] using Nat.mul_le_mul_right X hell)
  have hell_prod := Nat.mul_le_mul hell_sum (show tCoeffs.length + 1 ≤ B_t X + 1 by omega)
  have hkb := hK X
  have hc1 : (stepsLinP (sPts.length * (sPts.length + 1) + npPts.length * (npPts.length + 1) + nmPts.length * (nmPts.length + 1) +
      sIdxs.length * sIdxs.length + npIdxs.length * npIdxs.length + nmIdxs.length * nmIdxs.length +
      (ellIdxs.map List.length).sum * (tCoeffs.length + 1) + (pts.map SLP.size).sum + 1)).cost O ≤
      (3 * (B_s X * (B_s X + 1)) + 3 * (X * X) + (B_e X * X) * (B_t X + 1) + B_pts X + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (by
      have a1 := Nat.mul_le_mul hs (show sPts.length + 1 ≤ B_s X + 1 by omega); have a2 := Nat.mul_le_mul hnp (show npPts.length + 1 ≤ B_s X + 1 by omega)
      have a3 := Nat.mul_le_mul hnm (show nmPts.length + 1 ≤ B_s X + 1 by omega); have b1 := Nat.mul_le_mul hs_le hs_le
      have b2 := Nat.mul_le_mul hnp_le hnp_le; have b3 := Nat.mul_le_mul hnm_le hnm_le; omega))
  set np1 : List (Fin 1 → Fin f.natDegree) := npIdxs.map fun i _ => i; set nm1 : List (Fin 1 → Fin f.natDegree) := nmIdxs.map fun i _ => i
  have hnp1_le : np1.length ≤ X := by simpa [np1] using hnp_le
  have hnm1_le : nm1.length ≤ X := by simpa [nm1] using hnm_le
  by_cases hcond : (np1.isEmpty || nm1.isEmpty || !(listSetNe np1 nm1)) = true
  · simp only [hcond, ↓reduceIte, Prog.cost_pure', add_zero]; omega
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
    have hmp : maxPairLen [(np1, nm1), (np1, [])] ≤ X := by unfold maxPairLen; simp only [List.foldl_cons, List.foldl_nil, List.length_nil]; omega
    have hc2 : (multilinearSepFamilyP f a 1 3 [(np1, nm1), (np1, [])]).cost O ≤ Kfam * (X + X + 2 + X + 1 + 3 + 2) ^ Kfam :=
      (hKfam f a 1 3 [(np1, nm1), (np1, [])]).trans (Nat.mul_le_mul_left Kfam (Nat.pow_le_pow_left (by
        have h1 : f.natDegree ^ 1 ≤ X := by simpa using hdeg
        change inSize f a + f.natDegree ^ 1 + [(np1, nm1), (np1, [])].length + maxPairLen [(np1, nm1), (np1, [])] + 1 + 3 + 2 ≤ _; rw [← hX]; simp only [List.length_cons, List.length_nil]; omega) Kfam))
    cases hm : (multilinearSepFamilyP f a 1 3 [(np1, nm1), (np1, [])]).run O with
    | none => simp only [Prog.cost_pure', add_zero]; omega
    | some ws =>
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      have hmul3 : (ws.take 2).length * (np1.length + nm1.length + 1) ≤ 2 * (X + X + 1) := Nat.mul_le_mul (List.length_take_le _ _) (by simp [np1, nm1]; omega)
      have hc3 : (stepsLinP ((ws.take 2).length * (np1.length + nm1.length + 1) + (pts.map SLP.size).sum + 1)).cost O ≤ (2 * (X + X + 1) + B_pts X + 1) * (K₀ * 3 ^ K₀) :=
        (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (by omega))
      omega

end OddEvenInvSpecs

end Proofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.OrthCountNegId
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.SecantPairs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.SepSp

/-!
# Elliptic 2-Plane Cyclic Orientation for `O^-(2m₀, q)` (`q % 4 = 1`)
(`PhaseD_AS.G4Outer.SepOrthEllCycles`)

Computable construction of the `PGO`-equivariant family `g4EllLines D` of cyclic orderings
on `N_- ∩ ℙ(E)` for every elliptic 2-plane `E ⊆ V`, using a single locked trace parameter `x₀`:
- `g4EllProdSLP` evaluates the product of cubic cyclic polynomials over `D.N_pg`-indexed cycles;
- `PΩ^-(2m₀, q)` preserves orientation in aggregate (`ellSignPGO : PGO K V Q →* ℤˣ` vanishes
  on `POmega` via `pomega_oddDim_sign_eq_one`);
- the canonical reflection `r₁ = reflEquiv Q w₁` (`Q w₁ = 1`) reverses an odd number
  `|N_- ∩ w₁^⊥|` of elliptic 2-plane cycles (`ellSignPGO r₁ = -1` by `evenDim_minus_ell2_flip_odd`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable Elliptic 2-Plane Enumeration, Trace-Locked Cycles, and `g4EllProdSLP` -/

section ComputableDefs

/-- Bilinear polar form `B(u, v) = Q(u + v) - Q(u) - Q(v)` computed via `D.ops`. -/
def ffQuadBilin {M : ℕ} (D : ProjPolarData M) (u v : Fin D.d → Fin D.q) : Fin D.q :=
  let qsum := evalQuadMat D.ops D.d D.formMat (ffVecAdd D.ops u v)
  let qu := evalQuadMat D.ops D.d D.formMat u
  let qv := evalQuadMat D.ops D.d D.formMat v
  D.ops.add qsum (D.ops.neg (D.ops.add qu qv))

/-- Line points on `P₁ ∨ P₂` in `Fin D.N_pg` (`P₁, P₂` included). -/
def ellLinePts {M : ℕ} (D : ProjPolarData M) (P₁ P₂ : Fin D.N_pg) : List (Fin D.N_pg) :=
  (List.finRange D.N_pg).filter fun R => R == P₁ || R == P₂ || D.linePG P₁ P₂ R

/-- All elliptic 2-planes in `Fin D.N_pg`, visited once via their smallest two point indices `P₁ < P₂`. -/
def g4EllPlaneLines {M : ℕ} (D : ProjPolarData M) : List (List (Fin D.N_pg)) :=
  (List.finRange D.N_pg).flatMap fun P₁ =>
    if M ≤ P₁.1 then
      ((List.finRange D.N_pg).filter fun P₂ =>
        decide (P₁.1 < P₂.1) &&
        let line := ellLinePts D P₁ P₂
        line.all (fun R => decide (M ≤ R.1)) &&
        line.all (fun R => R == P₁ || R == P₂ || decide (P₂.1 < R.1))).map fun P₂ =>
        ellLinePts D P₁ P₂
    else []

/-- Non-square (`N_-`) points on a line `line`. -/
def ellLineNegPts {M : ℕ} (D : ProjPolarData M) (line : List (Fin D.N_pg)) : List (Fin D.N_pg) :=
  line.filter fun R => !(ffIsSquareB D.ops (evalQuadMat D.ops D.d D.formMat (D.coordPG R)))

/-- Single `SO(E)` rotation step `(x, y)` on `negPts` relative to an orthogonal basis `(v₁, v₂)`. -/
def ellRotStep {M : ℕ} (D : ProjPolarData M) (v₁ v₂ : Fin D.d → Fin D.q)
    (q₁ q₂ x y : Fin D.q) (negPts : List (Fin D.N_pg)) (R : Fin D.N_pg) : Option (Fin D.N_pg) :=
  let v := D.coordPG R
  let two := D.ops.add D.ops.one D.ops.one
  let inv2q1 := D.ops.inv (D.ops.mul two q₁)
  let inv2q2 := D.ops.inv (D.ops.mul two q₂)
  let α := D.ops.mul (ffQuadBilin D v v₁) inv2q1
  let β := D.ops.mul (ffQuadBilin D v v₂) inv2q2
  let q2q1 := D.ops.mul q₂ (D.ops.inv q₁)
  let α' := D.ops.add (D.ops.mul x α) (D.ops.neg (D.ops.mul q2q1 (D.ops.mul y β)))
  let β' := D.ops.add (D.ops.mul y α) (D.ops.mul x β)
  let v' := ffVecAdd D.ops (ffVecSmul D.ops α' v₁) (ffVecSmul D.ops β' v₂)
  negPts.find? fun R' => ffProjEq D.ops (D.coordPG R') v'

/-- Iterate `f` `k` times from `R₀`, returning `some [R₀, f R₀, ..., f^{k-1} R₀]` if every step succeeds. -/
def iterCycleOpt {α : Type*} (f : α → Option α) : ℕ → α → Option (List α)
  | 0, _ => some []
  | k + 1, cur =>
    match f cur with
    | none => none
    | some nxt =>
      match iterCycleOpt f k nxt with
      | none => none
      | some rest => some (cur :: rest)

/-- Orthogonal basis pair `(v₁, v₂)` and quadratic values `(q₁, q₂)` for an elliptic line `line`. -/
def ellPlaneOrthBasis {M : ℕ} (D : ProjPolarData M) (line : List (Fin D.N_pg)) :
    Option ((Fin D.d → Fin D.q) × (Fin D.d → Fin D.q) × Fin D.q × Fin D.q) :=
  match line with
  | [] => none
  | P₁ :: _ =>
    let v₁ := D.coordPG P₁
    match line.find? fun P' => P' != P₁ && (ffQuadBilin D v₁ (D.coordPG P') == D.ops.zero) with
    | none => none
    | some P₂ =>
      let v₂ := D.coordPG P₂
      let q₁ := evalQuadMat D.ops D.d D.formMat v₁
      let q₂ := evalQuadMat D.ops D.d D.formMat v₂
      some (v₁, v₂, q₁, q₂)

/-- Build the cyclic orbit on `negPts` for parameters `(x, y)` on `line`. -/
def ellPlaneCycleWith {M : ℕ} (D : ProjPolarData M) (line : List (Fin D.N_pg))
    (x y : Fin D.q) : Option (List (Fin D.N_pg)) :=
  match ellPlaneOrthBasis D line with
  | none => none
  | some (v₁, v₂, q₁, q₂) =>
    if (x == D.ops.zero) || (y == D.ops.zero) ||
        (D.ops.add (D.ops.mul x x) (D.ops.mul (D.ops.mul q₂ (D.ops.inv q₁)) (D.ops.mul y y)) != D.ops.one) then
      none
    else
      let negPts := ellLineNegPts D line
      if negPts.length < 3 then none
      else
        match negPts with
        | [] => none
        | R₀ :: _ =>
          match iterCycleOpt (ellRotStep D v₁ v₂ q₁ q₂ x y negPts) negPts.length R₀ with
          | none => none
          | some cyc =>
            match cyc.getLast? with
            | none => none
            | some Rlast =>
              if (cyc.length == negPts.length) && cyc.Nodup &&
                  (ellRotStep D v₁ v₂ q₁ q₂ x y negPts Rlast == some R₀) then
                some cyc
              else none

/-- Given a trace parameter `x₀`, find a matching `y` on `line` forming a full cyclic orbit on `N_- ∩ line`. -/
def ellPlaneCycleForX {M : ℕ} (D : ProjPolarData M) (x₀ : Fin D.q) (line : List (Fin D.N_pg)) :
    Option (List (Fin D.N_pg)) :=
  (List.finRange D.q).findSome? fun y => ellPlaneCycleWith D line x₀ y

/-- Computable trace-locked cyclic orientation across all elliptic 2-planes in `D`. -/
def g4EllLines {M : ℕ} (D : ProjPolarData M) : Option (List (List (Fin D.N_pg))) :=
  match g4EllPlaneLines D with
  | [] => none
  | line₀ :: _ =>
    match (List.finRange D.q).findSome? fun x₀ =>
      match ellPlaneCycleForX D x₀ line₀ with
      | none => none
      | some _ => some x₀ with
    | none => none
    | some x₀ => (g4EllPlaneLines D).mapM (ellPlaneCycleForX D x₀)

/-- `N_pg`-indexed elliptic-line cyclic cubic product `∏_{cyc ∈ ellLines} l_E(t(pts[cyc]))` as an `SLP n`. -/
def g4EllProdSLP {n : ℕ} (N_pg : ℕ) (pts : List (SLP n)) (tCoeffs : List ℤ)
    (ellLines : List (List (Fin N_pg))) : SLP n :=
  let tExpr := (OuterShared.hornerPolyExpr tCoeffs).toSLP
  let tPts := (List.finRange N_pg).map fun i => OuterShared.composeSLPs [pts.getD i.1 ⟨[]⟩] tExpr
  OuterShared.composeSLPs tPts (SExpr.prodE (ellLines.map fun cyc => ellCyclicCubicE N_pg cyc)).toSLP

#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.ffQuadBilin
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.ellLinePts
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.g4EllPlaneLines
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.ellLineNegPts
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.ellRotStep
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.iterCycleOpt
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.ellPlaneOrthBasis
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.ellPlaneCycleWith
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.ellPlaneCycleForX
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.g4EllLines
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.g4EllProdSLP

end ComputableDefs

/-! ## 2. Exact `g4EllProdSLP` Evaluation and Dihedral Sign Equivariance -/

noncomputable section Proofs

section SLPEval

theorem g4EllProdSLP_eval {n N_pg : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n))
    (tCoeffs : List ℤ) (ellLines : List (List (Fin N_pg))) (x : Fin n → R) :
    (g4EllProdSLP N_pg pts tCoeffs ellLines).eval x =
      (ellLines.map fun cyc => (ellCyclicCubicE N_pg cyc).eval
        (fun i : Fin N_pg =>
          (OuterShared.hornerPolyExpr tCoeffs).eval (fun _ : Fin 1 => (pts.getD i.1 ⟨[]⟩).eval x))).prod := by
  unfold g4EllProdSLP
  rw [OuterShared.composeSLPs_eval, SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map]
  have hpts :
      (fun i : Fin N_pg =>
        (((List.finRange N_pg).map fun j =>
          OuterShared.composeSLPs [pts.getD j.1 ⟨[]⟩]
            (OuterShared.hornerPolyExpr tCoeffs).toSLP).getD i.1 ⟨[]⟩).eval x) =
      fun i : Fin N_pg =>
        (OuterShared.hornerPolyExpr tCoeffs).eval (fun _ : Fin 1 => (pts.getD i.1 ⟨[]⟩).eval x) := by
    funext i
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange,
      OuterShared.composeSLPs_eval, SExpr.eval_toSLP]
    congr 1; funext j; simp [Fin.eq_zero j]
  rw [hpts]; rfl

theorem g4EllProdSLP_perm_sign {n N_pg : ℕ} {R : Type*} [CommRing R]
    (pts : List (SLP n)) (tCoeffs : List ℤ) (ellLines : List (List (Fin N_pg)))
    (x : Fin n → R) (π : Perm (Fin n)) (πp : Perm (Fin N_pg))
    (τ : Perm (Fin ellLines.length)) (rev : Fin ellLines.length → Bool)
    (hpts : ∀ i : Fin N_pg,
      (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x)
    (hlines : ∀ k : Fin ellLines.length, ∃ hlen : (ellLines[k]).length = (ellLines[τ k]).length,
      (rev k = false → ∃ s : ℕ, ∀ i : Fin (ellLines[k]).length,
        πp (ellLines[k])[i] = (ellLines[τ k])[(i.1 + s) % (ellLines[τ k]).length]'(Nat.mod_lt _ (hlen ▸ i.pos))) ∧
      (rev k = true → ∃ s : ℕ, ∀ i : Fin (ellLines[k]).length,
        πp (ellLines[k])[i] = (ellLines[τ k])[(ellLines[τ k]).length - 1 - (i.1 + s) % (ellLines[τ k]).length]'(by
          have := Nat.mod_lt (i.1 + s) (hlen ▸ i.pos); omega))) :
    (g4EllProdSLP N_pg pts tCoeffs ellLines).eval (fun k => x (π k)) =
      (-1 : R) ^ ((Finset.univ.filter (fun k => rev k = true)).card) *
        (g4EllProdSLP N_pg pts tCoeffs ellLines).eval x := by
  classical
  let y : Fin N_pg → R := fun i =>
    (OuterShared.hornerPolyExpr tCoeffs).eval (fun _ : Fin 1 => (pts.getD i.1 ⟨[]⟩).eval x)
  have hy : (fun i : Fin N_pg =>
      (OuterShared.hornerPolyExpr tCoeffs).eval (fun _ : Fin 1 => (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)))) =
      fun i => y (πp i) := by funext i; simp only [y, hpts]
  have hofn (z : Fin N_pg → R) :
      (ellLines.map fun cyc => (ellCyclicCubicE N_pg cyc).eval z).prod =
        ∏ k : Fin ellLines.length, (ellCyclicCubicE N_pg ellLines[k]).eval z := by
    rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
  rw [g4EllProdSLP_eval, g4EllProdSLP_eval, hy, hofn (fun i => y (πp i)), hofn y]
  have hprod_eq : (∏ k : Fin ellLines.length, (ellCyclicCubicE N_pg ellLines[k]).eval (fun i => y (πp i))) =
      ∏ k : Fin ellLines.length, (if rev k then (-1 : R) else 1) * (ellCyclicCubicE N_pg ellLines[τ k]).eval y := by
    refine Finset.prod_congr rfl fun k _ => ?_
    have hmap_eval : (ellCyclicCubicE N_pg ellLines[k]).eval (fun i => y (πp i)) =
        (ellCyclicCubicE N_pg (ellLines[k].map πp)).eval y := by
      rw [ellCyclicCubicE_eval, ellCyclicCubicE_eval]
      refine Fintype.sum_equiv (Fin.castOrderIso (List.length_map πp)).symm.toEquiv _ _ fun j => ?_
      simp [List.length_map]
    rw [hmap_eval]
    obtain ⟨hlen, hf, ht⟩ := hlines k
    cases hrv : rev k
    · obtain ⟨s, hs⟩ := hf hrv
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact ellCyclicCubicE_cyclic_shift _ _ (by simpa using hlen) s
        (fun i => by simpa using hs ⟨i.1, by simpa using i.2⟩) y
    · obtain ⟨s, hs⟩ := ht hrv
      simp only [↓reduceIte, neg_mul, one_mul]
      exact ellCyclicCubicE_reverse _ _ (by simpa using hlen) s
        (fun i => by simpa using hs ⟨i.1, by simpa using i.2⟩) y
  rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one,
    Fintype.prod_equiv τ _ (fun k => (ellCyclicCubicE N_pg ellLines[k]).eval y) fun _ => rfl]

end SLPEval

/-! ## 3. Quadratic Extension Norm-1 Torus `C(r)` & Chebyshev Period -/

section QuadTorus

/-- Local quadratic extension `K[√(-r)]` when `-r` is a non-square in `K`. -/
private structure QuadExt (K : Type*) (r : K) where
  re : K
  im : K
  deriving DecidableEq

private def QuadExt.norm {K : Type*} [Ring K] {r : K} (z : QuadExt K r) : K :=
  z.re * z.re + r * (z.im * z.im)

private lemma QuadExt.norm_ne_zero {K : Type*} [Field K] {r : K}
    (hr : ¬ IsSquare (-r)) {z : QuadExt K r} (hz : z ≠ ⟨0, 0⟩) : z.norm ≠ 0 := by
  intro h0
  by_cases him : z.im = 0
  · have hre : z.re * z.re = 0 := by simpa [QuadExt.norm, him] using h0
    have hre0 : z.re = 0 := mul_self_eq_zero.1 hre
    exact hz (by cases z; simp_all)
  · apply hr
    refine ⟨z.re / z.im, ?_⟩
    have : z.re * z.re = -r * (z.im * z.im) := by
      have := h0; dsimp [QuadExt.norm] at this; linear_combination this
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero him him)]
    linear_combination -this

private def qeAdd {K : Type*} [Add K] {r : K} (a b : QuadExt K r) : QuadExt K r := ⟨a.re + b.re, a.im + b.im⟩
private def qeNeg {K : Type*} [Neg K] {r : K} (a : QuadExt K r) : QuadExt K r := ⟨-a.re, -a.im⟩
private def qeMul {K : Type*} [Ring K] (r : K) (a b : QuadExt K r) : QuadExt K r :=
  ⟨a.re * b.re - r * (a.im * b.im), a.re * b.im + a.im * b.re⟩

private def quadExtField {K : Type*} [Field K] (r : K) (hr : ¬ IsSquare (-r)) :
    Field (QuadExt K r) :=
  let _instAdd : Add (QuadExt K r) := ⟨qeAdd⟩
  let _instZero : Zero (QuadExt K r) := ⟨⟨0, 0⟩⟩
  let _instNeg : Neg (QuadExt K r) := ⟨qeNeg⟩
  let instCR : CommRing (QuadExt K r) :=
    { add := qeAdd,
      add_assoc := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by
        change qeAdd (qeAdd ⟨a₁, a₂⟩ ⟨b₁, b₂⟩) ⟨c₁, c₂⟩ = qeAdd ⟨a₁, a₂⟩ (qeAdd ⟨b₁, b₂⟩ ⟨c₁, c₂⟩)
        dsimp only [qeAdd]; congr 1 <;> ring,
      zero := ⟨0, 0⟩,
      zero_add := fun ⟨a₁, a₂⟩ => by
        change qeAdd ⟨0, 0⟩ ⟨a₁, a₂⟩ = ⟨a₁, a₂⟩; dsimp only [qeAdd]; congr 1 <;> ring,
      add_zero := fun ⟨a₁, a₂⟩ => by
        change qeAdd ⟨a₁, a₂⟩ ⟨0, 0⟩ = ⟨a₁, a₂⟩; dsimp only [qeAdd]; congr 1 <;> ring,
      nsmul := nsmulRec, neg := qeNeg, zsmul := zsmulRec,
      neg_add_cancel := fun ⟨a₁, a₂⟩ => by
        change qeAdd (qeNeg ⟨a₁, a₂⟩) ⟨a₁, a₂⟩ = ⟨0, 0⟩
        dsimp only [qeAdd, qeNeg]; congr 1 <;> ring,
      add_comm := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ => by
        change qeAdd ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ = qeAdd ⟨b₁, b₂⟩ ⟨a₁, a₂⟩
        dsimp only [qeAdd]; congr 1 <;> ring,
      mul := qeMul r,
      mul_assoc := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by
        change qeMul r (qeMul r ⟨a₁, a₂⟩ ⟨b₁, b₂⟩) ⟨c₁, c₂⟩ = qeMul r ⟨a₁, a₂⟩ (qeMul r ⟨b₁, b₂⟩ ⟨c₁, c₂⟩)
        dsimp only [qeMul]; congr 1 <;> ring,
      one := ⟨1, 0⟩,
      one_mul := fun ⟨a₁, a₂⟩ => by
        change qeMul r ⟨1, 0⟩ ⟨a₁, a₂⟩ = ⟨a₁, a₂⟩; dsimp only [qeMul]; congr 1 <;> ring,
      mul_one := fun ⟨a₁, a₂⟩ => by
        change qeMul r ⟨a₁, a₂⟩ ⟨1, 0⟩ = ⟨a₁, a₂⟩; dsimp only [qeMul]; congr 1 <;> ring,
      left_distrib := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by
        change qeMul r ⟨a₁, a₂⟩ (qeAdd ⟨b₁, b₂⟩ ⟨c₁, c₂⟩) = qeAdd (qeMul r ⟨a₁, a₂⟩ ⟨b₁, b₂⟩) (qeMul r ⟨a₁, a₂⟩ ⟨c₁, c₂⟩)
        dsimp only [qeMul, qeAdd]; congr 1 <;> ring,
      right_distrib := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by
        change qeMul r (qeAdd ⟨a₁, a₂⟩ ⟨b₁, b₂⟩) ⟨c₁, c₂⟩ = qeAdd (qeMul r ⟨a₁, a₂⟩ ⟨c₁, c₂⟩) (qeMul r ⟨b₁, b₂⟩ ⟨c₁, c₂⟩)
        dsimp only [qeMul, qeAdd]; congr 1 <;> ring,
      zero_mul := fun ⟨a₁, a₂⟩ => by
        change qeMul r ⟨0, 0⟩ ⟨a₁, a₂⟩ = ⟨0, 0⟩; dsimp only [qeMul]; congr 1 <;> ring,
      mul_zero := fun ⟨a₁, a₂⟩ => by
        change qeMul r ⟨a₁, a₂⟩ ⟨0, 0⟩ = ⟨0, 0⟩; dsimp only [qeMul]; congr 1 <;> ring,
      mul_comm := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ => by
        change qeMul r ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ = qeMul r ⟨b₁, b₂⟩ ⟨a₁, a₂⟩
        dsimp only [qeMul]; congr 1 <;> ring }
  { toCommRing := instCR
    inv := fun a => ⟨a.re / a.norm, -a.im / a.norm⟩
    exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg QuadExt.re h)⟩
    mul_inv_cancel := fun a ha => by
      have hn : a.norm ≠ 0 := QuadExt.norm_ne_zero hr ha
      change qeMul r a ⟨a.re / a.norm, -a.im / a.norm⟩ = ⟨1, 0⟩
      dsimp only [qeMul]
      congr 1
      · calc a.re * (a.re / a.norm) - r * (a.im * (-a.im / a.norm))
            = (a.re * a.re + r * (a.im * a.im)) / a.norm := by ring
          _ = a.norm / a.norm := rfl
          _ = 1 := div_self hn
      · field_simp [hn]; ring
    inv_zero := by
      change QuadExt.mk ((0 : K) / QuadExt.norm ⟨(0 : K), 0⟩) (-(0 : K) / QuadExt.norm ⟨(0 : K), 0⟩) = ⟨0, 0⟩
      simp [QuadExt.norm]
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

private lemma QuadExt.norm_mul {K : Type*} [Field K] {r : K} (hr : ¬ IsSquare (-r))
    (a b : QuadExt K r) :
    letI := quadExtField r hr
    (a * b).norm = a.norm * b.norm := by
  dsimp [QuadExt.norm]
  change (a.re * b.re - r * (a.im * b.im)) * (a.re * b.re - r * (a.im * b.im)) +
    r * ((a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re)) =
    (a.re * a.re + r * (a.im * a.im)) * (b.re * b.re + r * (b.im * b.im))
  ring

private lemma quadExt_card {K : Type*} [Field K] [Fintype K] (r : K) :
    letI : Fintype (QuadExt K r) := Fintype.ofEquiv (K × K)
      ⟨fun p => ⟨p.1, p.2⟩, fun z => (z.re, z.im), fun _ => rfl, fun _ => rfl⟩
    Fintype.card (QuadExt K r) = Fintype.card K * Fintype.card K := by
  letI : Fintype (QuadExt K r) := Fintype.ofEquiv (K × K)
    ⟨fun p => ⟨p.1, p.2⟩, fun z => (z.re, z.im), fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr ⟨fun z => (z.re, z.im), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩,
    Fintype.card_prod]

open Classical in
private lemma norm_one_card {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0)
    (r : K) (hr : ¬ IsSquare (-r)) :
    Nat.card { z : QuadExt K r // z.norm = 1 } = Fintype.card K + 1 := by
  have hr0 : r ≠ 0 := fun h0 => hr ⟨0, by simp [h0]⟩
  have hden : ∀ t : K, r * (t * t) + 1 ≠ 0 := fun t ht => by
    have ht0 : t ≠ 0 := fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa [h0] using ht)
    apply hr; refine ⟨1 / t, ?_⟩
    have h1 : r * (t * t) = -1 := by linear_combination ht
    rw [div_mul_div_comm, one_mul, eq_div_iff (mul_ne_zero ht0 ht0)]
    linear_combination -h1
  let f : Option K → { z : QuadExt K r // z.norm = 1 } := fun o =>
    match o with
    | none => ⟨⟨1, 0⟩, by simp [QuadExt.norm]⟩
    | some t => ⟨⟨(r * (t * t) - 1) / (r * (t * t) + 1), -2 * t / (r * (t * t) + 1)⟩, by
        have hinv : (r * (t * t) + 1) * (r * (t * t) + 1)⁻¹ = 1 := mul_inv_cancel₀ (hden t)
        dsimp [QuadExt.norm]
        linear_combination ((r * (t * t) + 1) * (r * (t * t) + 1)⁻¹ + 1) * hinv⟩
  let g : { z : QuadExt K r // z.norm = 1 } → Option K := fun ⟨z, _⟩ =>
    if z.re = 1 then none else some (z.im / (z.re - 1))
  have hfg : Function.LeftInverse g f := fun o => by
    rcases o with _ | t
    · simp [f, g]
    · dsimp [f, g]
      have hd := hden t
      have hinv : (r * (t * t) + 1) * (r * (t * t) + 1)⁻¹ = 1 := mul_inv_cancel₀ hd
      have hne1 : (r * (t * t) - 1) / (r * (t * t) + 1) ≠ 1 := by
        intro h1
        have heq := (div_eq_one_iff_eq hd).1 h1
        exact h2 (by linear_combination -heq)
      have hX1 : (r * (t * t) - 1) / (r * (t * t) + 1) - 1 ≠ 0 := sub_ne_zero.2 hne1
      simp only [hne1, ↓reduceIte]
      congr 1
      rw [div_eq_iff hX1]
      linear_combination (-t) * hinv
  have hgf : Function.RightInverse g f := fun ⟨z, hz⟩ => by
    dsimp [g, f]
    by_cases h1 : z.re = 1
    · simp only [h1, ↓reduceIte]
      apply Subtype.ext
      have him2 : r * (z.im * z.im) = 0 := by
        have := hz; dsimp [QuadExt.norm] at this; rw [h1] at this; linear_combination this
      have him0 : z.im = 0 := mul_self_eq_zero.1 ((mul_eq_zero.1 him2).resolve_left hr0)
      cases z; simp_all
    · simp only [h1, ↓reduceIte]
      apply Subtype.ext
      have hm1 : z.re - 1 ≠ 0 := sub_ne_zero.2 h1
      have hnorm : r * (z.im * z.im) = -(z.re - 1) * (z.re + 1) := by
        have := hz; dsimp [QuadExt.norm] at this; linear_combination this
      have hsu : (z.re - 1) * (z.re - 1)⁻¹ = 1 := mul_inv_cancel₀ hm1
      have hre_eq : (r * (z.im / (z.re - 1) * (z.im / (z.re - 1))) - 1) /
          (r * (z.im / (z.re - 1) * (z.im / (z.re - 1))) + 1) = z.re := by
        rw [div_eq_iff (hden (z.im / (z.re - 1)))]
        linear_combination (-(z.re - 1) * (z.re - 1)⁻¹ ^ 2) * hnorm +
          ((z.re + 1) * ((z.re - 1) * (z.re - 1)⁻¹ + 1)) * hsu
      have him_eq : -2 * (z.im / (z.re - 1)) /
          (r * (z.im / (z.re - 1) * (z.im / (z.re - 1))) + 1) = z.im := by
        rw [div_eq_iff (hden (z.im / (z.re - 1)))]
        linear_combination (-z.im * (z.re - 1)⁻¹ ^ 2) * hnorm +
          (z.im * (1 + (z.re - 1)⁻¹ * (z.re + 1))) * hsu
      cases z
      exact congrArg₂ QuadExt.mk hre_eq him_eq
  have hcard_eq : Nat.card (Option K) = Nat.card { z : QuadExt K r // z.norm = 1 } :=
    Nat.card_congr ⟨f, g, hfg, hgf⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_option] at hcard_eq
  exact hcard_eq.symm

private def chebPair {K : Type*} [Ring K] (x : K) : ℕ → K × K
  | 0 => (1, 0)
  | k + 1 => let p := chebPair x k; (x * p.1 - (1 - x * x) * p.2, x * p.2 + p.1)

private lemma quadExt_pow_eq_cheb {K : Type*} [Field K] {r : K} (hr : ¬ IsSquare (-r))
    (x y : K) (hxy : x * x + r * (y * y) = 1) :
    letI := quadExtField r hr
    ∀ k : ℕ, ((⟨x, y⟩ : QuadExt K r) ^ k).re = (chebPair x k).1 ∧
      ((⟨x, y⟩ : QuadExt K r) ^ k).im = y * (chebPair x k).2 := by
  letI := quadExtField r hr
  intro k
  induction k with
  | zero =>
    change (1 : QuadExt K r).re = 1 ∧ (1 : QuadExt K r).im = y * 0
    have h1 : (1 : QuadExt K r) = ⟨1, 0⟩ := rfl
    rw [h1]; exact ⟨rfl, (mul_zero y).symm⟩
  | succ k ih =>
    rw [pow_succ]
    change (qeMul r (⟨x, y⟩ ^ k) ⟨x, y⟩).re = (chebPair x (k + 1)).1 ∧
      (qeMul r (⟨x, y⟩ ^ k) ⟨x, y⟩).im = y * (chebPair x (k + 1)).2
    dsimp only [qeMul]
    rw [ih.1, ih.2]
    dsimp [chebPair]
    have hry : r * (y * y) = 1 - x * x := by linear_combination hxy
    constructor
    · linear_combination -(chebPair x k).2 * hry
    · ring

private lemma exists_ell_torus_gen {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0)
    (hq_odd : Fintype.card K % 2 = 1) (hq5 : 5 ≤ Fintype.card K)
    (r : K) (hr : ¬ IsSquare (-r)) :
    ∃ x₀ y₀ : K, x₀ * x₀ + r * (y₀ * y₀) = 1 ∧ x₀ ≠ 0 ∧ y₀ ≠ 0 ∧
      (∀ k : ℕ, 0 < k → k < (Fintype.card K + 1) / 2 → (chebPair x₀ k).2 ≠ 0) ∧
      (chebPair x₀ ((Fintype.card K + 1) / 2)).2 = 0 := by
  letI : Field (QuadExt K r) := quadExtField r hr
  letI : Fintype (QuadExt K r) := Fintype.ofEquiv (K × K)
    ⟨fun p => ⟨p.1, p.2⟩, fun z => (z.re, z.im), fun _ => rfl, fun _ => rfl⟩
  letI : Fintype (QuadExt K r)ˣ := Fintype.ofFinite _
  let normHom : (QuadExt K r)ˣ →* Kˣ :=
    { toFun := fun z => Units.mk0 z.1.norm (QuadExt.norm_ne_zero hr z.ne_zero)
      map_one' := Units.ext (by
        change (1 : QuadExt K r).norm = (1 : K)
        have : (1 : QuadExt K r) = ⟨1, 0⟩ := rfl
        rw [this]; simp [QuadExt.norm])
      map_mul' := fun a b => Units.ext (QuadExt.norm_mul hr a.1 b.1) }
  let kerNorm := normHom.ker
  letI : Fintype kerNorm := Fintype.ofFinite _
  have hker_card : Fintype.card kerNorm = Fintype.card K + 1 := by
    letI : DecidablePred (fun z : QuadExt K r => z.norm = 1) := Classical.decPred _
    have heq : Fintype.card kerNorm = Fintype.card { z : QuadExt K r // z.norm = 1 } := by
      refine Fintype.card_congr
        ⟨fun ⟨z, hz⟩ => ⟨z.1, Units.ext_iff.1 hz⟩,
         fun ⟨z, hz⟩ => ⟨Units.mk0 z (fun h0 => by
           have hre : z.re = 0 := congrArg QuadExt.re h0
           have him : z.im = 0 := congrArg QuadExt.im h0
           have hz0 : z.norm = 0 := by simp [QuadExt.norm, hre, him]
           exact zero_ne_one (hz0.symm.trans hz)), Units.ext hz⟩,
         fun ⟨z, hz⟩ => Subtype.ext (Units.ext rfl),
         fun ⟨z, hz⟩ => Subtype.ext rfl⟩
    rw [heq, Fintype.card_eq_nat_card]
    exact norm_one_card h2 r hr
  haveI : IsCyclic (QuadExt K r)ˣ := inferInstance
  haveI : IsCyclic kerNorm := Subgroup.isCyclic kerNorm
  obtain ⟨z₀, hz₀⟩ := IsCyclic.exists_generator (α := kerNorm)
  have hord : orderOf z₀ = Fintype.card K + 1 := by
    have hcard_zp : Fintype.card (Subgroup.zpowers z₀) = Fintype.card kerNorm :=
      Fintype.card_congr ⟨fun x => x.1, fun x => ⟨x, hz₀ x⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← Fintype.card_zpowers, hcard_zp, hker_card]
  let x₀ : K := z₀.1.1.re
  let y₀ : K := z₀.1.1.im
  have hxy : x₀ * x₀ + r * (y₀ * y₀) = 1 := Units.ext_iff.1 z₀.2
  have h2pow : ∀ k : ℕ, z₀ ^ k = 1 ↔ (Fintype.card K + 1) ∣ k := fun k => by
    rw [← orderOf_dvd_iff_pow_eq_one, hord]
  have hy₀ : y₀ ≠ 0 := by
    intro h0
    have hsq1 : x₀ * x₀ = 1 := by simpa [h0] using hxy
    have hz_pm : z₀.1.1 = ⟨1, 0⟩ ∨ z₀.1.1 = ⟨-1, 0⟩ := by
      rcases mul_self_eq_one_iff.1 (by simpa [sq] using hsq1) with h1 | h1
      · left; exact by cases hz : z₀.1.1; simp_all [x₀, y₀]
      · right; exact by cases hz : z₀.1.1; simp_all [x₀, y₀]
    have hz2 : z₀ ^ 2 = 1 := by
      apply Subtype.ext; apply Units.ext
      have hsq : (z₀ ^ 2).1.1 = z₀.1.1 * z₀.1.1 := by rw [sq]; rfl
      rw [hsq]
      rcases hz_pm with h1 | h1
      · rw [h1]; change qeMul r ⟨1, 0⟩ ⟨1, 0⟩ = ⟨1, 0⟩; dsimp [qeMul]; congr 1 <;> ring
      · rw [h1]; change qeMul r ⟨-1, 0⟩ ⟨-1, 0⟩ = ⟨1, 0⟩; dsimp [qeMul]; congr 1 <;> ring
    have hdvd := (h2pow 2).1 hz2
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    have hry : r * (y₀ * y₀) = 1 := by simpa [h0] using hxy
    have hz2 : z₀.1.1 ^ 2 = ⟨-1, 0⟩ := by
      rw [sq]
      have : z₀.1.1 = ⟨0, y₀⟩ := by cases hz : z₀.1.1; simp_all [x₀, y₀]
      rw [this]
      change qeMul r ⟨0, y₀⟩ ⟨0, y₀⟩ = ⟨-1, 0⟩
      dsimp only [qeMul]
      congr 1 <;> [linear_combination -hry; ring]
    have hz4 : z₀ ^ 4 = 1 := by
      apply Subtype.ext; apply Units.ext
      have h4 : (z₀ ^ 4).1.1 = (z₀.1.1 ^ 2) * (z₀.1.1 ^ 2) := by
        have h22 : (4 : ℕ) = 2 * 2 := by norm_num
        rw [h22, pow_mul, sq]; rfl
      rw [h4, hz2]
      change qeMul r ⟨-1, 0⟩ ⟨-1, 0⟩ = ⟨1, 0⟩
      dsimp only [qeMul]; congr 1 <;> ring
    have hdvd := (h2pow 4).1 hz4
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hcheb := quadExt_pow_eq_cheb hr x₀ y₀ hxy
  have hcoe_pow : ∀ j : ℕ, (z₀ ^ j).1.1 = (⟨x₀, y₀⟩ : QuadExt K r) ^ j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ, pow_succ, ← ih]
      rfl
  have hmid : (chebPair x₀ ((Fintype.card K + 1) / 2)).2 = 0 := by
    let m := (Fintype.card K + 1) / 2
    have hm2 : 2 * m = Fintype.card K + 1 := by omega
    have hsq1 : (z₀ ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hm2, ← hord, pow_orderOf_eq_one]
    have hm_eq : (z₀ ^ m).1.1 * (z₀ ^ m).1.1 = ⟨1, 0⟩ := by
      have h1 : ((z₀ ^ m) ^ 2).1.1 = (1 : kerNorm).1.1 := congrArg (fun g : kerNorm => g.1.1) hsq1
      have h2' : ((z₀ ^ m) ^ 2).1.1 = (z₀ ^ m).1.1 * (z₀ ^ m).1.1 := by rw [sq]; rfl
      rw [h2'] at h1
      exact h1
    have him_mul : (z₀ ^ m).1.1.re * (z₀ ^ m).1.1.im + (z₀ ^ m).1.1.im * (z₀ ^ m).1.1.re = 0 :=
      congrArg QuadExt.im hm_eq
    have hre_mul : (z₀ ^ m).1.1.re * (z₀ ^ m).1.1.re - r * ((z₀ ^ m).1.1.im * (z₀ ^ m).1.1.im) = 1 :=
      congrArg QuadExt.re hm_eq
    have hnm : (z₀ ^ m).1.1.re * (z₀ ^ m).1.1.re + r * ((z₀ ^ m).1.1.im * (z₀ ^ m).1.1.im) = 1 :=
      Units.ext_iff.1 (z₀ ^ m).2
    have h2reim : 2 * (z₀ ^ m).1.1.re * (z₀ ^ m).1.1.im = 0 := by linear_combination him_mul
    have him0 : (z₀ ^ m).1.1.im = 0 := by
      by_contra him_nz
      have hre0 : (z₀ ^ m).1.1.re = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 h2reim).resolve_right him_nz)).resolve_left h2
      have h1 : 2 * (r * ((z₀ ^ m).1.1.im * (z₀ ^ m).1.1.im)) = 0 := by
        rw [hre0] at hnm hre_mul; linear_combination hnm - hre_mul
      have hr0 : r ≠ 0 := fun hr0 => hr ⟨0, by simp [hr0]⟩
      have : r * ((z₀ ^ m).1.1.im * (z₀ ^ m).1.1.im) = 0 := (mul_eq_zero.1 h1).resolve_left h2
      exact him_nz (mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hr0))
    have hzm_im := (hcheb m).2
    rw [← hcoe_pow m, him0] at hzm_im
    exact (mul_eq_zero.1 hzm_im.symm).resolve_left hy₀
  refine ⟨x₀, y₀, hxy, hx₀, hy₀, ?_, hmid⟩
  intro k hkpos hklt hs0
  have hzk_im : (z₀ ^ k).1.1.im = 0 := by
    have := (hcheb k).2
    rw [← hcoe_pow k, hs0, mul_zero] at this
    exact this
  have hnm : (z₀ ^ k).1.1.re * (z₀ ^ k).1.1.re + r * ((z₀ ^ k).1.1.im * (z₀ ^ k).1.1.im) = 1 :=
    Units.ext_iff.1 (z₀ ^ k).2
  have hsq : (z₀ ^ k).1.1.re * (z₀ ^ k).1.1.re = 1 := by
    rwa [hzk_im, mul_zero, mul_zero, add_zero] at hnm
  have hz_pm : (z₀ ^ k).1.1 = ⟨1, 0⟩ ∨ (z₀ ^ k).1.1 = ⟨-1, 0⟩ := by
    have mk_eq : ∀ (a : QuadExt K r) (c : K), a.re = c → a.im = 0 → a = ⟨c, 0⟩ :=
      fun ⟨_, _⟩ c h1 h2 => congrArg₂ QuadExt.mk h1 h2
    rcases mul_self_eq_one_iff.1 (by simpa [sq] using hsq) with h1 | h1
    · left; exact mk_eq _ 1 h1 hzk_im
    · right; exact mk_eq _ (-1) h1 hzk_im
  have h2k : z₀ ^ (2 * k) = 1 := by
    rw [mul_comm, pow_mul]
    apply Subtype.ext; apply Units.ext
    have hval2 : ((z₀ ^ k) ^ 2).1.1 = (z₀ ^ k).1.1 * (z₀ ^ k).1.1 := by rw [sq]; rfl
    rw [hval2]
    rcases hz_pm with h | h
    · rw [h]; change qeMul r ⟨1, 0⟩ ⟨1, 0⟩ = ⟨1, 0⟩; dsimp only [qeMul]; congr 1 <;> ring
    · rw [h]; change qeMul r ⟨-1, 0⟩ ⟨-1, 0⟩ = ⟨1, 0⟩; dsimp only [qeMul]; congr 1 <;> ring
  have hdvd := (h2pow (2 * k)).1 h2k
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma normHom_surjective {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0)
    (r : K) (hr : ¬ IsSquare (-r)) :
    ∀ u : Kˣ, ∃ a b : K, a * a + r * (b * b) = (u : K) := by
  classical
  let _instF : Field (QuadExt K r) := quadExtField r hr
  letI := _instF
  let _instFin : Fintype (QuadExt K r) := Fintype.ofEquiv (K × K)
    ⟨fun p => ⟨p.1, p.2⟩, fun z => (z.re, z.im), fun _ => rfl, fun _ => rfl⟩
  let normHom : (QuadExt K r)ˣ →* Kˣ :=
    { toFun := fun z => Units.mk0 z.1.norm (QuadExt.norm_ne_zero hr z.ne_zero)
      map_one' := Units.ext (by
        have h1 : (1 : QuadExt K r) = ⟨1, 0⟩ := rfl
        change (1 : QuadExt K r).norm = (1 : K)
        rw [h1]; simp [QuadExt.norm])
      map_mul' := fun a b => Units.ext (QuadExt.norm_mul hr a.1 b.1) }
  have hker_card : Fintype.card normHom.ker = Fintype.card K + 1 := by
    have heq : Fintype.card normHom.ker = Fintype.card { z : QuadExt K r // z.norm = 1 } :=
      Fintype.card_congr
        ⟨fun ⟨z, hz⟩ => ⟨z.1, Units.ext_iff.1 hz⟩,
         fun ⟨z, hz⟩ => ⟨Units.mk0 z (fun h0 => by
           have hre : z.re = 0 := congrArg QuadExt.re h0
           have him : z.im = 0 := congrArg QuadExt.im h0
           have hz0 : z.norm = 0 := by simp [QuadExt.norm, hre, him]
           exact zero_ne_one (hz0.symm.trans hz)), Units.ext hz⟩,
         fun ⟨z, hz⟩ => Subtype.ext (Units.ext rfl), fun ⟨z, hz⟩ => Subtype.ext rfl⟩
    rw [heq, Fintype.card_eq_nat_card]
    exact norm_one_card h2 r hr
  have hunit_q : Fintype.card (QuadExt K r)ˣ = Fintype.card K * Fintype.card K - 1 := by
    have heq : Fintype.card (QuadExt K r)ˣ = Fintype.card { z : QuadExt K r // z ≠ 0 } :=
      Fintype.card_congr ⟨fun u => ⟨u.1, u.ne_zero⟩, fun z => Units.mk0 z.1 z.2,
        fun u => Units.ext rfl, fun z => Subtype.ext rfl⟩
    rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq, quadExt_card]
  have hrange_card : Fintype.card normHom.range = Fintype.card K - 1 := by
    have hmul : Fintype.card normHom.ker * Fintype.card normHom.range = Fintype.card (QuadExt K r)ˣ := by
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
      have hidx : normHom.ker.index = Nat.card normHom.range :=
        (Subgroup.index_eq_card _).trans (Nat.card_congr (QuotientGroup.quotientKerEquivRange normHom).toEquiv)
      rw [← hidx]
      exact Subgroup.card_mul_index normHom.ker
    rw [hker_card, hunit_q] at hmul
    have hdiff : Fintype.card K * Fintype.card K - 1 = (Fintype.card K + 1) * (Fintype.card K - 1) := by
      have hk1 : 1 ≤ Fintype.card K := Fintype.card_pos
      have hkk1 : 1 ≤ Fintype.card K * Fintype.card K := Nat.mul_pos hk1 hk1
      zify [hk1, hkk1]; ring
    rw [hdiff] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have htop : normHom.range = ⊤ := Subgroup.eq_top_of_card_eq normHom.range (by
    rw [← Fintype.card_eq_nat_card, hrange_card, ← Fintype.card_units, Fintype.card_eq_nat_card])
  intro u
  have hu : u ∈ normHom.range := htop ▸ Subgroup.mem_top u
  obtain ⟨z, hz⟩ := hu
  exact ⟨z.1.re, z.1.im, Units.ext_iff.1 hz⟩

end QuadTorus

/-! ## 4. Algebraic Specifications of `ellLinePts`, `g4EllPlaneLines`, `ellLineNegPts`, and `ellPlaneOrthBasis` -/

section EllPlaneSpecs

private lemma ffIsSquareB_iff {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (x : Fin D.q) :
    letI : Fact D.p.Prime := G.hp
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    ffIsSquareB D.ops x = true ↔ IsSquare (G.eF ⟨x⟩) := by
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  unfold ffIsSquareB
  simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨G.eF ⟨r⟩, ?_⟩
    exact (congrArg (fun z => G.eF ⟨z⟩) hr).symm.trans (map_mul G.eF ⟨r⟩ ⟨r⟩)
  · rintro ⟨r, hr⟩
    refine ⟨(G.eF.symm r).val, ?_⟩
    apply congrArg FFCarrier.val
    apply G.eF.injective
    change G.eF (⟨(G.eF.symm r).val⟩ * ⟨(G.eF.symm r).val⟩) = G.eF ⟨x⟩
    rw [map_mul, G.eF.apply_symm_apply, ← hr]

private lemma ffQuadBilin_eq {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (u v : Fin D.d → Fin D.q) :
    letI : Fact D.p.Prime := G.hp
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    G.eF ⟨ffQuadBilin D u v⟩ =
      QuadraticMap.polarBilin (quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat)
        (fun i => G.eF ⟨u i⟩) (fun i => G.eF ⟨v i⟩) := by
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  unfold ffQuadBilin QuadraticMap.polarBilin
  change G.eF (⟨evalQuadMat D.ops D.d D.formMat (ffVecAdd D.ops u v)⟩ +
      ⟨D.ops.neg (D.ops.add (evalQuadMat D.ops D.d D.formMat u)
        (evalQuadMat D.ops D.d D.formMat v))⟩) = _
  rw [map_add, checkFieldOps_neg_eq G.hOps, map_neg, evalQuadMat_eq G.hOps G.eF, ← sub_eq_add_neg]
  have hsum_eq : ∀ a b : Fin D.q, G.eF ⟨D.ops.add a b⟩ = G.eF ⟨a⟩ + G.eF ⟨b⟩ :=
    fun a b => map_add G.eF ⟨a⟩ ⟨b⟩
  rw [hsum_eq, evalQuadMat_eq G.hOps G.eF, evalQuadMat_eq G.hOps G.eF]
  have hadd : (fun i => G.eF ⟨ffVecAdd D.ops u v i⟩) =
      (fun i => G.eF ⟨u i⟩) + (fun i => G.eF ⟨v i⟩) := by
    ext i; exact ffVecAdd_eq G.hOps G.eF u v i
  rw [hadd]
  change quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat _ - _ =
    quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat ((fun i => G.eF ⟨u i⟩) + (fun i => G.eF ⟨v i⟩)) -
      quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat (fun i => G.eF ⟨u i⟩) -
      quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat (fun i => G.eF ⟨v i⟩)
  ring

private lemma line_sub_card_eq {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {P₁ P₂ : ℙ K V} (hne : P₁ ≠ P₂) :
    Nat.card { P : ℙ K V // P.submodule ≤ P₁.submodule ⊔ P₂.submodule } = Fintype.card K + 1 := by
  classical
  let u₁ := P₁.rep
  let u₂ := P₂.rep
  have hu₁ : u₁ ≠ 0 := P₁.rep_ne_zero
  have hu₂ : u₂ ≠ 0 := P₂.rep_ne_zero
  have hspan1 : P₁.submodule = Submodule.span K {u₁} := by
    rw [← P₁.mk_rep, Projectivization.submodule_mk]
  have hspan2 : P₂.submodule = Submodule.span K {u₂} := by
    rw [← P₂.mk_rep, Projectivization.submodule_mk]
  have hli : ∀ a b : K, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb0 : b = 0
    · subst hb0; rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right hu₁, rfl⟩
    · exfalso; apply hne
      rw [← P₁.mk_rep, ← P₂.mk_rep, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 ((-a)⁻¹ * b) (fun h0 => by
        have ha0 : a = 0 := by
          have : (-a)⁻¹ = 0 := (mul_eq_zero.1 h0).resolve_right hb0
          exact neg_eq_zero.1 (inv_eq_zero.1 this)
        rw [ha0, zero_smul, zero_add] at hab
        exact hb0 ((smul_eq_zero.1 hab).resolve_right hu₂)), ?_⟩
      change ((-a)⁻¹ * b) • u₂ = u₁
      have h1 : b • u₂ = (-a) • u₁ := eq_neg_of_add_eq_zero_right hab |>.trans (neg_smul a u₁).symm
      by_cases ha0 : a = 0
      · rw [ha0, neg_zero, zero_smul] at h1
        exact absurd ((smul_eq_zero.1 h1).resolve_right hu₂) hb0
      · have hmul := congrArg ((-a)⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 ha0), one_smul] at hmul
        exact hmul
  have hmk_nz : ∀ t : K, u₁ + t • u₂ ≠ 0 := fun t ht => by
    have := (hli 1 t (by simpa using ht)).1
    exact one_ne_zero this
  let f : Option K → { P : ℙ K V // P.submodule ≤ P₁.submodule ⊔ P₂.submodule } := fun o =>
    match o with
    | none => ⟨P₂, le_sup_right⟩
    | some t => ⟨Projectivization.mk K (u₁ + t • u₂) (hmk_nz t), by
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, hspan1, hspan2]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
          (Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.subset_span rfl)))⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      rcases a with _ | t₁ <;> rcases b with _ | t₂
      · rfl
      · exfalso
        have hmk : P₂ = Projectivization.mk K (u₁ + t₂ • u₂) (hmk_nz t₂) := congrArg Subtype.val hab
        rw [← P₂.mk_rep, Projectivization.mk_eq_mk_iff] at hmk
        obtain ⟨c, hc⟩ := hmk
        have hzero : (c : K) • u₁ + ((c : K) * t₂ - 1) • u₂ = 0 := by
          change (c : K) • (u₁ + t₂ • u₂) = u₂ at hc
          calc (c : K) • u₁ + ((c : K) * t₂ - 1) • u₂
              = (c : K) • (u₁ + t₂ • u₂) - u₂ := by module
            _ = u₂ - u₂ := by rw [hc]
            _ = 0 := sub_self _
        exact c.ne_zero (hli _ _ hzero).1
      · exfalso
        have hmk : Projectivization.mk K (u₁ + t₁ • u₂) (hmk_nz t₁) = P₂ := congrArg Subtype.val hab
        rw [← P₂.mk_rep, Projectivization.mk_eq_mk_iff] at hmk
        obtain ⟨c, hc⟩ := hmk
        have hzero : (1 : K) • u₁ + (t₁ - (c : K)) • u₂ = 0 := by
          change (c : K) • u₂ = u₁ + t₁ • u₂ at hc
          calc (1 : K) • u₁ + (t₁ - (c : K)) • u₂
              = (u₁ + t₁ • u₂) - (c : K) • u₂ := by module
            _ = 0 := by rw [← hc, sub_self]
        exact one_ne_zero (hli _ _ hzero).1
      · congr 1
        have hmk : Projectivization.mk K (u₁ + t₁ • u₂) (hmk_nz t₁) =
            Projectivization.mk K (u₁ + t₂ • u₂) (hmk_nz t₂) := congrArg Subtype.val hab
        rw [Projectivization.mk_eq_mk_iff] at hmk
        obtain ⟨c, hc⟩ := hmk
        have hzero : ((c : K) - 1) • u₁ + ((c : K) * t₂ - t₁) • u₂ = 0 := by
          change (c : K) • (u₁ + t₂ • u₂) = u₁ + t₁ • u₂ at hc
          calc ((c : K) - 1) • u₁ + ((c : K) * t₂ - t₁) • u₂
              = (c : K) • (u₁ + t₂ • u₂) - (u₁ + t₁ • u₂) := by module
            _ = 0 := sub_eq_zero.2 hc
        obtain ⟨hc1, hct⟩ := hli _ _ hzero
        have hc_eq : (c : K) = 1 := sub_eq_zero.1 hc1
        rw [hc_eq, one_mul] at hct
        exact (sub_eq_zero.1 hct).symm
    · rintro ⟨P, hP⟩
      have hmem : P.rep ∈ Submodule.span K {u₁} ⊔ Submodule.span K {u₂} := by
        rw [← hspan1, ← hspan2]
        have hrepP : P.rep ∈ P.submodule := by
          rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
        exact hP hrepP
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hmem
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
      by_cases ha : a = 0
      · subst ha; rw [zero_smul, zero_add] at hxy
        have hb : b ≠ 0 := fun hb0 => P.rep_ne_zero (by rw [← hxy, hb0, zero_smul])
        refine ⟨none, Subtype.ext ?_⟩
        dsimp [f]; rw [← P₂.mk_rep, ← P.mk_rep, Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 b⁻¹ (inv_ne_zero hb), by
          change b⁻¹ • P.rep = u₂
          have := congrArg (b⁻¹ • ·) hxy
          simpa [smul_smul, inv_mul_cancel₀ hb] using this.symm⟩
      · refine ⟨some (b / a), Subtype.ext ?_⟩
        dsimp [f]; rw [← P.mk_rep, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha), ?_⟩
        change a⁻¹ • P.rep = u₁ + (b / a) • u₂
        rw [← hxy]
        simp only [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, div_eq_inv_mul]
  have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [Nat.card_eq_fintype_card, Fintype.card_option] at hcard
  exact hcard.symm

private lemma ellLinePts_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) {P₁ P₂ : Fin D.N_pg} (hne : P₁ ≠ P₂) :
    letI : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    letI : Fintype K := Fintype.ofFinite K
    (ellLinePts D P₁ P₂).Nodup ∧
    (∀ R : Fin D.N_pg, R ∈ ellLinePts D P₁ P₂ ↔
      (G.ιPG R).submodule ≤ (G.ιPG P₁).submodule ⊔ (G.ιPG P₂).submodule) ∧
    (ellLinePts D P₁ P₂).length = Fintype.card K + 1 := by
  classical
  letI : Fact D.p.Prime := G.hp
  let K := GaloisField D.p D.e
  letI : Fintype K := Fintype.ofFinite K
  have hnd : (ellLinePts D P₁ P₂).Nodup := (List.nodup_finRange D.N_pg).filter _
  have hmem : ∀ R : Fin D.N_pg, R ∈ ellLinePts D P₁ P₂ ↔
      (G.ιPG R).submodule ≤ (G.ιPG P₁).submodule ⊔ (G.ιPG P₂).submodule := fun R => by
    unfold ellLinePts
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true, beq_iff_eq,
      G.hline P₁ P₂ R]
    constructor
    · rintro ((rfl | rfl) | h)
      · exact le_sup_left
      · exact le_sup_right
      · exact h
    · exact fun h => Or.inr h
  have hlen : (ellLinePts D P₁ P₂).length = Fintype.card K + 1 := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hfin : (ellLinePts D P₁ P₂).toFinset.card =
        Nat.card { P : ℙ K (Fin D.d → K) // P.submodule ≤ (G.ιPG P₁).submodule ⊔ (G.ιPG P₂).submodule } := by
      letI : Fintype { P : ℙ K (Fin D.d → K) // P.submodule ≤ (G.ιPG P₁).submodule ⊔ (G.ιPG P₂).submodule } :=
        Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun ⟨R, hR⟩ => ⟨G.ιPG R, (hmem R).1 (List.mem_toFinset.1 hR)⟩,
         fun ⟨P, hP⟩ => ⟨G.ιPG.symm P, List.mem_toFinset.2 ((hmem _).2 (by simpa using hP))⟩,
         fun ⟨R, hR⟩ => Subtype.ext (G.ιPG.symm_apply_apply R),
         fun ⟨P, hP⟩ => Subtype.ext (G.ιPG.apply_symm_apply P)⟩
    rw [hfin]
    exact line_sub_card_eq (mt G.ιPG.injective.eq_iff.1 hne)
  exact ⟨hnd, hmem, hlen⟩

private lemma g4EllPlaneLines_mem_iff {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hk : D.kind = .orth) :
    letI : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    letI : Fintype K := Fintype.ofFinite K
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    (g4EllPlaneLines D).Nodup ∧
    (∀ line ∈ g4EllPlaneLines D,
      line.Nodup ∧ line.length = Fintype.card K + 1 ∧ (∀ R ∈ line, M ≤ R.1) ∧
      ∃ P₁ P₂ : Fin D.N_pg, P₁ ≠ P₂ ∧ line = ellLinePts D P₁ P₂ ∧
        (∀ R : Fin D.N_pg, R ∈ line ↔
          (G.ιPG R).submodule ≤ (G.ιPG P₁).submodule ⊔ (G.ιPG P₂).submodule) ∧
        (∀ v ∈ (G.ιPG P₁).submodule ⊔ (G.ιPG P₂).submodule, v ≠ 0 → Q v ≠ 0)) ∧
    (∀ P₁ P₂ : Fin D.N_pg, P₁ ≠ P₂ →
      (∀ v ∈ (G.ιPG P₁).submodule ⊔ (G.ιPG P₂).submodule, v ≠ 0 → Q v ≠ 0) →
      ∃ line ∈ g4EllPlaneLines D, ∀ R : Fin D.N_pg, R ∈ line ↔
        (G.ιPG R).submodule ≤ (G.ιPG P₁).submodule ⊔ (G.ιPG P₂).submodule) := by
  classical
  letI : Fact D.p.Prime := G.hp
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  letI : Fintype K := Fintype.ofFinite K
  let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
  have hKind := G.hKindSpec
  rw [hk] at hKind
  obtain ⟨_, _, _, hQsing, _, _⟩ := hKind
  have hM_iff : ∀ R : Fin D.N_pg, M ≤ R.1 ↔ Q (G.ιPG R).rep ≠ 0 := fun R => by
    constructor
    · intro hM h0; have := (hQsing R).1 h0; omega
    · intro hnz; by_contra hlt; apply hnz; exact (hQsing R).2 (by omega)
  have hline_min_inj : ∀ {P₁ P₂ P₁' P₂' : Fin D.N_pg},
      P₁.1 < P₂.1 → P₁'.1 < P₂'.1 →
      (ellLinePts D P₁ P₂).all (fun R => R == P₁ || R == P₂ || decide (P₂.1 < R.1)) = true →
      (ellLinePts D P₁' P₂').all (fun R => R == P₁' || R == P₂' || decide (P₂'.1 < R.1)) = true →
      ellLinePts D P₁ P₂ = ellLinePts D P₁' P₂' → P₁ = P₁' ∧ P₂ = P₂' := by
    intro P₁ P₂ P₁' P₂' h12 h12' hall hall' heq
    have hmem1 : P₁ ∈ ellLinePts D P₁ P₂ := (ellLinePts_spec G (Fin.ne_of_lt h12)).2.1 P₁ |>.2 le_sup_left
    have hmem2 : P₂ ∈ ellLinePts D P₁ P₂ := (ellLinePts_spec G (Fin.ne_of_lt h12)).2.1 P₂ |>.2 le_sup_right
    have hmem1' : P₁' ∈ ellLinePts D P₁' P₂' := (ellLinePts_spec G (Fin.ne_of_lt h12')).2.1 P₁' |>.2 le_sup_left
    have hmem2' : P₂' ∈ ellLinePts D P₁' P₂' := (ellLinePts_spec G (Fin.ne_of_lt h12')).2.1 P₂' |>.2 le_sup_right
    rw [heq] at hmem1 hmem2
    rw [← heq] at hmem1' hmem2'
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hall hall'
    have hle1 : P₁'.1 ≤ P₁.1 := by
      rcases hall' P₁ hmem1 with (rfl | rfl) | hlt
      · exact le_rfl
      · omega
      · omega
    have hle1' : P₁.1 ≤ P₁'.1 := by
      rcases hall P₁' hmem1' with (rfl | rfl) | hlt
      · exact le_rfl
      · omega
      · omega
    have hP1 : P₁ = P₁' := Fin.ext (le_antisymm hle1' hle1)
    subst hP1
    have hle2 : P₂'.1 ≤ P₂.1 := by
      rcases hall' P₂ hmem2 with (h | rfl) | hlt
      · exact absurd h (Fin.ne_of_lt h12).symm
      · exact le_rfl
      · exact le_of_lt hlt
    have hle2' : P₂.1 ≤ P₂'.1 := by
      rcases hall P₂' hmem2' with (h | rfl) | hlt
      · exact absurd h (Fin.ne_of_lt h12').symm
      · exact le_rfl
      · exact le_of_lt hlt
    exact ⟨rfl, Fin.ext (le_antisymm hle2' hle2)⟩
  have hnd_all : (g4EllPlaneLines D).Nodup := by
    unfold g4EllPlaneLines
    rw [List.nodup_flatMap]
    refine ⟨fun P₁ _ => ?_, (List.nodup_finRange D.N_pg).imp fun {a b} hab line ha hb => ?_⟩
    · split_ifs
      · refine ((List.nodup_finRange D.N_pg).filter _).map_on fun P₂ h2 P₂' h2' heq => ?_
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          decide_eq_true_eq] at h2 h2'
        exact (hline_min_inj h2.1 h2'.1 h2.2.2 h2'.2.2 heq).2
      · exact List.nodup_nil
    · dsimp only at ha hb
      split_ifs at ha hb
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at ha hb
        obtain ⟨P₂, h2, rfl⟩ := ha
        obtain ⟨P₂', h2', heq⟩ := hb
        exact hab (hline_min_inj h2.1 h2'.1 h2.2.2 h2'.2.2 heq.symm).1
      all_goals simp at ha hb
  refine ⟨hnd_all, ?_, ?_⟩
  · intro line hline
    unfold g4EllPlaneLines at hline
    rw [List.mem_flatMap] at hline
    obtain ⟨P₁, _, hline⟩ := hline
    split_ifs at hline with hM1
    · rw [List.mem_map] at hline
      obtain ⟨P₂, hP2, rfl⟩ := hline
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq] at hP2
      have hne : P₁ ≠ P₂ := Fin.ne_of_lt hP2.1
      obtain ⟨hnd, hmem, hlen⟩ := ellLinePts_spec G hne
      refine ⟨hnd, hlen, hP2.2.1, P₁, P₂, hne, rfl, hmem, ?_⟩
      intro v hv hv0
      let R := G.ιPG.symm (Projectivization.mk K v hv0)
      have hR_mem : R ∈ ellLinePts D P₁ P₂ := (hmem R).2 (by
        rw [Equiv.apply_symm_apply, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact hv)
      have hQ_rep : Q (G.ιPG R).rep ≠ 0 := (hM_iff R).1 (hP2.2.1 R hR_mem)
      have hmk : Projectivization.mk K (G.ιPG R).rep (G.ιPG R).rep_ne_zero =
          Projectivization.mk K v hv0 := by
        rw [(G.ιPG R).mk_rep]; exact Equiv.apply_symm_apply G.ιPG _
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG R).rep_ne_zero hv0).1 hmk
      change (c : K) • v = (G.ιPG R).rep at hc
      intro h0
      apply hQ_rep
      rw [← hc, QuadraticMap.map_smul, smul_eq_mul, h0, mul_zero]
    · simp at hline
  · intro P₁ P₂ hne hell
    let E := (G.ιPG P₁).submodule ⊔ (G.ιPG P₂).submodule
    let S := (List.finRange D.N_pg).filter fun R => decide ((G.ιPG R).submodule ≤ E)
    have hS_mem : ∀ R, R ∈ S ↔ (G.ιPG R).submodule ≤ E := fun R => by
      simp [S, List.mem_filter, List.mem_finRange]
    have hS_nd : S.Nodup := (List.nodup_finRange D.N_pg).filter _
    have hS_sorted : S.Pairwise (· < ·) := by
      apply List.Pairwise.filter
      exact List.pairwise_lt_finRange D.N_pg
    have hS_len2 : 2 ≤ S.length := by
      have h1 : P₁ ∈ S := (hS_mem P₁).2 le_sup_left
      have h2 : P₂ ∈ S := (hS_mem P₂).2 le_sup_right
      rcases S with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp at h1
      · simp only [List.mem_singleton] at h1 h2
        exact absurd (h1.trans h2.symm) hne
      · simp
    let Q₁ := S[0]'(by omega)
    let Q₂ := S[1]'(by omega)
    have hQ12 : Q₁ < Q₂ := List.pairwise_iff_getElem.1 hS_sorted 0 1 (by omega) (by omega) (by omega)
    have hQ1_ne_Q2 : Q₁ ≠ Q₂ := Fin.ne_of_lt hQ12
    have hspan_Q : (G.ιPG Q₁).submodule ⊔ (G.ιPG Q₂).submodule = E := by
      apply le_antisymm
      · exact sup_le ((hS_mem Q₁).1 (List.getElem_mem _)) ((hS_mem Q₂).1 (List.getElem_mem _))
      · have he_sub_Q : ∀ R ∈ ellLinePts D P₁ P₂, (G.ιPG R).submodule ≤ E := fun R hR =>
          (ellLinePts_spec G hne).2.1 R |>.1 hR
        have hlen_ell : (ellLinePts D P₁ P₂).length = Fintype.card K + 1 :=
          (ellLinePts_spec G hne).2.2
        have hlen_Q : (ellLinePts D Q₁ Q₂).length = Fintype.card K + 1 :=
          (ellLinePts_spec G hQ1_ne_Q2).2.2
        have hsub_to_ell : ∀ R ∈ ellLinePts D Q₁ Q₂, R ∈ ellLinePts D P₁ P₂ := fun R hR => by
          rw [(ellLinePts_spec G hne).2.1]
          exact le_trans ((ellLinePts_spec G hQ1_ne_Q2).2.1 R |>.1 hR)
            (sup_le ((hS_mem Q₁).1 (List.getElem_mem _)) ((hS_mem Q₂).1 (List.getElem_mem _)))
        have hfin_eq : (ellLinePts D Q₁ Q₂).toFinset = (ellLinePts D P₁ P₂).toFinset := by
          apply Finset.eq_of_subset_of_card_le
          · intro R hR; exact List.mem_toFinset.2 (hsub_to_ell R (List.mem_toFinset.1 hR))
          · rw [List.toFinset_card_of_nodup (ellLinePts_spec G hQ1_ne_Q2).1,
              List.toFinset_card_of_nodup (ellLinePts_spec G hne).1, hlen_Q, hlen_ell]
        have hP1 : P₁ ∈ ellLinePts D Q₁ Q₂ :=
          List.mem_toFinset.1 (hfin_eq ▸ List.mem_toFinset.2 ((ellLinePts_spec G hne).2.1 P₁ |>.2 le_sup_left))
        have hP2 : P₂ ∈ ellLinePts D Q₁ Q₂ :=
          List.mem_toFinset.1 (hfin_eq ▸ List.mem_toFinset.2 ((ellLinePts_spec G hne).2.1 P₂ |>.2 le_sup_right))
        exact sup_le ((ellLinePts_spec G hQ1_ne_Q2).2.1 P₁ |>.1 hP1)
          ((ellLinePts_spec G hQ1_ne_Q2).2.1 P₂ |>.1 hP2)
    have hline_eq : ellLinePts D Q₁ Q₂ = S := by
      unfold ellLinePts S
      congr 1; funext R
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, G.hline Q₁ Q₂ R]
      constructor
      · rintro ((h | h) | h)
        · rw [h]; exact (hS_mem Q₁).1 (List.getElem_mem _)
        · rw [h]; exact (hS_mem Q₂).1 (List.getElem_mem _)
        · rw [← hspan_Q]; exact h
      · intro h
        rw [← hspan_Q] at h
        exact Or.inr h
    have hM_all : ∀ R ∈ ellLinePts D Q₁ Q₂, M ≤ R.1 := fun R hR => by
      rw [hline_eq, hS_mem] at hR
      rw [hM_iff]
      have hrep : (G.ιPG R).rep ∈ (G.ιPG R).submodule := by
        rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
      exact hell _ (hR hrep) (G.ιPG R).rep_ne_zero
    have hM_Q1 : M ≤ Q₁.1 := hM_all Q₁ ((ellLinePts_spec G hQ1_ne_Q2).2.1 Q₁ |>.2 le_sup_left)
    have hall_min : (ellLinePts D Q₁ Q₂).all (fun R => R == Q₁ || R == Q₂ || decide (Q₂.1 < R.1)) = true := by
      rw [hline_eq, List.all_eq_true]
      intro R hR
      rw [List.mem_iff_getElem] at hR
      obtain ⟨j, hj, rfl⟩ := hR
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      rcases (by omega : j = 0 ∨ j = 1 ∨ 1 < j) with rfl | rfl | hj1
      · left; left; rfl
      · left; right; rfl
      · right; exact List.pairwise_iff_getElem.1 hS_sorted 1 j (by omega) hj hj1
    refine ⟨ellLinePts D Q₁ Q₂, ?_, fun R => by rw [hline_eq, hS_mem]⟩
    unfold g4EllPlaneLines
    rw [List.mem_flatMap]
    refine ⟨Q₁, List.mem_finRange _, ?_⟩
    rw [if_pos hM_Q1, List.mem_map]
    refine ⟨Q₂, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨hQ12, hM_all, List.all_eq_true.1 hall_min⟩

end EllPlaneSpecs

end Proofs

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

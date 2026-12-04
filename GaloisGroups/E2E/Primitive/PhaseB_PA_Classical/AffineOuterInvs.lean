import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.POmegaOddInv

set_option autoImplicit false

/-!
# Tier-0 Affine `PA` Outer Invariants (`PhaseB_PA_Classical.AffineOuterInvs`)

Outer-quotient invariants for an affine `PA` component `H ≤ AΓL_{a₀}(p ^ e)`, built from a single
multilinear-form compiler over the coordinate points:

* `formSLP pts terms` compiles `∑_{t ∈ terms} c_t · ∏_{v ∈ t} y_v` over any commutative ring, with an
  exact evaluation lemma and a homogeneity (common-scaling) law;
* `paAffDetInvP` — the determinant of the diagonal linear-part block
  `det diag(y_{i₁}, …, y_{i_k})` (the `ΓL`/`ΣL` scaling character on the diagonal torus);
* `paAffSpSimilInvP` — a pair of quadratic forms `(Q₁, Q₂)` for the symplectic similitude quotient,
  with the cross-ratio identity `Q₁(x) Q₂(y) = Q₁(y) Q₂(x)` on a similitude orbit;
* `paAffOrthOddUnitInvP` — the odd-dimensional orthogonal bundle: Vandermonde sign invariant on the
  singular points (reusing `vdmSubsetSLP`), the odd-length unit/Eichler product, the elliptic
  two-space spinor product (reusing `ellProdSLP`) and the level sum;
* `paAffAltInvP` — the alternating form `B(x, y) - B(y, x)` on two point families, antisymmetric
  under swapping them;
* `paAffOuterInvBundleP` — the bundle of all four.

Every program is computable, its local construction is charged by `stepsLinP`, and soundness,
completeness and uniform `PolyB` cost bounds are proved below.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open scoped LinearAlgebra.Projectivization

/-! ## Section 1: Multilinear forms and computable invariants -/

section ComputableDefs

/-- Monomial `c · ∏_{v ∈ vs} X_v`. -/
def monoE {n : ℕ} (c : ℤ) (vs : List (Fin n)) : SExpr n :=
  SExpr.mul (.const c) (SExpr.prodE (vs.map SExpr.var))

/-- Multilinear form `∑_{t ∈ terms} c_t · ∏_{v ∈ t} X_v`. -/
def formE {n : ℕ} (terms : List (ℤ × List (Fin n))) : SExpr n :=
  SExpr.sumE (terms.map fun t => monoE t.1 t.2)

/-- The multilinear form compiled to an `SLP` and composed with the point family `pts`. -/
def formSLP {n : ℕ} (pts : List (SLP n)) (terms : List (ℤ × List (Fin n))) : SLP n :=
  OuterShared.composeSLPs pts (formE terms).toSLP

/-- Two quadratic forms for the symplectic similitude quotient. -/
structure AffSimilBundle (n : ℕ) where
  /-- First quadratic form. -/
  form1 : SLP n
  /-- Second quadratic form. -/
  form2 : SLP n

/-- Odd-dimensional orthogonal bundle: Vandermonde sign, odd unit product, spinor product and the
level sum. -/
structure AffOrthUnitBundle (n : ℕ) where
  /-- Vandermonde sign invariant on the singular points. -/
  sgnVdm : SLP n
  /-- Odd-length unit/Eichler product. -/
  unitProd : SLP n
  /-- Elliptic two-space spinor product. -/
  spinorProd : SLP n
  /-- Level sum `∑ y_v`. -/
  levelSum : SLP n

/-- Bundle of all affine outer invariants. -/
structure AffOuterInvBundle (n : ℕ) where
  /-- Determinant of the diagonal linear-part block. -/
  det : Option (SLP n)
  /-- Symplectic similitude pair. -/
  simil : Option (AffSimilBundle n)
  /-- Odd orthogonal unit bundle. -/
  orthUnit : Option (AffOrthUnitBundle n)
  /-- Alternating form on two point families. -/
  alt : Option (SLP (n + n))

/-- **Determinant of the diagonal linear-part block (`paAffDetInvP`)**.  Deduplicates `idxs` and
compiles `∏_{i ∈ idxs} y_{i}`; returns `none` when the index set is empty. -/
def paAffDetInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n)) (idxs : List ℕ) :
    GProg (Option (SLP n)) := do
  let I := dedupFinIndices n idxs
  stepsLinP (idxs.length * (idxs.length + 1) + I.length + (pts.map SLP.size).sum + 2)
  if I.isEmpty then pure none else pure (some (formSLP pts [(1, I)]))

/-- **Symplectic similitude pair (`paAffSpSimilInvP`)**.  Compiles two quadratic multilinear forms
`Q₁, Q₂` from their term lists; returns `none` unless both are non-empty. -/
def paAffSpSimilInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (terms₁ terms₂ : List (ℤ × List (Fin n))) : GProg (Option (AffSimilBundle n)) := do
  stepsLinP ((terms₁.length + terms₂.length) * (n + 1) + (pts.map SLP.size).sum + 2)
  if terms₁.isEmpty || terms₂.isEmpty then pure none
  else pure (some ⟨formSLP pts terms₁, formSLP pts terms₂⟩)

/-- **Odd-dimensional orthogonal unit bundle (`paAffOrthOddUnitInvP`)**.  Vandermonde sign on the
singular points `sPts`, odd unit product on `unitPts`, elliptic spinor product on `spinorLines` and
the level sum on `unitPts`. -/
def paAffOrthOddUnitInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (sPts unitPts : List ℕ) (spinorLines : List (List ℕ)) (tCoeffs : List ℤ) :
    GProg (Option (AffOrthUnitBundle n)) := do
  let sI := dedupFinIndices n sPts
  let uI := dedupFinIndices n unitPts
  let spL := spinorLines.map (dedupFinIndices n)
  stepsLinP (sPts.length * (sPts.length + 1) + unitPts.length * (unitPts.length + 1) +
    sI.length * sI.length + uI.length * uI.length +
    (spL.map List.length).sum * (tCoeffs.length + 1) + (pts.map SLP.size).sum + 2)
  if uI.isEmpty then pure none
  else
    pure (some ⟨vdmSubsetSLP pts sI, formSLP pts [(1, uI)],
      ellProdSLP pts tCoeffs spL, formSLP pts (uI.map fun v => (1, [v]))⟩)

/-- Coefficient-swapped bilinear form. -/
def swapIdx {n : ℕ} (terms : List (ℤ × Fin n × Fin n)) : List (ℤ × Fin n × Fin n) :=
  terms.map fun t => (t.1, t.2.2, t.2.1)

/-- Bilinear form `∑_{t} c_t · X_{i_t} · Y_{j_t}` on the concatenated two-family variable set
`Fin n ⊕ Fin n`. -/
def bilinE {n : ℕ} (terms : List (ℤ × Fin n × Fin n)) : SExpr (n + n) :=
  SExpr.sumE (terms.map fun t =>
    SExpr.mul (.const t.1) (SExpr.mul (.var (Fin.castAdd n t.2.1)) (.var (Fin.natAdd n t.2.2))))

/-- Alternating form `B(x, y) - B(y, x)`. -/
def skewE {n : ℕ} (terms : List (ℤ × Fin n × Fin n)) : SExpr (n + n) :=
  SExpr.sub (bilinE terms) (bilinE (swapIdx terms))

/-- **Alternating form (`paAffAltInvP`)**.  Compiles `B(x, y) - B(y, x)` on the two-family variable
set; returns `none` unless the coefficient list is non-empty. -/
def paAffAltInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ}
    (terms : List (ℤ × Fin n × Fin n)) : GProg (Option (SLP (n + n))) := do
  stepsLinP (terms.length * (n + 1) + 2)
  if terms.isEmpty then pure none else pure (some (skewE terms).toSLP)

/-- **Bundle of all affine outer invariants (`paAffOuterInvBundleP`)**. -/
def paAffOuterInvBundleP (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (detIdxs sPts unitPts : List ℕ) (simTerms₁ simTerms₂ : List (ℤ × List (Fin n)))
    (spinorLines : List (List ℕ)) (tCoeffs : List ℤ) (altTerms : List (ℤ × Fin n × Fin n)) :
    GProg (Option (AffOuterInvBundle n)) := do
  let detInv ← paAffDetInvP f a pts detIdxs
  let similInv ← paAffSpSimilInvP f a pts simTerms₁ simTerms₂
  let orthInv ← paAffOrthOddUnitInvP f a pts sPts unitPts spinorLines tCoeffs
  let altInv ← paAffAltInvP f a altTerms
  stepsLinP (detIdxs.length + sPts.length + unitPts.length + altTerms.length + 2)
  pure (some ⟨detInv, similInv, orthInv, altInv⟩)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.monoE
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.formE
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.formSLP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffDetInvP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffSpSimilInvP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffOrthOddUnitInvP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.swapIdx
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.bilinE
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.skewE
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffAltInvP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffOuterInvBundleP

end ComputableDefs

/-! ## Section 2: Evaluation and scaling of multilinear forms -/

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

variable {O : GOracle}

/-- `dedupFinIndices` is duplicate-free. -/
private lemma dedupFinIndices_nodup (n : ℕ) (idxs : List ℕ) :
    (dedupFinIndices n idxs).Nodup := nodup_dedupFirst _

/-- `dedupFinIndices` never grows past the ambient degree. -/
private lemma dedupFinIndices_len_le (n : ℕ) (idxs : List ℕ) :
    (dedupFinIndices n idxs).length ≤ n := by
  have h := (dedupFinIndices_nodup n idxs).length_le_card
  simpa using h

/-- Evaluation of a monomial. -/
theorem monoE_eval {n : ℕ} {R : Type*} [CommRing R] (c : ℤ) (vs : List (Fin n))
    (y : Fin n → R) : (monoE c vs).eval y = (c : R) * (vs.map y).prod := by
  simp only [monoE, SExpr.eval, SExpr.eval_prodE, List.map_map]
  rfl

/-- Evaluation of a multilinear form. -/
theorem formE_eval {n : ℕ} {R : Type*} [CommRing R] (terms : List (ℤ × List (Fin n)))
    (y : Fin n → R) :
    (formE terms).eval y = (terms.map fun t => (t.1 : R) * (t.2.map y).prod).sum := by
  rw [formE, SExpr.eval_sumE]
  induction terms with
  | nil => simp [SExpr.eval]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih, monoE_eval]

/-- Evaluation of the composed form on the point family `pts`. -/
theorem formSLP_eval {n : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n))
    (terms : List (ℤ × List (Fin n))) (x : Fin n → R) :
    (formSLP pts terms).eval x =
      (terms.map fun t =>
        (t.1 : R) * (t.2.map fun v : Fin n => (pts.getD v.1 ⟨[]⟩).eval x).prod).sum := by
  rw [formSLP, OuterShared.composeSLPs_eval, SExpr.eval_toSLP,
    formE_eval (y := fun v => (pts.getD v.1 ⟨[]⟩).eval x)]

/-- A product of a point family all scaling by `lam` scales by `lam ^ length`. -/
theorem prod_map_scale {n : ℕ} {R : Type*} [CommRing R] (vs : List (Fin n)) (y z : Fin n → R)
    (lam : R) (h : ∀ v : Fin n, y v = lam * z v) :
    (vs.map y).prod = lam ^ vs.length * (vs.map z).prod := by
  induction vs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [h a, ih]
    ring

/-- A sum of monomials of uniform length `k` scales by `lam ^ k`. -/
theorem sum_form_scale {n : ℕ} {R : Type*} [CommRing R]
    (terms : List (ℤ × List (Fin n))) (k : ℕ) (hlen : ∀ t ∈ terms, t.2.length = k)
    (y z : Fin n → R) (lam : R) (h : ∀ v : Fin n, y v = lam * z v) :
    (terms.map fun t => (t.1 : R) * (t.2.map y).prod).sum =
      lam ^ k * (terms.map fun t => (t.1 : R) * (t.2.map z).prod).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    have ht : t.2.length = k := hlen t List.mem_cons_self
    have hts : ∀ u ∈ ts, u.2.length = k := fun u hu => hlen u (List.mem_cons_of_mem t hu)
    simp only [List.map_cons, List.sum_cons]
    rw [prod_map_scale t.2 y z lam h, ht, ih hts]
    ring

/-- **Homogeneity of `formSLP`**: if every point value scales by `lam` and all terms have length
`k`, the form scales by `lam ^ k`. -/
theorem formSLP_eval_scale {n : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n))
    (terms : List (ℤ × List (Fin n))) (k : ℕ) (hlen : ∀ t ∈ terms, t.2.length = k)
    (x x' : Fin n → R) (lam : R)
    (h : ∀ v : Fin n, (pts.getD v ⟨[]⟩).eval x = lam * (pts.getD v ⟨[]⟩).eval x') :
    (formSLP pts terms).eval x = lam ^ k * (formSLP pts terms).eval x' := by
  rw [formSLP_eval (x := x), formSLP_eval (x := x')]
  exact sum_form_scale terms k hlen _ _ lam h

/-- The level sum `∑ y_v` is exactly the diagonal form on the point indices. -/
private lemma formSLP_diag_eval {n : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n))
    (vs : List (Fin n)) (x : Fin n → R) :
    (formSLP pts (vs.map fun v => (1, [v]))).eval x =
      (vs.map fun v => (pts.getD v.1 ⟨[]⟩).eval x).sum := by
  rw [formSLP_eval, List.map_map]
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp

/-! ## Section 3: `paAffDetInvP` -/

/-- Run equation of `paAffDetInvP` in the nonempty branch. -/
theorem paAffDetInvP_run_some (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (idxs : List ℕ) (hI : (dedupFinIndices n idxs).isEmpty = false) :
    (paAffDetInvP f a pts idxs).run O = some (formSLP pts [(1, dedupFinIndices n idxs)]) := by
  unfold paAffDetInvP
  simp only [Prog.run_bind, run_stepsLinP, hI, Bool.false_eq_true, ↓reduceIte, Prog.run_pure']

/-- Run equation of `paAffDetInvP` in the empty branch. -/
theorem paAffDetInvP_run_none (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (idxs : List ℕ) (hI : (dedupFinIndices n idxs).isEmpty = true) :
    (paAffDetInvP f a pts idxs).run O = none := by
  unfold paAffDetInvP
  simp only [Prog.run_bind, run_stepsLinP, hI, ↓reduceIte, Prog.run_pure']

/-- Soundness of `paAffDetInvP`: the invariant is the product of the selected point values, i.e. the
determinant of the diagonal block, and it scales by `c ^ k` under a common scaling `c`. -/
theorem paAffDetInvP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (idxs : List ℕ) {J : SLP n} (hrun : (paAffDetInvP f a pts idxs).run O = some J) :
    J = formSLP pts [(1, dedupFinIndices n idxs)] ∧ (dedupFinIndices n idxs).Nodup ∧
      (∀ {R : Type*} [CommRing R] (x : Fin n → R), J.eval x =
        (Matrix.det (Matrix.diagonal fun i : Fin (dedupFinIndices n idxs).length =>
          (pts.getD ((dedupFinIndices n idxs).get i).1 ⟨[]⟩).eval x) : R)) ∧
      (∀ {R : Type*} [CommRing R] (x x' : Fin n → R) (lam : R),
        (∀ v : Fin n, (pts.getD v ⟨[]⟩).eval x = lam * (pts.getD v ⟨[]⟩).eval x') →
        J.eval x = lam ^ (dedupFinIndices n idxs).length * J.eval x') := by
  by_cases hI : (dedupFinIndices n idxs).isEmpty = true
  · rw [paAffDetInvP_run_none f a pts idxs hI] at hrun
    cases hrun
  · rw [paAffDetInvP_run_some f a pts idxs (by simpa using hI), Option.some.injEq] at hrun
    subst hrun
    refine ⟨rfl, dedupFinIndices_nodup n idxs, ?_, ?_⟩
    · intro R _ x
      rw [formSLP_eval]
      simp only [List.map_cons, List.map_nil, List.prod_nil, mul_one, one_mul, List.sum_cons,
        List.sum_nil, add_zero]
      rw [Matrix.det_diagonal, ← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
      simp
    · intro R _ x x' lam hsc
      refine formSLP_eval_scale pts [(1, dedupFinIndices n idxs)] _ ?_ x x' lam hsc
      intro t ht
      simp only [List.mem_singleton] at ht
      rw [ht]

/-- Completeness of `paAffDetInvP`. -/
theorem paAffDetInvP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (idxs : List ℕ) (hne : (dedupFinIndices n idxs).isEmpty = false) :
    ∃ J, (paAffDetInvP f a pts idxs).run O = some J :=
  ⟨_, paAffDetInvP_run_some f a pts idxs hne⟩

/-- Uniform `PolyB` cost bound for `paAffDetInvP`. -/
theorem paAffDetInvP_cost (hO : Level0Spec O) {B_idx B_n B_pts : ℕ → ℕ} (hB_idx : PolyB B_idx)
    (hB_n : PolyB B_n) (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n)) (idxs : List ℕ),
      idxs.length ≤ B_idx (inSize f a) → n ≤ B_n (inSize f a) →
      (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (paAffDetInvP f a pts idxs).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  let S : ℕ → ℕ := fun X => B_idx X * (B_idx X + 1) + B_n X + B_pts X + 2
  let G : ℕ → ℕ := fun X => S X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a n pts idxs hi hn hp => ?_⟩
  have hk : idxs.length * (idxs.length + 1) + (dedupFinIndices n idxs).length +
      (pts.map SLP.size).sum + 2 ≤ S (inSize f a) := by
    have hI := dedupFinIndices_len_le n idxs
    have h1 : idxs.length * (idxs.length + 1) ≤ B_idx (inSize f a) * (B_idx (inSize f a) + 1) :=
      Nat.mul_le_mul hi (Nat.add_le_add_right hi 1)
    dsimp only [S]
    omega
  have hcost : (stepsLinP (idxs.length * (idxs.length + 1) + (dedupFinIndices n idxs).length +
      (pts.map SLP.size).sum + 2)).cost O ≤ G (inSize f a) :=
    (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ hk)
  calc (paAffDetInvP f a pts idxs).cost O
      ≤ (stepsLinP (idxs.length * (idxs.length + 1) + (dedupFinIndices n idxs).length +
          (pts.map SLP.size).sum + 2)).cost O := by
        unfold paAffDetInvP
        rw [Prog.cost_bind]
        split_ifs <;> simp
    _ ≤ G (inSize f a) := hcost
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-! ## Section 4: `paAffSpSimilInvP` -/

/-- Run equation of `paAffSpSimilInvP` in the nonempty branch. -/
theorem paAffSpSimilInvP_run_some (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (terms₁ terms₂ : List (ℤ × List (Fin n)))
    (hT : (terms₁.isEmpty || terms₂.isEmpty) = false) :
    (paAffSpSimilInvP f a pts terms₁ terms₂).run O =
      some ⟨formSLP pts terms₁, formSLP pts terms₂⟩ := by
  unfold paAffSpSimilInvP
  simp only [Prog.run_bind, run_stepsLinP, hT, Bool.false_eq_true, ↓reduceIte, Prog.run_pure']

/-- Run equation of `paAffSpSimilInvP` in the empty branch. -/
theorem paAffSpSimilInvP_run_none (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (terms₁ terms₂ : List (ℤ × List (Fin n)))
    (hT : (terms₁.isEmpty || terms₂.isEmpty) = true) :
    (paAffSpSimilInvP f a pts terms₁ terms₂).run O = none := by
  unfold paAffSpSimilInvP
  simp only [Prog.run_bind, run_stepsLinP, hT, ↓reduceIte, Prog.run_pure']

/-- Soundness of `paAffSpSimilInvP`: exact component evaluation, quadratic homogeneity and the
cross-ratio identity on a similitude orbit. -/
theorem paAffSpSimilInvP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (terms₁ terms₂ : List (ℤ × List (Fin n))) {bnd : AffSimilBundle n}
    (hrun : (paAffSpSimilInvP f a pts terms₁ terms₂).run O = some bnd)
    (h₁ : ∀ t ∈ terms₁, t.2.length = 2) (h₂ : ∀ t ∈ terms₂, t.2.length = 2) :
    bnd.form1 = formSLP pts terms₁ ∧ bnd.form2 = formSLP pts terms₂ ∧
      (∀ {R : Type*} [CommRing R] (x x' : Fin n → R) (lam : R),
        (∀ v : Fin n, (pts.getD v ⟨[]⟩).eval x = lam * (pts.getD v ⟨[]⟩).eval x') →
        bnd.form1.eval x = lam ^ 2 * bnd.form1.eval x' ∧
        bnd.form2.eval x = lam ^ 2 * bnd.form2.eval x') ∧
      (∀ {R : Type*} [CommRing R] (x x' : Fin n → R) (lam : R),
        (∀ v : Fin n, (pts.getD v ⟨[]⟩).eval x = lam * (pts.getD v ⟨[]⟩).eval x') →
        bnd.form1.eval x * bnd.form2.eval x' = bnd.form1.eval x' * bnd.form2.eval x) := by
  by_cases hT : (terms₁.isEmpty || terms₂.isEmpty) = true
  · rw [paAffSpSimilInvP_run_none f a pts terms₁ terms₂ hT] at hrun
    cases hrun
  · rw [paAffSpSimilInvP_run_some f a pts terms₁ terms₂ (by simpa using hT),
      Option.some.injEq] at hrun
    subst hrun
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro R _ x x' lam hsc
      exact ⟨formSLP_eval_scale pts terms₁ 2 h₁ x x' lam hsc,
        formSLP_eval_scale pts terms₂ 2 h₂ x x' lam hsc⟩
    · intro R _ x x' lam hsc
      have e1 := formSLP_eval_scale pts terms₁ 2 h₁ x x' lam hsc
      have e2 := formSLP_eval_scale pts terms₂ 2 h₂ x x' lam hsc
      rw [e1, e2]
      ring

/-- Completeness of `paAffSpSimilInvP`. -/
theorem paAffSpSimilInvP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (terms₁ terms₂ : List (ℤ × List (Fin n)))
    (hne : (terms₁.isEmpty || terms₂.isEmpty) = false) :
    ∃ bnd, (paAffSpSimilInvP f a pts terms₁ terms₂).run O = some bnd :=
  ⟨_, paAffSpSimilInvP_run_some f a pts terms₁ terms₂ hne⟩

/-- Uniform `PolyB` cost bound for `paAffSpSimilInvP`. -/
theorem paAffSpSimilInvP_cost (hO : Level0Spec O) {B_t B_n B_pts : ℕ → ℕ} (hB_t : PolyB B_t)
    (hB_n : PolyB B_n) (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
      (terms₁ terms₂ : List (ℤ × List (Fin n))),
      terms₁.length + terms₂.length ≤ B_t (inSize f a) → n ≤ B_n (inSize f a) →
      (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (paAffSpSimilInvP f a pts terms₁ terms₂).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  let S : ℕ → ℕ := fun X => B_t X * (B_n X + 1) + B_pts X + 2
  let G : ℕ → ℕ := fun X => S X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a n pts terms₁ terms₂ ht hn hp => ?_⟩
  have hk : (terms₁.length + terms₂.length) * (n + 1) + (pts.map SLP.size).sum + 2 ≤
      S (inSize f a) := by
    have h1 : (terms₁.length + terms₂.length) * (n + 1) ≤
        B_t (inSize f a) * (B_n (inSize f a) + 1) :=
      Nat.mul_le_mul ht (Nat.add_le_add_right hn 1)
    dsimp only [S]
    omega
  have hcost : (stepsLinP ((terms₁.length + terms₂.length) * (n + 1) +
      (pts.map SLP.size).sum + 2)).cost O ≤ G (inSize f a) :=
    (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ hk)
  calc (paAffSpSimilInvP f a pts terms₁ terms₂).cost O
      ≤ (stepsLinP ((terms₁.length + terms₂.length) * (n + 1) +
          (pts.map SLP.size).sum + 2)).cost O := by
        unfold paAffSpSimilInvP
        rw [Prog.cost_bind]
        split_ifs <;> simp
    _ ≤ G (inSize f a) := hcost
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-! ## Section 5: `paAffOrthOddUnitInvP` -/

/-- Run equation of `paAffOrthOddUnitInvP` in the nonempty branch. -/
theorem paAffOrthOddUnitInvP_run_some (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (sPts unitPts : List ℕ) (spinorLines : List (List ℕ)) (tCoeffs : List ℤ)
    (hU : (dedupFinIndices n unitPts).isEmpty = false) :
    (paAffOrthOddUnitInvP f a pts sPts unitPts spinorLines tCoeffs).run O =
      some ⟨vdmSubsetSLP pts (dedupFinIndices n sPts),
        formSLP pts [(1, dedupFinIndices n unitPts)],
        ellProdSLP pts tCoeffs (spinorLines.map (dedupFinIndices n)),
        formSLP pts ((dedupFinIndices n unitPts).map fun v => (1, [v]))⟩ := by
  unfold paAffOrthOddUnitInvP
  simp only [Prog.run_bind, run_stepsLinP, hU, Bool.false_eq_true, ↓reduceIte, Prog.run_pure']

/-- Run equation of `paAffOrthOddUnitInvP` in the empty branch. -/
theorem paAffOrthOddUnitInvP_run_none (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (sPts unitPts : List ℕ) (spinorLines : List (List ℕ)) (tCoeffs : List ℤ)
    (hU : (dedupFinIndices n unitPts).isEmpty = true) :
    (paAffOrthOddUnitInvP f a pts sPts unitPts spinorLines tCoeffs).run O = none := by
  unfold paAffOrthOddUnitInvP
  simp only [Prog.run_bind, run_stepsLinP, hU, ↓reduceIte, Prog.run_pure']

/-- Soundness of `paAffOrthOddUnitInvP`: the four components are the expected SLPs; the Vandermonde
component obeys the relabelling sign law; the unit product scales by `lam ^ k`; the level sum is the
sum of the selected point values. -/
theorem paAffOrthOddUnitInvP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (sPts unitPts : List ℕ) (spinorLines : List (List ℕ)) (tCoeffs : List ℤ)
    {bnd : AffOrthUnitBundle n}
    (hrun : (paAffOrthOddUnitInvP f a pts sPts unitPts spinorLines tCoeffs).run O = some bnd) :
    bnd.sgnVdm = vdmSubsetSLP pts (dedupFinIndices n sPts) ∧
      bnd.unitProd = formSLP pts [(1, dedupFinIndices n unitPts)] ∧
      bnd.spinorProd = ellProdSLP pts tCoeffs (spinorLines.map (dedupFinIndices n)) ∧
      bnd.levelSum = formSLP pts ((dedupFinIndices n unitPts).map fun v => (1, [v])) ∧
      (∀ {R : Type*} [CommRing R] (x : Fin n → R) (π πp : Perm (Fin n))
        (σ : Perm (Fin (dedupFinIndices n sPts).length)),
        (∀ i : Fin n, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) =
          (pts.getD (πp i).1 ⟨[]⟩).eval x) →
        (∀ i : Fin (dedupFinIndices n sPts).length,
          πp (dedupFinIndices n sPts)[i] = (dedupFinIndices n sPts)[σ i]) →
        bnd.sgnVdm.eval (fun k => x (π k)) = (Perm.sign σ : R) * bnd.sgnVdm.eval x) ∧
      (∀ {R : Type*} [CommRing R] (x x' : Fin n → R) (lam : R),
        (∀ v : Fin n, (pts.getD v ⟨[]⟩).eval x = lam * (pts.getD v ⟨[]⟩).eval x') →
        bnd.unitProd.eval x =
          lam ^ (dedupFinIndices n unitPts).length * bnd.unitProd.eval x') ∧
      (∀ {R : Type*} [CommRing R] (x : Fin n → R),
        bnd.levelSum.eval x =
          ((dedupFinIndices n unitPts).map fun v => (pts.getD v.1 ⟨[]⟩).eval x).sum) := by
  by_cases hU : (dedupFinIndices n unitPts).isEmpty = true
  · rw [paAffOrthOddUnitInvP_run_none f a pts sPts unitPts spinorLines tCoeffs hU] at hrun
    cases hrun
  · rw [paAffOrthOddUnitInvP_run_some f a pts sPts unitPts spinorLines tCoeffs (by simpa using hU),
      Option.some.injEq] at hrun
    subst hrun
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro R _ x π πp σ hpts hidx
      exact vdmSubsetSLP_relabel_sign pts (dedupFinIndices n sPts) x π πp σ hpts hidx
    · intro R _ x x' lam hsc
      refine formSLP_eval_scale pts [(1, dedupFinIndices n unitPts)]
        (dedupFinIndices n unitPts).length ?_ x x' lam hsc
      intro t ht
      simp only [List.mem_singleton] at ht
      rw [ht]
    · intro R _ x
      exact formSLP_diag_eval pts (dedupFinIndices n unitPts) x

/-- Completeness of `paAffOrthOddUnitInvP`. -/
theorem paAffOrthOddUnitInvP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (sPts unitPts : List ℕ) (spinorLines : List (List ℕ)) (tCoeffs : List ℤ)
    (hne : (dedupFinIndices n unitPts).isEmpty = false) :
    ∃ bnd, (paAffOrthOddUnitInvP f a pts sPts unitPts spinorLines tCoeffs).run O = some bnd :=
  ⟨_, paAffOrthOddUnitInvP_run_some f a pts sPts unitPts spinorLines tCoeffs hne⟩

/-- Bound on the sum of the deduplicated spinor line lengths. -/
private lemma map_dedup_length_sum_le {n : ℕ} (spinorLines : List (List ℕ)) :
    ((spinorLines.map (dedupFinIndices n)).map List.length).sum ≤ spinorLines.length * n := by
  induction spinorLines with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hl' : (dedupFinIndices n l).length ≤ n := dedupFinIndices_len_le n l
    calc (dedupFinIndices n l).length +
          ((ls.map (dedupFinIndices n)).map List.length).sum
        ≤ n + ls.length * n := Nat.add_le_add hl' ih
      _ = (ls.length + 1) * n := by ring

/-- Uniform `PolyB` cost bound for `paAffOrthOddUnitInvP`. -/
theorem paAffOrthOddUnitInvP_cost (hO : Level0Spec O)
    {B_s B_l B_n B_pts : ℕ → ℕ} (hB_s : PolyB B_s) (hB_l : PolyB B_l) (hB_n : PolyB B_n)
    (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
      (sPts unitPts : List ℕ) (spinorLines : List (List ℕ)) (tCoeffs : List ℤ),
      sPts.length ≤ B_s (inSize f a) → unitPts.length ≤ B_s (inSize f a) →
      (spinorLines.map List.length).sum + spinorLines.length + tCoeffs.length ≤ B_l (inSize f a) →
      n ≤ B_n (inSize f a) → (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (paAffOrthOddUnitInvP f a pts sPts unitPts spinorLines tCoeffs).cost O ≤
        K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  let S : ℕ → ℕ := fun X => B_s X * (B_s X + 1) + B_s X * (B_s X + 1) + B_n X * B_n X +
    B_n X * B_n X + B_l X * (B_l X + 1) * B_n X + B_pts X + 2
  let G : ℕ → ℕ := fun X => S X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a n pts sPts unitPts spinorLines tCoeffs hs hu hl hn hp => ?_⟩
  have hsI : (dedupFinIndices n sPts).length ≤ n := dedupFinIndices_len_le n sPts
  have huI : (dedupFinIndices n unitPts).length ≤ n := dedupFinIndices_len_le n unitPts
  have hsl : ((spinorLines.map (dedupFinIndices n)).map List.length).sum ≤
      spinorLines.length * n := map_dedup_length_sum_le spinorLines
  have hk : sPts.length * (sPts.length + 1) + unitPts.length * (unitPts.length + 1) +
      (dedupFinIndices n sPts).length * (dedupFinIndices n sPts).length +
      (dedupFinIndices n unitPts).length * (dedupFinIndices n unitPts).length +
      ((spinorLines.map (dedupFinIndices n)).map List.length).sum * (tCoeffs.length + 1) +
      (pts.map SLP.size).sum + 2 ≤ S (inSize f a) := by
    have h1 : sPts.length * (sPts.length + 1) ≤ B_s (inSize f a) * (B_s (inSize f a) + 1) :=
      Nat.mul_le_mul hs (Nat.add_le_add_right hs 1)
    have h2 : unitPts.length * (unitPts.length + 1) ≤
        B_s (inSize f a) * (B_s (inSize f a) + 1) :=
      Nat.mul_le_mul hu (Nat.add_le_add_right hu 1)
    have h3 : (dedupFinIndices n sPts).length * (dedupFinIndices n sPts).length ≤
        B_n (inSize f a) * B_n (inSize f a) :=
      Nat.mul_le_mul (hsI.trans hn) (hsI.trans hn)
    have h4 : (dedupFinIndices n unitPts).length * (dedupFinIndices n unitPts).length ≤
        B_n (inSize f a) * B_n (inSize f a) :=
      Nat.mul_le_mul (huI.trans hn) (huI.trans hn)
    have hl1 : spinorLines.length ≤ B_l (inSize f a) := by omega
    have hl2 : tCoeffs.length ≤ B_l (inSize f a) := by omega
    have h5 : ((spinorLines.map (dedupFinIndices n)).map List.length).sum * (tCoeffs.length + 1) ≤
        B_l (inSize f a) * (B_l (inSize f a) + 1) * B_n (inSize f a) :=
      (Nat.mul_le_mul (hsl.trans (Nat.mul_le_mul hl1 hn)) (Nat.add_le_add_right hl2 1)).trans_eq
        (by ring)
    dsimp only [S]
    gcongr
  have hcost : (stepsLinP (sPts.length * (sPts.length + 1) + unitPts.length * (unitPts.length + 1) +
      (dedupFinIndices n sPts).length * (dedupFinIndices n sPts).length +
      (dedupFinIndices n unitPts).length * (dedupFinIndices n unitPts).length +
      ((spinorLines.map (dedupFinIndices n)).map List.length).sum * (tCoeffs.length + 1) +
      (pts.map SLP.size).sum + 2)).cost O ≤ G (inSize f a) :=
    (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ hk)
  calc (paAffOrthOddUnitInvP f a pts sPts unitPts spinorLines tCoeffs).cost O
      ≤ (stepsLinP (sPts.length * (sPts.length + 1) + unitPts.length * (unitPts.length + 1) +
          (dedupFinIndices n sPts).length * (dedupFinIndices n sPts).length +
          (dedupFinIndices n unitPts).length * (dedupFinIndices n unitPts).length +
          ((spinorLines.map (dedupFinIndices n)).map List.length).sum * (tCoeffs.length + 1) +
          (pts.map SLP.size).sum + 2)).cost O := by
        unfold paAffOrthOddUnitInvP
        rw [Prog.cost_bind]
        split_ifs <;> simp
    _ ≤ G (inSize f a) := hcost
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-! ## Section 6: `paAffAltInvP` -/

/-- Evaluation of the bilinear form on the concatenated two-family variable set. -/
theorem bilinE_eval {n : ℕ} {R : Type*} [CommRing R] (terms : List (ℤ × Fin n × Fin n))
    (x y : Fin n → R) :
    (bilinE terms).eval (Fin.append x y) =
      (terms.map fun t => (t.1 : R) * x t.2.1 * y t.2.2).sum := by
  rw [bilinE, SExpr.eval_sumE, List.map_map]
  induction terms with
  | nil => simp [SExpr.eval]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih, Function.comp_apply]
    obtain ⟨c, i, j⟩ := t
    have h1 : Fin.append x y (Fin.natAdd n j) = y j := Fin.append_right x y j
    simp only [SExpr.eval, Fin.append_left, h1]
    ring

/-- Swapping the two point families turns the swapped bilinear form into the original one. -/
theorem bilinE_swap_eval {n : ℕ} {R : Type*} [CommRing R] (terms : List (ℤ × Fin n × Fin n))
    (x y : Fin n → R) :
    (bilinE (swapIdx terms)).eval (Fin.append x y) =
      (bilinE terms).eval (Fin.append y x) := by
  rw [bilinE_eval, bilinE_eval]
  induction terms with
  | nil => simp [swapIdx]
  | cons t ts ih =>
    obtain ⟨c, i, j⟩ := t
    have hswap : swapIdx ((c, i, j) :: ts) = (c, j, i) :: swapIdx ts := rfl
    rw [hswap, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    ring

/-- Unfolding of the alternating form on the two point families. -/
theorem skewE_eval_apply {n : ℕ} {R : Type*} [CommRing R] (terms : List (ℤ × Fin n × Fin n))
    (x y : Fin n → R) :
    (skewE terms).eval (Fin.append x y) =
      (bilinE terms).eval (Fin.append x y) - (bilinE (swapIdx terms)).eval (Fin.append x y) := by
  unfold skewE
  simp only [SExpr.eval]

/-- Explicit two-family evaluation of the alternating form. -/
theorem skewE_eval_form {n : ℕ} {R : Type*} [CommRing R] (terms : List (ℤ × Fin n × Fin n))
    (x y : Fin n → R) :
    (skewE terms).eval (Fin.append x y) =
      (terms.map fun t => (t.1 : R) * x t.2.1 * y t.2.2).sum -
        (terms.map fun t => (t.1 : R) * y t.2.1 * x t.2.2).sum := by
  rw [skewE_eval_apply, bilinE_eval, bilinE_swap_eval, bilinE_eval]

/-- **Antisymmetry of `skewE`**: swapping the two point families negates the alternating form. -/
theorem skewE_eval_swap {n : ℕ} {R : Type*} [CommRing R] (terms : List (ℤ × Fin n × Fin n))
    (x y : Fin n → R) :
    (skewE terms).eval (Fin.append x y) = - (skewE terms).eval (Fin.append y x) := by
  rw [skewE_eval_form terms x y, skewE_eval_form terms y x]
  ring

/-- Run equation of `paAffAltInvP` in the nonempty branch. -/
theorem paAffAltInvP_run_some (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ}
    (terms : List (ℤ × Fin n × Fin n)) (hT : terms.isEmpty = false) :
    (paAffAltInvP f a terms).run O = some (skewE terms).toSLP := by
  unfold paAffAltInvP
  simp only [Prog.run_bind, run_stepsLinP, hT, Bool.false_eq_true, ↓reduceIte, Prog.run_pure']

/-- Run equation of `paAffAltInvP` in the empty branch. -/
theorem paAffAltInvP_run_none (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ}
    (terms : List (ℤ × Fin n × Fin n)) (hT : terms.isEmpty = true) :
    (paAffAltInvP f a terms).run O = none := by
  unfold paAffAltInvP
  simp only [Prog.run_bind, run_stepsLinP, hT, ↓reduceIte, Prog.run_pure']

/-- Soundness of `paAffAltInvP`: exact evaluation and antisymmetry under swapping the two point
families. -/
theorem paAffAltInvP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ}
    (terms : List (ℤ × Fin n × Fin n)) {J : SLP (n + n)}
    (hrun : (paAffAltInvP f a terms).run O = some J) :
    J = (skewE terms).toSLP ∧
      (∀ {R : Type*} [CommRing R] (x y : Fin n → R), J.eval (Fin.append x y) =
        (terms.map fun t => (t.1 : R) * x t.2.1 * y t.2.2).sum -
          (terms.map fun t => (t.1 : R) * y t.2.1 * x t.2.2).sum) ∧
      (∀ {R : Type*} [CommRing R] (x y : Fin n → R),
        J.eval (Fin.append x y) = - J.eval (Fin.append y x)) := by
  by_cases hT : terms.isEmpty = true
  · rw [paAffAltInvP_run_none f a terms hT] at hrun
    cases hrun
  · rw [paAffAltInvP_run_some f a terms (by simpa using hT), Option.some.injEq] at hrun
    subst hrun
    refine ⟨rfl, ?_, ?_⟩
    · intro R _ x y
      rw [SExpr.eval_toSLP]
      exact skewE_eval_form terms x y
    · intro R _ x y
      rw [SExpr.eval_toSLP, SExpr.eval_toSLP]
      exact skewE_eval_swap terms x y

/-- Completeness of `paAffAltInvP`. -/
theorem paAffAltInvP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ}
    (terms : List (ℤ × Fin n × Fin n)) (hne : terms.isEmpty = false) :
    ∃ J, (paAffAltInvP f a terms).run O = some J :=
  ⟨_, paAffAltInvP_run_some f a terms hne⟩

/-- Uniform `PolyB` cost bound for `paAffAltInvP`. -/
theorem paAffAltInvP_cost (hO : Level0Spec O) {B_t B_n : ℕ → ℕ} (hB_t : PolyB B_t)
    (hB_n : PolyB B_n) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (terms : List (ℤ × Fin n × Fin n)),
      terms.length ≤ B_t (inSize f a) → n ≤ B_n (inSize f a) →
      (paAffAltInvP f a terms).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  let S : ℕ → ℕ := fun X => B_t X * (B_n X + 1) + 2
  let G : ℕ → ℕ := fun X => S X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a n terms ht hn => ?_⟩
  have hk : terms.length * (n + 1) + 2 ≤ S (inSize f a) := by
    have h1 : terms.length * (n + 1) ≤ B_t (inSize f a) * (B_n (inSize f a) + 1) :=
      Nat.mul_le_mul ht (Nat.add_le_add_right hn 1)
    dsimp only [S]
    omega
  have hcost : (stepsLinP (terms.length * (n + 1) + 2)).cost O ≤ G (inSize f a) :=
    (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ hk)
  calc (paAffAltInvP f a terms).cost O
      ≤ (stepsLinP (terms.length * (n + 1) + 2)).cost O := by
        unfold paAffAltInvP
        rw [Prog.cost_bind]
        split_ifs <;> simp
    _ ≤ G (inSize f a) := hcost
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-! ## Section 7: `paAffOuterInvBundleP` -/

/-- Run equation of `paAffOuterInvBundleP`. -/
theorem paAffOuterInvBundleP_run (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (detIdxs sPts unitPts : List ℕ) (simTerms₁ simTerms₂ : List (ℤ × List (Fin n)))
    (spinorLines : List (List ℕ)) (tCoeffs : List ℤ) (altTerms : List (ℤ × Fin n × Fin n)) :
    (paAffOuterInvBundleP f a pts detIdxs sPts unitPts simTerms₁ simTerms₂ spinorLines tCoeffs
        altTerms).run O =
      some ⟨(paAffDetInvP f a pts detIdxs).run O,
        (paAffSpSimilInvP f a pts simTerms₁ simTerms₂).run O,
        (paAffOrthOddUnitInvP f a pts sPts unitPts spinorLines tCoeffs).run O,
        (paAffAltInvP f a altTerms).run O⟩ := by
  simp only [paAffOuterInvBundleP, Prog.run_bind, run_stepsLinP, Prog.run_pure']

/-- Soundness of `paAffOuterInvBundleP`: each component is the corresponding single invariant
program. -/
theorem paAffOuterInvBundleP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (detIdxs sPts unitPts : List ℕ) (simTerms₁ simTerms₂ : List (ℤ × List (Fin n)))
    (spinorLines : List (List ℕ)) (tCoeffs : List ℤ) (altTerms : List (ℤ × Fin n × Fin n))
    {bnd : AffOuterInvBundle n}
    (hrun : (paAffOuterInvBundleP f a pts detIdxs sPts unitPts simTerms₁ simTerms₂ spinorLines
      tCoeffs altTerms).run O = some bnd) :
    bnd.det = (paAffDetInvP f a pts detIdxs).run O ∧
      bnd.simil = (paAffSpSimilInvP f a pts simTerms₁ simTerms₂).run O ∧
      bnd.orthUnit = (paAffOrthOddUnitInvP f a pts sPts unitPts spinorLines tCoeffs).run O ∧
      bnd.alt = (paAffAltInvP f a altTerms).run O := by
  rw [paAffOuterInvBundleP_run, Option.some.injEq] at hrun
  rw [← hrun]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Completeness of `paAffOuterInvBundleP`. -/
theorem paAffOuterInvBundleP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
    (detIdxs sPts unitPts : List ℕ) (simTerms₁ simTerms₂ : List (ℤ × List (Fin n)))
    (spinorLines : List (List ℕ)) (tCoeffs : List ℤ) (altTerms : List (ℤ × Fin n × Fin n)) :
    ∃ bnd, (paAffOuterInvBundleP f a pts detIdxs sPts unitPts simTerms₁ simTerms₂ spinorLines
      tCoeffs altTerms).run O = some bnd :=
  ⟨_, paAffOuterInvBundleP_run f a pts detIdxs sPts unitPts simTerms₁ simTerms₂ spinorLines
    tCoeffs altTerms⟩

/-- Uniform `PolyB` cost bound for `paAffOuterInvBundleP`. -/
theorem paAffOuterInvBundleP_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    {B_idx B_s B_t B_n B_pts : ℕ → ℕ} (hB_idx : PolyB B_idx) (hB_s : PolyB B_s)
    (hB_t : PolyB B_t) (hB_n : PolyB B_n) (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {n : ℕ} (pts : List (SLP n))
      (detIdxs sPts unitPts : List ℕ) (simTerms₁ simTerms₂ : List (ℤ × List (Fin n)))
      (spinorLines : List (List ℕ)) (tCoeffs : List ℤ) (altTerms : List (ℤ × Fin n × Fin n)),
      detIdxs.length ≤ B_idx (inSize f a) → sPts.length ≤ B_s (inSize f a) →
      unitPts.length ≤ B_s (inSize f a) →
      simTerms₁.length + simTerms₂.length ≤ B_t (inSize f a) →
      (spinorLines.map List.length).sum + spinorLines.length + tCoeffs.length ≤ B_t (inSize f a) →
      altTerms.length ≤ B_idx (inSize f a) → n ≤ B_n (inSize f a) →
      (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (paAffOuterInvBundleP f a pts detIdxs sPts unitPts simTerms₁ simTerms₂ spinorLines tCoeffs
        altTerms).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  obtain ⟨Kd, hKd⟩ := paAffDetInvP_cost (O := O) hO (B_idx := B_idx) (B_n := B_n)
    (B_pts := B_pts) hB_idx hB_n hB_pts
  obtain ⟨Ks, hKs⟩ := paAffSpSimilInvP_cost (O := O) hO (B_t := B_t) (B_n := B_n)
    (B_pts := B_pts) hB_t hB_n hB_pts
  obtain ⟨Ko, hKo⟩ := paAffOrthOddUnitInvP_cost (O := O) hO (B_s := B_s) (B_l := B_t)
    (B_n := B_n) (B_pts := B_pts) hB_s hB_t hB_n hB_pts
  obtain ⟨Ka, hKa⟩ := paAffAltInvP_cost (O := O) hO (B_t := B_idx) (B_n := B_n) hB_idx hB_n
  let G : ℕ → ℕ := fun X => Kd * (X + 2) ^ Kd + Ks * (X + 2) ^ Ks + Ko * (X + 2) ^ Ko +
    Ka * (X + 2) ^ Ka + (B_idx X + B_s X + B_s X + B_idx X + 2) * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a n pts detIdxs sPts unitPts simTerms₁ simTerms₂ spinorLines tCoeffs altTerms
    hd hs hu ht hl ha hn hp => ?_⟩
  have hc1 := hKd f a pts detIdxs hd hn hp
  have hc2 := hKs f a pts simTerms₁ simTerms₂ ht hn hp
  have hc3 := hKo f a pts sPts unitPts spinorLines tCoeffs hs hu hl hn hp
  have hc4 := hKa f a altTerms ha hn
  have hc5 : (stepsLinP (detIdxs.length + sPts.length + unitPts.length + altTerms.length + 2)).cost O ≤
      (B_idx (inSize f a) + B_s (inSize f a) + B_s (inSize f a) + B_idx (inSize f a) + 2) *
        (K0 * 3 ^ K0) := by
    refine (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ ?_)
    omega
  have hG := hK (inSize f a)
  dsimp only [G] at hG
  have hcost : (paAffOuterInvBundleP f a pts detIdxs sPts unitPts simTerms₁ simTerms₂ spinorLines
      tCoeffs altTerms).cost O ≤
      Kd * (inSize f a + 2) ^ Kd + Ks * (inSize f a + 2) ^ Ks +
        Ko * (inSize f a + 2) ^ Ko + Ka * (inSize f a + 2) ^ Ka +
        (B_idx (inSize f a) + B_s (inSize f a) + B_s (inSize f a) + B_idx (inSize f a) + 2) *
          (K0 * 3 ^ K0) := by
    unfold paAffOuterInvBundleP
    simp only [Prog.cost_bind, run_stepsLinP]
    cases h1 : (paAffDetInvP f a pts detIdxs).run O <;>
      cases h2 : (paAffSpSimilInvP f a pts simTerms₁ simTerms₂).run O <;>
      cases h3 : (paAffOrthOddUnitInvP f a pts sPts unitPts spinorLines tCoeffs).run O <;>
      cases h4 : (paAffAltInvP f a altTerms).run O <;>
      simp only [h1, h2, h3, h4, Prog.cost_pure', add_zero] <;>
      omega
  exact hcost.trans hG

end Proofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

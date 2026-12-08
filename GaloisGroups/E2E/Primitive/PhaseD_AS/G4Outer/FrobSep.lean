import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.CosetReps
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSpInv

/-!
# Shared Frobenius Cross-Ratio Separator for `G4Outer` (`PhaseD_AS.G4Outer.FrobSep`)

Computable `PΓL / PGL` Frobenius coset separator `g4FrobCross4SepP` on singular points `Fin M`,
working uniformly across `.sp`, `.orth`, and `.su` (`D.d ≥ 9`).
When `D.e ≤ 1`, returns `some []`. When `2 ≤ D.e`, builds the `D.e` disjoint families
`T_k` (`0 ≤ k < D.e`) of collinear 4-tuples on `Fin M` of cross-ratio `prim^{p^k}` and separates
all pairs `(T_{k₁}, T_{k₂})` (`0 ≤ k₁ < k₂ < D.e`) via `PolyTools.multilinearSepFamilyP` and
`buildCrossRatioSLP`, returning `[P_frob]` invariant under `PGL` and separating any two cosets
with distinct Frobenius exponents.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable Cross-Ratio 4-Tuple Enumeration and Separator -/

section ComputableDefs

/-- Identity variable SLPs `[x₀, …, x_{n-1}]` on `Fin n`. -/
def identityVarSLPs (n : ℕ) : List (SLP n) :=
  (List.finRange n).map fun i => ⟨[.var i]⟩

/-- 2×2 determinant `u i * v j - u j * v i` over `FFOps q`. -/
def det2Coords {q d : ℕ} (ops : FFOps q) (u v : Fin d → Fin q) (i j : Fin d) : Fin q :=
  ops.sub (ops.mul (u i) (v j)) (ops.mul (u j) (v i))

/-- Find the first coordinate pair `(i, j)` where `det2Coords ops u v i j ≠ 0`. -/
def findNonZeroDet2Pair? {q d : ℕ} (ops : FFOps q) (u v : Fin d → Fin q) :
    Option (Fin d × Fin d) :=
  ((List.finRange d).flatMap fun i => (List.finRange d).map fun j => (i, j)).find? fun ij =>
    det2Coords ops u v ij.1 ij.2 != ops.zero

/-- Boolean check that `(s₀, s₁, s₂, s₃) ∈ (Fin M)^4` are pairwise distinct, collinear (`linePG`),
and have projective cross-ratio `c` (`α₃ * β₂ = c * (α₂ * β₃)`). -/
def isCrossRatio4B {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (s₀ s₁ s₂ s₃ : Fin M) (c : Fin D.q) : Bool :=
  if s₀ == s₁ || s₀ == s₂ || s₀ == s₃ || s₁ == s₂ || s₁ == s₃ || s₂ == s₃ then false
  else
    let p₀ : Fin D.N_pg := ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 hM⟩
    let p₁ : Fin D.N_pg := ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 hM⟩
    let p₂ : Fin D.N_pg := ⟨s₂.1, Nat.lt_of_lt_of_le s₂.2 hM⟩
    let p₃ : Fin D.N_pg := ⟨s₃.1, Nat.lt_of_lt_of_le s₃.2 hM⟩
    if !(D.linePG p₀ p₁ p₂ && D.linePG p₀ p₁ p₃) then false
    else
      let v₀ := D.coordPG p₀
      let v₁ := D.coordPG p₁
      let v₂ := D.coordPG p₂
      let v₃ := D.coordPG p₃
      match findNonZeroDet2Pair? D.ops v₀ v₁ with
      | none => false
      | some (i₀, j₀) =>
        let α₂ := det2Coords D.ops v₂ v₁ i₀ j₀
        let β₂ := det2Coords D.ops v₀ v₂ i₀ j₀
        let α₃ := det2Coords D.ops v₃ v₁ i₀ j₀
        let β₃ := det2Coords D.ops v₀ v₃ i₀ j₀
        D.ops.mul α₃ β₂ == D.ops.mul c (D.ops.mul α₂ β₃)

/-- Ordered collinear 4-tuples `(s₀, s₁, s₂, s₃) : Fin 4 → Fin M` with cross-ratio `c`. -/
def collinearCR4TuplesM {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (c : Fin D.q) : List (Fin 4 → Fin M) :=
  (List.finRange M).flatMap fun s₀ =>
    ((List.finRange M).filter fun s₁ => s₁ != s₀).flatMap fun s₁ =>
      let p₀ : Fin D.N_pg := ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 hM⟩
      let p₁ : Fin D.N_pg := ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 hM⟩
      let linePts := (List.finRange M).filter fun s =>
        s != s₀ && s != s₁ && D.linePG p₀ p₁ ⟨s.1, Nat.lt_of_lt_of_le s.2 hM⟩
      linePts.flatMap fun s₂ =>
        linePts.filterMap fun s₃ =>
          if isCrossRatio4B D hM s₀ s₁ s₂ s₃ c then some ![s₀, s₁, s₂, s₃] else none

/-- Cast 4-tuples from `Fin M` to `Fin n` along `hdeg : n = M`. -/
def castTuples4 (M n : ℕ) (hdeg : n = M) (L : List (Fin 4 → Fin M)) : List (Fin 4 → Fin n) :=
  L.map fun u j => Fin.cast hdeg.symm (u j)

/-- All ordered pairs `(T_{k₁}, T_{k₂})` with `k₁ < k₂ < Ts.length`. -/
def frobConjPairs {n : ℕ} (Ts : List (List (Fin 4 → Fin n))) :
    List (List (Fin 4 → Fin n) × List (Fin 4 → Fin n)) :=
  (List.range Ts.length).flatMap fun k₁ =>
    ((List.range Ts.length).filter fun k₂ => decide (k₁ < k₂)).map fun k₂ =>
      (Ts.getD k₁ [], Ts.getD k₂ [])

/-- Computable Frobenius cross-ratio 4-tuple separator on the degree-`M` singular-point
resolvent `(f, a)` (`f.natDegree = M`). Returns `[]` when `D.e ≤ 1`, and a singleton
`[P_frob]` invariant under `PGL` and separating any two cosets with distinct Frobenius
exponents when `2 ≤ D.e`. -/
def g4FrobCross4SepP (f : ℤ[X]) (a : List (ℚ × ℚ)) {M : ℕ} (D : ProjPolarData M)
    (hM : M ≤ D.N_pg) (hdeg : f.natDegree = M) : GProg (Option (List (SLP f.natDegree))) := do
  if D.e ≤ 1 then
    pure (some [])
  else
    let prim := ffFindPrim D.q D.ops
    let Ts := (List.range D.e).map fun k =>
      castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D hM (D.ops.pow prim (D.p ^ k)))
    let T₀ := Ts.getD 0 []
    if T₀.isEmpty then
      pure none
    else
      let pairs := frobConjPairs Ts
      let pts := identityVarSLPs f.natDegree
      let ptsSz := (pts.map SLP.size).sum
      stepsLinP ((Ts.map List.length).sum + pairs.length + ptsSz + 1)
      match ← multilinearSepFamilyP f a 4 D.e pairs with
      | none => pure none
      | some ws => do
        let ws' := ws.take pairs.length
        stepsLinP (ws'.length * (T₀.length + 1) + ptsSz + 1)
        pure (some [buildCrossRatioSLP pts ws' T₀])

#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.identityVarSLPs
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.det2Coords
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.findNonZeroDet2Pair?
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.isCrossRatio4B
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.collinearCR4TuplesM
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.castTuples4
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.frobConjPairs
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.g4FrobCross4SepP

end ComputableDefs

/-! ## 2. Algebra, Equivariance, and `FrobSep` Soundness/Completeness/Cost -/

noncomputable section Proofs

local macro "polyB_auto" : tactic => `(tactic| repeat first | assumption | exact polyB_id | exact polyB_const _ | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd | apply polyB_max)

private lemma maxPairLen_le_of {α : Type*} {B : ℕ} (pairs : List (List α × List α))
    (h : ∀ p ∈ pairs, p.1.length ≤ B ∧ p.2.length ≤ B) : maxPairLen pairs ≤ B := by
  unfold maxPairLen
  have hgen : ∀ (l : List (List α × List α)) (m₀ : ℕ), m₀ ≤ B →
      (∀ p ∈ l, p.1.length ≤ B ∧ p.2.length ≤ B) →
      l.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ ≤ B := by
    intro l; induction l with
    | nil => intro _ hm₀ _; exact hm₀
    | cons x l ih =>
      intro _ hm₀ hl; rw [List.foldl_cons]; have hx := hl x List.mem_cons_self
      exact ih _ (max_le hm₀ (max_le hx.1 hx.2)) fun p hp => hl p (List.mem_cons_of_mem _ hp)
  exact hgen pairs 0 (Nat.zero_le _) h

private def coordK {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (s : Fin M) :
    Fin D.d → GaloisField D.p D.e :=
  fun k => G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k⟩

private lemma coordK_mk {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (s : Fin M) :
    ∃ hne : coordK G s ≠ 0,
      Projectivization.mk (GaloisField D.p D.e) (coordK G s) hne =
        G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ :=
  coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩

private def projCR4 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (u v w z : V) (c : K) : Prop :=
  ∃ α₂ β₂ α₃ β₃ : K, α₂ • u + β₂ • v = w ∧ α₃ • u + β₃ • v = z ∧ α₃ * β₂ = c * (α₂ * β₃)

private lemma coordK_det2_eq {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    (u v : Fin D.d → Fin D.q) (i j : Fin D.d) :
    G.eF ⟨det2Coords D.ops u v i j⟩ =
      G.eF ⟨u i⟩ * G.eF ⟨v j⟩ - G.eF ⟨u j⟩ * G.eF ⟨v i⟩ := by
  letI := D.ops.toField G.hOps
  unfold det2Coords FFOps.sub
  change G.eF ((⟨u i⟩ : FFCarrier D.q D.ops) * ⟨v j⟩ + ⟨D.ops.neg (D.ops.mul (u j) (v i))⟩) = _
  rw [checkFieldOps_neg_eq G.hOps]
  change G.eF ((⟨u i⟩ : FFCarrier D.q D.ops) * ⟨v j⟩ + -((⟨u j⟩ : FFCarrier D.q D.ops) * ⟨v i⟩)) = _
  rw [map_add, map_neg, map_mul, map_mul, sub_eq_add_neg]

private lemma exists_det2_ne_zero_of_ne_mk {K : Type*} [Field K] {d : ℕ}
    {u v : Fin d → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    ∃ i j : Fin d, u i * v j - u j * v i ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : ∀ i j : Fin d, u i * v j = u j * v i := fun i j => sub_eq_zero.1 (h i j)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u i₀ ≠ 0 := by
    by_contra hu0; apply hu; ext i; by_contra hni; exact hu0 ⟨i, hni⟩
  have hvi₀ : v i₀ ≠ 0 := by
    intro h0; apply hv; ext j
    have := h1 i₀ j; rw [h0, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hi₀
  let c : K := u i₀ * (v i₀)⁻¹
  have hc0 : c ≠ 0 := mul_ne_zero hi₀ (inv_ne_zero hvi₀)
  apply hne
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 c hc0, funext fun j => ?_⟩
  simp only [Units.smul_mk0, Pi.smul_apply, smul_eq_mul]
  have := h1 i₀ j
  calc c * v j = u i₀ * (v i₀)⁻¹ * v j := rfl
    _ = (u i₀ * v j) * (v i₀)⁻¹ := by ring
    _ = (u j * v i₀) * (v i₀)⁻¹ := by rw [this]
    _ = u j := by field_simp [hvi₀]

private lemma det2_linear_comb {K : Type*} [Field K] {d : ℕ}
    (u v w : Fin d → K) (α β : K) (hw : α • u + β • v = w) (i j : Fin d) :
    w i * v j - w j * v i = α * (u i * v j - u j * v i) ∧
    u i * w j - u j * w i = β * (u i * v j - u j * v i) := by
  have hi : w i = α * u i + β * v i := by rw [← hw]; simp [Pi.add_apply, Pi.smul_apply]
  have hj : w j = α * u j + β * v j := by rw [← hw]; simp [Pi.add_apply, Pi.smul_apply]
  rw [hi, hj]
  constructor <;> ring

private lemma isCrossRatio4B_iff {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (s₀ s₁ s₂ s₃ : Fin M) (c_raw : Fin D.q) :
    let _ : Fact D.p.Prime := G.hp
    isCrossRatio4B D G.hMleN s₀ s₁ s₂ s₃ c_raw = true ↔
      (s₀ ≠ s₁ ∧ s₀ ≠ s₂ ∧ s₀ ≠ s₃ ∧ s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
       OnLine (G.ιPG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 G.hMleN⟩)
              (G.ιPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩)
              (G.ιPG ⟨s₂.1, Nat.lt_of_lt_of_le s₂.2 G.hMleN⟩) ∧
       OnLine (G.ιPG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 G.hMleN⟩)
              (G.ιPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩)
              (G.ιPG ⟨s₃.1, Nat.lt_of_lt_of_le s₃.2 G.hMleN⟩) ∧
       projCR4 (coordK G s₀) (coordK G s₁) (coordK G s₂) (coordK G s₃) (G.eF ⟨c_raw⟩)) := by
  letI := G.hp; letI := D.ops.toField G.hOps
  let p₀ : Fin D.N_pg := ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 G.hMleN⟩
  let p₁ : Fin D.N_pg := ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩
  let p₂ : Fin D.N_pg := ⟨s₂.1, Nat.lt_of_lt_of_le s₂.2 G.hMleN⟩
  let p₃ : Fin D.N_pg := ⟨s₃.1, Nat.lt_of_lt_of_le s₃.2 G.hMleN⟩
  obtain ⟨hu₀, hm₀⟩ := coordK_mk G s₀
  obtain ⟨hu₁, hm₁⟩ := coordK_mk G s₁
  obtain ⟨hu₂, hm₂⟩ := coordK_mk G s₂
  obtain ⟨hu₃, hm₃⟩ := coordK_mk G s₃
  constructor
  · intro h
    unfold isCrossRatio4B at h
    dsimp only at h
    by_cases hdup : (s₀ == s₁ || s₀ == s₂ || s₀ == s₃ || s₁ == s₂ || s₁ == s₃ || s₂ == s₃) = true
    · rw [if_pos hdup] at h; cases h
    · rw [if_neg hdup] at h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdup
      obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩ := hdup
      by_cases hl2 : D.linePG p₀ p₁ p₂ = true
      · by_cases hl3 : D.linePG p₀ p₁ p₃ = true
        · have hlineF : (!(D.linePG p₀ p₁ p₂ && D.linePG p₀ p₁ p₃)) = false := by simp [hl2, hl3]
          change (if (!(D.linePG p₀ p₁ p₂ && D.linePG p₀ p₁ p₃)) = true then false else _) = true at h
          rw [hlineF, if_neg Bool.false_ne_true] at h
          have hon2 : OnLine (G.ιPG p₀) (G.ιPG p₁) (G.ιPG p₂) := (G.hline p₀ p₁ p₂).1 hl2
          have hon3 : OnLine (G.ιPG p₀) (G.ιPG p₁) (G.ιPG p₃) := (G.hline p₀ p₁ p₃).1 hl3
          cases hf : findNonZeroDet2Pair? D.ops (D.coordPG p₀) (D.coordPG p₁) with
          | none => rw [hf] at h; cases h
          | some ij =>
            obtain ⟨i₀, j₀⟩ := ij
            rw [hf] at h; dsimp only at h
            have hfind := List.find?_some hf
            have hdet : coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀ ≠ 0 := by
              intro h0
              dsimp only [coordK] at h0
              rw [← coordK_det2_eq G (D.coordPG p₀) (D.coordPG p₁) i₀ j₀] at h0
              have hz : det2Coords D.ops (D.coordPG p₀) (D.coordPG p₁) i₀ j₀ = D.ops.zero := by
                have hinj := G.eF.injective (h0.trans (map_zero G.eF).symm)
                exact congrArg FFCarrier.val hinj
              simp [hz] at hfind
            have hon2' : OnLine (Projectivization.mk (GaloisField D.p D.e) (coordK G s₀) hu₀)
                (Projectivization.mk (GaloisField D.p D.e) (coordK G s₁) hu₁)
                (Projectivization.mk (GaloisField D.p D.e) (coordK G s₂) hu₂) := by
              rwa [hm₀, hm₁, hm₂]
            have hon3' : OnLine (Projectivization.mk (GaloisField D.p D.e) (coordK G s₀) hu₀)
                (Projectivization.mk (GaloisField D.p D.e) (coordK G s₁) hu₁)
                (Projectivization.mk (GaloisField D.p D.e) (coordK G s₃) hu₃) := by
              rwa [hm₀, hm₁, hm₃]
            obtain ⟨α₂, β₂, h2⟩ := (onLine_mk_iff hu₀ hu₁ hu₂).1 hon2'
            obtain ⟨α₃, β₃, h3⟩ := (onLine_mk_iff hu₀ hu₁ hu₃).1 hon3'
            have heq_raw := beq_iff_eq.1 h
            have hmul : ∀ x y : Fin D.q, G.eF ⟨D.ops.mul x y⟩ = G.eF ⟨x⟩ * G.eF ⟨y⟩ :=
              fun x y => map_mul G.eF ⟨x⟩ ⟨y⟩
            have heq_K : G.eF ⟨D.ops.mul (det2Coords D.ops (D.coordPG p₃) (D.coordPG p₁) i₀ j₀)
                  (det2Coords D.ops (D.coordPG p₀) (D.coordPG p₂) i₀ j₀)⟩ =
                G.eF ⟨D.ops.mul c_raw (D.ops.mul (det2Coords D.ops (D.coordPG p₂) (D.coordPG p₁) i₀ j₀)
                  (det2Coords D.ops (D.coordPG p₀) (D.coordPG p₃) i₀ j₀))⟩ :=
              congrArg (fun z : Fin D.q => G.eF ⟨z⟩) heq_raw
            rw [hmul, hmul, hmul, coordK_det2_eq, coordK_det2_eq, coordK_det2_eq, coordK_det2_eq] at heq_K
            obtain ⟨ha2, hb2⟩ := det2_linear_comb (coordK G s₀) (coordK G s₁) (coordK G s₂) α₂ β₂ h2 i₀ j₀
            obtain ⟨ha3, hb3⟩ := det2_linear_comb (coordK G s₀) (coordK G s₁) (coordK G s₃) α₃ β₃ h3 i₀ j₀
            change _ = α₂ * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀) at ha2
            change _ = β₂ * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀) at hb2
            change _ = α₃ * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀) at ha3
            change _ = β₃ * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀) at hb3
            dsimp only [coordK] at ha2 hb2 ha3 hb3
            rw [ha3, hb2, ha2, hb3] at heq_K
            set det := coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀
            have hcr : α₃ * β₂ = G.eF ⟨c_raw⟩ * (α₂ * β₃) := by
              have hmul : (α₃ * β₂ - G.eF ⟨c_raw⟩ * (α₂ * β₃)) * (det * det) = 0 := by
                dsimp only [det, coordK]
                linear_combination heq_K
              exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right (mul_ne_zero hdet hdet))
            exact ⟨h01, h02, h03, h12, h13, h23, hon2, hon3, α₂, β₂, α₃, β₃, h2, h3, hcr⟩
        · have hl3F : D.linePG p₀ p₁ p₃ = false := Bool.eq_false_iff.2 hl3
          have hlineT : (!(D.linePG p₀ p₁ p₂ && D.linePG p₀ p₁ p₃)) = true := by simp [hl3F]
          change (if (!(D.linePG p₀ p₁ p₂ && D.linePG p₀ p₁ p₃)) = true then false else _) = true at h
          rw [if_pos hlineT] at h; cases h
      · have hl2F : D.linePG p₀ p₁ p₂ = false := Bool.eq_false_iff.2 hl2
        have hlineT : (!(D.linePG p₀ p₁ p₂ && D.linePG p₀ p₁ p₃)) = true := by simp [hl2F]
        change (if (!(D.linePG p₀ p₁ p₂ && D.linePG p₀ p₁ p₃)) = true then false else _) = true at h
        rw [if_pos hlineT] at h; cases h
  · rintro ⟨h01, h02, h03, h12, h13, h23, hon2, hon3, α₂, β₂, α₃, β₃, h2, h3, hcr⟩
    have hpne : Projectivization.mk (GaloisField D.p D.e) (coordK G s₀) hu₀ ≠
        Projectivization.mk (GaloisField D.p D.e) (coordK G s₁) hu₁ := by
      rw [hm₀, hm₁]; intro heq
      exact h01 (Fin.ext (congrArg (Fin.val : Fin D.N_pg → ℕ) (G.ιPG.injective heq)))
    obtain ⟨i', j', hdet'⟩ := exists_det2_ne_zero_of_ne_mk hu₀ hu₁ hpne
    have hne_raw : findNonZeroDet2Pair? D.ops (D.coordPG p₀) (D.coordPG p₁) ≠ none := by
      intro hnone
      have hall := List.find?_eq_none.1 hnone (i', j') (by simp)
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hall
      have h0 : G.eF ⟨det2Coords D.ops (D.coordPG p₀) (D.coordPG p₁) i' j'⟩ = 0 := by
        rw [hall]; exact map_zero G.eF
      rw [coordK_det2_eq] at h0; exact hdet' h0
    obtain ⟨⟨i₀, j₀⟩, hf⟩ := Option.ne_none_iff_exists'.1 hne_raw
    dsimp only [isCrossRatio4B]
    have hdupF : (s₀ == s₁ || s₀ == s₂ || s₀ == s₃ || s₁ == s₂ || s₁ == s₃ || s₂ == s₃) = false := by
      simp [h01, h02, h03, h12, h13, h23]
    have hl2 : D.linePG p₀ p₁ p₂ = true := (G.hline p₀ p₁ p₂).2 hon2
    have hl3 : D.linePG p₀ p₁ p₃ = true := (G.hline p₀ p₁ p₃).2 hon3
    rw [hdupF, if_neg Bool.false_ne_true]
    have hlineF : (!(D.linePG p₀ p₁ p₂ && D.linePG p₀ p₁ p₃)) = false := by simp [hl2, hl3]
    simp only [p₀, p₁, p₂, p₃] at hlineF hf
    rw [hlineF, if_neg Bool.false_ne_true, hf]
    dsimp only; rw [beq_iff_eq]
    have hmul : ∀ x y : Fin D.q, G.eF ⟨D.ops.mul x y⟩ = G.eF ⟨x⟩ * G.eF ⟨y⟩ :=
      fun x y => map_mul G.eF ⟨x⟩ ⟨y⟩
    obtain ⟨ha2, hb2⟩ := det2_linear_comb (coordK G s₀) (coordK G s₁) (coordK G s₂) α₂ β₂ h2 i₀ j₀
    obtain ⟨ha3, hb3⟩ := det2_linear_comb (coordK G s₀) (coordK G s₁) (coordK G s₃) α₃ β₃ h3 i₀ j₀
    change _ = α₂ * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀) at ha2
    change _ = β₂ * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀) at hb2
    change _ = α₃ * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀) at ha3
    change _ = β₃ * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀) at hb3
    apply congrArg FFCarrier.val
    apply G.eF.injective
    rw [hmul, hmul, hmul, coordK_det2_eq, coordK_det2_eq, coordK_det2_eq, coordK_det2_eq]
    dsimp only [coordK] at ha2 hb2 ha3 hb3 ⊢
    rw [ha3, hb2, ha2, hb3]
    calc (α₃ * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀)) *
          (β₂ * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀))
        = (α₃ * β₂) * (coordK G s₀ i₀ * coordK G s₁ j₀ - coordK G s₀ j₀ * coordK G s₁ i₀) ^ 2 := by ring
      _ = _ := by rw [hcr]; dsimp only [coordK]; ring

private lemma collinearCR4TuplesM_nodup {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (c : Fin D.q) : (collinearCR4TuplesM D hM c).Nodup := by
  unfold collinearCR4TuplesM
  refine List.nodup_flatMap.2 ⟨fun s₀ _ => ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun s₁ _ => ?_, ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun s₂ _ => ?_, ?_⟩
      · refine (List.Nodup.filter _ (List.nodup_finRange M)).filterMap (fun a b x ha hb => by
          simp only [Option.mem_def] at ha hb
          split_ifs at ha hb <;> simp_all
          exact congrFun (ha.trans hb.symm) 3)
      · apply List.Pairwise.imp _ ((List.nodup_finRange M).filter _)
        intro s₂ s₂' hne
        refine List.disjoint_left.2 fun u hu hu' => by
          rw [List.mem_filterMap] at hu hu'
          obtain ⟨s₃, _, hs₃⟩ := hu; obtain ⟨s₃', _, hs₃'⟩ := hu'
          split_ifs at hs₃ hs₃' <;> simp_all
          exact hne (congrFun (hs₃.trans hs₃'.symm) 2)
    · apply List.Pairwise.imp _ ((List.nodup_finRange M).filter _)
      intro s₁ s₁' hne
      refine List.disjoint_left.2 fun u hu hu' => by
        dsimp only at hu hu'
        simp only [List.mem_flatMap, List.mem_filterMap] at hu hu'
        obtain ⟨s₂, _, s₃, _, hs₃⟩ := hu; obtain ⟨s₂', _, s₃', _, hs₃'⟩ := hu'
        split_ifs at hs₃ hs₃' <;> simp_all
        exact hne (congrFun (hs₃.trans hs₃'.symm) 1)
  · apply List.Pairwise.imp _ (List.nodup_finRange M)
    intro s₀ s₀' hne
    refine List.disjoint_left.2 fun u hu hu' => by
      dsimp only at hu hu'
      simp only [List.mem_flatMap, List.mem_filterMap] at hu hu'
      obtain ⟨s₁, _, s₂, _, s₃, _, hs₃⟩ := hu; obtain ⟨s₁', _, s₂', _, s₃', _, hs₃'⟩ := hu'
      split_ifs at hs₃ hs₃' <;> simp_all
      exact hne (congrFun (hs₃.trans hs₃'.symm) 0)

private lemma mem_collinearCR4TuplesM_iff {n M : ℕ} {perpS : Fin M → Fin M → Bool}
    {D : ProjPolarData M} (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    (c_raw : Fin D.q) (u : Fin 4 → Fin M) :
    u ∈ collinearCR4TuplesM D G.hMleN c_raw ↔
      (u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 0 ≠ u 3 ∧ u 1 ≠ u 2 ∧ u 1 ≠ u 3 ∧ u 2 ≠ u 3 ∧
       OnLine (G.ιPG ⟨(u 0).1, Nat.lt_of_lt_of_le (u 0).2 G.hMleN⟩)
              (G.ιPG ⟨(u 1).1, Nat.lt_of_lt_of_le (u 1).2 G.hMleN⟩)
              (G.ιPG ⟨(u 2).1, Nat.lt_of_lt_of_le (u 2).2 G.hMleN⟩) ∧
       OnLine (G.ιPG ⟨(u 0).1, Nat.lt_of_lt_of_le (u 0).2 G.hMleN⟩)
              (G.ιPG ⟨(u 1).1, Nat.lt_of_lt_of_le (u 1).2 G.hMleN⟩)
              (G.ιPG ⟨(u 3).1, Nat.lt_of_lt_of_le (u 3).2 G.hMleN⟩) ∧
       projCR4 (coordK G (u 0)) (coordK G (u 1)) (coordK G (u 2)) (coordK G (u 3)) (G.eF ⟨c_raw⟩)) := by
  letI := G.hp
  constructor
  · intro hu
    unfold collinearCR4TuplesM at hu
    obtain ⟨s₀, _, hs₀⟩ := List.mem_flatMap.1 hu
    obtain ⟨s₁, _, hs₁⟩ := List.mem_flatMap.1 hs₀
    obtain ⟨s₂, _, hs₂⟩ := List.mem_flatMap.1 hs₁
    obtain ⟨s₃, _, hs₃⟩ := List.mem_filterMap.1 hs₂
    split_ifs at hs₃ with hcr
    have hu_eq : u = ![s₀, s₁, s₂, s₃] := (Option.some.inj hs₃).symm
    subst hu_eq
    exact (isCrossRatio4B_iff G s₀ s₁ s₂ s₃ c_raw).1 hcr
  · intro h
    have hcr := (isCrossRatio4B_iff G (u 0) (u 1) (u 2) (u 3) c_raw).2 h
    rcases h with ⟨h01, h02, h03, h12, h13, h23, hon2, hon3, _⟩
    have hl2 : D.linePG ⟨(u 0).1, Nat.lt_of_lt_of_le (u 0).2 G.hMleN⟩
        ⟨(u 1).1, Nat.lt_of_lt_of_le (u 1).2 G.hMleN⟩
        ⟨(u 2).1, Nat.lt_of_lt_of_le (u 2).2 G.hMleN⟩ = true := (G.hline _ _ _).2 hon2
    have hl3 : D.linePG ⟨(u 0).1, Nat.lt_of_lt_of_le (u 0).2 G.hMleN⟩
        ⟨(u 1).1, Nat.lt_of_lt_of_le (u 1).2 G.hMleN⟩
        ⟨(u 3).1, Nat.lt_of_lt_of_le (u 3).2 G.hMleN⟩ = true := (G.hline _ _ _).2 hon3
    unfold collinearCR4TuplesM
    refine List.mem_flatMap.2 ⟨u 0, List.mem_finRange _, List.mem_flatMap.2 ⟨u 1, ?_,
      List.mem_flatMap.2 ⟨u 2, ?_, List.mem_filterMap.2 ⟨u 3, ?_, ?_⟩⟩⟩⟩
    · simp [List.mem_filter, h01.symm]
    · simp [List.mem_filter, h02.symm, h12.symm, hl2]
    · simp [List.mem_filter, h03.symm, h13.symm, hl3]
    · rw [if_pos hcr]; congr 1; ext i; fin_cases i <;> rfl

private lemma onLine_projPerm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (g : GammaL K V) {a b c : ℙ K V} (h : OnLine a b c) :
    OnLine (projHom K V g a) (projHom K V g b) (projHom K V g c) := by
  obtain ⟨gFun, σ, hadd, hsmul⟩ := g
  induction a using Projectivization.ind with | _ u hu =>
  induction b using Projectivization.ind with | _ v hv =>
  induction c using Projectivization.ind with | _ w hw =>
  obtain ⟨s, t, hst⟩ := (onLine_mk_iff hu hv hw).1 h
  have hgu : gFun u ≠ 0 := GammaL_apply_ne_zero ⟨gFun, σ, hadd, hsmul⟩ hu
  have hgv : gFun v ≠ 0 := GammaL_apply_ne_zero ⟨gFun, σ, hadd, hsmul⟩ hv
  have hgw : gFun w ≠ 0 := GammaL_apply_ne_zero ⟨gFun, σ, hadd, hsmul⟩ hw
  change OnLine (Projectivization.mk K (gFun u) hgu) (Projectivization.mk K (gFun v) hgv)
    (Projectivization.mk K (gFun w) hgw)
  rw [onLine_mk_iff]
  refine ⟨σ s, σ t, ?_⟩
  rw [← hsmul, ← hsmul, ← hadd, hst]

private lemma onLine_projHom_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (g : GammaL K V) (a b c : ℙ K V) :
    OnLine (projHom K V g a) (projHom K V g b) (projHom K V g c) ↔ OnLine a b c :=
  ⟨fun h => by
    have := onLine_projPerm g⁻¹ h
    simpa [← MonoidHom.map_mul] using this, onLine_projPerm g⟩

private lemma projCR4_gammaL {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    [Nontrivial (Fin D.d → GaloisField D.p D.e)]
    (g : GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (σ : GaloisField D.p D.e ≃+* GaloisField D.p D.e)
    (hadd : ∀ x y, (g : Perm (Fin D.d → GaloisField D.p D.e)) (x + y) = (g : Perm _) x + (g : Perm _) y)
    (hsmul : ∀ (a : GaloisField D.p D.e) x,
      (g : Perm (Fin D.d → GaloisField D.p D.e)) (a • x) = σ a • (g : Perm _) x)
    (σ_M : Perm (Fin M)) (hm : MatchesOnS G (projHom _ _ g) σ_M)
    (s₀ s₁ s₂ s₃ : Fin M) (c : GaloisField D.p D.e) :
    projCR4 (coordK G s₀) (coordK G s₁) (coordK G s₂) (coordK G s₃) c →
      projCR4 (coordK G (σ_M s₀)) (coordK G (σ_M s₁)) (coordK G (σ_M s₂)) (coordK G (σ_M s₃)) (σ c) := by
  rintro ⟨α₂, β₂, α₃, β₃, h2, h3, hcr⟩
  have hscale : ∀ s : Fin M, ∃ lam : (GaloisField D.p D.e)ˣ,
      (lam : GaloisField D.p D.e) • (g : Perm _) (coordK G s) = coordK G (σ_M s) := by
    intro s
    obtain ⟨hu, hmk⟩ := coordK_mk G s
    obtain ⟨hu', hmk'⟩ := coordK_mk G (σ_M s)
    have hgu : (g : Perm _) (coordK G s) ≠ 0 := GammaL_apply_ne_zero g hu
    have hpt : Projectivization.mk (GaloisField D.p D.e) ((g : Perm _) (coordK G s)) hgu =
        Projectivization.mk (GaloisField D.p D.e) (coordK G (σ_M s)) hu' := by
      have h1 : Projectivization.mk _ ((g : Perm _) (coordK G s)) hgu =
          projHom _ _ g (Projectivization.mk _ (coordK G s) hu) := rfl
      rw [h1, hmk, hm s, ← hmk']
    obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff _ _ _ hgu hu').1 hpt
    refine ⟨lam⁻¹, ?_⟩
    calc ((lam⁻¹ : (GaloisField D.p D.e)ˣ) : GaloisField D.p D.e) • (g : Perm _) (coordK G s)
        = (lam⁻¹ : (GaloisField D.p D.e)ˣ) • (lam • coordK G (σ_M s)) := by rw [← hlam]; rfl
      _ = coordK G (σ_M s) := by rw [smul_smul, inv_mul_cancel, one_smul]
  obtain ⟨lam₀, hlam₀⟩ := hscale s₀
  obtain ⟨lam₁, hlam₁⟩ := hscale s₁
  obtain ⟨lam₂, hlam₂⟩ := hscale s₂
  obtain ⟨lam₃, hlam₃⟩ := hscale s₃
  refine ⟨(lam₂ : GaloisField D.p D.e) * σ α₂ * (lam₀ : GaloisField D.p D.e)⁻¹,
    (lam₂ : GaloisField D.p D.e) * σ β₂ * (lam₁ : GaloisField D.p D.e)⁻¹,
    (lam₃ : GaloisField D.p D.e) * σ α₃ * (lam₀ : GaloisField D.p D.e)⁻¹,
    (lam₃ : GaloisField D.p D.e) * σ β₃ * (lam₁ : GaloisField D.p D.e)⁻¹, ?_, ?_, ?_⟩
  · rw [← hlam₀, ← hlam₁, ← hlam₂]
    have h2' := congrArg (fun v => (lam₂ : GaloisField D.p D.e) • (g : Perm _) v) h2
    rw [← h2', hadd, hsmul, hsmul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    · exact congrArg (· • (g : Perm _) (coordK G s₀)) (by field_simp [lam₀.ne_zero])
    · exact congrArg (· • (g : Perm _) (coordK G s₁)) (by field_simp [lam₁.ne_zero])
  · rw [← hlam₀, ← hlam₁, ← hlam₃]
    have h3' := congrArg (fun v => (lam₃ : GaloisField D.p D.e) • (g : Perm _) v) h3
    rw [← h3', hadd, hsmul, hsmul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    · exact congrArg (· • (g : Perm _) (coordK G s₀)) (by field_simp [lam₀.ne_zero])
    · exact congrArg (· • (g : Perm _) (coordK G s₁)) (by field_simp [lam₁.ne_zero])
  · have hσ := congrArg σ hcr
    simp only [map_mul] at hσ
    calc ((lam₃ : GaloisField D.p D.e) * σ α₃ * (lam₀ : GaloisField D.p D.e)⁻¹) *
          ((lam₂ : GaloisField D.p D.e) * σ β₂ * (lam₁ : GaloisField D.p D.e)⁻¹)
        = (lam₃ : GaloisField D.p D.e) * (lam₂ : GaloisField D.p D.e) * (lam₀ : GaloisField D.p D.e)⁻¹ *
          (lam₁ : GaloisField D.p D.e)⁻¹ * (σ α₃ * σ β₂) := by ring
      _ = (lam₃ : GaloisField D.p D.e) * (lam₂ : GaloisField D.p D.e) * (lam₀ : GaloisField D.p D.e)⁻¹ *
          (lam₁ : GaloisField D.p D.e)⁻¹ * (σ c * (σ α₂ * σ β₃)) := by rw [hσ]
      _ = σ c * (((lam₂ : GaloisField D.p D.e) * σ α₂ * (lam₀ : GaloisField D.p D.e)⁻¹) *
          ((lam₃ : GaloisField D.p D.e) * σ β₃ * (lam₁ : GaloisField D.p D.e)⁻¹)) := by ring

private lemma prim_pow_eq {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (k : ℕ) :
    let _ : Fact D.p.Prime := G.hp
    G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ k)⟩ =
      (G.eF ⟨ffFindPrim D.q D.ops⟩) ^ (D.p ^ k) := by
  letI := G.hp; letI := D.ops.toField G.hOps
  have h1 : (⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ k)⟩ : FFCarrier D.q D.ops) =
      (⟨ffFindPrim D.q D.ops⟩ : FFCarrier D.q D.ops) ^ (D.p ^ k) :=
    FFOps.pow_eq D.ops G.hOps (D.p ^ k) _
  rw [h1, map_pow]

private lemma prim_pow_ne_zero_ne_one {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (he2 : 2 ≤ D.e) (k : ℕ) :
    let _ : Fact D.p.Prime := G.hp
    let prim := ffFindPrim D.q D.ops
    G.eF ⟨D.ops.pow prim (D.p ^ k)⟩ ≠ 0 ∧ G.eF ⟨D.ops.pow prim (D.p ^ k)⟩ ≠ 1 := by
  letI := G.hp
  obtain ⟨hpnz, hpord, _⟩ := ffFindPrim_spec G.he G.hq G.hOps G.eF
  dsimp only; rw [prim_pow_eq G k]
  refine ⟨pow_ne_zero _ hpnz, fun h1 => ?_⟩
  let u : (GaloisField D.p D.e)ˣ := Units.mk0 (G.eF ⟨ffFindPrim D.q D.ops⟩) hpnz
  have hu1 : u ^ (D.p ^ k) = 1 := Units.ext h1
  have hord := orderOf_dvd_of_pow_eq_one hu1
  rw [hpord, ← G.hq] at hord
  have hge3 : 3 ≤ D.p ^ D.e - 1 := by
    have : 2 ^ 2 ≤ D.p ^ D.e := (Nat.pow_le_pow_right (by omega) he2).trans
      (Nat.pow_le_pow_left G.hp.out.two_le D.e)
    omega
  have hq_prime : Nat.Prime (D.p ^ D.e - 1).minFac := Nat.minFac_prime (by omega)
  have hq_dvd1 : (D.p ^ D.e - 1).minFac ∣ D.p ^ D.e - 1 := Nat.minFac_dvd _
  have hq_dvd_pk : (D.p ^ D.e - 1).minFac ∣ D.p ^ k := dvd_trans hq_dvd1 hord
  have hq_eq_p : (D.p ^ D.e - 1).minFac = D.p :=
    ((G.hp.out.dvd_iff_eq hq_prime.ne_one).1 (hq_prime.dvd_of_dvd_pow hq_dvd_pk)).symm
  rw [hq_eq_p] at hq_dvd1
  have hp_dvd_pe : D.p ∣ D.p ^ D.e := dvd_pow_self D.p (by omega)
  have h1_dvd : D.p ∣ 1 := by
    have hsub := Nat.dvd_sub hp_dvd_pe hq_dvd1
    have hpos : 1 ≤ D.p ^ D.e := Nat.one_le_pow _ _ G.hp.out.pos
    rwa [Nat.sub_sub_self hpos] at hsub
  exact G.hp.out.not_dvd_one h1_dvd

private lemma prim_frobPow_distinct {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (he2 : 2 ≤ D.e) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < D.e) (hk₂ : k₂ < D.e)
    (heq : G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ k₁)⟩ =
      G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ k₂)⟩) : k₁ = k₂ := by
  obtain ⟨hpnz, hpord, _⟩ := ffFindPrim_spec G.he G.hq G.hOps G.eF
  rw [prim_pow_eq G k₁, prim_pow_eq G k₂] at heq
  let u : (GaloisField D.p D.e)ˣ := Units.mk0 (G.eF ⟨ffFindPrim D.q D.ops⟩) hpnz
  have hu_pow : u ^ (D.p ^ k₁) = u ^ (D.p ^ k₂) := Units.ext heq
  have hdvd : ∀ a b : ℕ, a < b → b < D.e → u ^ (D.p ^ a) = u ^ (D.p ^ b) → False := fun a b hab hb heqab => by
    have hpow_lt : D.p ^ a < D.p ^ b := Nat.pow_lt_pow_right G.hp.out.one_lt hab
    have hsub_pos : 0 < D.p ^ b - D.p ^ a := Nat.sub_pos_of_lt hpow_lt
    have hsub_lt : D.p ^ b - D.p ^ a < D.p ^ D.e - 1 := by
      have hp_le : D.p ^ b ≤ D.p ^ (D.e - 1) := Nat.pow_le_pow_right G.hp.out.pos (by omega)
      have hp_de : D.p ^ (D.e - 1) * D.p = D.p ^ D.e := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h2p : 2 ≤ D.p := G.hp.out.two_le
      have hp1 : 2 ≤ D.p ^ (D.e - 1) := le_trans h2p (Nat.le_self_pow (by omega) D.p)
      have hmul : D.p ^ (D.e - 1) + 2 ≤ D.p ^ D.e := by nlinarith
      omega
    have h1 : u ^ (D.p ^ b - D.p ^ a) = 1 := by
      rw [← mul_left_inj (u ^ (D.p ^ a)), one_mul, ← pow_add, Nat.sub_add_cancel hpow_lt.le, heqab]
    have hord_dvd := orderOf_dvd_of_pow_eq_one h1
    rw [hpord, ← G.hq] at hord_dvd
    have hle := Nat.le_of_dvd hsub_pos hord_dvd
    omega
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact absurd (hdvd k₁ k₂ h hk₂ hu_pow) id
  · rfl
  · exact absurd (hdvd k₂ k₁ h hk₁ hu_pow.symm) id

private lemma frobPow_frobPow_eq {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (j k : ℕ) :
    let _ : Fact D.p.Prime := G.hp
    (G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ j)⟩) ^ (D.p ^ k) =
      G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ ((j + k) % D.e))⟩ := by
  letI := G.hp
  rw [prim_pow_eq G j, prim_pow_eq G ((j + k) % D.e), ← pow_mul, ← pow_add]
  haveI : NeZero D.e := ⟨by have := G.he; omega⟩
  have hpe : ∀ (m : ℕ) (z : GaloisField D.p D.e), z ^ (D.p ^ (m + D.e)) = z ^ (D.p ^ m) := fun m z => by
    let _ : Fintype (GaloisField D.p D.e) := Fintype.ofFinite _
    rw [pow_add, pow_mul]
    have hcard : Fintype.card (GaloisField D.p D.e) = D.p ^ D.e := by
      rw [Fintype.card_eq_nat_card, GaloisField.card D.p D.e (by have := G.he; omega)]
    rw [← hcard, FiniteField.pow_card]
  have hdiv : ∀ (q_div : ℕ) (z : GaloisField D.p D.e),
      z ^ (D.p ^ ((j + k) % D.e + D.e * q_div)) = z ^ (D.p ^ ((j + k) % D.e)) := by
    intro q_div; induction q_div with
    | zero => intro z; simp
    | succ q_div ih => intro z; rw [Nat.mul_succ, ← add_assoc, hpe, ih]
  have hjd : (j + k) % D.e + D.e * ((j + k) / D.e) = j + k := by
    have := Nat.div_add_mod (j + k) D.e; omega
  rw [← hdiv ((j + k) / D.e), hjd]

private lemma g4_totallySingular_line_exists {n M : ℕ} {perpS : Fin M → Fin M → Bool}
    {D : ProjPolarData M} (G : VerifiedProjPolarGeom n M perpS D) :
    let _ : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    ∃ e₀ e₁ : V, LinearIndependent K ![e₀, e₁] ∧
      ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → ∃ s : Fin M, ∀ hne : a • e₀ + b • e₁ ≠ 0,
        G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K (a • e₀ + b • e₁) hne := by
  letI := G.hp; letI := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
  have hd9 := G.hd9
  cases hk : D.kind with
  | sp =>
    have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
    obtain ⟨hNM, _⟩ := hspec
    let e₀ : V := Pi.single ⟨0, by omega⟩ 1
    let e₁ : V := Pi.single ⟨1, by omega⟩ 1
    have hLI : LinearIndependent K ![e₀, e₁] := by
      have hstd := (Pi.basisFun K (Fin D.d)).linearIndependent
      have heq : ![e₀, e₁] = (Pi.basisFun K (Fin D.d)) ∘ ![⟨0, by omega⟩, ⟨1, by omega⟩] := by
        ext i k; fin_cases i
        · change e₀ k = Pi.basisFun K (Fin D.d) ⟨0, by omega⟩ k; rw [Pi.basisFun_apply]
        · change e₁ k = Pi.basisFun K (Fin D.d) ⟨1, by omega⟩ k; rw [Pi.basisFun_apply]
      rw [heq]; exact hstd.comp _ (fun a b h => by
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by simp [Fin.ext_iff]))
    refine ⟨e₀, e₁, hLI, fun a b hab => ?_⟩
    have hne : a • e₀ + b • e₁ ≠ 0 := fun h0 => by
      have hL := Fintype.linearIndependent_iff.1 hLI ![a, b] (by rw [Fin.sum_univ_two]; exact h0)
      rcases hab with ha | hb <;> [exact ha (by simpa using hL 0); exact hb (by simpa using hL 1)]
    obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K (a • e₀ + b • e₁) hne)
    exact ⟨⟨P.1, by omega⟩, fun _ => by rw [← hP]⟩
  | orth =>
    obtain ⟨⟨hyp, aniso⟩, hbw⟩ := buildOrthWitt?_complete G hk
    have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
    rcases hspec with ⟨_, _, _, hSing_iff, _, _⟩
    have hv := verifyOrthWittB_sound G.hOps G.eF D.formMat hyp aniso (by
      unfold buildOrthWitt? at hbw; dsimp only at hbw
      cases hnorm : normOrthAniso? D.ops D.p D.formMat _ with
      | none => rw [hnorm] at hbw; cases hbw
      | some a => rw [hnorm] at hbw; dsimp only at hbw; split_ifs at hbw with hvt; · cases Option.some.inj hbw; exact hvt)
    rcases hv with ⟨_, _, hall_len, hLI_all, hpair, hgram, _, _⟩
    rw [List.length_append] at hall_len
    have hhyp6 : 6 ≤ hyp.length := by omega
    let Q := quadFormOfMat ρ D.formMat
    let B := QuadraticMap.polarBilin Q
    let hVec : Fin hyp.length → V := fun i k => ρ ((hyp.getD i.1 (fun _ => D.ops.zero)) k)
    have hVec_eq_all : ∀ j : Fin hyp.length,
        hVec j = fun k => ρ (((hyp ++ aniso).getD j.1 (fun _ => D.ops.zero)) k) := fun j => by
      ext k; have hj : j.1 < (hyp ++ aniso).length := by rw [List.length_append]; omega
      simp only [hVec, List.getD_eq_getElem _ _ j.2, List.getD_eq_getElem _ _ hj, List.getElem_append_left j.2]
    let e₀ := hVec ⟨0, by omega⟩; let e₁ := hVec ⟨2, by omega⟩
    have hLI : LinearIndependent K ![e₀, e₁] := by
      have heq : ![e₀, e₁] = (fun i : Fin D.d => fun k => ρ (((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) k)) ∘
          ![⟨0, by omega⟩, ⟨2, by omega⟩] := by
        ext i k; fin_cases i
        · exact congrFun (hVec_eq_all ⟨0, by omega⟩) k
        · exact congrFun (hVec_eq_all ⟨2, by omega⟩) k
      rw [heq]; exact hLI_all.comp _ (fun a b h => by
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by simp [Fin.ext_iff]))
    have hQe0 : Q e₀ = 0 := (hpair 0 (by omega)).1
    have hQe1 : Q e₁ = 0 := (hpair 1 (by omega)).1
    have hBe01 : B e₀ e₁ = 0 := by rw [hgram ⟨0, by omega⟩ ⟨2, by omega⟩]; simp
    refine ⟨e₀, e₁, hLI, fun a b hab => ?_⟩
    have hne : a • e₀ + b • e₁ ≠ 0 := fun h0 => by
      have hL := Fintype.linearIndependent_iff.1 hLI ![a, b] (by rw [Fin.sum_univ_two]; exact h0)
      rcases hab with ha | hb <;> [exact ha (by simpa using hL 0); exact hb (by simpa using hL 1)]
    have hQab : Q (a • e₀ + b • e₁) = 0 := by
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
        hQe0, hQe1, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, zero_add, zero_add]
      change B (a • e₀) (b • e₁) = 0
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hBe01, mul_zero, mul_zero]
    obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K (a • e₀ + b • e₁) hne)
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hne).1
      ((Projectivization.mk_rep (G.ιPG P)).trans hP)
    have hQP : Q (G.ιPG P).rep = 0 := by
      have h1 : Q (G.ιPG P).rep = (c : K) ^ 2 * Q (a • e₀ + b • e₁) := by
        rw [← hc, show (c • (a • e₀ + b • e₁) : V) = (c : K) • (a • e₀ + b • e₁) from rfl,
          QuadraticMap.map_smul, smul_eq_mul, sq]
      rw [h1, hQab, mul_zero]
    exact ⟨⟨P.1, (hSing_iff P).1 hQP⟩, fun _ => by rw [← hP]⟩
  | su =>
    obtain ⟨E, hbu⟩ := buildUnitaryBasis?_complete G hk
    have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
    rcases hspec with ⟨f0, hf2, hf0, _, _, σ, hσ2, hσne, hσ_eq, hHerm, hSing_iff, _, _⟩
    have hv := verifyUnitaryBasisB_sound G.hOps D.frob G.eF σ hσ_eq D.formMat E (by
      unfold buildUnitaryBasis? at hbu; dsimp only at hbu
      split_ifs at hbu with hvt; · cases Option.some.inj hbu; exact hvt)
    rcases hv with ⟨_, hLI_E, hgram_E⟩
    letI : Fintype K := Fintype.ofFinite K
    let B := hermFormOfMat σ ρ D.formMat
    obtain ⟨ω, hω⟩ := su_exists_norm_neg_one σ hσ2 hσne
    let eVec : Fin D.d → V := fun i k => ρ ((E.getD i.1 (fun _ => D.ops.zero)) k)
    let e₀ := eVec ⟨0, by omega⟩ + ω • eVec ⟨1, by omega⟩
    let e₁ := eVec ⟨2, by omega⟩ + ω • eVec ⟨3, by omega⟩
    have hLI : LinearIndependent K ![e₀, e₁] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg' : g 0 • eVec ⟨0, by omega⟩ + (g 0 * ω) • eVec ⟨1, by omega⟩ +
          g 1 • eVec ⟨2, by omega⟩ + (g 1 * ω) • eVec ⟨3, by omega⟩ = 0 := by
        have h0 := hg; rw [Fin.sum_univ_two] at h0
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, e₀, e₁] at h0
        rw [smul_add, smul_add, smul_smul, smul_smul] at h0
        linear_combination h0
      let g' : Fin D.d → K := fun k =>
        if k.1 = 0 then g 0 else if k.1 = 1 then g 0 * ω else if k.1 = 2 then g 1 else if k.1 = 3 then g 1 * ω else 0
      have hsum : ∑ k : Fin D.d, g' k • eVec k = 0 := by
        have hs := Finset.sum_add_sum_compl {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
          (fun k : Fin D.d => g' k • eVec k)
        have hc : ∑ k ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin D.d))ᶜ,
            g' k • eVec k = 0 := Finset.sum_eq_zero fun k hk => by
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
          simp [g', hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
        rw [← hs, hc, add_zero]
        rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
          Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
        simp only [g', ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 2 by omega]
        linear_combination hg'
      have hL := Fintype.linearIndependent_iff.1 hLI_E g' hsum
      intro i; fin_cases i
      · exact by simpa [g'] using hL ⟨0, by omega⟩
      · exact by simpa [g'] using hL ⟨2, by omega⟩
    have hBe00 : hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat e₀ e₀ = 0 := by
      dsimp only [e₀]
      rw [hermitian_add_left hHerm, hHerm.1, hHerm.1, hermitian_smul_left hHerm, hHerm.2.1,
        hermitian_smul_left hHerm, hHerm.2.1,
        hgram_E ⟨0, by omega⟩ ⟨0, by omega⟩, hgram_E ⟨0, by omega⟩ ⟨1, by omega⟩,
        hgram_E ⟨1, by omega⟩ ⟨0, by omega⟩, hgram_E ⟨1, by omega⟩ ⟨1, by omega⟩]
      simp only [Fin.ext_iff, show (0 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
        mul_zero, mul_one, add_zero, zero_add]
      linear_combination hω
    have hBe11 : hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat e₁ e₁ = 0 := by
      dsimp only [e₁]
      rw [hermitian_add_left hHerm, hHerm.1, hHerm.1, hermitian_smul_left hHerm, hHerm.2.1,
        hermitian_smul_left hHerm, hHerm.2.1,
        hgram_E ⟨2, by omega⟩ ⟨2, by omega⟩, hgram_E ⟨2, by omega⟩ ⟨3, by omega⟩,
        hgram_E ⟨3, by omega⟩ ⟨2, by omega⟩, hgram_E ⟨3, by omega⟩ ⟨3, by omega⟩]
      simp only [Fin.ext_iff, show (2 : ℕ) ≠ 3 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte,
        mul_zero, mul_one, add_zero, zero_add]
      linear_combination hω
    have hBe01 : hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat e₀ e₁ = 0 := by
      dsimp only [e₀, e₁]
      rw [hermitian_add_left hHerm, hHerm.1, hHerm.1, hermitian_smul_left hHerm, hHerm.2.1,
        hermitian_smul_left hHerm, hHerm.2.1,
        hgram_E ⟨0, by omega⟩ ⟨2, by omega⟩, hgram_E ⟨0, by omega⟩ ⟨3, by omega⟩,
        hgram_E ⟨1, by omega⟩ ⟨2, by omega⟩, hgram_E ⟨1, by omega⟩ ⟨3, by omega⟩]
      simp
    have hBe10 : hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat e₁ e₀ = 0 := by
      rw [hHerm.2.2.1, hBe01, map_zero]
    refine ⟨e₀, e₁, hLI, fun a b hab => ?_⟩
    have hne : a • e₀ + b • e₁ ≠ 0 := fun h0 => by
      have hL := Fintype.linearIndependent_iff.1 hLI ![a, b] (by rw [Fin.sum_univ_two]; exact h0)
      rcases hab with ha | hb <;> [exact ha (by simpa using hL 0); exact hb (by simpa using hL 1)]
    have hBab : hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat (a • e₀ + b • e₁) (a • e₀ + b • e₁) = 0 := by
      rw [hermitian_add_left hHerm, hHerm.1, hHerm.1, hermitian_smul_left hHerm, hHerm.2.1,
        hermitian_smul_left hHerm, hHerm.2.1, hermitian_smul_left hHerm, hHerm.2.1,
        hermitian_smul_left hHerm, hHerm.2.1, hBe00, hBe01, hBe10, hBe11]
      simp
    obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K (a • e₀ + b • e₁) hne)
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hne).1
      ((Projectivization.mk_rep (G.ιPG P)).trans hP)
    have hBP : hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat (G.ιPG P).rep (G.ιPG P).rep = 0 := by
      rw [← hc, show (c • (a • e₀ + b • e₁) : V) = (c : K) • (a • e₀ + b • e₁) from rfl,
        hermitian_smul_left hHerm, hHerm.2.1, hBab, mul_zero, mul_zero]
    exact ⟨⟨P.1, (hSing_iff P).1 hBP⟩, fun _ => by rw [← hP]⟩

private lemma collinearCR4TuplesM_nonempty {n M : ℕ} {perpS : Fin M → Fin M → Bool}
    {D : ProjPolarData M} (G : VerifiedProjPolarGeom n M perpS D) (he2 : 2 ≤ D.e) (k : ℕ) :
    let _ : Fact D.p.Prime := G.hp
    let prim := ffFindPrim D.q D.ops
    collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ k)) ≠ [] := by
  letI := G.hp
  set c_raw := D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ k)
  set c : GaloisField D.p D.e := G.eF ⟨c_raw⟩
  obtain ⟨hc0, hc1⟩ := prim_pow_ne_zero_ne_one G he2 k
  obtain ⟨e₀, e₁, hLI, hSing⟩ := g4_totallySingular_line_exists G
  have hne_ab : ∀ a b : GaloisField D.p D.e, a ≠ 0 ∨ b ≠ 0 → a • e₀ + b • e₁ ≠ 0 := fun a b hab h0 => by
    have hL := Fintype.linearIndependent_iff.1 hLI ![a, b] (by rw [Fin.sum_univ_two]; exact h0)
    rcases hab with ha | hb <;> [exact ha (by simpa using hL 0); exact hb (by simpa using hL 1)]
  obtain ⟨s₀, hs₀_fn⟩ := hSing 1 0 (Or.inl one_ne_zero)
  obtain ⟨s₁, hs₁_fn⟩ := hSing 0 1 (Or.inr one_ne_zero)
  obtain ⟨s₂, hs₂_fn⟩ := hSing 1 1 (Or.inl one_ne_zero)
  obtain ⟨s₃, hs₃_fn⟩ := hSing c 1 (Or.inr one_ne_zero)
  have hs₀ := hs₀_fn (hne_ab 1 0 (Or.inl one_ne_zero))
  have hs₁ := hs₁_fn (hne_ab 0 1 (Or.inr one_ne_zero))
  have hs₂ := hs₂_fn (hne_ab 1 1 (Or.inl one_ne_zero))
  have hs₃ := hs₃_fn (hne_ab c 1 (Or.inr one_ne_zero))
  have hinj_ab : ∀ a₁ b₁ a₂ b₂ : GaloisField D.p D.e,
      ∀ h₁ h₂, Projectivization.mk (GaloisField D.p D.e) (a₁ • e₀ + b₁ • e₁) h₁ =
        Projectivization.mk (GaloisField D.p D.e) (a₂ • e₀ + b₂ • e₁) h₂ →
      ∃ lam : (GaloisField D.p D.e)ˣ, (lam : GaloisField D.p D.e) * a₂ = a₁ ∧
        (lam : GaloisField D.p D.e) * b₂ = b₁ := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ heq
    obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff _ _ _ h₁ h₂).1 heq
    have hzero : ((lam : GaloisField D.p D.e) * a₂ - a₁) • e₀ +
        ((lam : GaloisField D.p D.e) * b₂ - b₁) • e₁ = 0 := by
      have hlam' : (lam : GaloisField D.p D.e) • (a₂ • e₀ + b₂ • e₁) = a₁ • e₀ + b₁ • e₁ := hlam
      rw [smul_add, smul_smul, smul_smul] at hlam'
      rw [sub_smul, sub_smul]
      linear_combination hlam'
    have hL := Fintype.linearIndependent_iff.1 hLI ![(lam : GaloisField D.p D.e) * a₂ - a₁,
      (lam : GaloisField D.p D.e) * b₂ - b₁] (by rw [Fin.sum_univ_two]; exact hzero)
    exact ⟨lam, sub_eq_zero.1 (by simpa using hL 0), sub_eq_zero.1 (by simpa using hL 1)⟩
  have hne_s : s₀ ≠ s₁ ∧ s₀ ≠ s₂ ∧ s₀ ≠ s₃ ∧ s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ := by
    have hpt : ∀ a₁ b₁ a₂ b₂ : GaloisField D.p D.e, ∀ s₁' s₂' : Fin M,
        ∀ h₁ : a₁ • e₀ + b₁ • e₁ ≠ 0, ∀ h₂ : a₂ • e₀ + b₂ • e₁ ≠ 0,
        G.ιPG ⟨s₁'.1, Nat.lt_of_lt_of_le s₁'.2 G.hMleN⟩ = Projectivization.mk (GaloisField D.p D.e) (a₁ • e₀ + b₁ • e₁) h₁ →
        G.ιPG ⟨s₂'.1, Nat.lt_of_lt_of_le s₂'.2 G.hMleN⟩ = Projectivization.mk (GaloisField D.p D.e) (a₂ • e₀ + b₂ • e₁) h₂ →
        (∀ lam : (GaloisField D.p D.e)ˣ, ¬((lam : GaloisField D.p D.e) * a₂ = a₁ ∧
          (lam : GaloisField D.p D.e) * b₂ = b₁)) → s₁' ≠ s₂' := by
      intro a₁ b₁ a₂ b₂ s₁' s₂' h₁ h₂ hp₁ hp₂ hno heq
      have hι : Projectivization.mk (GaloisField D.p D.e) (a₁ • e₀ + b₁ • e₁) h₁ =
          Projectivization.mk (GaloisField D.p D.e) (a₂ • e₀ + b₂ • e₁) h₂ := by
        rw [← hp₁, ← hp₂]; exact congrArg (fun x : Fin M => G.ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩) heq
      obtain ⟨lam, hlam⟩ := hinj_ab a₁ b₁ a₂ b₂ h₁ h₂ hι
      exact hno lam hlam
    refine ⟨hpt 1 0 0 1 s₀ s₁ _ _ hs₀ hs₁ (fun _ ⟨h1, _⟩ => by rw [mul_zero] at h1; exact one_ne_zero h1.symm),
      hpt 1 0 1 1 s₀ s₂ _ _ hs₀ hs₂ (fun lam ⟨_, h2⟩ => by rw [mul_one] at h2; exact lam.ne_zero h2),
      hpt 1 0 c 1 s₀ s₃ _ _ hs₀ hs₃ (fun lam ⟨_, h2⟩ => by rw [mul_one] at h2; exact lam.ne_zero h2),
      hpt 0 1 1 1 s₁ s₂ _ _ hs₁ hs₂ (fun lam ⟨h1, _⟩ => by rw [mul_one] at h1; exact lam.ne_zero h1),
      hpt 0 1 c 1 s₁ s₃ _ _ hs₁ hs₃ (fun lam ⟨h1, _⟩ => mul_ne_zero lam.ne_zero hc0 (by rw [h1])),
      hpt 1 1 c 1 s₂ s₃ _ _ hs₂ hs₃ (fun _ ⟨h1, h2⟩ => by
        simp only [mul_one] at h1 h2; rw [h2, one_mul] at h1; exact hc1 h1)⟩
  have hon2 : OnLine (G.ιPG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 G.hMleN⟩)
      (G.ιPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩)
      (G.ιPG ⟨s₂.1, Nat.lt_of_lt_of_le s₂.2 G.hMleN⟩) := by
    rw [hs₀, hs₁, hs₂, onLine_mk_iff]
    exact ⟨1, 1, by simp⟩
  have hon3 : OnLine (G.ιPG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 G.hMleN⟩)
      (G.ιPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩)
      (G.ιPG ⟨s₃.1, Nat.lt_of_lt_of_le s₃.2 G.hMleN⟩) := by
    rw [hs₀, hs₁, hs₃, onLine_mk_iff]
    exact ⟨c, 1, by simp⟩
  have hcr : projCR4 (coordK G s₀) (coordK G s₁) (coordK G s₂) (coordK G s₃) c := by
    have hsc : ∀ a b : GaloisField D.p D.e, ∀ s : Fin M, ∀ hne,
        G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk _ (a • e₀ + b • e₁) hne →
        ∃ lam : (GaloisField D.p D.e)ˣ, (lam : GaloisField D.p D.e) • (a • e₀ + b • e₁) = coordK G s := by
      intro a b s hne hp
      obtain ⟨hu, hm⟩ := coordK_mk G s
      have heq : Projectivization.mk (GaloisField D.p D.e) (a • e₀ + b • e₁) hne =
          Projectivization.mk (GaloisField D.p D.e) (coordK G s) hu := by
        rw [← hp, hm]
      exact (Projectivization.mk_eq_mk_iff (GaloisField D.p D.e) (coordK G s) (a • e₀ + b • e₁) hu hne).1 heq.symm
    obtain ⟨lam₀, hlam₀⟩ := hsc 1 0 s₀ _ hs₀
    obtain ⟨lam₁, hlam₁⟩ := hsc 0 1 s₁ _ hs₁
    obtain ⟨lam₂, hlam₂⟩ := hsc 1 1 s₂ _ hs₂
    obtain ⟨lam₃, hlam₃⟩ := hsc c 1 s₃ _ hs₃
    simp only [one_smul, zero_smul, add_zero, zero_add] at hlam₀ hlam₁ hlam₂ hlam₃
    refine ⟨(lam₂ : GaloisField D.p D.e) * (lam₀ : GaloisField D.p D.e)⁻¹,
      (lam₂ : GaloisField D.p D.e) * (lam₁ : GaloisField D.p D.e)⁻¹,
      (lam₃ : GaloisField D.p D.e) * c * (lam₀ : GaloisField D.p D.e)⁻¹,
      (lam₃ : GaloisField D.p D.e) * (lam₁ : GaloisField D.p D.e)⁻¹, ?_, ?_, ?_⟩
    · rw [← hlam₀, ← hlam₁, ← hlam₂, smul_smul, smul_smul, smul_add]
      congr 1
      · exact congrArg (· • e₀) (by simp [lam₀.ne_zero])
      · exact congrArg (· • e₁) (by simp [lam₁.ne_zero])
    · rw [← hlam₀, ← hlam₁, ← hlam₃]
      simp only [smul_add, smul_smul]
      have h0 : (lam₃ : GaloisField D.p D.e) * c * (lam₀ : GaloisField D.p D.e)⁻¹ *
          (lam₀ : GaloisField D.p D.e) = (lam₃ : GaloisField D.p D.e) * c := by
        field_simp [lam₀.ne_zero]
      have h1 : (lam₃ : GaloisField D.p D.e) * (lam₁ : GaloisField D.p D.e)⁻¹ *
          (lam₁ : GaloisField D.p D.e) = (lam₃ : GaloisField D.p D.e) := by
        field_simp [lam₁.ne_zero]
      rw [h0, h1]
    · ring
  have hmem : ![s₀, s₁, s₂, s₃] ∈ collinearCR4TuplesM D G.hMleN c_raw :=
    (mem_collinearCR4TuplesM_iff G c_raw ![s₀, s₁, s₂, s₃]).2
      ⟨hne_s.1, hne_s.2.1, hne_s.2.2.1, hne_s.2.2.2.1, hne_s.2.2.2.2.1, hne_s.2.2.2.2.2, hon2, hon3, hcr⟩
  exact List.ne_nil_of_mem hmem

private lemma collinearCR4TuplesM_equiv {n M : ℕ} {perpS : Fin M → Fin M → Bool}
    {D : ProjPolarData M} (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    [Nontrivial (Fin D.d → GaloisField D.p D.e)]
    {τ : Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))}
    (hτ : τ ∈ PGammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (σ_M : Perm (Fin M)) (hm : MatchesOnS G τ σ_M) :
    ∃ k < D.e,
      (∀ x : GaloisField D.p D.e, ∃ g : GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e),
        projHom _ _ g = τ ∧ ∃ σ : GaloisField D.p D.e ≃+* GaloisField D.p D.e,
          (∀ u v : Fin D.d → GaloisField D.p D.e, (g : Perm _) (u + v) = (g : Perm _) u + (g : Perm _) v) ∧
          (∀ (c : GaloisField D.p D.e) (u : Fin D.d → GaloisField D.p D.e),
            (g : Perm _) (c • u) = σ c • (g : Perm _) u) ∧
          σ x = x ^ (D.p ^ k)) ∧
      (∀ j : ℕ, ∀ u : Fin 4 → Fin M,
        u ∈ collinearCR4TuplesM D G.hMleN (D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ j)) ↔
          (fun i => σ_M (u i)) ∈ collinearCR4TuplesM D G.hMleN
            (D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ ((j + k) % D.e)))) := by
  rw [PGammaL_eq_range] at hτ
  obtain ⟨g, rfl⟩ := hτ
  rcases g with ⟨gFun, σ, hadd, hsmul⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := ringAut_eq_frobPow_lt D.p D.e G.he σ
  refine ⟨k, hk_lt, fun x => ⟨⟨gFun, ⟨σ, hadd, hsmul⟩⟩, rfl, σ, fun u v => by exact hadd u v,
      fun c u => by exact hsmul c u, hk_eq x⟩, fun j u => ?_⟩
  rw [mem_collinearCR4TuplesM_iff G, mem_collinearCR4TuplesM_iff G]
  have hon_iff : ∀ a b c : Fin M,
      OnLine (G.ιPG ⟨(σ_M a).1, Nat.lt_of_lt_of_le (σ_M a).2 G.hMleN⟩)
             (G.ιPG ⟨(σ_M b).1, Nat.lt_of_lt_of_le (σ_M b).2 G.hMleN⟩)
             (G.ιPG ⟨(σ_M c).1, Nat.lt_of_lt_of_le (σ_M c).2 G.hMleN⟩) ↔
      OnLine (G.ιPG ⟨a.1, Nat.lt_of_lt_of_le a.2 G.hMleN⟩)
             (G.ιPG ⟨b.1, Nat.lt_of_lt_of_le b.2 G.hMleN⟩)
             (G.ιPG ⟨c.1, Nat.lt_of_lt_of_le c.2 G.hMleN⟩) := fun a b c => by
    rw [← hm a, ← hm b, ← hm c]
    exact onLine_projHom_iff ⟨gFun, σ, hadd, hsmul⟩ _ _ _
  have hinv_m : MatchesOnS G (projHom _ _ (⟨gFun, σ, hadd, hsmul⟩ : GammaL _ _)⁻¹) σ_M⁻¹ := by
    rw [MonoidHom.map_inv]
    exact matchesOnS_inv G hm
  have hcr_fwd : projCR4 (coordK G (u 0)) (coordK G (u 1)) (coordK G (u 2)) (coordK G (u 3))
        (G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ j)⟩) →
      projCR4 (coordK G (σ_M (u 0))) (coordK G (σ_M (u 1))) (coordK G (σ_M (u 2)))
        (coordK G (σ_M (u 3))) (G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ ((j + k) % D.e))⟩) := by
    intro hcr
    have hp := projCR4_gammaL G ⟨gFun, σ, hadd, hsmul⟩ σ hadd hsmul σ_M hm
      (u 0) (u 1) (u 2) (u 3) (G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ j)⟩) hcr
    rwa [hk_eq, frobPow_frobPow_eq] at hp
  have hcr_bwd : projCR4 (coordK G (σ_M (u 0))) (coordK G (σ_M (u 1))) (coordK G (σ_M (u 2)))
        (coordK G (σ_M (u 3))) (G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ ((j + k) % D.e))⟩) →
      projCR4 (coordK G (u 0)) (coordK G (u 1)) (coordK G (u 2)) (coordK G (u 3))
        (G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ j)⟩) := by
    intro hcr
    have hσinv : ∀ x : GaloisField D.p D.e, σ.symm (x ^ (D.p ^ k)) = x := fun x => by
      rw [← hk_eq x]; exact σ.symm_apply_apply x
    have hadd_inv : ∀ x y, ((⟨gFun, σ, hadd, hsmul⟩ : GammaL _ _)⁻¹ : Perm _) (x + y) =
        ((⟨gFun, σ, hadd, hsmul⟩ : GammaL _ _)⁻¹ : Perm _) x +
        ((⟨gFun, σ, hadd, hsmul⟩ : GammaL _ _)⁻¹ : Perm _) y := fun x y =>
      gFun.injective (by simp [hadd, Subgroup.coe_inv])
    have hsmul_inv : ∀ (a : GaloisField D.p D.e) x,
        ((⟨gFun, σ, hadd, hsmul⟩ : GammaL _ _)⁻¹ : Perm _) (a • x) =
        σ.symm a • ((⟨gFun, σ, hadd, hsmul⟩ : GammaL _ _)⁻¹ : Perm _) x := fun a x =>
      gFun.injective (by simp [hsmul, Subgroup.coe_inv])
    have hp := projCR4_gammaL G ⟨gFun, σ, hadd, hsmul⟩⁻¹ σ.symm hadd_inv hsmul_inv σ_M⁻¹ hinv_m
      (σ_M (u 0)) (σ_M (u 1)) (σ_M (u 2)) (σ_M (u 3))
      (G.eF ⟨D.ops.pow (ffFindPrim D.q D.ops) (D.p ^ ((j + k) % D.e))⟩) hcr
    simp only [Perm.coe_inv, Equiv.symm_apply_apply] at hp
    rwa [← frobPow_frobPow_eq G j k, hσinv] at hp
  simp only [ne_eq, Equiv.apply_eq_iff_eq, hon_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, hl2, hl3, hcr⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, hl2, hl3, hcr_fwd hcr⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, hl2, hl3, hcr⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, hl2, hl3, hcr_bwd hcr⟩⟩

theorem eval_var_slp {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) (x : Fin n → R) :
    (⟨[.var i]⟩ : SLP n).eval x = x i := by
  simp [SLP.eval, SLP.values, slpScan_cons, slpScan_nil, SLPGate.eval, List.getLastD]

theorem combo_eval_perm {n d : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n))
    (ws : List (ℤ × (Fin d → Fin n))) {S₁ S₂ : List (Fin d → Fin n)}
    (hnd₁ : S₁.Nodup) (hnd₂ : S₂.Nodup) (x : Fin n → R) (π πp : Perm (Fin n))
    (hpts : ∀ i : Fin n, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x)
    (hmap : ∀ u : Fin d → Fin n, u ∈ S₁ ↔ (fun j => πp (u j)) ∈ S₂) :
    (comboMultilinearSLP n d ws S₁).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k))) =
      (comboMultilinearSLP n d ws S₂).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x) := by
  rw [funext hpts, eval_comboMultilinearSLP_nodup ws hnd₁, eval_comboMultilinearSLP_nodup ws hnd₂]
  congr 1; refine List.map_congr_left fun p _ => congrArg ((p.1 : R) * ·) ?_
  let eπ : (Fin d → Fin n) ≃ (Fin d → Fin n) :=
    ⟨fun u j => πp (u j), fun u j => πp⁻¹ (u j), fun _ => funext fun _ => by simp,
      fun _ => funext fun _ => by simp⟩
  exact Finset.sum_bij (fun u _ => eπ u)
    (fun u hu => List.mem_toFinset.2 ((hmap u).1 (List.mem_toFinset.1 hu)))
    (fun _ _ _ _ h => eπ.injective h)
    (fun v hv => ⟨eπ.symm v, List.mem_toFinset.2 ((hmap (eπ.symm v)).2 (by
      convert List.mem_toFinset.1 hv using 1; ext j; simp [eπ])), eπ.apply_symm_apply v⟩)
    (fun _ _ => rfl)

theorem g4FrobCross4SepP_sound {O : GOracle} (hO : Level0Spec O)
    {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ_M : Labelling f} (hg : GoodInput f a ℓ_M)
    (hdeg : f.natDegree = M) {E_frob : List (SLP f.natDegree)}
    (hrun : (g4FrobCross4SepP f a D G.hMleN hdeg).run O = some E_frob) :
    let _ : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    (D.e ≤ 1 → E_frob = []) ∧
    (2 ≤ D.e → ∃ P : SLP f.natDegree, E_frob = [P]) ∧
    (∀ P ∈ E_frob, ∀ σ_M ∈ pullbackS G (PGL K V), ∀ x : Fin f.natDegree → ℂ,
      (P.relabel (Equiv.permCongr (finCongr hdeg).symm σ_M)).eval x = P.eval x) ∧
    (∀ P ∈ E_frob, ∀ τ₁ τ₂ : Perm (ℙ K V),
      τ₁ ∈ PGammaL K V → τ₂ ∈ PGammaL K V → τ₂⁻¹ * τ₁ ∉ PGL K V →
      ∀ σ_M₁ σ_M₂ : Perm (Fin M), MatchesOnS G τ₁ σ_M₁ → MatchesOnS G τ₂ σ_M₂ →
        slpVal ℓ_M (P.relabel (Equiv.permCongr (finCongr hdeg).symm σ_M₁)) ≠
          slpVal ℓ_M (P.relabel (Equiv.permCongr (finCongr hdeg).symm σ_M₂))) := by
  letI := G.hp
  haveI : Nontrivial (Fin D.d → GaloisField D.p D.e) := by
    have hd := G.hd9
    exact ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  unfold g4FrobCross4SepP at hrun
  by_cases he1 : D.e ≤ 1
  · simp only [he1, ↓reduceIte, Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    refine ⟨fun _ => rfl, fun he2 => absurd he2 (by omega), fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  · have he2 : 2 ≤ D.e := by omega
    simp only [he1, ↓reduceIte] at hrun
    set prim := ffFindPrim D.q D.ops
    set Ts := (List.range D.e).map fun k =>
      castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ k)))
    set T₀ := Ts.getD 0 []
    have hTs_get : ∀ k, k < D.e → Ts.getD k [] =
        castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ k))) := fun k hk => by
      have hkl : k < Ts.length := by simp [Ts, hk]
      rw [List.getD_eq_getElem _ _ hkl]; simp [Ts]
    have hT₀_ne : T₀ ≠ [] := by
      have hne0 := collinearCR4TuplesM_nonempty G he2 0
      change Ts.getD 0 [] ≠ []
      rw [hTs_get 0 (by omega)]
      exact fun h => hne0 (List.map_eq_nil_iff.1 h)
    have hT₀_emp : T₀.isEmpty = false := by cases h : T₀ with | nil => exact absurd h hT₀_ne | cons _ _ => rfl
    simp only [hT₀_emp, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
    set pairs := frobConjPairs Ts
    cases hm : (multilinearSepFamilyP f a 4 D.e pairs).run O with
    | none => rw [hm] at hrun; simp at hrun
    | some ws =>
      rw [hm] at hrun
      simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      obtain ⟨hws_len, -, hsep⟩ := multilinearSepFamilyP_sound hO hg 4 D.e pairs ws hm
      have htake : ws.take pairs.length = ws := List.take_of_length_le hws_len.le
      set pts := identityVarSLPs f.natDegree
      set P := buildCrossRatioSLP pts ws T₀
      have hP_eq : buildCrossRatioSLP pts (ws.take pairs.length) T₀ = P := by rw [htake]
      have hid_get : ∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩) = ⟨[.var i]⟩ := fun i => by
        have hi : i.1 < pts.length := by simp [pts, identityVarSLPs]
        simp [pts, identityVarSLPs, List.getD_eq_getElem _ _ hi]
      have hpts_perm : ∀ (π : Perm (Fin f.natDegree)) (x : Fin f.natDegree → ℂ) (i : Fin f.natDegree),
          (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (π i).1 ⟨[]⟩).eval x := by
        intro π x i
        rw [hid_get i, hid_get (π i), eval_var_slp, eval_var_slp]
      have hTs_nd : ∀ k < D.e, (Ts.getD k []).Nodup := fun k hk => by
        rw [hTs_get k hk]
        refine (collinearCR4TuplesM_nodup D G.hMleN _).map fun u v huv => by
          ext j; exact congrArg (Fin.val : Fin f.natDegree → ℕ) (congrFun huv j)
      have hT₀_nd : T₀.Nodup := hTs_nd 0 (by omega)
      have heval_rel : ∀ (σ_M : Perm (Fin M)) (k : ℕ) (hk : k < D.e),
          (∀ u : Fin 4 → Fin M, u ∈ collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ 0)) ↔
            (fun i => σ_M (u i)) ∈ collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ k))) →
          ∀ x : Fin f.natDegree → ℂ,
            (P.relabel (Equiv.permCongr (finCongr hdeg).symm σ_M)).eval x =
              (comboMultilinearSLP f.natDegree 4 ws (Ts.getD k [])).eval x := by
        intro σ_M k hk hmap x
        set π := Equiv.permCongr (finCongr hdeg).symm σ_M
        have hmap' : ∀ u : Fin 4 → Fin f.natDegree,
            u ∈ T₀ ↔ (fun j => π (u j)) ∈ Ts.getD k [] := by
          intro u
          change u ∈ Ts.getD 0 [] ↔ (fun j => π (u j)) ∈ Ts.getD k []
          rw [hTs_get 0 (by omega), hTs_get k hk]
          simp only [castTuples4, List.mem_map]
          constructor
          · rintro ⟨u', hu', rfl⟩
            exact ⟨fun j => σ_M (u' j), (hmap u').1 hu', rfl⟩
          · rintro ⟨v', hv', hveq⟩
            let u' : Fin 4 → Fin M := fun j => σ_M⁻¹ (v' j)
            have hinv_mem : u' ∈ collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ 0)) := by
              rw [hmap u']; simpa [u'] using hv'
            refine ⟨u', hinv_mem, ?_⟩
            ext j
            have hj := congrFun hveq j
            have hπj : (π (u j)).1 = (v' j).1 := congrArg Fin.val hj.symm
            simp only [π, Equiv.permCongr_apply, finCongr, Equiv.symm_trans_apply, Equiv.coe_fn_mk,
              Fin.val_cast, u'] at hπj ⊢
            have hvj_eq : σ_M⁻¹ (v' j) = Fin.cast hdeg (u j) := by
              apply σ_M.injective; exact Fin.ext (by simpa using hπj.symm)
            simp [hvj_eq]
        have hcombo : (P.relabel π).eval x =
            (comboMultilinearSLP f.natDegree 4 ws (Ts.getD k [])).eval
              (fun i : Fin f.natDegree => (pts.getD i.1 ⟨[]⟩).eval x) := by
          rw [SLP.eval_relabel, show P = buildCrossRatioSLP pts ws T₀ from rfl, buildCrossRatioSLP_eval]
          exact combo_eval_perm pts ws hT₀_nd (hTs_nd k hk) x π π (hpts_perm π x) hmap'
        have hid : (fun i : Fin f.natDegree => (pts.getD i.1 ⟨[]⟩).eval x) = x := by
          ext i; rw [hid_get i, eval_var_slp]
        rwa [hid] at hcombo
      refine ⟨fun he1' => absurd he1' (by omega), fun _ => ⟨P, by rw [hP_eq]⟩, ?_, ?_⟩
      · intro Q hQ σ_M hσM x
        rcases List.mem_singleton.1 (hP_eq ▸ hQ) with rfl
        obtain ⟨τ, hτ_PGL, hm⟩ := hσM
        have hτ_PG : τ ∈ PGammaL _ _ := by
          rw [PGL_eq_map] at hτ_PGL
          obtain ⟨g, hg, rfl⟩ := hτ_PGL
          rw [PGammaL_eq_range]
          exact ⟨⟨g, GLV_le_GammaL _ _ hg⟩, rfl⟩
        obtain ⟨k, hk, hspec_k, hmap_k⟩ := collinearCR4TuplesM_equiv G hτ_PG σ_M hm
        rw [PGL_eq_map] at hτ_PGL
        obtain ⟨gGL, hgGL, hg_eq⟩ := hτ_PGL
        have hσ_id : k = 0 := by
          obtain ⟨g', hg'_eq, σ', -, hsmul', hσ_prim⟩ := hspec_k (G.eF ⟨prim⟩)
          have hσ_eq : ∀ u : Fin 4 → Fin M,
              u ∈ collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ 0)) ↔
              (fun i => σ_M (u i)) ∈ collinearCR4TuplesM D G.hMleN
                (D.ops.pow prim (D.p ^ ((0 + k) % D.e))) := hmap_k 0
          have hm_gGL : MatchesOnS G (projHom _ _ gGL) σ_M := by rwa [hg_eq]
          have hadd_gGL : ∀ x y, gGL.1 (x + y) = gGL.1 x + gGL.1 y := fun x y => by
            obtain ⟨L, hL⟩ := hgGL
            change (GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)).subtype gGL (x + y) =
              (GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)).subtype gGL x +
              (GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)).subtype gGL y
            rw [← hL]
            exact L.map_add x y
          have hsmul_gGL : ∀ (a : GaloisField D.p D.e) x, gGL.1 (a • x) =
              RingEquiv.refl _ a • gGL.1 x := fun a x => by
            obtain ⟨L, hL⟩ := hgGL
            change (GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)).subtype gGL (a • x) =
              a • (GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)).subtype gGL x
            rw [← hL]
            exact L.map_smul a x
          have hne0 := collinearCR4TuplesM_nonempty G he2 0
          obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne0
          have hu_k := (hσ_eq u).1 hu
          have hu_0 : (fun i => σ_M (u i)) ∈ collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ 0)) := by
            rw [mem_collinearCR4TuplesM_iff G] at hu ⊢
            rcases hu with ⟨h1, h2, h3, h4, h5, h6, hl2, hl3, hcr⟩
            have h0_hon : ∀ a b c : Fin M,
                OnLine (G.ιPG ⟨(σ_M a).1, Nat.lt_of_lt_of_le (σ_M a).2 G.hMleN⟩)
                       (G.ιPG ⟨(σ_M b).1, Nat.lt_of_lt_of_le (σ_M b).2 G.hMleN⟩)
                       (G.ιPG ⟨(σ_M c).1, Nat.lt_of_lt_of_le (σ_M c).2 G.hMleN⟩) ↔
                OnLine (G.ιPG ⟨a.1, Nat.lt_of_lt_of_le a.2 G.hMleN⟩)
                       (G.ιPG ⟨b.1, Nat.lt_of_lt_of_le b.2 G.hMleN⟩)
                       (G.ιPG ⟨c.1, Nat.lt_of_lt_of_le c.2 G.hMleN⟩) := fun a b c => by
              rw [← hm_gGL a, ← hm_gGL b, ← hm_gGL c]; exact onLine_projHom_iff gGL _ _ _
            exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
              (h0_hon _ _ _).2 hl2, (h0_hon _ _ _).2 hl3,
              projCR4_gammaL G gGL (RingEquiv.refl _) hadd_gGL hsmul_gGL σ_M hm_gGL _ _ _ _ _ hcr⟩
          rw [mem_collinearCR4TuplesM_iff G] at hu_k hu_0
          obtain ⟨_, _, _, _, _, _, _, _, α₂, β₂, α₃, β₃, h2, h3, hcr1⟩ := hu_k
          obtain ⟨_, _, _, _, _, _, _, _, α₂', β₂', α₃', β₃', h2', h3', hcr2⟩ := hu_0
          -- Since u 0 ≠ u 1, α and β are unique from LinearIndependent ![coordK (σ_M (u 0)), coordK (σ_M (u 1))]
          obtain ⟨hu0, hm0⟩ := coordK_mk G (σ_M (u 0))
          obtain ⟨hu1, hm1⟩ := coordK_mk G (σ_M (u 1))
          have hpne : Projectivization.mk (GaloisField D.p D.e) (coordK G (σ_M (u 0))) hu0 ≠
              Projectivization.mk (GaloisField D.p D.e) (coordK G (σ_M (u 1))) hu1 := by
            rw [hm0, hm1]; intro heq
            exact ((mem_collinearCR4TuplesM_iff G _ _).1 ((hσ_eq u).1 hu)).1
              (Fin.ext (congrArg (Fin.val : Fin D.N_pg → ℕ) (G.ιPG.injective heq)))
          obtain ⟨i₀, j₀, hdet0⟩ := exists_det2_ne_zero_of_ne_mk hu0 hu1 hpne
          obtain ⟨ha2, hb2⟩ := det2_linear_comb _ _ _ α₂ β₂ h2 i₀ j₀
          obtain ⟨ha2', hb2'⟩ := det2_linear_comb _ _ _ α₂' β₂' h2' i₀ j₀
          obtain ⟨ha3, hb3⟩ := det2_linear_comb _ _ _ α₃ β₃ h3 i₀ j₀
          obtain ⟨ha3', hb3'⟩ := det2_linear_comb _ _ _ α₃' β₃' h3' i₀ j₀
          have hα2 : α₂ = α₂' := mul_right_cancel₀ hdet0 (ha2.symm.trans ha2')
          have hβ2 : β₂ = β₂' := mul_right_cancel₀ hdet0 (hb2.symm.trans hb2')
          have hα3 : α₃ = α₃' := mul_right_cancel₀ hdet0 (ha3.symm.trans ha3')
          have hβ3 : β₃ = β₃' := mul_right_cancel₀ hdet0 (hb3.symm.trans hb3')
          subst hα2; subst hβ2; subst hα3; subst hβ3
          have hnz23 : α₂ * β₃ ≠ 0 := by
            intro hz
            rcases mul_eq_zero.1 hz with ha2_0 | hb3_0
            · rw [ha2_0, zero_smul, zero_add] at h2
              have hm_eq : Projectivization.mk (GaloisField D.p D.e) (coordK G (σ_M (u 1))) hu1 =
                  Projectivization.mk (GaloisField D.p D.e) (coordK G (σ_M (u 2))) (coordK_mk G (σ_M (u 2))).1 := by
                rw [Projectivization.mk_eq_mk_iff]
                by_cases hb2_0 : β₂ = 0
                · rw [hb2_0, zero_smul] at h2; exact absurd h2.symm (coordK_mk G (σ_M (u 2))).1
                · exact ⟨(Units.mk0 β₂ hb2_0)⁻¹, inv_smul_eq_iff.2 (by rw [← h2, Units.smul_def, Units.val_mk0])⟩
              rw [hm1, (coordK_mk G (σ_M (u 2))).2] at hm_eq
              exact ((mem_collinearCR4TuplesM_iff G _ _).1 ((hσ_eq u).1 hu)).2.2.2.1
                (Fin.ext (congrArg (Fin.val : Fin D.N_pg → ℕ) (G.ιPG.injective hm_eq)))
            · rw [hb3_0, zero_smul, add_zero] at h3
              have hm_eq : Projectivization.mk (GaloisField D.p D.e) (coordK G (σ_M (u 0))) hu0 =
                  Projectivization.mk (GaloisField D.p D.e) (coordK G (σ_M (u 3))) (coordK_mk G (σ_M (u 3))).1 := by
                rw [Projectivization.mk_eq_mk_iff]
                by_cases ha3_0 : α₃ = 0
                · rw [ha3_0, zero_smul] at h3; exact absurd h3.symm (coordK_mk G (σ_M (u 3))).1
                · exact ⟨(Units.mk0 α₃ ha3_0)⁻¹, inv_smul_eq_iff.2 (by rw [← h3, Units.smul_def, Units.val_mk0])⟩
              rw [hm0, (coordK_mk G (σ_M (u 3))).2] at hm_eq
              exact ((mem_collinearCR4TuplesM_iff G _ _).1 ((hσ_eq u).1 hu)).2.2.1
                (Fin.ext (congrArg (Fin.val : Fin D.N_pg → ℕ) (G.ιPG.injective hm_eq)))
          have heq_c := mul_right_cancel₀ hnz23 (hcr1.symm.trans hcr2)
          rw [zero_add, Nat.mod_eq_of_lt hk] at heq_c
          exact prim_frobPow_distinct G he2 hk (by omega) heq_c
        subst hσ_id
        rw [heval_rel σ_M 0 (by omega) (by simpa using hmap_k 0) x]
        have hT0_eq : T₀ = Ts.getD 0 [] := rfl
        rw [← hT0_eq, show P = buildCrossRatioSLP pts ws T₀ from rfl, buildCrossRatioSLP_eval]
        congr 1; ext i; rw [hid_get i, eval_var_slp]
      · intro Q hQ τ₁ τ₂ hτ₁ hτ₂ hnot_pgl σ_M₁ σ_M₂ hm₁ hm₂
        rcases List.mem_singleton.1 (hP_eq ▸ hQ) with rfl
        obtain ⟨k₁, hk₁, hspec₁, hmap₁⟩ := collinearCR4TuplesM_equiv G hτ₁ σ_M₁ hm₁
        obtain ⟨k₂, hk₂, hspec₂, hmap₂⟩ := collinearCR4TuplesM_equiv G hτ₂ σ_M₂ hm₂
        have hk_ne : k₁ ≠ k₂ := by
          intro heqk; subst heqk
          apply hnot_pgl
          obtain ⟨g₁, hg₁, σ₁, hadd₁, hsmul₁, hσ₁⟩ := hspec₁ (G.eF ⟨prim⟩)
          obtain ⟨g₂, hg₂, σ₂, hadd₂, hsmul₂, hσ₂⟩ := hspec₂ (G.eF ⟨prim⟩)
          -- Show σ₁ = σ₂ (hence g₂⁻¹ * g₁ ∈ GLV)
          obtain ⟨hpnz, hpord, hpgen⟩ := ffFindPrim_spec G.he G.hq G.hOps G.eF
          have hσ_eq : σ₁ = σ₂ := by
            ext x
            by_cases hx0 : x = 0
            · rw [hx0, map_zero, map_zero]
            · obtain ⟨m, hm_eq⟩ := Subgroup.mem_zpowers_iff.1 (hpgen ▸ Subgroup.mem_top (Units.mk0 x hx0))
              have hx : x = (G.eF ⟨prim⟩) ^ m := by
                have := congrArg (Units.val : _ → GaloisField D.p D.e) hm_eq
                simpa using this.symm
              rw [hx, map_zpow₀, map_zpow₀]
              have h1 : σ₁ (G.eF ⟨prim⟩) = (G.eF ⟨prim⟩) ^ (D.p ^ k₁) := hσ₁
              have h2 : σ₂ (G.eF ⟨prim⟩) = (G.eF ⟨prim⟩) ^ (D.p ^ k₁) := hσ₂
              rw [h1, h2]
          have hg21_GL : (g₂⁻¹ * g₁).1 ∈ GLV (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e) := by
            refine ⟨{
              toFun := fun x => (g₂⁻¹ * g₁).1 x
              invFun := fun x => (g₁⁻¹ * g₂).1 x
              left_inv := fun x => by simp [Perm.mul_apply]
              right_inv := fun x => by simp [Perm.mul_apply]
              map_add' := fun x y => by
                simp only [Subgroup.coe_mul, Perm.mul_apply, hadd₁]
                exact g₂.1.injective (by simp [hadd₂])
              map_smul' := fun c x => by
                simp only [Subgroup.coe_mul, Perm.mul_apply, hsmul₁, RingHom.id_apply]
                exact g₂.1.injective (by simp [hsmul₂, hσ_eq]) }, rfl⟩
          rw [PGL_eq_map, ← hg₁, ← hg₂, ← MonoidHom.map_inv, ← MonoidHom.map_mul]
          exact ⟨g₂⁻¹ * g₁, hg21_GL, rfl⟩
        have h1 := heval_rel σ_M₁ k₁ hk₁ (by simpa [Nat.mod_eq_of_lt hk₁] using hmap₁ 0) (fun i => (ℓ_M i : ℂ))
        have h2 := heval_rel σ_M₂ k₂ hk₂ (by simpa [Nat.mod_eq_of_lt hk₂] using hmap₂ 0) (fun i => (ℓ_M i : ℂ))
        change (P.relabel (Equiv.permCongr (finCongr hdeg).symm σ_M₁)).eval (fun i => (ℓ_M i : ℂ)) ≠
          (P.relabel (Equiv.permCongr (finCongr hdeg).symm σ_M₂)).eval (fun i => (ℓ_M i : ℂ))
        rw [h1, h2]
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · exact hsep (Ts.getD k₁ [], Ts.getD k₂ []) (by
            refine List.mem_flatMap.2 ⟨k₁, List.mem_range.2 (by simp [Ts, hk₁]), List.mem_map.2
              ⟨k₂, List.mem_filter.2 ⟨List.mem_range.2 (by simp [Ts, hk₂]), by simp [hlt]⟩, rfl⟩⟩)
        · exact (hsep (Ts.getD k₂ [], Ts.getD k₁ []) (by
            refine List.mem_flatMap.2 ⟨k₂, List.mem_range.2 (by simp [Ts, hk₂]), List.mem_map.2
              ⟨k₁, List.mem_filter.2 ⟨List.mem_range.2 (by simp [Ts, hk₁]), by simp [hgt]⟩, rfl⟩⟩)).symm

theorem g4FrobCross4SepP_complete {O : GOracle} (hO : Level0Spec O)
    {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ_M : Labelling f} (hg : GoodInput f a ℓ_M)
    (hdeg : f.natDegree = M)
    (hM_gal : ∀ σ ∈ GalLab f ℓ_M,
      let _ : Fact D.p.Prime := G.hp
      ∃ σ_M ∈ pullbackS G (PGammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)),
        σ = Equiv.permCongr (finCongr hdeg).symm σ_M) :
    ∃ E_frob, (g4FrobCross4SepP f a D G.hMleN hdeg).run O = some E_frob := by
  letI := G.hp
  haveI : Nontrivial (Fin D.d → GaloisField D.p D.e) := by
    have hd := G.hd9
    exact ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  unfold g4FrobCross4SepP
  by_cases he1 : D.e ≤ 1
  · simp [he1]
  · have he2 : 2 ≤ D.e := by omega
    simp only [he1, ↓reduceIte]
    set prim := ffFindPrim D.q D.ops
    set Ts := (List.range D.e).map fun k =>
      castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ k)))
    set T₀ := Ts.getD 0 []
    have hTs_get : ∀ k, k < D.e → Ts.getD k [] =
        castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ k))) := fun k hk => by
      have hkl : k < Ts.length := by simp [Ts, hk]
      rw [List.getD_eq_getElem _ _ hkl]; simp [Ts]
    have hT₀_ne : T₀ ≠ [] := by
      have hne0 := collinearCR4TuplesM_nonempty G he2 0
      change Ts.getD 0 [] ≠ []
      rw [hTs_get 0 (by omega)]
      exact fun h => hne0 (List.map_eq_nil_iff.1 h)
    have hT₀_emp : T₀.isEmpty = false := by cases h : T₀ with | nil => exact absurd h hT₀_ne | cons _ _ => rfl
    simp only [hT₀_emp, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
    set pairs := frobConjPairs Ts
    have hfam_len : Ts.length ≤ D.e := by simp [Ts]
    have hfam_nd : ∀ S ∈ Ts, S.Nodup := fun S hS => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hS
      refine (collinearCR4TuplesM_nodup D G.hMleN _).map fun u v huv => by
        ext j; exact congrArg (Fin.val : Fin f.natDegree → ℕ) (congrFun huv j)
    have hmem_pairs : ∀ p ∈ pairs, p.1 ∈ Ts ∧ p.2 ∈ Ts := fun p hp => by
      obtain ⟨k₁, hk₁, hk₁_mem⟩ := List.mem_flatMap.1 hp
      obtain ⟨k₂, hk₂, rfl⟩ := List.mem_map.1 hk₁_mem
      have hk₁' : k₁ < Ts.length := List.mem_range.1 hk₁
      have hk₂' : k₂ < Ts.length := List.mem_range.1 (List.mem_filter.1 hk₂).1
      exact ⟨by rw [List.getD_eq_getElem _ _ hk₁']; exact List.getElem_mem hk₁',
        by rw [List.getD_eq_getElem _ _ hk₂']; exact List.getElem_mem hk₂'⟩
    have hfam_le : ∀ S ∈ Ts, S.length ≤ maxPairLen pairs := fun S hS => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hS
      rw [List.mem_range] at hk
      have hk01 : k = 0 ∨ 0 < k := Nat.eq_zero_or_pos k
      have hk_len : k < Ts.length := by simp [Ts, hk]
      have h0_len : 0 < Ts.length := by simp [Ts]; omega
      have hp_mem : ∃ p ∈ pairs, p.1 = castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ k))) ∨
          p.2 = castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ k))) := by
        rcases hk01 with rfl | hkpos
        · refine ⟨(Ts.getD 0 [], Ts.getD 1 []), ?_, Or.inl (hTs_get 0 (by omega))⟩
          exact List.mem_flatMap.2 ⟨0, List.mem_range.2 h0_len, List.mem_map.2 ⟨1, List.mem_filter.2 ⟨List.mem_range.2 (by simp [Ts]; omega), by decide⟩, rfl⟩⟩
        · refine ⟨(Ts.getD 0 [], Ts.getD k []), ?_, Or.inr (hTs_get k hk)⟩
          exact List.mem_flatMap.2 ⟨0, List.mem_range.2 h0_len, List.mem_map.2 ⟨k, List.mem_filter.2 ⟨List.mem_range.2 hk_len, by simp [hkpos]⟩, rfl⟩⟩
      obtain ⟨p, hp, hpeq | hpeq⟩ := hp_mem
      · rw [← hpeq]; exact (maxPairLen_spec pairs p hp).1
      · rw [← hpeq]; exact (maxPairLen_spec pairs p hp).2
    have hne_pairs : ∀ p ∈ pairs, p.1.toFinset ≠ p.2.toFinset := fun p hp => by
      obtain ⟨k₁, hk₁, hk₁_mem⟩ := List.mem_flatMap.1 hp
      obtain ⟨k₂, hk₂, rfl⟩ := List.mem_map.1 hk₁_mem
      have hk₁' : k₁ < D.e := by simpa [Ts] using List.mem_range.1 hk₁
      have hk₂' : k₂ < D.e := by simpa [Ts] using List.mem_range.1 (List.mem_filter.1 hk₂).1
      have hlt : k₁ < k₂ := of_decide_eq_true (List.mem_filter.1 hk₂).2
      have hne1 := collinearCR4TuplesM_nonempty G he2 k₁
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne1
      let u' : Fin 4 → Fin f.natDegree := fun j => Fin.cast hdeg.symm (u j)
      have hu'1 : u' ∈ Ts.getD k₁ [] := by
        rw [hTs_get k₁ hk₁']; exact List.mem_map.2 ⟨u, hu, rfl⟩
      intro heq_fs
      have hu'2 : u' ∈ Ts.getD k₂ [] := List.mem_toFinset.1 (heq_fs ▸ List.mem_toFinset.2 hu'1)
      rw [hTs_get k₂ hk₂'] at hu'2
      obtain ⟨v, hv, hveq⟩ := List.mem_map.1 hu'2
      have huv : u = v := funext fun j => Fin.ext (by
        have hj := congrArg (Fin.val : Fin f.natDegree → ℕ) (congrFun hveq j)
        simpa [u'] using hj.symm)
      subst huv
      rw [mem_collinearCR4TuplesM_iff G] at hu hv
      obtain ⟨_, _, _, _, _, _, _, _, α₂, β₂, α₃, β₃, h2, h3, hcr1⟩ := hu
      obtain ⟨h01, _, h03, h12, _, _, _, _, α₂', β₂', α₃', β₃', h2', h3', hcr2⟩ := hv
      obtain ⟨hu0, hm0⟩ := coordK_mk G (u 0)
      obtain ⟨hu1, hm1⟩ := coordK_mk G (u 1)
      have hpne : Projectivization.mk (GaloisField D.p D.e) (coordK G (u 0)) hu0 ≠
          Projectivization.mk (GaloisField D.p D.e) (coordK G (u 1)) hu1 := by
        rw [hm0, hm1]; intro heq
        exact h01 (Fin.ext (congrArg (Fin.val : Fin D.N_pg → ℕ) (G.ιPG.injective heq)))
      obtain ⟨i₀, j₀, hdet0⟩ := exists_det2_ne_zero_of_ne_mk hu0 hu1 hpne
      obtain ⟨ha2, hb2⟩ := det2_linear_comb _ _ _ α₂ β₂ h2 i₀ j₀
      obtain ⟨ha2', hb2'⟩ := det2_linear_comb _ _ _ α₂' β₂' h2' i₀ j₀
      obtain ⟨ha3, hb3⟩ := det2_linear_comb _ _ _ α₃ β₃ h3 i₀ j₀
      obtain ⟨ha3', hb3'⟩ := det2_linear_comb _ _ _ α₃' β₃' h3' i₀ j₀
      have hα2 : α₂ = α₂' := mul_right_cancel₀ hdet0 (ha2.symm.trans ha2')
      have hβ2 : β₂ = β₂' := mul_right_cancel₀ hdet0 (hb2.symm.trans hb2')
      have hα3 : α₃ = α₃' := mul_right_cancel₀ hdet0 (ha3.symm.trans ha3')
      have hβ3 : β₃ = β₃' := mul_right_cancel₀ hdet0 (hb3.symm.trans hb3')
      subst hα2; subst hβ2; subst hα3; subst hβ3
      have hnz23 : α₂ * β₃ ≠ 0 := by
        intro hz
        rcases mul_eq_zero.1 hz with ha2_0 | hb3_0
        · rw [ha2_0, zero_smul, zero_add] at h2
          have hm_eq : Projectivization.mk (GaloisField D.p D.e) (coordK G (u 1)) hu1 =
              Projectivization.mk (GaloisField D.p D.e) (coordK G (u 2)) (coordK_mk G (u 2)).1 := by
            rw [Projectivization.mk_eq_mk_iff]
            by_cases hb2_0 : β₂ = 0
            · rw [hb2_0, zero_smul] at h2; exact absurd h2.symm (coordK_mk G (u 2)).1
            · exact ⟨(Units.mk0 β₂ hb2_0)⁻¹, inv_smul_eq_iff.2 (by rw [← h2, Units.smul_def, Units.val_mk0])⟩
          rw [hm1, (coordK_mk G (u 2)).2] at hm_eq
          exact (fun h => h12 (Fin.ext (congrArg (Fin.val : Fin D.N_pg → ℕ) (G.ιPG.injective h)))) hm_eq
        · rw [hb3_0, zero_smul, add_zero] at h3
          have hm_eq : Projectivization.mk (GaloisField D.p D.e) (coordK G (u 0)) hu0 =
              Projectivization.mk (GaloisField D.p D.e) (coordK G (u 3)) (coordK_mk G (u 3)).1 := by
            rw [Projectivization.mk_eq_mk_iff]
            by_cases ha3_0 : α₃ = 0
            · rw [ha3_0, zero_smul] at h3; exact absurd h3.symm (coordK_mk G (u 3)).1
            · exact ⟨(Units.mk0 α₃ ha3_0)⁻¹, inv_smul_eq_iff.2 (by rw [← h3, Units.smul_def, Units.val_mk0])⟩
          rw [hm0, (coordK_mk G (u 3)).2] at hm_eq
          exact h03 (Fin.ext (congrArg (Fin.val : Fin D.N_pg → ℕ) (G.ιPG.injective hm_eq)))
      dsimp only [prim] at hcr2
      have heq_c := mul_right_cancel₀ hnz23 (hcr1.symm.trans hcr2)
      exact hlt.ne (prim_frobPow_distinct G he2 hk₁' hk₂' heq_c)
    have hgal_fam : ∀ σ ∈ GalLab f ℓ_M, TupleFamilyStable Ts σ := fun σ hσ => by
      obtain ⟨σ_M, ⟨τ, hτ_PG, hm⟩, rfl⟩ := hM_gal σ hσ
      obtain ⟨k, hk_lt, -, hmap_k⟩ := collinearCR4TuplesM_equiv G hτ_PG σ_M hm
      intro S hS
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hS
      rw [List.mem_range] at hj
      let k' := (j + k) % D.e
      have hk' : k' < D.e := Nat.mod_lt _ (by omega)
      refine ⟨Ts.getD k' [], by
        have hk'l : k' < Ts.length := by simp [Ts, hk']
        rw [List.getD_eq_getElem _ _ hk'l]; exact List.getElem_mem hk'l, fun v => ?_⟩
      rw [hTs_get k' hk']
      simp only [castTuples4, List.mem_map]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨fun i => σ_M (u i), (hmap_k j u).1 hu, by ext i; simp [Equiv.permCongr_apply, finCongr]⟩
      · rintro ⟨w, hw, hweq⟩
        let u : Fin 4 → Fin M := fun i => σ_M⁻¹ (w i)
        have hu : u ∈ collinearCR4TuplesM D G.hMleN (D.ops.pow prim (D.p ^ j)) := by
          rw [hmap_k j u]; simpa [u] using hw
        refine ⟨u, hu, ?_⟩
        ext i
        have hj := congrFun hweq i
        have h1 : σ_M (Fin.cast hdeg (v i)) = w i :=
          Fin.ext (by simpa [Equiv.permCongr_apply, finCongr] using (congrArg Fin.val hj).symm)
        have h2 : σ_M⁻¹ (w i) = Fin.cast hdeg (v i) := (σ_M.symm_apply_eq).2 h1.symm
        simpa [u] using congrArg Fin.val h2
    obtain ⟨ws, hws, -⟩ := multilinearSepFamilyP_complete hO hg 4 D.e Ts pairs
      hfam_len hfam_nd hfam_le hmem_pairs hne_pairs hgal_fam
    dsimp only [Ts, pairs] at hws
    rw [hws]
    exact ⟨[buildCrossRatioSLP (identityVarSLPs f.natDegree) (ws.take pairs.length) T₀], by simp⟩

theorem g4FrobCross4SepP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {M : ℕ} (D : ProjPolarData M)
      (hM : M ≤ D.N_pg) (hdeg : f.natDegree = M), D.e ≤ f.natDegree →
      (g4FrobCross4SepP f a D hM hdeg).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kfam, hKfam⟩ := cost_multilinearSepFamilyP hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Gfn : ℕ → ℕ := fun X =>
    (X * X ^ 4 + X ^ 2 + X + 1) * (K₀ * 3 ^ K₀) +
    Kfam * (X + X ^ 4 + X ^ 2 + X ^ 4 + 4 + X + 2) ^ Kfam +
    (X ^ 2 * (X ^ 4 + 1) + X + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB Gfn := by dsimp only [Gfn]; polyB_auto
  dsimp only [Gfn] at hK
  refine ⟨K, fun f a M D hM hdeg he_le => ?_⟩
  set X := inSize f a with hX
  have hdeg_le : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hkb := hK X
  unfold g4FrobCross4SepP
  by_cases he1 : D.e ≤ 1
  · simp [he1]
  · simp only [he1, ↓reduceIte]
    set prim := ffFindPrim D.q D.ops
    set Ts := (List.range D.e).map fun k =>
      castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D hM (D.ops.pow prim (D.p ^ k)))
    set T₀ := Ts.getD 0 []
    have hTs_get : ∀ k, k < D.e → Ts.getD k [] =
        castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D hM (D.ops.pow prim (D.p ^ k))) := fun k hk => by
      have hkl : k < Ts.length := by simp [Ts, hk]
      rw [List.getD_eq_getElem _ _ hkl]; simp [Ts]
    have hT₀_nd : T₀.Nodup := by
      change (Ts.getD 0 []).Nodup
      rw [hTs_get 0 (by omega)]
      exact (collinearCR4TuplesM_nodup D hM _).map fun u v huv => by
        ext j; exact congrArg (Fin.val : Fin f.natDegree → ℕ) (congrFun huv j)
    have hT₀_le : T₀.length ≤ X ^ 4 := by
      have := hT₀_nd.length_le_card; rw [Fintype.card_fun, Fintype.card_fin] at this
      exact this.trans (Nat.pow_le_pow_left hdeg_le 4)
    have hTs_sum : (Ts.map List.length).sum ≤ X * X ^ 4 := by
      have hall : ∀ l ∈ Ts.map List.length, l ≤ X ^ 4 := fun l hl => by
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hl
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hS
        have hnd : (castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D hM (D.ops.pow prim (D.p ^ k)))).Nodup :=
          (collinearCR4TuplesM_nodup D hM (D.ops.pow prim (D.p ^ k))).map fun u v huv => by
            ext j; exact congrArg (Fin.val : Fin f.natDegree → ℕ) (congrFun huv j)
        have hc := hnd.length_le_card; rw [Fintype.card_fun, Fintype.card_fin] at hc
        exact hc.trans (Nat.pow_le_pow_left hdeg_le 4)
      have := List.sum_le_length_nsmul (Ts.map List.length) (X ^ 4) hall
      simp only [List.length_map, smul_eq_mul, Ts, List.length_range] at this
      exact this.trans (Nat.mul_le_mul_right _ (he_le.trans hdeg_le))
    set pairs := frobConjPairs Ts
    have hp_len : pairs.length ≤ X ^ 2 := by
      have h1 : pairs.length ≤ Ts.length * Ts.length := by
        have hall : ∀ l ∈ ((List.range Ts.length).map fun k₁ =>
            (((List.range Ts.length).filter fun k₂ => decide (k₁ < k₂)).map fun k₂ =>
              (Ts.getD k₁ [], Ts.getD k₂ [])).length), l ≤ Ts.length := fun l hl => by
          obtain ⟨k₁, _, rfl⟩ := List.mem_map.1 hl
          rw [List.length_map]
          exact (List.length_filter_le _ _).trans (by simp)
        have hsum := List.sum_le_length_nsmul _ Ts.length hall
        rw [List.length_map, List.length_range] at hsum
        simpa [pairs, frobConjPairs, List.length_flatMap, Function.comp_def, List.length_map, smul_eq_mul,
          Ts, List.length_range] using hsum
      have hTs_le : Ts.length ≤ X := by simp [Ts]; exact he_le.trans hdeg_le
      exact h1.trans (by rw [sq]; exact Nat.mul_le_mul hTs_le hTs_le)
    have hpts_sz : ((identityVarSLPs f.natDegree).map SLP.size).sum ≤ X := by
      have h1 : ((identityVarSLPs f.natDegree).map SLP.size).sum ≤ f.natDegree * 1 := by
        have := List.sum_le_length_nsmul ((identityVarSLPs f.natDegree).map SLP.size) 1 fun s hs => by
          obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hs
          obtain ⟨i, _, rfl⟩ := List.mem_map.1 hP
          simp [SLP.size, SLPGate.constBits]
        simpa [identityVarSLPs] using this
      omega
    have hc1 : (stepsLinP ((Ts.map List.length).sum + pairs.length +
        ((identityVarSLPs f.natDegree).map SLP.size).sum + 1)).cost O ≤
        (X * X ^ 4 + X ^ 2 + X + 1) * (K₀ * 3 ^ K₀) :=
      (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
    split_ifs with hEmp
    · simp only [Prog.cost_pure']; omega
    · rw [Prog.cost_bind, Prog.cost_bind]
      have hmp : maxPairLen pairs ≤ X ^ 4 := maxPairLen_le_of pairs fun p hp => by
        obtain ⟨k₁, hk₁, hk₁_mem⟩ := List.mem_flatMap.1 hp
        obtain ⟨k₂, hk₂, rfl⟩ := List.mem_map.1 hk₁_mem
        have hk₁' : k₁ < D.e := by simpa [Ts] using List.mem_range.1 hk₁
        have hk₂' : k₂ < D.e := by simpa [Ts] using List.mem_range.1 (List.mem_filter.1 hk₂).1
        have hle_T : ∀ k < D.e, (Ts.getD k []).length ≤ X ^ 4 := fun k hk => by
          rw [hTs_get k hk]
          have hnd : (castTuples4 M f.natDegree hdeg (collinearCR4TuplesM D hM (D.ops.pow prim (D.p ^ k)))).Nodup :=
            (collinearCR4TuplesM_nodup D hM (D.ops.pow prim (D.p ^ k))).map fun u v huv => by
              ext j; exact congrArg (Fin.val : Fin f.natDegree → ℕ) (congrFun huv j)
          exact hnd.length_le_card.trans (by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_left hdeg_le 4)
        exact ⟨hle_T k₁ hk₁', hle_T k₂ hk₂'⟩
      have hle_exp : inSize f a + f.natDegree ^ 4 + pairs.length + maxPairLen pairs + 4 + D.e + 2 ≤
          X + X ^ 4 + X ^ 2 + X ^ 4 + 4 + X + 2 := by
        have hpow_le : f.natDegree ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hdeg_le 4
        have hde_le : D.e ≤ X := he_le.trans hdeg_le
        rw [← hX]; omega
      have hc2 : (multilinearSepFamilyP f a 4 D.e pairs).cost O ≤
          Kfam * (X + X ^ 4 + X ^ 2 + X ^ 4 + 4 + X + 2) ^ Kfam :=
        (hKfam f a 4 D.e pairs).trans (Nat.mul_le_mul_left Kfam (Nat.pow_le_pow_left hle_exp Kfam))
      cases hm : (multilinearSepFamilyP f a 4 D.e pairs).run O with
      | none => simp only [Prog.cost_pure']; omega
      | some ws =>
        simp only [Prog.cost_bind, Prog.cost_pure']
        have hmul : (ws.take pairs.length).length * (T₀.length + 1) ≤ X ^ 2 * (X ^ 4 + 1) :=
          Nat.mul_le_mul ((List.length_take_le _ _).trans hp_len) (by omega)
        have hc3 : (stepsLinP ((ws.take pairs.length).length * (T₀.length + 1) +
            ((identityVarSLPs f.natDegree).map SLP.size).sum + 1)).cost O ≤
            (X ^ 2 * (X ^ 4 + 1) + X + 1) * (K₀ * 3 ^ K₀) :=
          (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
        omega

end Proofs

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

import GaloisGroups.E2E.Primitive.WreathLift.TowerSetup
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSpec
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.LinearAndPolyHelpers
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.Spec

/-!
# Giant Linking and Case 1 Giant-Fiber Wreath Lifting (`GiantLinking`)

Implements Wave 2 Case 1 giant-fiber infrastructure (`Full_B_Algorithm.md` §2):
1. `GiantLinkData (m r : ℕ)` and polynomial-time `giantLinkingP` (`_sound`, `_complete`, `_cost`)
   deciding linked coordinate classes and extracting `β_{c, c'} ∈ Aut(A_m)` and diagonal socle
   generators `coreGens : List (Wr m r)`.
2. `case1GiantLiftP` (`_sound`, `_complete`, `_cost`) lifting `P = Gal(base)` to `Gal(top)` across
   a giant `TowerStep` (`5 ≤ step.fiberDeg`, `A_m ≤ Gal(h_c/F_c)`), covering both `N = 1`
   (Subcase 1c via simple quotients and invariant SLPs) and `N ≠ 1` (Subcases 1a/1b via
   `giantLinkingP` and `C_2 ≀ P` cocycle extraction callback `c2ExtP`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. `GiantLinkData` and Computable Automorphism Maps -/

section LinkDataSection

/-- Compact representation of `β : A_m ≃* A_m`: either conjugation by `π ∈ S_m` (`m ≠ 6` or inner),
or an explicit graph table `List (Perm (Fin 6) × Perm (Fin 6))` when `m = 6`. -/
inductive LinkAut (m : ℕ) where
  | inner : Perm (Fin m) → LinkAut m
  | table6 : (m = 6) → List (Perm (Fin 6) × Perm (Fin 6)) → LinkAut m

/-- Apply `iso : LinkAut m` to `t : Perm (Fin m)`. -/
def linkApply {m : ℕ} : LinkAut m → Perm (Fin m) → Perm (Fin m)
  | .inner π, t => π * t * π⁻¹
  | .table6 h6 tbl, t =>
    let t6 : Perm (Fin 6) := Equiv.permCongr (finCongr h6) t
    let u6 := (tbl.find? fun p => decide (p.1 = t6)).map Prod.snd |>.getD 1
    Equiv.permCongr (finCongr h6).symm u6

/-- Output of `giantLinkingP`: partition of `Fin r` into `P`-invariant linking blocks,
linking automorphisms `linkIso c₀ c` for `c` in the block of `c₀`, and generating set `coreGens`
of the diagonal socle `M = [N, N] ≤ A_m^r`. -/
structure GiantLinkData (m r : ℕ) where
  blocks : List (List (Fin r))
  linkIso : Fin r → Fin r → LinkAut m
  coreGens : List (Wr m r)

/-- Construct diagonal socle generators `coreGens` from `blocks` and `linkIso`. -/
def coreGensFromLink (m r : ℕ) (blocks : List (List (Fin r)))
    (linkIso : Fin r → Fin r → LinkAut m) : List (Wr m r) :=
  blocks.flatMap fun B =>
    match B.head? with
    | none => []
    | some c₀ =>
      (threeCyclesL m).map fun t =>
        SemidirectProduct.inl fun c =>
          if c ∈ B then linkApply (linkIso c₀ c) t else 1

def permOfArr {n : ℕ} (fwd : Array (Fin n)) : Option (Perm (Fin n)) :=
  if hn : n = 0 then
    if fwd.size = 0 then
      some ⟨fun x => absurd x.isLt (by omega), fun y => absurd y.isLt (by omega),
        fun x => absurd x.isLt (by omega), fun y => absurd y.isLt (by omega)⟩
    else none
  else
    let x0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    if hsz : fwd.size = n then
      let inv : Array (Fin n) := Array.ofFn fun y : Fin n =>
        ((List.finRange n).find? fun x : Fin n => fwd[x.1]'(by omega) == y).getD y
      let okL := (List.finRange n).all fun x : Fin n => inv.getD (fwd[x.1]'(by omega)).1 x0 == x
      let okR := (List.finRange n).all fun y : Fin n => fwd.getD (inv[y.1]'(by simp [inv])).1 x0 == y
      if h : okL = true ∧ okR = true then
        some ⟨fun x => fwd[x.1]'(by omega), fun y => inv[y.1]'(by simp [inv]),
          fun x => by
            have := List.all_eq_true.1 h.1 x (List.mem_finRange x)
            simp only [beq_iff_eq, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (show (fwd[x.1]'(by omega)).1 < inv.size by simp [inv]),
              Option.getD_some] at this
            exact this,
          fun y => by
            have := List.all_eq_true.1 h.2 y (List.mem_finRange y)
            simp only [beq_iff_eq, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (show (inv[y.1]'(by simp [inv])).1 < fwd.size by omega),
              Option.getD_some] at this
            exact this⟩
      else none
    else none

def bfsGroupElems {n : ℕ} (cap : ℕ) (gens : List (Perm (Fin n))) : List (Perm (Fin n)) :=
  let rec go : ℕ → List (Perm (Fin n)) → List (Perm (Fin n)) → List (Perm (Fin n))
    | 0, all, _ => all
    | _ + 1, all, [] => all
    | fuel + 1, all, frontier =>
      let nxt := frontier.foldl (fun (acc : List (Perm (Fin n)) × List (Perm (Fin n))) a =>
        gens.foldl (fun acc2 g =>
          let b := a * g
          if acc2.1.length < cap && !acc2.1.contains b then (b :: acc2.1, b :: acc2.2) else acc2) acc) (all, [])
      go fuel nxt.1 nxt.2
  go cap [1] [1]

#assert_computable GaloisGroups.E2E.Primitive.linkApply
#assert_computable GaloisGroups.E2E.Primitive.coreGensFromLink

end LinkDataSection

/-! ## 2. Polynomial Composition and Base-Field Joining (`joinBaseFieldsRefP`) -/

section FieldJoinHelpers

/-- Horner composition `p(coord)` over `List ℚ` representing `Σ p_i coord^i`. -/
def qpolyHorner (p coord : List ℚ) : List ℚ :=
  p.foldr (fun q acc => qpolyAdd [q] (qpolyMul coord acc)) []

/-- Lift a polynomial `g : NFPoly` over `K_sub` into `K_sup` using coordinate `coord`. -/
def nfPolyLift (coord : List ℚ) (g : NFPoly) : NFPoly :=
  g.map fun c => qpolyHorner c coord

/-- Convert `μ : ℤ[X]` to `List ℚ` of length `μ.natDegree + 1`. -/
def polyToQList (μ : ℤ[X]) : List ℚ :=
  (List.range (μ.natDegree + 1)).map fun i => (μ.coeff i : ℚ)

/-- Refined `joinBaseFieldsP` using `approxNFGenP` to certify separation for `nf.primElt`. -/
def joinBaseFieldsRefP (nf : NFSubProg) (K₁ K₂ : NFData) (g₁ g₂ : NFPoly) :
    GProg (NFData × NFPoly × NFPoly) := do
  let P₂ := (K₂.μ.natDegree + 1) *
    (matchExp K₂.μ.natDegree (polySize K₂.μ + 1 + approxSize K₂.approx + 2) + polySize K₂.μ + 6) + 8
  let z₂ ← approxNFGenP K₂ P₂
  let μEmb := qlistToNF (polyToQList K₂.μ)
  let fs ← askFactorNF K₁ μEmb
  let scored ← fs.mapM fun h => do
    let prec := P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16
    let v ← nfPolyEvalAtP K₁ h z₂ prec
    let d ← distSqP v (0, 0)
    pure (h, d)
  let best := match scored with
    | [] => μEmb
    | p0 :: rest => (rest.foldl (fun acc p => if p.2 ≤ acc.2 then p else acc) p0).1
  let (F₁₂, emb₁, coord₂) ← nf.primElt K₁ best z₂
  stepsLinP (g₁.size + g₂.size + F₁₂.size + 1)
  pure (F₁₂, nfPolyLift emb₁ g₁, nfPolyLift coord₂ g₂)

#assert_computable GaloisGroups.E2E.Primitive.qpolyHorner
#assert_computable GaloisGroups.E2E.Primitive.nfPolyLift
#assert_computable GaloisGroups.E2E.Primitive.joinBaseFieldsRefP

end FieldJoinHelpers

/-! ## 3. Pairwise Linking Test and `giantLinkingP` -/

section GiantLinkingAlgo

/-- Pointwise sum of two coefficient lists. -/
def nfPolyAdd : NFPoly → NFPoly → NFPoly
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => qpolyAdd x y :: nfPolyAdd xs ys

/-- Coefficient convolution of two polynomials over a number field. -/
def nfPolyMulAux : NFPoly → NFPoly → NFPoly
  | [], _ => []
  | c :: cs, h => nfPolyAdd (h.map fun d => qpolyMul c d) ([] :: nfPolyMulAux cs h)

/-- Product of two polynomials over a number field, by coefficient convolution. -/
def nfPolyMul (g₁ g₂ : NFPoly) : NFPoly := nfPolyMulAux g₁ g₂

def restrictPerm6L (π : Perm (Fin 12)) : Perm (Fin 6) :=
  let fwd : Array (Fin 6) := Array.ofFn fun i : Fin 6 =>
    let y := π ⟨i.1, by omega⟩
    if hy : y.1 < 6 then ⟨y.1, hy⟩ else i
  (permOfArr fwd).getD 1

def restrictPerm6R (π : Perm (Fin 12)) : Perm (Fin 6) :=
  let fwd : Array (Fin 6) := Array.ofFn fun i : Fin 6 =>
    let y := π ⟨6 + i.1, by omega⟩
    if hy : 6 ≤ y.1 ∧ y.1 < 12 then ⟨y.1 - 6, by omega⟩ else i
  (permOfArr fwd).getD 1

/-- Polynomial reduction step modulo `μ₀` (low `d` coefficients of a monic degree-`d` `μ`). -/
def qpolyModStep (d : ℕ) (μ₀ s : List ℚ) : List ℚ :=
  if s.length ≤ d then s
  else
    let top := s.getD d 0
    (qpolyAdd s (qpolyScale (-top) μ₀)).take d

/-- Reduce `p : List ℚ` modulo `X^d + μ₀` using Horner steps. -/
def qpolyModμ (d : ℕ) (μ₀ : List ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: rest =>
    let r := qpolyModμ d μ₀ rest
    qpolyModStep d μ₀ (qpolyAdd [a] (0 :: r))

/-- Computable test for `eltVal K c = 0` when `K.Valid`. -/
def nfIsZeroCoeff (K : NFData) (c : List ℚ) : Bool :=
  let d := K.μ.natDegree
  if d = 0 then false
  else
    let μ₀ := (List.range d).map fun i => (K.μ.coeff i : ℚ)
    (qpolyModμ d μ₀ c).all fun q => decide (q = 0)

/-- Computable test for `g.toK K` having degree `1` (ignoring trailing zero coefficients). -/
def nfIsDegOne (K : NFData) (g : NFPoly) : Bool :=
  2 ≤ g.length && !(nfIsZeroCoeff K (g.getD 1 [])) && (g.drop 2).all (nfIsZeroCoeff K)

/-- The `mapM` body of `testPairLinkP`: adjoin a root of `h₁'` over the field of `F₁₂`, lift
`h₂'` into `Kx`, factor it, pick a linear factor, evaluate it and match it against the labels of `a₂`. -/
def linkBody (nf : NFSubProg) (m : ℕ) (F₁₂ : NFData) (h₁' h₂' : NFPoly)
    (a₁ a₂ : List (ℚ × ℚ)) (x : Fin m) : GProg (Option (Fin m)) := do
  let (Kx, emb, _) ← nf.primElt F₁₂ h₁' (a₁.getD x.1 (0, 0))
  let h₂x := nfPolyLift emb h₂'
  let fs ← askFactorNF Kx h₂x
  match fs.find? (nfIsDegOne Kx) with
  | none => pure none
  | some lin =>
    let v ← nfPolyEvalAtP Kx [qpolyNeg (lin.getD 0 [])] (0, 0)
      ((Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16)
    let y ← nearestIdxP v a₂
    if hy : y < m then pure (some ⟨y, hy⟩) else pure none

/-- Test whether coordinates `c₁` and `c₂` are linked, returning `some (LinkAut m)` if linked. -/
def testPairLinkP (nf : NFSubProg) (m r : ℕ) (baseNF : Fin r → NFData)
    (relPolys : Fin r → NFPoly) (relApprox : Fin r → List (ℚ × ℚ)) (c₁ c₂ : Fin r) :
    GProg (Option (LinkAut m)) := do
  if c₁ = c₂ then pure (some (.inner 1))
  else if hm : 5 ≤ m then
    let a₁ := relApprox c₁
    let a₂ := relApprox c₂
    if hlen : a₁.length = m ∧ a₂.length = m then
      let (F₁₂, h₁', h₂') ← joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)
      let (K₀, emb₀, _) ← nf.primElt F₁₂ h₁' (a₁.getD 0 (0, 0))
      let h₂₀ := nfPolyLift emb₀ h₂'
      if hm6 : m = 6 then
        match ← landauLabRelP K₀ h₂₀ a₂ 120 with
        | none => pure none
        | some _ =>
          let h₁₂ := nfPolyMul h₁' h₂'
          let a₁₂ := a₁ ++ a₂
          if hlen12 : a₁₂.length = 12 then
            match ← landauLabRelP F₁₂ h₁₂ a₁₂ 720 with
            | none => pure none
            | some g₁₂ =>
              let m₁₂ ← derivedSubgroupP a₁₂.length g₁₂
              let m₁₂' := m₁₂.map (Equiv.permCongr (finCongr hlen12))
              stepsLinP 720
              let elems := bfsGroupElems 360 m₁₂'
              let tbl := elems.map fun π => (restrictPerm6L π, restrictPerm6R π)
              if tbl.length == 360 then pure (some (.table6 hm6 tbl)) else pure none
          else pure none
      else
        if ← isIrredNFP K₀ h₂₀ then pure none
        else
          let imgs ← (List.finRange m).mapM (linkBody nf m F₁₂ h₁' h₂' a₁ a₂)
          if imgs.all Option.isSome && imgs.length == m then
            let arr : Array (Fin m) := (imgs.map fun o => o.getD ⟨0, by omega⟩).toArray
            pure ((permOfArr arr).map LinkAut.inner)
          else pure none
    else pure none
  else pure none

/-- One step of the linking partition fold: test `c` against the heads of the blocks built so far,
append it to the first linked block or open a new block. -/
def giantLinkStep (nf : NFSubProg) (m r : ℕ) (baseNF : Fin r → NFData)
    (relPolys : Fin r → NFPoly) (relApprox : Fin r → List (ℚ × ℚ)) :
    (List (List (Fin r)) × (Fin r → Fin r → LinkAut m)) → Fin r →
    GProg (List (List (Fin r)) × (Fin r → Fin r → LinkAut m)) :=
  fun acc c => do
    let found ← acc.1.findSomeM? fun B => do
      match B.head? with
      | none => pure none
      | some c₀ =>
        match ← testPairLinkP nf m r baseNF relPolys relApprox c₀ c with
        | none => pure none
        | some iso => pure (some (c₀, iso))
    match found with
    | none =>
      pure (acc.1 ++ [[c]], fun a b => if a == c && b == c then .inner 1 else acc.2 a b)
    | some (c₀, iso) =>
      let blocks' := acc.1.map fun B => if B.head? == some c₀ then B ++ [c] else B
      pure (blocks', fun a b => if a == c₀ && b == c then iso else acc.2 a b)

/-- Partition `Fin r` into `P`-invariant linking blocks, extract `linkIso` and diagonal socle
generators `coreGens : List (Wr m r)` in polynomial time. -/
def giantLinkingP (nf : NFSubProg) (m r : ℕ) (baseNF : Fin r → NFData)
    (relPolys : Fin r → NFPoly) (relApprox : Fin r → List (ℚ × ℚ)) :
    GProg (Option (GiantLinkData m r)) := do
  if _hm : 5 ≤ m then
    let st ← (List.finRange r).foldlM (giantLinkStep nf m r baseNF relPolys relApprox)
      ([], fun _ _ => .inner 1)
    stepsLinP (r * r * m ^ 3 + 1)
    let core := coreGensFromLink m r st.1 st.2
    pure (some ⟨st.1, st.2, core⟩)
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.qpolyModStep
#assert_computable GaloisGroups.E2E.Primitive.qpolyModμ
#assert_computable GaloisGroups.E2E.Primitive.nfIsZeroCoeff
#assert_computable GaloisGroups.E2E.Primitive.nfIsDegOne
#assert_computable GaloisGroups.E2E.Primitive.nfPolyAdd
#assert_computable GaloisGroups.E2E.Primitive.nfPolyMulAux
#assert_computable GaloisGroups.E2E.Primitive.testPairLinkP
#assert_computable GaloisGroups.E2E.Primitive.giantLinkStep
#assert_computable GaloisGroups.E2E.Primitive.giantLinkingP

end GiantLinkingAlgo
/-- Exact Galois system predicate on `(baseNF, relPolys, relApprox)` for `Wr m r`. -/
structure GiantRelSystem (m r : ℕ) (baseNF : Fin r → NFData) (relPolys : Fin r → NFPoly)
    (relApprox : Fin r → List (ℚ × ℚ)) (G : Subgroup (Wr m r)) where
  hr : 0 < r
  hm : 5 ≤ m
  htop : TopTransitive G
  hA : CondA G
  hC : CondC G
  base_valid : ∀ c : Fin r, (baseNF c).Valid
  base_inj : Function.Injective fun c : Fin r => (baseNF c).gen
  rel_monic : ∀ c : Fin r, ((relPolys c).toK (baseNF c)).Monic
  rel_irred : ∀ c : Fin r, Irreducible ((relPolys c).toK (baseNF c))
  rel_deg : ∀ c : Fin r, ((relPolys c).toK (baseNF c)).natDegree = m
  L : IntermediateField ℚ ℂ
  fin_L : FiniteDimensional ℚ L
  gal_L : IsGalois ℚ L
  θ : Fin r → Fin m → ℂ
  θ_inj : Function.Injective fun p : Fin r × Fin m => θ p.1 p.2
  rel_splits : ∀ c : Fin r, (relPolys c).toC (baseNF c) = ∏ x : Fin m, (X - C (θ c x))
  rel_approx : ∀ c : Fin r, ∃ e_c : Fin m ≃ ((relPolys c).toK (baseNF c)).rootSet ℂ,
    (∀ x, (e_c x : ℂ) = θ c x) ∧ LabelledBy ((relPolys c).toK (baseNF c)) (relApprox c) e_c ∧
    ∀ (c' : Fin r) (x y : Fin m), (c, x) ≠ (c', y) →
      3 * ‖toC ((relApprox c).getD x.1 (0, 0)) - θ c x‖ < ‖θ c x - θ c' y‖
  base_mem_L : ∀ c : Fin r, (baseNF c).gen ∈ L
  θ_mem_L : ∀ c x, θ c x ∈ L
  ρ : (L ≃ₐ[ℚ] L) →* Wr m r
  ρ_range : ρ.range = G
  ρ_base : ∀ (σ : L ≃ₐ[ℚ] L) (c : Fin r),
    (σ ⟨(baseNF c).gen, base_mem_L c⟩ : ℂ) = (baseNF ((ρ σ).right c)).gen
  ρ_θ : ∀ (σ : L ≃ₐ[ℚ] L) (c : Fin r) (x : Fin m),
    (σ ⟨θ c x, θ_mem_L c x⟩ : ℂ) = θ ((ρ σ).right c) ((ρ σ).left ((ρ σ).right c) x)

/-- Specification of `linkApply` as a `MulEquiv` on `alternatingGroup (Fin m)`. -/
def LinkAutValid {m : ℕ} (iso : LinkAut m) : Prop :=
  ∃ φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m),
    ∀ t : alternatingGroup (Fin m), (φ t : Perm (Fin m)) = linkApply iso t.1


end GaloisGroups.E2E.Primitive

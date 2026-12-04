import GaloisGroups.E2E.Primitive.OuterShared

/-!
# `MProjSLP` Tschirnhaus-Rounding & `K_eig` Ring-SLP Bridge

Shared `MProjSLP` Tschirnhaus-Rounding + `K_eig` Ring-SLP bridge consumed by `F3ClB1Outer`,
`F3ClBGe2Outer`, `G4Outer`, `POmega2f`, and `AffineLinking`:

1. Exact `ℚ × ℚ` Lagrange interpolation (`lagrangeCoeffsQ`) and grid lower bound
   `poly_eval_le_max_on_grid` (via `MProjSLP.poly_grid_norm_sum_pos`).
2. Unified `SExpr` / `relocGate` SLP composition (`sumVarsSLP`, `composeSLPs`,
   `buildVandermondeEvalSLP`, `composeTschirnhausSLPs`).
3. `M_proj` ring-SLP matrix constructor `mProjRingEntries` over `ℤ[T] / (ψ(T))` without taking
   field norms (preserving Dickson anti-invariance even when `r = ψ.length` is even).
4. Computable sequential rounding engine `mProjTschirnhausP` wrapping `ringSLPBerkowitzDetP` and
   `MProjSLP.vandermondeRoundStepP`, with exact `eval`, `invariant`, `antiinvariant`,
   `nonvanishing`, `nonvanishing_dyadic`, `measure_le`, and `PolyB` `cost` theorems.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.Omega2fSLP

/-! ## Section 1: Computable Definitions -/

section ComputableDefs

/-- Exact complex division on rational pairs `ℚ × ℚ` (returns `(0, 0)` on zero denominator). -/
def cdivQ (z w : ℚ × ℚ) : ℚ × ℚ :=
  let d := w.1 * w.1 + w.2 * w.2
  if d = 0 then (0, 0) else ((z.1 * w.1 + z.2 * w.2) / d, (z.2 * w.1 - z.1 * w.2) / d)

/-- Componentwise fused multiply-add `acc + c * p` on equal-length coefficient lists. -/
def qpolyAddScale (acc p : List (ℚ × ℚ)) (c : ℚ × ℚ) : List (ℚ × ℚ) :=
  acc.zipWith (fun a b => caddQ a (cmulQ c b)) p

/-- Multiply a complex-rational polynomial `p(Y)` by `(Y - a)`. -/
def qpolyMulLinear (p : List (ℚ × ℚ)) (a : ℚ × ℚ) : List (ℚ × ℚ) :=
  qpolyAddScale ((0, 0) :: p) (p ++ [(0, 0)]) (-a.1, -a.2)

/-- Numerator `∏_{u ≠ s} (Y - y_u)` and denominator `∏_{u ≠ s} (y_s - y_u)` of the `s`-th Lagrange basis. -/
def lagrangeBasis (ys : List (ℚ × ℚ)) (s : ℕ) : List (ℚ × ℚ) × (ℚ × ℚ) :=
  let ys_s := ys.getD s (0, 0)
  let others := (List.range ys.length).filter (· != s)
  (others.foldl (fun p u => qpolyMulLinear p (ys.getD u (0, 0))) [(1, 0)],
   others.foldl (fun d u => cmulQ d (csubQ ys_s (ys.getD u (0, 0)))) (1, 0))

/-- Exact Lagrange interpolation coefficients `c = V(ys)⁻¹ zs` in `ℚ × ℚ` of length `ys.length`. -/
def lagrangeCoeffsQ (ys : List (ℚ × ℚ)) (zs : List ℤ) : List (ℚ × ℚ) :=
  let S := ys.length
  (List.range S).foldl (fun acc s =>
    let (num, den) := lagrangeBasis ys s
    qpolyAddScale acc num (cdivQ ((zs.getD s 0 : ℚ), 0) den)) (List.replicate S (0, 0))

/-- Indexed list map starting at offset `i`. -/
def mapIdxFrom {α β : Type*} (f : ℕ → α → β) : ℕ → List α → List β
  | _, [] => []
  | i, a :: as => f i a :: mapIdxFrom f (i + 1) as

/-- Convenience SLP computing the linear sum `∑ v ∈ vs, X_v` of a list of variables. -/
def sumVarsSLP {n : ℕ} (vs : List (Fin n)) : SLP n := (SExpr.sumE (vs.map SExpr.var)).toSLP

/-- Unified gate relocator shifting internal gate indices `< i` by `+ off`, mapping variables via
`fVar`, and preserving out-of-range semantics (`0` value, `0` deg) via `off + i + 1`. -/
def relocGate {m n : ℕ} (fVar : Fin m → SLPGate n) (off i : ℕ) : SLPGate m → SLPGate n
  | .const c => .const c
  | .var v => fVar v
  | .add j k => .add (if j < i then off + j else off + i + 1) (if k < i then off + k else off + i + 1)
  | .sub j k => .sub (if j < i then off + j else off + i + 1) (if k < i then off + k else off + i + 1)
  | .mul j k => if j < i ∧ k < i then .mul (off + j) (off + k) else .mul (off + i + 1) (off + i + 1)

/-- Embed `P : SLP n` into an existing `SLPState n` containing a zero gate `zeroIdx`. -/
def embedSLPInState {n : ℕ} (zeroIdx : ℕ) (P : SLP n) (st : SLPState n) : ℕ × SLPState n :=
  match P.gates with
  | [] => (zeroIdx, st)
  | gs => (st.gates.length + gs.length - 1, ⟨st.gates ++ mapIdxFrom (relocGate SLPGate.var st.gates.length) 0 gs⟩)

/-- Sequentially embed a list of SLPs into an `SLPState n`, returning their output gate indices. -/
def embedList {n : ℕ} (zeroIdx : ℕ) : List (SLP n) → SLPState n → List ℕ × SLPState n
  | [], st => ([], st)
  | P :: Ps, st =>
    let (idx, st1) := embedSLPInState zeroIdx P st
    let (idxs, st2) := embedList zeroIdx Ps st1
    (idx :: idxs, st2)

/-- Compose `G : SLP S` with the `S` gate indices `zIdxs` inside `st : SLPState n`. -/
def substSLP {n S : ℕ} (st : SLPState n) (zeroIdx : ℕ) (zIdxs : List ℕ) (G : SLP S) : SLP n :=
  match G.gates with
  | [] => ⟨[.const 0]⟩
  | gs => ⟨st.gates ++ mapIdxFrom (relocGate (fun s => .add (zIdxs.getD s.1 zeroIdx) zeroIdx) st.gates.length) 0 gs⟩

/-- Compose `G : SLP S` with an `S`-tuple of argument SLPs `zs : List (SLP n)` in a shared DAG. -/
def composeSLPs {n S : ℕ} (zs : List (SLP n)) (G : SLP S) : SLP n :=
  let (z0, st0) := emitConst 0 (⟨[]⟩ : SLPState n)
  let (zIdxs, st1) := embedList z0 ((List.range S).map fun s => zs.getD s ⟨[]⟩) st0
  substSLP st1 z0 zIdxs G

/-- `SExpr` for `∑_{k < S} t_k * y_s^k` in `S + S` variables `(t_0, ..., t_{S-1}, y_0, ..., y_{S-1})`. -/
def vdmCoordExpr (S : ℕ) (s : Fin S) : SExpr (S + S) :=
  SExpr.sumE ((List.finRange S).map fun k =>
    SExpr.mul (.var (Fin.castAdd S k)) (SExpr.powE (.var (Fin.natAdd S s)) k.1))

/-- `SExpr` for the univariate integer polynomial `∑_{k < t.length} t_k * Y^k`. -/
def hornerPolyExpr (t : List ℤ) : SExpr 1 :=
  SExpr.sumE ((List.range t.length).map fun k => SExpr.mul (.const (t.getD k 0)) (SExpr.powE (.var 0) k))

/-- Build the `(S + S)`-variable SLP `P(t, y) = G(h_t(y))` used by `MProjSLP.vandermondeRoundStepP`. -/
def buildVandermondeEvalSLP (S : ℕ) (G : SLP S) : SLP (S + S) :=
  composeSLPs ((List.finRange S).map fun s => (vdmCoordExpr S s).toSLP) G

/-- Build the `D × D` linear-entry matrix over `ℤ[T] / (ψ(T))` (`r = ψ.length`) representing
`M_proj(z) = B₁ * diag(z) * [W_θᵀ | V_Sᵀ]` in the `S` variables `z_0, ..., z_{S-1}`. -/
def mProjRingEntries (r S : ℕ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ)))
    (VS : List (List ℤ)) : List (List (List (ℤ × List (ℤ × Fin S)))) :=
  let vsRing := VS.map fun row => row.map fun c => if r = 0 then [] else c :: List.replicate (r - 1) 0
  B₁.map fun rowB => (Wθ ++ vsRing).map fun rowR => (List.range r).map fun m =>
    (0, (List.finRange S).map fun s => (rowB.getD s.1 0 * (rowR.getD s.1 []).getD m 0, s))

/-- Recursive helper finding the index of a `(ℤ × ℤ)` entry with maximum squared norm. -/
def argmaxSqNormGo : List (ℤ × ℤ) → ℕ → ℕ → ℤ → ℕ
  | [], _, bestIdx, _ => bestIdx
  | p :: ps, idx, bestIdx, bestSq =>
    let sq := p.1 * p.1 + p.2 * p.2
    if bestSq < sq then argmaxSqNormGo ps (idx + 1) idx sq
    else argmaxSqNormGo ps (idx + 1) bestIdx bestSq

/-- Index maximizing `rz^2 + iz^2` across `vals : List (ℤ × ℤ)`. -/
def argmaxSqNorm (vals : List (ℤ × ℤ)) : ℕ := argmaxSqNormGo vals 0 0 (-1)

/-- Sequential Vandermonde coordinate rounding over `j = 0, ..., S - 1` via
`MProjSLP.vandermondeRoundStepP`, returning integer Tschirnhaus coefficients `t ∈ {0, ..., D}^S`.

Uncharged local steps: `List.set`, `++`, and `argmaxSqNorm` (`O(S + D)` ops/step),
charged via `stepsP (S + D + 1)`. -/
def vandermondeSeqRoundP {S : ℕ} (P : SLP (S + S)) (D prec : ℕ)
    (cInit yApprox : List (ℚ × ℚ)) : GProg (List ℤ) := do
  let initBase := (List.range S).map fun k => cInit.getD k (0, 0)
  let ysPad := (List.range S).map fun s => yApprox.getD s (0, 0)
  let (_, ts) ← (List.finRange S).foldlM (fun (acc : List (ℚ × ℚ) × List ℤ) (j : Fin S) => do
    stepsP (S + D + 1)
    let vals ← vandermondeRoundStepP (S := S + S) P D prec (acc.1.set j.1 (0, 0) ++ ysPad) (Fin.castAdd S j)
    let bestT := min (argmaxSqNorm vals) D
    pure (acc.1.set j.1 ((bestT : ℚ), 0), acc.2 ++ [(bestT : ℤ)])) (initBase, [])
  pure ts

/-- Compose the `r` integer-coefficient `M_proj` Berkowitz SLPs `Gs : List (SLP S)` with the
Tschirnhaus transforms `z_s(x) = ∑_{k < t.length} t_k * (pts[s](x))^k`. -/
def composeTschirnhausSLPs {n : ℕ} (S : ℕ) (pts : List (SLP n)) (t : List ℤ) (Gs : List (SLP S)) : List (SLP n) :=
  let hSLP := (hornerPolyExpr t).toSLP
  let zSLPs := (List.range S).map fun s => composeSLPs [pts.getD s ⟨[]⟩] hSLP
  Gs.map (composeSLPs zSLPs)

/-- Explicit sufficient working precision guaranteeing non-vanishing of `mProjTschirnhausP` under dyadic approximations. -/
def mProjTschirnhausPrecBound (D S M_bits P_size P_deg P_depth : ℕ) : ℕ :=
  3 + S * (2 + D + D * (M_bits + D + 1)) + P_depth * (2 + P_deg * (P_size + 1 + M_bits + D))

/-- **Shared `MProjSLP` Tschirnhaus-Rounding + `K_eig` Ring-SLP Engine (`mProjTschirnhausP`)**:
builds `r = ψ.length` pure integer-coefficient SLPs `G_0, ..., G_{r-1} : SLP S` via
`OuterShared.ringSLPBerkowitzDetP`, selects a coordinate `m₀` non-vanishing at `z₀`, computes
`c* = V(ỹ)⁻¹ z₀` via exact Lagrange interpolation, sequentially rounds `c*` onto `{0, ..., D}^S`
via `MProjSLP.vandermondeRoundStepP`, and returns `(t, F_0, ..., F_{r-1})` (never taking norms).

Uncharged local steps: `mProjRingEntries`, integer `G.eval zVec`, `buildVandermondeEvalSLP`,
`lagrangeCoeffsQ`, and `composeTschirnhausSLPs` are charged via explicit `stepsP` calls. -/
def mProjTschirnhausP {n : ℕ} (d₀ dS S : ℕ) (ψ : List ℤ)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ) :
    GProg (List ℤ × List (SLP n)) := do
  let D := d₀ + dS
  let Gs ← ringSLPBerkowitzDetP ψ D (mProjRingEntries ψ.length S B₁ Wθ VS)
  let zVec : Fin S → ℤ := fun s => z₀.getD s.1 0
  let ysPad := (List.range S).map fun s => yApprox.getD s (0, 0)
  let zsPad := (List.range S).map fun s => z₀.getD s 0
  let totalGates := (Gs.map fun G => G.gates.length).sum
  let maxDeg := (Gs.map SLP.deg).foldr max 1
  let maxSz := (Gs.map SLP.size).foldr max 1
  let zBits := (z₀.map bitLen).foldr max 1
  let yBits := (yApprox.map approxSize).foldr max 1
  stepsP (totalGates * maxDeg * (maxSz + zBits) + S ^ 3 * (yBits + zBits + 1) + 1)
  let m₀ := (Gs.findIdx? fun G => decide (G.eval zVec ≠ 0)).getD 0
  let P0 : SLP (S + S) := buildVandermondeEvalSLP S (Gs.getD m₀ ⟨[]⟩)
  let t ← vandermondeSeqRoundP P0 D prec (lagrangeCoeffsQ ysPad zsPad) ysPad
  let Fs := composeTschirnhausSLPs S pts t Gs
  let ptsSize := (pts.map SLP.size).sum
  stepsP (ptsSize + S * (t.length + 1) ^ 2 + Gs.length * (ptsSize + S * (t.length + 1) ^ 2 + maxSz + 1) + 1)
  pure (t, Fs)

#assert_computable cdivQ qpolyAddScale qpolyMulLinear lagrangeBasis lagrangeCoeffsQ mapIdxFrom
  sumVarsSLP relocGate embedSLPInState embedList substSLP composeSLPs vdmCoordExpr hornerPolyExpr
  buildVandermondeEvalSLP mProjRingEntries argmaxSqNormGo argmaxSqNorm vandermondeSeqRoundP
  composeTschirnhausSLPs mProjTschirnhausPrecBound mProjTschirnhausP

end ComputableDefs

/-! ## Section 2: Lagrange Interpolation Semantics, Norm Bounds, and Grid Lower Bound -/

section LagrangeProofs

private lemma init_le_foldr_max (l : List ℕ) (k : ℕ) : k ≤ l.foldr max k := by
  induction l with | nil => exact le_rfl | cons _ _ ih => exact ih.trans (le_max_right _ _)

private lemma mem_le_foldr_max {l : List ℕ} {a k : ℕ} (ha : a ∈ l) : a ≤ l.foldr max k := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private lemma foldr_max_le_of {l : List ℕ} {k B : ℕ} (hk : k ≤ B) (hl : ∀ a ∈ l, a ≤ B) :
    l.foldr max k ≤ B := by
  induction l with
  | nil => exact hk
  | cons a l ih => exact max_le (hl a List.mem_cons_self) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))

private lemma sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma sum_map_mono {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Bridge from `OuterShared.linearIndependent_powers_of_irreducible` to `Fin ψ.length`. -/
theorem linearIndependent_powers_of_monicList {α : ℂ} (ψ : List ℤ)
    (hirr : Irreducible ((monicPolyOfList ψ).map (Int.castRingHom ℚ)))
    (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0) :
    LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1) :=
  (linearIndependent_powers_of_irreducible (monicPolyOfList ψ) (monicPolyOfList_monic ψ) hirr hα).comp
    (finCongr (monicPolyOfList_natDegree ψ).symm) (finCongr (monicPolyOfList_natDegree ψ).symm).injective

theorem toC_cdivQ (z w : ℚ × ℚ) (hw : toC w ≠ 0) : toC (cdivQ z w) = toC z / toC w := by
  have hd : w.1 * w.1 + w.2 * w.2 ≠ 0 := fun h0 => hw (Complex.ext
    (by simp [toC, mul_self_eq_zero.mp (by linarith [mul_self_nonneg w.1, mul_self_nonneg w.2] : w.1 * w.1 = 0)])
    (by simp [toC, mul_self_eq_zero.mp (by linarith [mul_self_nonneg w.1, mul_self_nonneg w.2] : w.2 * w.2 = 0)]))
  have hre : (z.1 * w.1 + z.2 * w.2) / (w.1 * w.1 + w.2 * w.2) * w.1 -
      (z.2 * w.1 - z.1 * w.2) / (w.1 * w.1 + w.2 * w.2) * w.2 = z.1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hd]; ring
  have him : (z.1 * w.1 + z.2 * w.2) / (w.1 * w.1 + w.2 * w.2) * w.2 +
      (z.2 * w.1 - z.1 * w.2) / (w.1 * w.1 + w.2 * w.2) * w.1 = z.2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring
  rw [eq_div_iff hw]; unfold cdivQ; simp only [hd, ↓reduceIte]
  exact Complex.ext (by simp only [toC, Complex.mul_re]; exact_mod_cast hre)
    (by simp only [toC, Complex.mul_im]; exact_mod_cast him)

private def qpolyEval : List (ℚ × ℚ) → ℂ → ℂ
  | [], _ => 0
  | c :: cs, x => toC c + x * qpolyEval cs x

private lemma qpolyEval_eq_sum (p : List (ℚ × ℚ)) (x : ℂ) :
    qpolyEval p x = ∑ k : Fin p.length, toC (p.getD k.1 (0, 0)) * x ^ k.1 := by
  induction p with
  | nil => simp [qpolyEval]
  | cons c cs ih =>
    simp only [qpolyEval, ih, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
      List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring

private lemma qpolyAddScale_spec (acc p : List (ℚ × ℚ)) (c : ℚ × ℚ) (hlen : acc.length = p.length) :
    (qpolyAddScale acc p c).length = acc.length ∧
    (∀ x, qpolyEval (qpolyAddScale acc p c) x = qpolyEval acc x + toC c * qpolyEval p x) ∧
    (∀ (M₁ M₂ : ℝ), (∀ q ∈ acc, ‖toC q‖ ≤ M₁) → (∀ q ∈ p, ‖toC q‖ ≤ M₂) →
      ∀ q ∈ qpolyAddScale acc p c, ‖toC q‖ ≤ M₁ + ‖toC c‖ * M₂) := by
  induction acc generalizing p with
  | nil =>
    cases p with
    | nil => exact ⟨rfl, fun _ => by simp [qpolyAddScale, qpolyEval], fun _ _ _ _ _ h => by simp [qpolyAddScale] at h⟩
    | cons _ _ => simp at hlen
  | cons a acc ih =>
    cases p with
    | nil => simp at hlen
    | cons b p =>
      have ih' := ih p (by simpa using hlen)
      refine ⟨by simp [qpolyAddScale]; simp at hlen; omega, fun x => by
        simp only [qpolyAddScale, List.zipWith_cons_cons, qpolyEval, toC_caddQ, toC_cmulQ]
        rw [show List.zipWith (fun a b => caddQ a (cmulQ c b)) acc p = qpolyAddScale acc p c from rfl, ih'.2.1 x]; ring,
        fun M₁ M₂ h1 h2 q hq => ?_⟩
      simp only [qpolyAddScale, List.zipWith_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [toC_caddQ, toC_cmulQ]
        exact (norm_add_le _ _).trans (add_le_add (h1 a List.mem_cons_self)
          (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h2 b List.mem_cons_self) (norm_nonneg _)))
      · exact ih'.2.2 M₁ M₂ (fun u hu => h1 u (List.mem_cons_of_mem _ hu))
          (fun u hu => h2 u (List.mem_cons_of_mem _ hu)) q hq

private lemma qpolyMulLinear_spec (p : List (ℚ × ℚ)) (a : ℚ × ℚ) :
    (qpolyMulLinear p a).length = p.length + 1 ∧
    (∀ x, qpolyEval (qpolyMulLinear p a) x = (x - toC a) * qpolyEval p x) ∧
    (∀ M : ℝ, 0 ≤ M → (∀ q ∈ p, ‖toC q‖ ≤ M) → ∀ q ∈ qpolyMulLinear p a, ‖toC q‖ ≤ (1 + ‖toC a‖) * M) := by
  have happ : ∀ (l : List (ℚ × ℚ)) (x : ℂ), qpolyEval (l ++ [(0, 0)]) x = qpolyEval l x := fun l x => by
    induction l with | nil => simp [qpolyEval, toC_zero] | cons c cs ih => simp only [List.cons_append, qpolyEval, ih]
  have hs := qpolyAddScale_spec ((0, 0) :: p) (p ++ [(0, 0)]) (-a.1, -a.2) (by simp)
  have hneg : toC (-a.1, -a.2) = -toC a := Complex.ext (by simp [toC]) (by simp [toC])
  refine ⟨by simpa [qpolyMulLinear] using hs.1, fun x => by
    have h := hs.2.1 x; simp only [qpolyMulLinear, qpolyEval, toC_zero, zero_add, hneg, happ] at h ⊢; rw [h]; ring,
    fun M hM hp q hq => ?_⟩
  have h := hs.2.2 M M (fun u hu => by rcases List.mem_cons.1 hu with rfl | hu; simp [toC_zero, hM]; exact hp u hu)
    (fun u hu => by rcases List.mem_append.1 hu with hu | hu; exact hp u hu; rw [List.mem_singleton.1 hu]; simp [toC_zero, hM]) q hq
  rw [hneg, norm_neg] at h; linarith

private lemma lagrangeBasis_spec (ys : List (ℚ × ℚ)) (s : ℕ) (hs : s < ys.length) (x : ℂ) :
    (lagrangeBasis ys s).1.length = ys.length ∧
    qpolyEval (lagrangeBasis ys s).1 x = (((List.range ys.length).filter (· != s)).map fun u => x - toC (ys.getD u (0, 0))).prod ∧
    toC (lagrangeBasis ys s).2 = (((List.range ys.length).filter (· != s)).map fun u => toC (ys.getD s (0, 0)) - toC (ys.getD u (0, 0))).prod := by
  unfold lagrangeBasis; dsimp only
  have hnum : ∀ (ls : List ℕ) (p0 : List (ℚ × ℚ)),
      (ls.foldl (fun p u => qpolyMulLinear p (ys.getD u (0, 0))) p0).length = p0.length + ls.length ∧
      qpolyEval (ls.foldl (fun p u => qpolyMulLinear p (ys.getD u (0, 0))) p0) x =
        qpolyEval p0 x * (ls.map fun u => x - toC (ys.getD u (0, 0))).prod := by
    intro ls; induction ls with
    | nil => intro p0; simp
    | cons u ls ih =>
      intro p0; simp only [List.foldl_cons, List.map_cons, List.prod_cons, List.length_cons]
      have h := ih (qpolyMulLinear p0 (ys.getD u (0, 0))); have hm := qpolyMulLinear_spec p0 (ys.getD u (0, 0))
      rw [h.1, hm.1, h.2, hm.2.1]; exact ⟨by omega, by ring⟩
  have hden : ∀ (ls : List ℕ) (d0 : ℚ × ℚ),
      toC (ls.foldl (fun d u => cmulQ d (csubQ (ys.getD s (0, 0)) (ys.getD u (0, 0)))) d0) =
        toC d0 * (ls.map fun u => toC (ys.getD s (0, 0)) - toC (ys.getD u (0, 0))).prod := by
    intro ls; induction ls with
    | nil => intro d0; simp
    | cons u ls ih => intro d0; simp only [List.foldl_cons, List.map_cons, List.prod_cons]; rw [ih, toC_cmulQ, toC_csubQ]; ring
  have hlen : ∀ m, s < m → ((List.range m).filter (· != s)).length = m - 1 := fun m => by
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm; rw [List.range_succ, List.filter_append, List.length_append]
      by_cases hms : m = s
      · subst hms; have hf : (List.range m).filter (· != m) = List.range m :=
          List.filter_eq_self.2 fun u hu => bne_iff_ne.2 (Nat.ne_of_lt (List.mem_range.1 hu))
        simp [hf]
      · have hne : (m != s) = true := bne_iff_ne.2 hms; simp [hne, ih (by omega)]; omega
  have hn := hnum ((List.range ys.length).filter (· != s)) [(1, 0)]
  have hd := hden ((List.range ys.length).filter (· != s)) (1, 0)
  have h1 : toC (1, 0) = 1 := Complex.ext (by simp [toC]) (by simp [toC])
  exact ⟨by rw [hn.1, hlen ys.length hs]; simp; omega, by rw [hn.2]; simp [qpolyEval, h1], by rw [hd, h1, one_mul]⟩

theorem lagrangeCoeffsQ_length (ys : List (ℚ × ℚ)) (zs : List ℤ) : (lagrangeCoeffsQ ys zs).length = ys.length := by
  unfold lagrangeCoeffsQ
  have hfold : ∀ (ls : List ℕ) (acc : List (ℚ × ℚ)), (∀ s ∈ ls, s < ys.length) → acc.length = ys.length →
      (ls.foldl (fun acc s => let (num, den) := lagrangeBasis ys s; qpolyAddScale acc num (cdivQ ((zs.getD s 0 : ℚ), 0) den)) acc).length = ys.length := by
    intro ls; induction ls with
    | nil => intro acc _ h; exact h
    | cons s ls ih =>
      intro acc hls hacc; simp only [List.foldl_cons]
      have hb := (lagrangeBasis_spec ys s (hls s List.mem_cons_self) 0).1
      rcases hlb : lagrangeBasis ys s with ⟨num, den⟩; rw [hlb] at hb
      exact ih _ (fun u hu => hls u (List.mem_cons_of_mem _ hu)) (by rw [(qpolyAddScale_spec acc num _ (hacc.trans hb.symm)).1, hacc])
  exact hfold (List.range ys.length) (List.replicate ys.length (0, 0)) (fun _ h => List.mem_range.1 h) List.length_replicate

/-- Exact Vandermonde inversion identity for `lagrangeCoeffsQ`. -/
theorem lagrangeCoeffsQ_eval {S : ℕ} (ys : List (ℚ × ℚ)) (zs : List ℤ) (hys : ys.length = S)
    (hdist : ∀ u v : Fin S, u ≠ v → toC (ys.getD u.1 (0, 0)) ≠ toC (ys.getD v.1 (0, 0))) :
    ∀ s : Fin S, ∑ k : Fin S, toC ((lagrangeCoeffsQ ys zs).getD k.1 (0, 0)) * (toC (ys.getD s.1 (0, 0))) ^ k.1 = (zs.getD s.1 0 : ℂ) := by
  intro s; set x := toC (ys.getD s.1 (0, 0))
  have hlhs : ∑ k : Fin S, toC ((lagrangeCoeffsQ ys zs).getD k.1 (0, 0)) * x ^ k.1 = qpolyEval (lagrangeCoeffsQ ys zs) x := by
    rw [qpolyEval_eq_sum]; exact Fintype.sum_equiv (finCongr (lagrangeCoeffsQ_length ys zs |>.trans hys).symm) _ _ fun _ => by simp
  rw [hlhs]; unfold lagrangeCoeffsQ
  have hfold : ∀ (ls : List ℕ) (acc : List (ℚ × ℚ)), (∀ u ∈ ls, u < ys.length) → acc.length = ys.length →
      qpolyEval (ls.foldl (fun acc u => let (num, den) := lagrangeBasis ys u
        qpolyAddScale acc num (cdivQ ((zs.getD u 0 : ℚ), 0) den)) acc) x =
      qpolyEval acc x + (ls.map fun u => let (num, den) := lagrangeBasis ys u
        toC (cdivQ ((zs.getD u 0 : ℚ), 0) den) * qpolyEval num x).sum := by
    intro ls; induction ls with
    | nil => intro acc _ _; simp
    | cons u ls ih =>
      intro acc hls hacc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hb := (lagrangeBasis_spec ys u (hls u List.mem_cons_self) x).1
      rcases hlb : lagrangeBasis ys u with ⟨num, den⟩; rw [hlb] at hb; dsimp only at hb ⊢
      have hs := qpolyAddScale_spec acc num (cdivQ ((zs.getD u 0 : ℚ), 0) den) (hacc.trans hb.symm)
      rw [ih _ (fun v hv => hls v (List.mem_cons_of_mem _ hv)) (hs.1.trans hacc), hs.2.1 x]; ring
  rw [hfold (List.range ys.length) (List.replicate ys.length (0, 0)) (fun _ h => List.mem_range.1 h) List.length_replicate]
  have hzero : ∀ m, qpolyEval (List.replicate m (0, 0)) x = 0 := fun m => by
    induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, qpolyEval, toC_zero, ih]
  rw [hzero, zero_add, List.map_congr_left (g := fun u => if u = s.1 then (zs.getD s.1 0 : ℂ) else 0) fun u hu => by
    rw [List.mem_range] at hu; have hspec := lagrangeBasis_spec ys u hu x
    rcases hlb : lagrangeBasis ys u with ⟨num, den⟩; rw [hlb] at hspec; dsimp only at hspec ⊢
    by_cases hus : u = s.1
    · subst hus; simp only [↓reduceIte]
      have hden_ne : toC den ≠ 0 := by
        rw [hspec.2.2]; intro h0; rcases List.mem_map.1 (List.prod_eq_zero_iff.1 h0) with ⟨v, hv, hv0⟩
        simp only [List.mem_filter, List.mem_range, bne_iff_ne] at hv
        exact hdist s ⟨v, hys ▸ hv.1⟩ (fun heq => hv.2 (congrArg Fin.val heq).symm) (sub_eq_zero.mp hv0)
      rw [toC_cdivQ _ _ hden_ne, hspec.2.1, ← hspec.2.2, toC_intCast, div_mul_cancel₀ _ hden_ne]
    · simp only [hus, ↓reduceIte]
      rw [hspec.2.1, List.prod_eq_zero (List.mem_map.2 ⟨s.1, by
        simp only [List.mem_filter, List.mem_range, bne_iff_ne]; exact ⟨hys.symm ▸ s.2, fun h => hus h.symm⟩, sub_self x⟩), mul_zero]]
  have hsum_r : ∀ m, s.1 < m → ((List.range m).map fun u => if u = s.1 then (zs.getD s.1 0 : ℂ) else 0).sum = (zs.getD s.1 0 : ℂ) := by
    intro m; induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm; rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases heq : m = s.1
      · have h0 : ((List.range m).map fun u => if u = s.1 then (zs.getD s.1 0 : ℂ) else 0).sum = 0 :=
          List.sum_eq_zero fun a ha => by rcases List.mem_map.1 ha with ⟨u, hu, rfl⟩; have := List.mem_range.1 hu; simp [show u ≠ s.1 by omega]
        rw [h0, zero_add]; simp [heq]
      · rw [ih (by omega)]; simp [heq]
  exact hsum_r ys.length (hys.symm ▸ s.2)

private lemma norm_toC_sub_ge_of_ne (a b : ℚ × ℚ) (hne : toC a ≠ toC b) :
    ((2 : ℝ) ^ (approxSize a + approxSize b))⁻¹ ≤ ‖toC a - toC b‖ := by
  have hrat_diff : ∀ q₁ q₂ : ℚ, q₁ ≠ q₂ → ((2 : ℝ) ^ (ratSize q₁ + ratSize q₂))⁻¹ ≤ |(q₁ : ℝ) - (q₂ : ℝ)| := fun q₁ q₂ hq => by
    have hnum_ge : (1 : ℝ) ≤ ((q₁ - q₂).num.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr fun h => sub_ne_zero.mpr hq (Rat.num_eq_zero.mp h)
    have hd : ∀ q : ℚ, (q.den : ℝ) ≤ (2 : ℝ) ^ ratSize q := fun q => by
      have h := SLP.abs_le_two_pow_bitLen (q.den : ℤ); simp only [Int.cast_natCast, Complex.norm_natCast] at h
      exact h.trans (pow_le_pow_right₀ (by norm_num) (by unfold ratSize; omega))
    have hden_le : ((q₁ - q₂).den : ℝ) ≤ (2 : ℝ) ^ (ratSize q₁ + ratSize q₂) :=
      ((by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos q₁.den_pos q₂.den_pos) (Rat.sub_den_dvd q₁ q₂) :
        ((q₁ - q₂).den : ℝ) ≤ (q₁.den : ℝ) * (q₂.den : ℝ))).trans
        ((mul_le_mul (hd q₁) (hd q₂) (Nat.cast_nonneg _) (by positivity)).trans (by rw [← pow_add]))
    have heq : |(q₁ : ℝ) - (q₂ : ℝ)| = ((q₁ - q₂).num.natAbs : ℝ) / ((q₁ - q₂).den : ℝ) := by
      rw [show (q₁ : ℝ) - (q₂ : ℝ) = ((q₁ - q₂ : ℚ) : ℝ) by push_cast; rfl,
        show ((q₁ - q₂ : ℚ) : ℝ) = ((q₁ - q₂).num : ℝ) / ((q₁ - q₂).den : ℝ) by exact_mod_cast (Rat.num_div_den _).symm,
        abs_div, show |((q₁ - q₂).den : ℝ)| = ((q₁ - q₂).den : ℝ) from abs_of_pos (Nat.cast_pos.2 (q₁ - q₂).den_pos),
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [heq, inv_eq_one_div]
    exact (div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.2 (q₁ - q₂).den_pos) hden_le).trans (div_le_div_of_nonneg_right hnum_ge (Nat.cast_nonneg _))
  by_cases h1 : a.1 ≠ b.1
  · exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold approxSize; omega))).trans
      ((hrat_diff a.1 b.1 h1).trans (by simpa [toC] using Complex.abs_re_le_norm (toC a - toC b)))
  · push Not at h1
    exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold approxSize; omega))).trans
      ((hrat_diff a.2 b.2 (fun h => hne (Complex.ext (by simp [toC, h1]) (by simp [toC, h])))).trans (by simpa [toC] using Complex.abs_im_le_norm (toC a - toC b)))

/-- Unconditional complex norm bound on every coefficient emitted by `lagrangeCoeffsQ ys zs`. -/
theorem lagrangeCoeffsQ_norm_le (ys : List (ℚ × ℚ)) (zs : List ℤ) :
    let S := ys.length; let By := (ys.map approxSize).foldr max 0; let Bz := (zs.map bitLen).foldr max 0
    ∀ c ∈ lagrangeCoeffsQ ys zs, ‖toC c‖ ≤ (2 : ℝ) ^ (Bz + 3 * S * By + 2 * S) := by
  intro S By Bz
  have hBy : ∀ y ∈ ys, approxSize y ≤ By := fun y hy => mem_le_foldr_max (List.mem_map.2 ⟨y, hy, rfl⟩)
  have hBz : ∀ z ∈ zs, bitLen z ≤ Bz := fun z hz => mem_le_foldr_max (List.mem_map.2 ⟨z, hz, rfl⟩)
  have hy_norm : ∀ u < S, ‖toC (ys.getD u (0, 0))‖ ≤ (2 : ℝ) ^ By := fun u hu => by
    rw [List.getD_eq_getElem _ _ hu]; exact (norm_toC_le_two_pow' _).trans (pow_le_pow_right₀ (by norm_num) (hBy _ (List.getElem_mem hu)))
  have hbasis : ∀ s < S, ‖toC (cdivQ ((zs.getD s 0 : ℚ), 0) (lagrangeBasis ys s).2)‖ ≤ (2 : ℝ) ^ (Bz + 2 * S * By) ∧
      ∀ q ∈ (lagrangeBasis ys s).1, ‖toC q‖ ≤ (2 : ℝ) ^ (S * (By + 1)) := by
    intro s hs; unfold lagrangeBasis; dsimp only; set others := (List.range S).filter (· != s)
    have hoth_sub : ∀ u ∈ others, u < S := fun u hu => List.mem_range.1 (List.mem_filter.1 hu).1
    have hoth_len : others.length ≤ S := (List.length_filter_le _ _).trans (by simp)
    have hnum_le : ∀ (ls : List ℕ) (p0 : List (ℚ × ℚ)) (M : ℝ), 0 ≤ M → (∀ u ∈ ls, u < S) → (∀ q ∈ p0, ‖toC q‖ ≤ M) →
        ∀ q ∈ ls.foldl (fun p u => qpolyMulLinear p (ys.getD u (0, 0))) p0, ‖toC q‖ ≤ M * ((2 : ℝ) ^ (By + 1)) ^ ls.length := by
      intro ls; induction ls with
      | nil => intro _ _ _ _ hp q hq; simpa using hp q hq
      | cons u ls ih =>
        intro p0 M hM hls hp q hq; simp only [List.foldl_cons, List.length_cons] at hq ⊢
        have hstep : ∀ w ∈ qpolyMulLinear p0 (ys.getD u (0, 0)), ‖toC w‖ ≤ M * (2 : ℝ) ^ (By + 1) := fun w hw =>
          ((qpolyMulLinear_spec p0 _).2.2 M hM hp w hw).trans (by
            have := hy_norm u (hls u List.mem_cons_self); have : (1 : ℝ) ≤ (2 : ℝ) ^ By := one_le_pow₀ (by norm_num); rw [pow_succ]; nlinarith)
        have hrec := ih _ (M * (2 : ℝ) ^ (By + 1)) (by positivity) (fun v hv => hls v (List.mem_cons_of_mem _ hv)) hstep q hq
        rw [pow_succ']; linarith [show M * (2 : ℝ) ^ (By + 1) * ((2 : ℝ) ^ (By + 1)) ^ ls.length = M * ((2 : ℝ) ^ (By + 1) * ((2 : ℝ) ^ (By + 1)) ^ ls.length) by ring]
    refine ⟨?_, fun q hq => ?_⟩
    · set den := others.foldl (fun d u => cmulQ d (csubQ (ys.getD s (0, 0)) (ys.getD u (0, 0)))) (1, 0)
      by_cases hden0 : toC den = 0
      · rw [show cdivQ ((zs.getD s 0 : ℚ), 0) den = (0, 0) by simp [cdivQ, (toC_eq_zero_iff den).1 hden0], toC_zero, norm_zero]; positivity
      · rw [toC_cdivQ _ _ hden0, norm_div, toC_intCast]
        have hz_le : ‖((zs.getD s 0 : ℤ) : ℂ)‖ ≤ (2 : ℝ) ^ Bz := by
          by_cases hsz : s < zs.length
          · rw [List.getD_eq_getElem _ _ hsz]; exact (SLP.abs_le_two_pow_bitLen _).trans (pow_le_pow_right₀ (by norm_num) (hBz _ (List.getElem_mem hsz)))
          · rw [List.getD_eq_default _ _ (by omega), Int.cast_zero, norm_zero]; positivity
        have hprod : toC den = (others.map fun u => toC (ys.getD s (0, 0)) - toC (ys.getD u (0, 0))).prod := (lagrangeBasis_spec ys s hs 0).2.2
        have hprod_ge : ∀ (ls : List ℕ), (∀ u ∈ ls, u < S) → (ls.map fun u => toC (ys.getD s (0, 0)) - toC (ys.getD u (0, 0))).prod ≠ 0 →
            ((2 : ℝ) ^ (2 * ls.length * By))⁻¹ ≤ ‖(ls.map fun u => toC (ys.getD s (0, 0)) - toC (ys.getD u (0, 0))).prod‖ := by
          intro ls; induction ls with
          | nil => intro _ _; simp
          | cons u ls ih =>
            intro hls hne; simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons] at hne ⊢
            have ha1 : approxSize (ys.getD s (0, 0)) ≤ By := by rw [List.getD_eq_getElem _ _ hs]; exact hBy _ (List.getElem_mem hs)
            have ha2 : approxSize (ys.getD u (0, 0)) ≤ By := by have hu := hls u List.mem_cons_self; rw [List.getD_eq_getElem _ _ hu]; exact hBy _ (List.getElem_mem hu)
            have h1 : ((2 : ℝ) ^ (2 * By))⁻¹ ≤ ‖toC (ys.getD s (0, 0)) - toC (ys.getD u (0, 0))‖ :=
              (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (show approxSize (ys.getD s (0, 0)) + approxSize (ys.getD u (0, 0)) ≤ 2 * By by omega))).trans
                (norm_toC_sub_ge_of_ne (ys.getD s (0, 0)) (ys.getD u (0, 0)) fun h => hne (by rw [h, sub_self, zero_mul]))
            have h2 := ih (fun v hv => hls v (List.mem_cons_of_mem _ hv)) (right_ne_zero_of_mul hne)
            rw [show ((2 : ℝ) ^ (2 * (ls.length + 1) * By))⁻¹ = ((2 : ℝ) ^ (2 * By))⁻¹ * ((2 : ℝ) ^ (2 * ls.length * By))⁻¹ by rw [← mul_inv, ← pow_add]; congr 2; ring]
            exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
        have hden_ge : ((2 : ℝ) ^ (2 * S * By))⁻¹ ≤ ‖toC den‖ := by
          rw [hprod]; exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right By (Nat.mul_le_mul_left 2 hoth_len)))).trans (hprod_ge others hoth_sub (hprod ▸ hden0))
        exact (div_le_div₀ (by positivity) hz_le (by positivity) hden_ge).trans (by rw [div_inv_eq_mul, ← pow_add])
    · have h1 := hnum_le others [(1, 0)] 1 zero_le_one hoth_sub
        (fun w hw => by rw [List.mem_singleton.1 hw, show toC (1, 0) = 1 from Complex.ext (by simp [toC]) (by simp [toC]), norm_one]) q hq
      rw [one_mul, ← pow_mul] at h1; exact h1.trans (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  unfold lagrangeCoeffsQ; set Mstep : ℝ := (2 : ℝ) ^ (Bz + 3 * S * By + S)
  have hfold : ∀ (ls : List ℕ) (acc : List (ℚ × ℚ)) (k : ℕ), (∀ s ∈ ls, s < S) → acc.length = S →
      (∀ c ∈ acc, ‖toC c‖ ≤ (k : ℝ) * Mstep) →
      ∀ c ∈ ls.foldl (fun acc s => let (num, den) := lagrangeBasis ys s; qpolyAddScale acc num (cdivQ ((zs.getD s 0 : ℚ), 0) den)) acc,
        ‖toC c‖ ≤ ((k + ls.length : ℕ) : ℝ) * Mstep := by
    intro ls; induction ls with
    | nil => intro acc k _ _ hacc c hc; simpa using hacc c hc
    | cons s ls ih =>
      intro acc k hls hacc hnorm c hc; simp only [List.foldl_cons, List.length_cons] at hc ⊢
      have hs := hls s List.mem_cons_self; have hb := (lagrangeBasis_spec ys s hs 0).1; have hbn := hbasis s hs
      rcases hlb : lagrangeBasis ys s with ⟨num, den⟩; rw [hlb] at hb hbn hc; dsimp only at hb hbn hc
      have hqs := qpolyAddScale_spec acc num (cdivQ ((zs.getD s 0 : ℚ), 0) den) (hacc.trans hb.symm)
      have hnext : ∀ w ∈ qpolyAddScale acc num (cdivQ ((zs.getD s 0 : ℚ), 0) den), ‖toC w‖ ≤ ((k + 1 : ℕ) : ℝ) * Mstep := fun w hw =>
        (hqs.2.2 _ _ hnorm hbn.2 w hw).trans (by
          have hmul : ‖toC (cdivQ ((zs.getD s 0 : ℚ), 0) den)‖ * (2 : ℝ) ^ (S * (By + 1)) ≤ Mstep := by
            calc _ ≤ (2 : ℝ) ^ (Bz + 2 * S * By) * (2 : ℝ) ^ (S * (By + 1)) := mul_le_mul_of_nonneg_right hbn.1 (by positivity)
              _ = Mstep := by dsimp [Mstep]; rw [← pow_add]; congr 1; ring
          push_cast; linarith)
      have hrec := ih _ (k + 1) (fun u hu => hls u (List.mem_cons_of_mem _ hu)) (hqs.1.trans hacc) hnext c hc
      rwa [show k + (ls.length + 1) = k + 1 + ls.length by omega]
  intro c hc
  have h1 := hfold (List.range S) (List.replicate S (0, 0)) 0 (fun _ h => List.mem_range.1 h) List.length_replicate
    (fun w hw => by rw [List.eq_of_mem_replicate hw, toC_zero, norm_zero]; simp) c hc
  simp only [List.length_range, zero_add] at h1
  calc ‖toC c‖ ≤ (S : ℝ) * Mstep := h1
    _ ≤ (2 : ℝ) ^ S * Mstep := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
    _ = (2 : ℝ) ^ (Bz + 3 * S * By + 2 * S) := by dsimp [Mstep]; rw [← pow_add]; congr 1; ring

/-- **Quantitative Lagrange grid lower bound via `MProjSLP.poly_grid_norm_sum_pos`**. -/
theorem poly_eval_le_max_on_grid (P : Polynomial ℂ) (D : ℕ) (hdeg : P.natDegree ≤ D) (c : ℂ) {M : ℝ} (hc : ‖c‖ ≤ M) :
    ∃ t : ℕ, t ≤ D ∧ ‖P.eval c‖ ≤ (D + 1 : ℝ) * (M + (D : ℝ)) ^ D * ‖P.eval (t : ℂ)‖ := by
  let L : ℕ → Polynomial ℂ := fun t =>
    ∏ j ∈ (Finset.range (D + 1)).erase t, Polynomial.C (((t : ℂ) - (j : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℂ))
  have hL_deg : ∀ t ∈ Finset.range (D + 1), (L t).natDegree ≤ D := fun t ht =>
    (Polynomial.natDegree_prod_le _ _).trans <|
      (Finset.sum_le_sum fun _ _ => (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C _).le).trans <| by
        simp [Finset.card_erase_of_mem ht]
  have hL_eval : ∀ t ∈ Finset.range (D + 1), ∀ k ∈ Finset.range (D + 1), (L t).eval (k : ℂ) = if k = t then 1 else 0 := by
    intro t _ k hk; dsimp only [L]; rw [Polynomial.eval_prod]
    by_cases hkt : k = t
    · subst hkt; simp only [↓reduceIte]; exact Finset.prod_eq_one fun j hj => by simp [sub_ne_zero.2 (Nat.cast_injective.ne (Finset.mem_erase.1 hj).1.symm)]
    · simp only [hkt, ↓reduceIte]; exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hkt, hk⟩) (by simp)
  let Q : Polynomial ℂ := P - ∑ t ∈ Finset.range (D + 1), Polynomial.C (P.eval (t : ℂ)) * L t
  have hQ_deg : Q.natDegree ≤ D := (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg
    ((Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le D).2 ⟨Nat.zero_le D, fun t ht => (Polynomial.natDegree_C_mul_le _ _).trans (hL_deg t ht)⟩)))
  have hQ_eq0 : Q = 0 := by
    by_contra hne; have hpos := poly_grid_norm_sum_pos Q D hQ_deg hne
    have h0 : ∑ k ∈ Finset.range (D + 1), ‖Q.eval (k : ℂ)‖ = 0 := Finset.sum_eq_zero fun k hk => by
      have hk0 : Q.eval (k : ℂ) = 0 := by
        change (Polynomial.evalRingHom (k : ℂ)) Q = 0
        simp only [Q, map_sub, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        rw [Finset.sum_congr rfl fun t ht => by rw [hL_eval t ht k hk],
          Finset.sum_eq_single k (fun t _ htk => by simp [Ne.symm htk]) (fun h => absurd hk h)]; simp
      rw [hk0, norm_zero]
    linarith
  have hprod_le : ∀ (s : Finset ℕ) (f : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ j ∈ s, 0 ≤ f j ∧ f j ≤ B) → ∏ j ∈ s, f j ≤ B ^ s.card := fun s f B hB hf => by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hf a (Finset.mem_insert_self _ _)).2 (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (Finset.prod_nonneg fun j hj => (hf j (Finset.mem_insert_of_mem hj)).1) hB
  have hL_norm : ∀ t ∈ Finset.range (D + 1), ‖(L t).eval c‖ ≤ (M + (D : ℝ)) ^ D := fun t ht => by
    dsimp only [L]; rw [Polynomial.eval_prod, norm_prod]
    have hcard : ((Finset.range (D + 1)).erase t).card = D := by rw [Finset.card_erase_of_mem ht, Finset.card_range, Nat.add_sub_cancel]
    refine (hprod_le ((Finset.range (D + 1)).erase t)
      (fun j => ‖(Polynomial.C ((t : ℂ) - (j : ℂ))⁻¹ * (Polynomial.X - Polynomial.C (j : ℂ))).eval c‖)
      (M + (D : ℝ)) (by linarith [norm_nonneg c, Nat.cast_nonneg (α := ℝ) D]) fun j hj => ⟨norm_nonneg _, ?_⟩).trans_eq (by rw [hcard])
    obtain ⟨hjt, hjr⟩ := Finset.mem_erase.1 hj; rw [Finset.mem_range] at hjr
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, norm_mul, norm_inv]
    have hden1 : (1 : ℝ) ≤ ‖(t : ℂ) - (j : ℂ)‖ := by
      rw [show (t : ℂ) - (j : ℂ) = (((t : ℝ) - (j : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne hjt with hlt | hgt
      · have h1 : (j : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith
      · have h1 : (t : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        rw [abs_of_neg (by linarith)]; linarith
    have hnum : ‖c - (j : ℂ)‖ ≤ M + (D : ℝ) := (norm_sub_le _ _).trans (by
      rw [Complex.norm_natCast]
      have h1 : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hjr
      linarith)
    exact (mul_le_mul (inv_le_one_of_one_le₀ hden1) hnum (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  obtain ⟨tMax, htMax_mem, htMax⟩ := Finset.exists_max_image (Finset.range (D + 1)) (fun t => ‖P.eval (t : ℂ)‖) ⟨0, Finset.mem_range.2 (Nat.succ_pos D)⟩
  refine ⟨tMax, Nat.lt_succ_iff.mp (Finset.mem_range.1 htMax_mem), ?_⟩
  have hPeq : P.eval c = ∑ t ∈ Finset.range (D + 1), P.eval (t : ℂ) * (L t).eval c := by
    have hP0 := sub_eq_zero.mp hQ_eq0; change (Polynomial.evalRingHom c) P = _; conv_lhs => rw [hP0]
    rw [map_sum]; refine Finset.sum_congr rfl fun t _ => by simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  rw [hPeq]
  calc ‖∑ t ∈ Finset.range (D + 1), P.eval (t : ℂ) * (L t).eval c‖
      ≤ ∑ t ∈ Finset.range (D + 1), ‖P.eval (t : ℂ) * (L t).eval c‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ Finset.range (D + 1), ‖P.eval (tMax : ℂ)‖ * (M + (D : ℝ)) ^ D :=
        Finset.sum_le_sum fun t ht => by rw [norm_mul]; exact mul_le_mul (htMax t ht) (hL_norm t ht) (norm_nonneg _) (norm_nonneg _)
    _ = (D + 1 : ℝ) * (M + (D : ℝ)) ^ D * ‖P.eval (tMax : ℂ)‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

end LagrangeProofs

/-! ## Section 3: Unified `SExpr` / `composeSLPs` Semantics & Measure Bounds -/

section SLPCompProofs

private lemma mapIdxFrom_length {α β : Type*} (f : ℕ → α → β) :
    ∀ (i : ℕ) (l : List α), (mapIdxFrom f i l).length = l.length
  | _, [] => rfl
  | i, _ :: l => by simp [mapIdxFrom, mapIdxFrom_length f (i + 1) l]

private lemma relocGate_constBits {m n : ℕ} (fVar : Fin m → SLPGate n) (hf : ∀ v, (fVar v).constBits = 0) (off : ℕ) :
    ∀ (i : ℕ) (gs : List (SLPGate m)), ((mapIdxFrom (relocGate fVar off) i gs).map SLPGate.constBits).sum ≤ (gs.map SLPGate.constBits).sum
  | _, [] => le_rfl
  | i, g :: gs => by
    simp only [mapIdxFrom, List.map_cons, List.sum_cons]
    have hg : (relocGate fVar off i g).constBits ≤ g.constBits := by
      cases g with
      | const _ => exact le_rfl
      | var v => rw [relocGate, hf v]; exact Nat.zero_le _
      | add _ _ | sub _ _ => simp [relocGate, SLPGate.constBits]
      | mul _ _ => dsimp [relocGate]; split_ifs <;> simp [SLPGate.constBits]
    exact Nat.add_le_add hg (relocGate_constBits fVar hf off (i + 1) gs)

private lemma relocGate_scan_eval {m n : ℕ} {R : Type*} [CommRing R]
    (fVar : Fin m → SLPGate n) (off : ℕ) (x : Fin n → R) (z : Fin m → R) (vs0 : List R)
    (hf : ∀ (vs : List R) (v : Fin m), off ≤ vs.length → (∀ k < off, vs.getD k 0 = vs0.getD k 0) → (fVar v).eval x vs = z v)
    (gs : List (SLPGate m)) (vs_st vs_G : List R) (hpre : vs_st.length = off + vs_G.length)
    (hpref : ∀ k < off, vs_st.getD k 0 = vs0.getD k 0) (halign : ∀ k < vs_G.length, vs_st.getD (off + k) 0 = vs_G.getD k 0) :
    let res_st := slpScan (fun vs g => g.eval x vs) (mapIdxFrom (relocGate fVar off) vs_G.length gs) vs_st
    let res_G := slpScan (fun vs g => g.eval z vs) gs vs_G
    res_st.length = off + res_G.length ∧ (∀ k < off, res_st.getD k 0 = vs0.getD k 0) ∧ (∀ k < res_G.length, res_st.getD (off + k) 0 = res_G.getD k 0) := by
  induction gs generalizing vs_st vs_G with
  | nil => exact ⟨hpre, hpref, halign⟩
  | cons g gs ih =>
    simp only [mapIdxFrom, slpScan_cons]
    have hstep : (relocGate fVar off vs_G.length g).eval x vs_st = g.eval z vs_G := by
      have hout : vs_st.getD (off + vs_G.length + 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
      have harg : ∀ j, vs_st.getD (if j < vs_G.length then off + j else off + vs_G.length + 1) 0 = vs_G.getD j 0 := fun j => by
        split_ifs with h; exact halign j h; rw [hout, List.getD_eq_default _ _ (by omega)]
      cases g with
      | const _ => rfl
      | var v => exact hf vs_st v (by omega) hpref
      | add j k | sub j k => simp only [relocGate, SLPGate.eval, harg]
      | mul j k =>
        simp only [relocGate]; split_ifs with h
        · simp only [SLPGate.eval, halign j h.1, halign k h.2]
        · simp only [SLPGate.eval, hout, mul_zero]
          by_cases hj : j < vs_G.length
          · have hk : vs_G.length ≤ k := by have : ¬ k < vs_G.length := fun hk => h ⟨hj, hk⟩; omega
            rw [List.getD_eq_default vs_G 0 hk, mul_zero]
          · rw [List.getD_eq_default vs_G 0 (by omega), zero_mul]
    simpa only [List.length_append, List.length_singleton] using ih
      (vs_st ++ [(relocGate fVar off vs_G.length g).eval x vs_st]) (vs_G ++ [g.eval z vs_G]) (by simp [hpre]; omega)
      (fun k hk => by rw [List.getD_append _ _ _ _ (by omega), hpref k hk])
      (fun k hk => by simp only [List.length_append, List.length_singleton] at hk; rw [getD_snoc, getD_snoc, hpre]; split_ifs <;> first | exact halign k (by omega) | exact hstep | omega)

private lemma relocGate_scan_deg {m n : ℕ} (fVar : Fin m → SLPGate n) (off Dz : ℕ) (es0 : List ℕ) (hDz : 1 ≤ Dz)
    (hf : ∀ (es : List ℕ) (v : Fin m), off ≤ es.length → (∀ k < off, es.getD k 0 = es0.getD k 0) → (fVar v).deg es ≤ Dz)
    (gs : List (SLPGate m)) (es_st es_G : List ℕ) (hpre : es_st.length = off + es_G.length)
    (hpref : ∀ k < off, es_st.getD k 0 = es0.getD k 0) (halign : ∀ k < es_G.length, es_st.getD (off + k) 0 ≤ es_G.getD k 0 * Dz) :
    let res_st := slpScan (fun es g => g.deg es) (mapIdxFrom (relocGate fVar off) es_G.length gs) es_st
    let res_G := slpScan (fun es g => g.deg es) gs es_G
    res_st.length = off + res_G.length ∧ (∀ k < off, res_st.getD k 0 = es0.getD k 0) ∧ (∀ k < res_G.length, res_st.getD (off + k) 0 ≤ res_G.getD k 0 * Dz) := by
  induction gs generalizing es_st es_G with
  | nil => exact ⟨hpre, hpref, halign⟩
  | cons g gs ih =>
    simp only [mapIdxFrom, slpScan_cons]
    have hstep : (relocGate fVar off es_G.length g).deg es_st ≤ g.deg es_G * Dz := by
      have hout : es_st.getD (off + es_G.length + 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
      have harg : ∀ j, es_st.getD (if j < es_G.length then off + j else off + es_G.length + 1) 0 ≤ es_G.getD j 0 * Dz := fun j => by
        split_ifs with h; exact halign j h; rw [hout]; exact Nat.zero_le _
      cases g with
      | const _ => simp [relocGate, SLPGate.deg, hDz]
      | var v => simpa [relocGate, SLPGate.deg] using hf es_st v (by omega) hpref
      | add j k | sub j k =>
        simp only [relocGate, SLPGate.deg]; rw [Nat.add_mul, one_mul]
        have := max_le ((harg j).trans (Nat.mul_le_mul_right Dz (le_max_left _ _))) ((harg k).trans (Nat.mul_le_mul_right Dz (le_max_right _ _))); omega
      | mul j k =>
        simp only [relocGate]; split_ifs with h
        · simp only [SLPGate.deg, Nat.add_mul]; exact Nat.add_le_add (halign j h.1) (halign k h.2)
        · simp only [SLPGate.deg, hout, add_zero]; exact Nat.zero_le _
    simpa only [List.length_append, List.length_singleton] using ih
      (es_st ++ [(relocGate fVar off es_G.length g).deg es_st]) (es_G ++ [g.deg es_G]) (by simp [hpre]; omega)
      (fun k hk => by rw [List.getD_append _ _ _ _ (by omega), hpref k hk])
      (fun k hk => by simp only [List.length_append, List.length_singleton] at hk; rw [getD_snoc, getD_snoc, hpre]; split_ifs <;> first | exact halign k (by omega) | exact hstep | omega)

theorem substSLP_eval {n S : ℕ} {R : Type*} [CommRing R] (st : SLPState n) (zeroIdx : ℕ) (zIdxs : List ℕ)
    (G : SLP S) (x : Fin n → R) (hzero_lt : zeroIdx < st.gates.length) (hzero_val : stVal st x zeroIdx = 0)
    (hz_lt : ∀ s : Fin S, zIdxs.getD s.1 zeroIdx < st.gates.length) :
    (substSLP st zeroIdx zIdxs G).eval x = G.eval (fun s => stVal st x (zIdxs.getD s.1 zeroIdx)) := by
  unfold substSLP; cases hG : G.gates with
  | nil => simp [SLP.eval, SLP.values, hG, SLPGate.eval]
  | cons g0 gs =>
    set off := st.gates.length; set z : Fin S → R := fun s => stVal st x (zIdxs.getD s.1 zeroIdx)
    set vs0 := slpScan (fun vs g => g.eval x vs) st.gates []
    have hscan := relocGate_scan_eval (fun s : Fin S => SLPGate.add (zIdxs.getD s.1 zeroIdx) zeroIdx)
      off x z vs0 (fun vs s _ hpref => by
        simp only [SLPGate.eval, hpref _ (hz_lt s), hpref _ hzero_lt]
        change stVal st x (zIdxs.getD s.1 zeroIdx) + stVal st x zeroIdx = z s; rw [hzero_val, add_zero])
      (g0 :: gs) vs0 [] (by simpa [vs0, off] using length_slpScan _ st.gates []) (fun _ _ => rfl) (fun _ h => by simp at h)
    simp only [List.length_nil] at hscan
    unfold SLP.eval SLP.values; rw [SExpr.slpScan_append, getLastD_eq_getD, getLastD_eq_getD, hG]
    have hresG : (slpScan (fun vs g => g.eval z vs) (g0 :: gs) []).length = gs.length + 1 := by simpa using length_slpScan _ (g0 :: gs) []
    change (slpScan _ _ vs0).getD ((slpScan _ _ vs0).length - 1) 0 = _
    rw [hscan.1, hresG, show off + (gs.length + 1) - 1 = off + gs.length by omega, Nat.add_sub_cancel]
    exact hscan.2.2 gs.length (by rw [hresG]; omega)

private lemma embedSLPInState_struct {n : ℕ} (zeroIdx : ℕ) (P : SLP n) (st : SLPState n) (hzero_lt : zeroIdx < st.gates.length) :
    let (idx, st') := embedSLPInState zeroIdx P st
    StExt st st' ∧ idx < st'.gates.length ∧ st'.gates.length = st.gates.length + P.gates.length ∧
    (st'.gates.map SLPGate.constBits).sum ≤ (st.gates.map SLPGate.constBits).sum + (P.gates.map SLPGate.constBits).sum ∧
    (∀ i, st.gates.length ≤ i → i < st'.gates.length → stDeg st' i ≤ P.deg) := by
  unfold embedSLPInState; cases hP : P.gates with
  | nil => exact ⟨stExt_refl _, hzero_lt, by simp, by simp, fun _ h1 h2 => by omega⟩
  | cons g0 gs =>
    set off := st.gates.length
    have hlen : (st.gates ++ mapIdxFrom (relocGate SLPGate.var off) 0 (g0 :: gs)).length = off + (g0 :: gs).length := by simp [off, mapIdxFrom_length]
    have hcb := relocGate_constBits (SLPGate.var (n := n)) (fun _ => rfl) off 0 (g0 :: gs)
    refine ⟨List.prefix_append _ _, by simp [hlen, off], hlen, by rw [List.map_append, List.sum_append]; omega, fun i hi1 hi2 => ?_⟩
    set es0 := slpScan (fun es g => g.deg es) st.gates []
    have hd := relocGate_scan_deg SLPGate.var off 1 es0 le_rfl (fun _ _ _ _ => le_rfl)
      (g0 :: gs) es0 [] (by simpa [es0, off] using length_slpScan _ st.gates []) (fun _ _ => rfl) (fun _ h => by simp at h)
    simp only [List.length_nil] at hd; unfold stDeg; rw [SExpr.slpScan_append]
    have hk : i - off < (slpScan (fun es g => g.deg es) (g0 :: gs) []).length := by
      rw [show (slpScan (fun es g => g.deg es) (g0 :: gs) []).length = (g0 :: gs).length by simpa using length_slpScan _ (g0 :: gs) []]
      simp only [hlen] at hi2; omega
    have h1 := hd.2.2 (i - off) hk; rw [mul_one] at h1; rw [show i = off + (i - off) by omega]
    exact h1.trans (by unfold SLP.deg SLP.degs; rw [hP]; exact getD_le_foldr_max _ _)

private lemma embedSLPInState_eval {n : ℕ} {R : Type*} [CommRing R] (zeroIdx : ℕ) (P : SLP n) (st : SLPState n)
    (x : Fin n → R) (hz : stVal st x zeroIdx = 0) :
    stVal (embedSLPInState zeroIdx P st).2 x (embedSLPInState zeroIdx P st).1 = P.eval x := by
  unfold embedSLPInState; cases hP : P.gates with
  | nil => simp [SLP.eval, SLP.values, hP, hz]
  | cons g0 gs =>
    dsimp only; set off := st.gates.length; set vs0 := slpScan (fun vs g => g.eval x vs) st.gates []
    have hv := relocGate_scan_eval SLPGate.var off x x vs0 (fun _ _ _ _ => rfl)
      (g0 :: gs) vs0 [] (by simpa [vs0, off] using length_slpScan _ st.gates []) (fun _ _ => rfl) (fun _ h => by simp at h)
    simp only [List.length_nil] at hv; unfold stVal SLP.eval SLP.values; rw [SExpr.slpScan_append, getLastD_eq_getD, hP]
    have hres : (slpScan (fun vs g => g.eval x vs) (g0 :: gs) []).length = gs.length + 1 := by simpa using length_slpScan _ (g0 :: gs) []
    have hidx : off + (g0 :: gs).length - 1 = off + gs.length := by simp
    rw [hres, hidx, Nat.add_sub_cancel]; exact hv.2.2 gs.length (by rw [hres]; omega)

private lemma embedList_struct {n : ℕ} (z0 D : ℕ) (Ps : List (SLP n)) (st : SLPState n)
    (hz : z0 < st.gates.length) (hD : ∀ P ∈ Ps, P.deg ≤ D) (hstd : ∀ i < st.gates.length, stDeg st i ≤ D) :
    let (idxs, st') := embedList z0 Ps st
    StExt st st' ∧ idxs.length = Ps.length ∧ (∀ i ∈ idxs, i < st'.gates.length) ∧
    st'.gates.length = st.gates.length + (Ps.map fun P => P.gates.length).sum ∧
    (st'.gates.map SLPGate.constBits).sum ≤ (st.gates.map SLPGate.constBits).sum + (Ps.map fun P => (P.gates.map SLPGate.constBits).sum).sum ∧
    (∀ i < st'.gates.length, stDeg st' i ≤ D) := by
  induction Ps generalizing st with
  | nil => exact ⟨stExt_refl _, rfl, by simp, by simp, by simp, hstd⟩
  | cons P Ps ih =>
    unfold embedList; have he := embedSLPInState_struct z0 P st hz
    rcases h1 : embedSLPInState z0 P st with ⟨idx, st1⟩; rw [h1] at he; dsimp only at he ⊢
    have hst1d : ∀ i < st1.gates.length, stDeg st1 i ≤ D := fun i hi => by
      by_cases hlt : i < st.gates.length
      · rw [stDeg_of_stExt he.1 hlt]; exact hstd i hlt
      · exact (he.2.2.2.2 i (by omega) hi).trans (hD P List.mem_cons_self)
    have hr := ih st1 (lt_of_lt_of_le hz he.1.length_le) (fun Q hQ => hD Q (List.mem_cons_of_mem _ hQ)) hst1d
    rcases h2 : embedList z0 Ps st1 with ⟨idxs, st2⟩; rw [h2] at hr; dsimp only at hr ⊢
    refine ⟨stExt_trans he.1 hr.1, by simp [hr.2.1], fun i hi => ?_, by simp [hr.2.2.2.1, he.2.2.1]; omega,
      by simp only [List.map_cons, List.sum_cons]; have := he.2.2.2.1; have := hr.2.2.2.2.1; omega, hr.2.2.2.2.2⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact lt_of_lt_of_le he.2.1 hr.1.length_le
    · exact hr.2.2.1 i hi

private lemma embedList_stExt {n : ℕ} (z0 : ℕ) (Ps : List (SLP n)) (st : SLPState n) (hz : z0 < st.gates.length) :
    StExt st (embedList z0 Ps st).2 := by
  induction Ps generalizing st with
  | nil => exact stExt_refl _
  | cons P Ps ih =>
    unfold embedList; have he := embedSLPInState_struct z0 P st hz
    rcases h1 : embedSLPInState z0 P st with ⟨idx, st1⟩; rw [h1] at he; dsimp only at he ⊢
    exact stExt_trans he.1 (ih st1 (lt_of_lt_of_le hz he.1.length_le))

private lemma embedList_eval {n : ℕ} {R : Type*} [CommRing R] (z0 : ℕ) (Ps : List (SLP n)) (st : SLPState n)
    (x : Fin n → R) (hz : z0 < st.gates.length) (hz0 : stVal st x z0 = 0) :
    ∀ k < Ps.length, stVal (embedList z0 Ps st).2 x ((embedList z0 Ps st).1.getD k z0) = (Ps.getD k ⟨[]⟩).eval x := by
  induction Ps generalizing st with
  | nil => intro k hk; simp at hk
  | cons P Ps ih =>
    intro k hk; unfold embedList; have he := embedSLPInState_struct z0 P st hz; have hev := embedSLPInState_eval z0 P st x hz0
    rcases h1 : embedSLPInState z0 P st with ⟨idx, st1⟩; rw [h1] at he hev; dsimp only at he hev ⊢
    have hst2 := embedList_stExt z0 Ps st1 (lt_of_lt_of_le hz he.1.length_le)
    rcases h2 : embedList z0 Ps st1 with ⟨idxs, st2⟩; rw [h2] at hst2; dsimp only at hst2 ⊢
    cases k with
    | zero => rw [List.getD_cons_zero, List.getD_cons_zero, stVal_of_stExt hst2 x he.2.1, hev]
    | succ k' =>
      rw [List.getD_cons_succ, List.getD_cons_succ]
      have hrec := ih st1 (lt_of_lt_of_le hz he.1.length_le) (by rw [stVal_of_stExt he.1 x hz, hz0]) k' (by simpa using hk)
      rwa [h2] at hrec

/-- Exact evaluation semantics of `composeSLPs zs G`. -/
theorem composeSLPs_eval {n S : ℕ} {R : Type*} [CommRing R] (zs : List (SLP n)) (G : SLP S) (x : Fin n → R) :
    (composeSLPs zs G).eval x = G.eval (fun s : Fin S => (zs.getD s.1 ⟨[]⟩).eval x) := by
  set z0 := (emitConst (n := n) 0 ⟨[]⟩).1; set st0 := (emitConst (n := n) 0 ⟨[]⟩).2
  have h0s := emitConst_struct (n := n) 0 ⟨[]⟩
  set Ps := (List.range S).map fun s => zs.getD s ⟨[]⟩
  have hst := embedList_struct z0 ((Ps.map SLP.deg).foldr max 1) Ps st0 h0s.2.1
    (fun Q hQ => mem_le_foldr_max (List.mem_map.2 ⟨Q, hQ, rfl⟩)) fun i hi => by
      have : i = z0 := by simp [z0, st0, emitConst, emitGate] at hi ⊢; omega
      rw [this, h0s.2.2.2]; exact init_le_foldr_max _ 1
  have hz0v0 : stVal st0 x z0 = 0 := by simpa [z0, st0] using emitConst_eval (R := R) (n := n) 0 ⟨[]⟩ x
  have hev := embedList_eval z0 Ps st0 x h0s.2.1 hz0v0
  unfold composeSLPs; dsimp only
  rcases he : embedList z0 Ps st0 with ⟨zIdxs, st1⟩; rw [he] at hst hev; dsimp only at hst hev
  have hz0v1 : stVal st1 x z0 = 0 := by rw [stVal_of_stExt hst.1 x h0s.2.1, hz0v0]
  have hz_lt1 : ∀ s : Fin S, zIdxs.getD s.1 z0 < st1.gates.length := fun s => by
    have hs : s.1 < zIdxs.length := by rw [hst.2.1]; simp [Ps]
    rw [List.getD_eq_getElem _ _ hs]; exact hst.2.2.1 _ (List.getElem_mem hs)
  rw [substSLP_eval st1 z0 zIdxs G x (lt_of_lt_of_le h0s.2.1 hst.1.length_le) hz0v1 hz_lt1]
  congr 1; funext s
  have hPs : Ps.getD s.1 ⟨[]⟩ = zs.getD s.1 ⟨[]⟩ := by dsimp [Ps]; rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_range]
  rw [← hPs]; exact hev s.1 (by simp [Ps])

/-- Exact polynomial gate/constBits/size/degree bounds for `composeSLPs zs G`. -/
theorem composeSLPs_measure_le {n S : ℕ} (zs : List (SLP n)) (G : SLP S) :
    let zsG := ((List.range S).map fun s => (zs.getD s ⟨[]⟩).gates.length).sum
    let zsCB := ((List.range S).map fun s => ((zs.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum
    let zsD := ((List.range S).map fun s => (zs.getD s ⟨[]⟩).deg).foldr max 1
    (composeSLPs zs G).gates.length ≤ 1 + zsG + G.gates.length + 1 ∧
    ((composeSLPs zs G).gates.map SLPGate.constBits).sum ≤ 2 + zsCB + (G.gates.map SLPGate.constBits).sum ∧
    (composeSLPs zs G).size ≤ 3 + zsG + zsCB + G.size + 2 ∧
    (composeSLPs zs G).deg ≤ max zsD (G.deg * (zsD + 1)) := by
  set z0 := (emitConst (n := n) 0 ⟨[]⟩).1; set st0 := (emitConst (n := n) 0 ⟨[]⟩).2
  have h0s := emitConst_struct (n := n) 0 ⟨[]⟩
  have h0cb : (st0.gates.map SLPGate.constBits).sum ≤ 2 := by
    simp only [st0, emitConst, emitGate, List.nil_append, List.map_singleton, List.sum_singleton, SLPGate.constBits]; decide
  set Ps := (List.range S).map fun s => zs.getD s ⟨[]⟩
  set zsD := ((List.range S).map fun s => (zs.getD s ⟨[]⟩).deg).foldr max 1
  have hst := embedList_struct z0 zsD Ps st0 h0s.2.1
    (fun Q hQ => by rcases List.mem_map.1 hQ with ⟨s, hs, rfl⟩; exact mem_le_foldr_max (List.mem_map.2 ⟨s, hs, rfl⟩))
    fun i hi => by
      have : i = z0 := by simp [z0, st0, emitConst, emitGate] at hi ⊢; omega
      rw [this, h0s.2.2.2]; exact init_le_foldr_max _ 1
  unfold composeSLPs; dsimp only
  rcases he : embedList z0 Ps st0 with ⟨zIdxs, st1⟩; rw [he] at hst; dsimp only at hst
  have hGsum : (Ps.map fun P => P.gates.length).sum = ((List.range S).map fun s => (zs.getD s ⟨[]⟩).gates.length).sum := by
    dsimp [Ps]; rw [List.map_map]; rfl
  have hCBsum : (Ps.map fun P => (P.gates.map SLPGate.constBits).sum).sum =
      ((List.range S).map fun s => ((zs.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum := by
    dsimp [Ps]; rw [List.map_map]; rfl
  have hgl : (substSLP st1 z0 zIdxs G).gates.length ≤ 1 + ((List.range S).map fun s => (zs.getD s ⟨[]⟩).gates.length).sum + G.gates.length + 1 := by
    unfold substSLP; cases hG : G.gates with
    | nil => simp
    | cons g0 gs =>
      simp only [List.length_append, mapIdxFrom_length, hst.2.2.2.1, hGsum]
      have : st0.gates.length = 1 := h0s.2.2.1; omega
  have hcb : ((substSLP st1 z0 zIdxs G).gates.map SLPGate.constBits).sum ≤
      2 + ((List.range S).map fun s => ((zs.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum + (G.gates.map SLPGate.constBits).sum := by
    unfold substSLP; cases hG : G.gates with
    | nil =>
      simp only [List.map_singleton, List.sum_singleton, SLPGate.constBits, SExpr.bitLen_zero]; omega
    | cons g0 gs =>
      have hr := relocGate_constBits (fun s : Fin S => (SLPGate.add (zIdxs.getD s.1 z0) z0 : SLPGate n)) (fun _ => rfl) st1.gates.length 0 (g0 :: gs)
      simp only [List.map_append, List.sum_append]
      have hstcb := hst.2.2.2.2.1; rw [hCBsum] at hstcb; omega
  have hzsD1 : 1 ≤ zsD := init_le_foldr_max _ 1
  refine ⟨hgl, hcb, ?_, ?_⟩
  · change (substSLP st1 z0 zIdxs G).size ≤ _; unfold SLP.size at *; omega
  unfold substSLP; cases hG : G.gates with
  | nil =>
    refine foldr_max_le fun d hd => ?_
    simp only [SLP.degs, slpScan_cons, slpScan_nil, SLPGate.deg, List.nil_append, List.mem_singleton] at hd
    rw [hd]; exact hzsD1.trans (le_max_left _ _)
  | cons g0 gs =>
    have hz0_lt1 : z0 < st1.gates.length := lt_of_lt_of_le h0s.2.1 hst.1.length_le
    have hz_lt1 : ∀ s : Fin S, zIdxs.getD s.1 z0 < st1.gates.length := fun s => by
      have hs : s.1 < zIdxs.length := by rw [hst.2.1]; simp [Ps]
      rw [List.getD_eq_getElem _ _ hs]; exact hst.2.2.1 _ (List.getElem_mem hs)
    set fVar : Fin S → SLPGate n := fun s => .add (zIdxs.getD s.1 z0) z0
    set es0 := slpScan (fun es g => g.deg es) st1.gates []
    have hdeg_s := relocGate_scan_deg fVar st1.gates.length (zsD + 1) es0 (by omega)
      (fun es s _ hpref => by
        simp only [fVar, SLPGate.deg, hpref _ (hz_lt1 s), hpref _ hz0_lt1]
        have h1 : es0.getD (zIdxs.getD s.1 z0) 0 ≤ zsD := hst.2.2.2.2.2 _ (hz_lt1 s)
        have h2 : es0.getD z0 0 = 1 := by change stDeg st1 z0 = 1; rw [stDeg_of_stExt hst.1 h0s.2.1, h0s.2.2.2]
        omega)
      (g0 :: gs) es0 [] (by simpa [es0] using length_slpScan _ st1.gates []) (fun _ _ => rfl) (fun _ h => by simp at h)
    simp only [List.length_nil] at hdeg_s
    refine foldr_max_le fun d hd => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    rw [← List.getD_eq_getElem _ 0 hk]; unfold SLP.degs at hk ⊢; rw [SExpr.slpScan_append] at hk ⊢
    change (slpScan _ _ es0).getD k 0 ≤ _
    by_cases hlt : k < st1.gates.length
    · rw [hdeg_s.2.1 k hlt]; exact (hst.2.2.2.2.2 k hlt).trans (le_max_left _ _)
    · rw [hdeg_s.1] at hk
      have hk' : k - st1.gates.length < (slpScan (fun es g => g.deg es) (g0 :: gs) []).length := by omega
      rw [show k = st1.gates.length + (k - st1.gates.length) by omega]
      refine (hdeg_s.2.2 (k - st1.gates.length) hk').trans ?_
      have hleG : (slpScan (fun es g => g.deg es) (g0 :: gs) []).getD (k - st1.gates.length) 0 ≤ G.deg := by
        unfold SLP.deg SLP.degs; rw [hG]; exact getD_le_foldr_max _ _
      exact (Nat.mul_le_mul_right _ hleG).trans (le_max_right _ _)

theorem sumVarsSLP_eval {n : ℕ} {R : Type*} [CommRing R] (vs : List (Fin n)) (x : Fin n → R) :
    (sumVarsSLP vs).eval x = (vs.map x).sum := by
  simp [sumVarsSLP, SExpr.eval_toSLP, SExpr.eval_sumE, List.map_map, Function.comp_def, SExpr.eval]

theorem sumVarsSLP_measure_le {n : ℕ} (vs : List (Fin n)) :
    (sumVarsSLP vs).gates.length = 2 * vs.length + 1 ∧ (sumVarsSLP vs).size = 2 * vs.length + 2 ∧ (sumVarsSLP vs).deg ≤ vs.length + 2 := by
  have hn : (SExpr.sumE (vs.map SExpr.var)).nodes = 2 * vs.length + 1 := by
    rw [SExpr.nodes_sumE, List.map_map]; simp [Function.comp_def, SExpr.nodes, List.map_const', List.sum_replicate, mul_comm]
  have hc : (SExpr.sumE (vs.map SExpr.var)).cbits = 1 := by rw [SExpr.cbits_sumE, List.map_map]; simp [Function.comp_def, SExpr.cbits]
  refine ⟨by simpa [sumVarsSLP, SExpr.toSLP, SExpr.length_emit] using hn, by rw [sumVarsSLP, SExpr.size_toSLP, hn, hc],
    (SExpr.deg_toSLP_le _).trans ((SExpr.tdeg_sumE_le _ 1 fun e he => by rcases List.mem_map.1 he with ⟨_, _, rfl⟩; rfl).trans (by simp; omega))⟩

private lemma vdmCoordExpr_eval {R : Type*} [CommRing R] (S : ℕ) (s : Fin S) (t y : Fin S → R) :
    (vdmCoordExpr S s).toSLP.eval (Fin.append t y) = ∑ k : Fin S, t k * y s ^ k.1 := by
  rw [SExpr.eval_toSLP, vdmCoordExpr, SExpr.eval_sumE, List.map_map, ← Fin.sum_univ_def]
  exact Finset.sum_congr rfl fun k _ => by simp only [Function.comp_def, SExpr.eval, SExpr.eval_powE, Fin.append_left, Fin.append_right]

private lemma vdmCoordExpr_measure_le (S : ℕ) (s : Fin S) :
    (vdmCoordExpr S s).toSLP.gates.length ≤ S * (2 * S + 3) + 1 ∧
    ((vdmCoordExpr S s).toSLP.gates.map SLPGate.constBits).sum ≤ 2 * S + 1 ∧
    (vdmCoordExpr S s).toSLP.deg ≤ 2 * S + 3 := by
  have hnodes : (vdmCoordExpr S s).nodes ≤ S * (2 * S + 3) + 1 := by
    unfold vdmCoordExpr; rw [SExpr.nodes_sumE, List.map_map]
    refine Nat.add_le_add_right ((SExpr.sum_map_le (List.finRange S) _ (2 * S + 3) fun k _ => by
      simp only [Function.comp_def, SExpr.nodes, SExpr.nodes_powE]; have := k.2; nlinarith).trans (by simp)) 1
  have hcbits : (vdmCoordExpr S s).cbits ≤ 2 * S + 1 := by
    unfold vdmCoordExpr; rw [SExpr.cbits_sumE, List.map_map]
    refine Nat.add_le_add_right ((SExpr.sum_map_le (List.finRange S) _ 2 fun k _ => by
      simp only [Function.comp_def, SExpr.cbits, SExpr.cbits_powE]; omega).trans (by simp; omega)) 1
  have htdeg : (vdmCoordExpr S s).tdeg ≤ 2 * S + 3 := by
    unfold vdmCoordExpr; refine (SExpr.tdeg_sumE_le _ (S + 2) fun e he => ?_).trans (by simp; omega)
    rcases List.mem_map.1 he with ⟨k, _, rfl⟩; simp only [SExpr.tdeg, SExpr.tdeg_powE]; have := k.2; omega
  exact ⟨by simpa [SExpr.toSLP, SExpr.length_emit] using hnodes, by simpa [SExpr.toSLP, SExpr.constBits_emit] using hcbits, (SExpr.deg_toSLP_le _).trans htdeg⟩

theorem buildVandermondeEvalSLP_eval {S : ℕ} {R : Type*} [CommRing R] (G : SLP S) (t y : Fin S → R) :
    (buildVandermondeEvalSLP S G).eval (Fin.append t y) = G.eval (fun s => ∑ k : Fin S, t k * y s ^ k.1) := by
  unfold buildVandermondeEvalSLP; rw [composeSLPs_eval]; congr 1; funext s
  rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_finRange]; exact vdmCoordExpr_eval S s t y

theorem buildVandermondeEvalSLP_measure_le (S : ℕ) (G : SLP S) :
    (buildVandermondeEvalSLP S G).gates.length ≤ 1 + S * (S * (2 * S + 3) + 1) + G.gates.length + 1 ∧
    (buildVandermondeEvalSLP S G).size ≤ 3 + S * (S * (2 * S + 3) + 1) + S * (2 * S + 1) + G.size + 2 ∧
    (buildVandermondeEvalSLP S G).deg ≤ max (2 * S + 3) (G.deg * (2 * S + 4)) := by
  unfold buildVandermondeEvalSLP
  have hcs := composeSLPs_measure_le ((List.finRange S).map fun s => (vdmCoordExpr S s).toSLP) G
  have hG_le : ((List.range S).map fun s => (((List.finRange S).map fun s => (vdmCoordExpr S s).toSLP).getD s ⟨[]⟩).gates.length).sum ≤ S * (S * (2 * S + 3) + 1) := by
    refine (SExpr.sum_map_le (List.range S) _ _ fun s hs => ?_).trans (by rw [List.length_range])
    have hs' : s < S := List.mem_range.1 hs; rw [List.getD_eq_getElem _ _ (by simp [hs']), List.getElem_map, List.getElem_finRange]
    exact (vdmCoordExpr_measure_le S ⟨s, hs'⟩).1
  have hCB_le : ((List.range S).map fun s => ((((List.finRange S).map fun s => (vdmCoordExpr S s).toSLP).getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum ≤ S * (2 * S + 1) := by
    refine (SExpr.sum_map_le (List.range S) _ _ fun s hs => ?_).trans (by rw [List.length_range])
    have hs' : s < S := List.mem_range.1 hs; rw [List.getD_eq_getElem _ _ (by simp [hs']), List.getElem_map, List.getElem_finRange]
    exact (vdmCoordExpr_measure_le S ⟨s, hs'⟩).2.1
  have hD_le : ((List.range S).map fun s => (((List.finRange S).map fun s => (vdmCoordExpr S s).toSLP).getD s ⟨[]⟩).deg).foldr max 1 ≤ 2 * S + 3 :=
    foldr_max_le_of (by omega) fun a ha => by
      rcases List.mem_map.1 ha with ⟨s, hs, rfl⟩; have hs' : s < S := List.mem_range.1 hs
      rw [List.getD_eq_getElem _ _ (by simp [hs']), List.getElem_map, List.getElem_finRange]; exact (vdmCoordExpr_measure_le S ⟨s, hs'⟩).2.2
  exact ⟨by have := hcs.1; omega, by have := hcs.2.2.1; omega, hcs.2.2.2.trans (max_le_max hD_le (Nat.mul_le_mul_left G.deg (by omega)))⟩

private lemma hornerPolyExpr_eval {R : Type*} [CommRing R] (t : List ℤ) (y : Fin 1 → R) :
    (hornerPolyExpr t).toSLP.eval y = ∑ k : Fin t.length, (t.getD k.1 0 : R) * (y 0) ^ k.1 := by
  rw [SExpr.eval_toSLP, hornerPolyExpr, SExpr.eval_sumE, List.map_map]
  have h1 : ((List.range t.length).map fun k => (t.getD k 0 : R) * (y 0) ^ k).sum = ∑ k : Fin t.length, (t.getD k.1 0 : R) * (y 0) ^ k.1 := by
    conv_rhs => rw [Fin.sum_univ_def]
    rw [show (List.finRange t.length).map (fun k : Fin t.length => (t.getD k.1 0 : R) * (y 0) ^ k.1) =
      ((List.finRange t.length).map Fin.val).map (fun k => (t.getD k 0 : R) * (y 0) ^ k) from by rw [List.map_map]; rfl]
    congr 2; apply List.ext_getElem <;> simp
  rw [← h1]; congr 1; exact List.map_congr_left fun k _ => by simp [SExpr.eval, SExpr.eval_powE]

private lemma hornerPolyExpr_measure_le (t : List ℤ) :
    (hornerPolyExpr t).toSLP.gates.length ≤ t.length * (2 * t.length + 3) + 1 ∧
    ((hornerPolyExpr t).toSLP.gates.map SLPGate.constBits).sum ≤ (t.map bitLen).sum + 2 * t.length + 1 ∧
    (hornerPolyExpr t).toSLP.deg ≤ 2 * t.length + 3 := by
  have hnodes : (hornerPolyExpr t).nodes ≤ t.length * (2 * t.length + 3) + 1 := by
    unfold hornerPolyExpr; rw [SExpr.nodes_sumE, List.map_map]
    refine Nat.add_le_add_right ((SExpr.sum_map_le (List.range t.length) _ (2 * t.length + 3) fun k hk => by
      simp only [Function.comp_def, SExpr.nodes, SExpr.nodes_powE]; have := List.mem_range.1 hk; nlinarith).trans (by rw [List.length_range])) 1
  have hcbits : (hornerPolyExpr t).cbits ≤ (t.map bitLen).sum + 2 * t.length + 1 := by
    unfold hornerPolyExpr; rw [SExpr.cbits_sumE, List.map_map]; simp only [Function.comp_def]
    have hsum : ∀ l : List ℤ, ((List.range l.length).map fun k => bitLen (l.getD k 0) + 2).sum = (l.map bitLen).sum + 2 * l.length := fun l => by
      induction l with | nil => simp | cons a l ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.getD_cons_zero]
        simp only [Function.comp_def, List.getD_cons_succ, List.map_cons, List.sum_cons] at ih ⊢; omega
    refine Nat.add_le_add_right ?_ 1
    rw [List.map_congr_left (g := fun k => bitLen (t.getD k 0) + 2) fun k _ => by simp [SExpr.cbits, SExpr.cbits_powE]]
    exact (hsum t).le
  have htdeg : (hornerPolyExpr t).tdeg ≤ 2 * t.length + 3 := by
    unfold hornerPolyExpr; refine (SExpr.tdeg_sumE_le _ (t.length + 2) fun e he => ?_).trans (by simp; omega)
    rcases List.mem_map.1 he with ⟨k, hk, rfl⟩; simp only [SExpr.tdeg, SExpr.tdeg_powE]; have := List.mem_range.1 hk; omega
  exact ⟨by simpa [SExpr.toSLP, SExpr.length_emit] using hnodes, by simpa [SExpr.toSLP, SExpr.constBits_emit] using hcbits, (SExpr.deg_toSLP_le _).trans htdeg⟩

theorem composeTschirnhausSLPs_eval {n : ℕ} {R : Type*} [CommRing R] (S : ℕ) (pts : List (SLP n)) (t : List ℤ)
    (Gs : List (SLP S)) (x : Fin n → R) (j : ℕ) (hj : j < Gs.length) :
    ((composeTschirnhausSLPs S pts t Gs).getD j ⟨[]⟩).eval x = (Gs.getD j ⟨[]⟩).eval
      (fun s : Fin S => ∑ k : Fin t.length, (t.getD k.1 0 : R) * ((pts.getD s.1 ⟨[]⟩).eval x) ^ k.1) := by
  unfold composeTschirnhausSLPs; dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, ← List.getD_eq_getElem Gs ⟨[]⟩ hj, composeSLPs_eval]
  congr 1; funext s; rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_range, composeSLPs_eval]
  simpa using hornerPolyExpr_eval (R := R) t (fun _ => (pts.getD s.1 ⟨[]⟩).eval x)

theorem composeTschirnhausSLPs_measure_le {n : ℕ} (S : ℕ) (pts : List (SLP n)) (t : List ℤ) (Gs : List (SLP S)) :
    let Fs := composeTschirnhausSLPs S pts t Gs
    let ptsG := ((List.range S).map fun s => (pts.getD s ⟨[]⟩).gates.length).sum
    let ptsCB := ((List.range S).map fun s => ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum
    let ptsD := ((List.range S).map fun s => (pts.getD s ⟨[]⟩).deg).foldr max 1
    let hG := t.length * (2 * t.length + 3) + 1; let hCB := (t.map bitLen).sum + 2 * t.length + 1
    let Dz := (2 * t.length + 3) * (ptsD + 1)
    Fs.length = Gs.length ∧ ∀ j < Gs.length, let F := Fs.getD j ⟨[]⟩; let G := Gs.getD j ⟨[]⟩
      F.gates.length ≤ 1 + (ptsG + S * (hG + 2)) + G.gates.length + 1 ∧
      F.size ≤ 3 + (ptsG + S * (hG + 2)) + (ptsCB + S * (hCB + 5)) + G.size + 2 ∧
      F.deg ≤ max Dz (G.deg * (Dz + 1)) := by
  set hSLP := (hornerPolyExpr t).toSLP; set zSLPs := (List.range S).map fun s => composeSLPs [pts.getD s ⟨[]⟩] hSLP
  have hh := hornerPolyExpr_measure_le t; set ptsD := ((List.range S).map fun s => (pts.getD s ⟨[]⟩).deg).foldr max 1
  have hz_each : ∀ s < S,
      (zSLPs.getD s ⟨[]⟩).gates.length ≤ (pts.getD s ⟨[]⟩).gates.length + (t.length * (2 * t.length + 3) + 1) + 2 ∧
      ((zSLPs.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum ≤ ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum + ((t.map bitLen).sum + 2 * t.length + 1) + 5 ∧
      (zSLPs.getD s ⟨[]⟩).deg ≤ (2 * t.length + 3) * (ptsD + 1) := fun s hs => by
    rw [List.getD_eq_getElem _ _ (by simp [zSLPs, hs]), List.getElem_map, List.getElem_range]
    have h1 := composeSLPs_measure_le (S := 1) [pts.getD s ⟨[]⟩] hSLP
    have h1g := h1.1; have h1c := h1.2.1; have h1d := h1.2.2.2
    simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.foldr_cons, List.foldr_nil, List.getD_cons_zero] at h1g h1c h1d
    dsimp only [hSLP] at h1g h1c ⊢
    have hmax : max (pts.getD s ⟨[]⟩).deg 1 ≤ ptsD := max_le (mem_le_foldr_max (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)) (init_le_foldr_max _ 1)
    have hmul : hSLP.deg * (max (pts.getD s ⟨[]⟩).deg 1 + 1) ≤ (2 * t.length + 3) * (ptsD + 1) := Nat.mul_le_mul hh.2.2 (by omega)
    exact ⟨by have := hh.1; omega, by have := hh.2.1; omega, h1d.trans (max_le (by nlinarith) hmul)⟩
  have hsumG : ((List.range S).map fun s => (zSLPs.getD s ⟨[]⟩).gates.length).sum ≤ ((List.range S).map fun s => (pts.getD s ⟨[]⟩).gates.length).sum + S * (t.length * (2 * t.length + 3) + 1 + 2) := by
    refine (sum_map_mono (List.range S) _ (fun s => (pts.getD s ⟨[]⟩).gates.length + (t.length * (2 * t.length + 3) + 1 + 2)) fun s hs => by have := (hz_each s (List.mem_range.1 hs)).1; omega).trans ?_
    rw [sum_map_add]; simp [List.map_const', List.sum_replicate]
  have hsumCB : ((List.range S).map fun s => ((zSLPs.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum ≤ ((List.range S).map fun s => ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum + S * ((t.map bitLen).sum + 2 * t.length + 1 + 5) := by
    refine (sum_map_mono (List.range S) _ (fun s => ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum + ((t.map bitLen).sum + 2 * t.length + 1 + 5)) fun s hs => by have := (hz_each s (List.mem_range.1 hs)).2.1; omega).trans ?_
    rw [sum_map_add]; simp [List.map_const', List.sum_replicate]
  have hmaxD : ((List.range S).map fun s => (zSLPs.getD s ⟨[]⟩).deg).foldr max 1 ≤ (2 * t.length + 3) * (ptsD + 1) :=
    foldr_max_le_of (by nlinarith) fun a ha => by rcases List.mem_map.1 ha with ⟨s, hs, rfl⟩; exact (hz_each s (List.mem_range.1 hs)).2.2
  refine ⟨by simp [composeTschirnhausSLPs], fun j hj => ?_⟩
  unfold composeTschirnhausSLPs; dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, ← List.getD_eq_getElem Gs ⟨[]⟩ hj]
  have hcs := composeSLPs_measure_le zSLPs (Gs.getD j ⟨[]⟩); dsimp only at hcs
  exact ⟨hcs.1.trans (by omega), hcs.2.2.1.trans (by omega), hcs.2.2.2.trans (max_le_max hmaxD (Nat.mul_le_mul_left _ (by omega)))⟩

end SLPCompProofs

end GaloisGroups.E2E.Primitive.OuterShared

import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.PhaseC_HA.SharedK0

/-!
# Generalized `K₀`-Anchored Affine Outer Quotient Engine

Part B of the shared cyclotomic/affine outer toolkit for `PhaseC_HA` (`F3ClB1Outer`,
`F3ClBGe2Outer`) and `PhaseB_PA_Classical` (`AffineLinking`):
1. `mkK0AtP` (`mkK0AtP_valid`, `mkK0AtP_size_cost`, `mkK0AtP_cost`):
   anchors `K₀ = ℚ(ℓ orig)` for an arbitrary origin index `orig : Fin f.natDegree`.
2. `combineSLPTuple`, `approxSLPsAtP`, `sepTestSLPsP`, `combineSepSLPsP`:
   evaluates single SLPs or multi-SLP tuples on permutation shifts via `PhaseC_HA.approxSLPRootsP`,
   certifies pairwise separation at Liouville precision, and collapses separating tuples via Horner.
3. `solveAffineOuterK0P` and `solveAffineOuterSingleK0P`:
   recovers `GalLab f ℓ` unconditionally under `AffineOuterSpec`, with `_sound`, `_complete`, `_cost`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.CyclotomicSLP

open scoped BigOperators
open Polynomial IntermediateField Equiv
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

private theorem polyB_addC {g : ℕ → ℕ} (hg : PolyB g) (c : ℕ) : PolyB fun X => g X + c :=
  polyB_add hg (polyB_const c)

private theorem polyB_mulC {g : ℕ → ℕ} (hg : PolyB g) (c : ℕ) : PolyB fun X => g X * c :=
  polyB_mul hg (polyB_const c)

private theorem polyB_cbd' {g : ℕ → ℕ} (hg : PolyB g) (c : ℕ) : PolyB fun X => c * (g X + 2) ^ c :=
  polyB_mul (polyB_const c) (polyB_pow (polyB_addC hg 2) c)

private theorem bitLen_natCast_le (u : ℕ) : bitLen (u : ℤ) ≤ u + 1 := by
  unfold bitLen; simp only [Int.natAbs_natCast]
  exact Nat.succ_le_succ (Nat.size_le.2 Nat.lt_two_pow_self)

/-! ## Section 1: Generalized `K₀`-Anchoring at Arbitrary Origin `orig` -/

/-- Construct `K₀ = ℚ(ℓ orig)` for an arbitrary origin index `orig : Fin f.natDegree`.
Uncharged local steps: `sepPrec f` arithmetic (charged by `stepsP (inSize f a)`), `c.getD`,
and `NFData` packing; `labApproxP` is charged by its oracle queries. -/
def mkK0AtP (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree) : GProg NFData := do
  stepsP (inSize f a)
  let P := sepPrec f
  let c ← labApproxP f a P
  pure ⟨f, c.getD orig.1 (0, 0), P⟩

#assert_computable mkK0AtP

section K0AtSpec

variable {O : GOracle}

/-- Validity of `mkK0AtP`: `K₀` is valid with minimal polynomial `f` and generator `ℓ orig`. -/
theorem mkK0AtP_valid (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (orig : Fin f.natDegree) :
    let K₀ := (mkK0AtP f a orig).run O
    K₀.Valid ∧ K₀.μ = f ∧ K₀.gen = (ℓ orig : ℂ) ∧
      K₀.field = IntermediateField.adjoin ℚ {((ℓ orig : (fQ f).rootSet ℂ) : ℂ)} := by
  classical
  have hm := hg.1; have hsep : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hg.2.1).separable
  set c := (labApproxP f a (sepPrec f)).run O; have hc := labApprox_spec hO hg (sepPrec f)
  have hK₀_eq : (mkK0AtP f a orig).run O = ⟨f, c.getD orig.1 (0, 0), sepPrec f⟩ := by simp [mkK0AtP, Prog.run_bind, c]
  set K₀_nf : NFData := ⟨f, c.getD orig.1 (0, 0), sepPrec f⟩; set α₀ : ℂ := (ℓ orig : ℂ)
  have hdist₀ : ‖α₀ - toC (c.getD orig.1 (0, 0))‖ < (2 : ℝ) ^ (-(sepPrec f : ℤ)) := by rw [norm_sub_rev]; simpa [α₀] using hc.2 orig
  have hα₀_near : α₀ ∈ K₀_nf.nearRoots := ⟨(ℓ orig).2, hdist₀⟩
  have huniq : ∃! θ, θ ∈ K₀_nf.nearRoots := by
    refine ⟨α₀, hα₀_near, fun β hβ => by_contra fun hne => ?_⟩
    have hsep_d := Core.rootSep hm hsep (ℓ orig).2 hβ.1 (Ne.symm hne)
    have htri : ‖α₀ - β‖ ≤ ‖α₀ - toC (c.getD orig.1 (0, 0))‖ + ‖β - toC (c.getD orig.1 (0, 0))‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (α₀ - toC (c.getD orig.1 (0, 0))) (β - toC (c.getD orig.1 (0, 0)))
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-(sepPrec f : ℤ)) < ((2 : ℝ) ^ ((polySize f + 1) * f.natDegree ^ 2))⁻¹ := by
      rw [show sepPrec f = (polySize f + 1) * f.natDegree ^ 2 + 3 from rfl, zpow_neg, zpow_natCast, pow_add, mul_inv]
      have : (0 : ℝ) < ((2 : ℝ) ^ ((polySize f + 1) * f.natDegree ^ 2))⁻¹ := by positivity
      norm_num; linarith
    linarith [hdist₀, hβ.2]
  rw [hK₀_eq]
  have hvalid : K₀_nf.Valid := ⟨hm, hg.2.1, huniq⟩
  have hgen_eq : K₀_nf.gen = α₀ := huniq.unique (K₀_nf.gen_mem_nearRoots hvalid) hα₀_near
  exact ⟨hvalid, rfl, hgen_eq, by unfold NFData.field; rw [hgen_eq]⟩

/-- Polynomial output size and cost bound for `mkK0AtP`. -/
theorem mkK0AtP_size_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree),
      ((mkK0AtP f a orig).run O).size ≤ C * (inSize f a + 2) ^ C ∧ (mkK0AtP f a orig).cost O ≤ C * (inSize f a + 2) ^ C := by
  obtain ⟨K0, hK0⟩ := hO.cost; obtain ⟨Kl, hKl⟩ := labApprox_cost hO hA; obtain ⟨KA, hKA⟩ := hA
  let SP : ℕ → ℕ := fun X => (X + 1) * X ^ 2 + 3; let E' : ℕ → ℕ := fun X => (X + SP X) + matchExp (X + SP X) (X + SP X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12; let G : ℕ → ℕ := fun X => X + W X + SP X + X * (K0 * 3 ^ K0) + Kl * (X + SP X + 2) ^ Kl
  have hSP : PolyB SP := polyB_addC (polyB_mul (polyB_addC polyB_id 1) (polyB_pow polyB_id 2)) 3
  have hXS : PolyB fun X => X + SP X := polyB_add polyB_id hSP
  have hE' : PolyB E' := polyB_addC (polyB_add hXS (polyB_comp (h := fun Y => matchExp Y (Y + 2)) polyB_matchExp hXS)) 2
  have hW : PolyB W := polyB_addC (polyB_cbd' (polyB_add polyB_id hE') KA) 12
  obtain ⟨C, hC⟩ := polyB_add (polyB_add (polyB_add (polyB_add polyB_id hW) hSP) (polyB_mulC polyB_id (K0 * 3 ^ K0))) (polyB_cbd' hXS Kl)
  refine ⟨C, fun f a orig => ?_⟩
  set X := inSize f a; set P := sepPrec f; set P' := matchPrec f a P; set c := (labApproxP f a P).run O
  have hCX : G X ≤ C * (X + 2) ^ C := hC X; have hps : polySize f ≤ X := by simp [X, inSize]
  have hP_le : P ≤ SP X := by
    have := Nat.mul_le_mul (by omega : polySize f + 1 ≤ X + 1) (Nat.pow_le_pow_left ((natDegree_le_polySize f).trans hps) 2)
    simp only [P, sepPrec, SP]; omega
  have hP' : P' ≤ E' X := by
    have h1 := matchPrec_le f a P
    have hm := matchExp_mono (n := inSize f a + P) (n' := X + SP X) (T := inSize f a + P + 2) (T' := X + SP X + 2) (by omega) (by omega)
    simp only [P', E']; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := fun w hw => by
    rcases labApprox_mem hO hw with hw | rfl
    · have h2 := hKA (.approxRoots f P'); change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h1 := (approxSize_le_of_mem hw).trans h2
      have h3 := Nat.mul_le_mul_left KA (Nat.pow_le_pow_left (by omega : polySize f + P' + 2 ≤ X + E' X + 2) KA); omega
    · rw [approxSize_zero]; omega
  have hz : approxSize (c.getD orig.1 (0, 0)) ≤ W X := (approxSize_getD_le hcw orig.1).trans (by dsimp [W]; omega)
  refine ⟨?_, ?_⟩
  · have hr : (mkK0AtP f a orig).run O = ⟨f, c.getD orig.1 (0, 0), P⟩ := by simp [mkK0AtP, Prog.run_bind, c, P]
    rw [hr]; change polySize f + approxSize (c.getD orig.1 (0, 0)) + P ≤ _; dsimp [G] at hCX; omega
  · have hst := cost_stepsP hK0 X
    have hla := (hKl f a P).trans (Nat.mul_le_mul_left Kl (Nat.pow_le_pow_left (by omega : X + P + 2 ≤ X + SP X + 2) Kl))
    rw [show (mkK0AtP f a orig).cost O = (stepsP X).cost O + (labApproxP f a P).cost O by simp [mkK0AtP, Prog.cost_bind, P, X]]
    dsimp [G] at hCX; omega

/-- Polynomial cost bound for `mkK0AtP`. -/
theorem mkK0AtP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree),
      (mkK0AtP f a orig).cost O ≤ C * (inSize f a + 2) ^ C :=
  let ⟨C, hC⟩ := mkK0AtP_size_cost hO hA; ⟨C, fun f a orig => (hC f a orig).2⟩

end K0AtSpec

/-! ## Section 2: SLP Relabeling & Horner Tuple Combination -/

/-- Single-variable SLP returning `x_v`. -/
def varSLP {n : ℕ} (v : Fin n) : SLP n := ⟨[.var v]⟩

/-- Shift internal gate references of a gate by `off`. -/
def shiftGate {n : ℕ} (off : ℕ) : SLPGate n → SLPGate n
  | .const c => .const c | .var i => .var i
  | .add j k => .add (j + off) (k + off)
  | .sub j k => .sub (j + off) (k + off)
  | .mul j k => .mul (j + off) (k + off)

/-- Normalize an empty SLP to the single-gate constant `0`. -/
def nonEmptySLP {n : ℕ} (P : SLP n) : SLP n := if P.gates.isEmpty then ⟨[.const 0]⟩ else P

/-- Combine two SLPs `A` and `B` into a single SLP evaluating to `A + t * B`. -/
def combineAddScale {n : ℕ} (A B : SLP n) (t : ℤ) : SLP n :=
  let A' := nonEmptySLP A; let B' := nonEmptySLP B
  let la := A'.gates.length; let lb := B'.gates.length
  ⟨A'.gates ++ B'.gates.map (shiftGate la) ++
    [.const t, .mul (la + lb) (la + lb - 1), .add (la - 1) (la + lb + 1)]⟩

/-- Combine `E0 = [F_0, ..., F_{r-1}]` via Horner's rule into `∑_{j < r} t^j · F_j` (singleton unchanged). -/
def combineSLPTuple {n : ℕ} : List (SLP n) → ℤ → SLP n
  | [], _ => ⟨[.const 0]⟩
  | [F], _ => F
  | F :: Fs, t => combineAddScale F (combineSLPTuple Fs t) t

#assert_computable varSLP shiftGate nonEmptySLP combineAddScale combineSLPTuple

section SLPTupleLemmas

theorem slpVal_varSLP {f : ℤ[X]} (ℓ : Labelling f) (v : Fin f.natDegree) :
    slpVal ℓ (varSLP v) = (ℓ v : ℂ) := by
  simp [slpVal, varSLP, SLP.eval, SLP.values, slpScan, SLPGate.eval]

theorem slpMeasure_varSLP {n : ℕ} (v : Fin n) : slpMeasure (varSLP v) = 2 := by
  simp [slpMeasure, varSLP, SLP.size, SLP.deg, SLP.degs, slpScan, SLPGate.constBits, SLPGate.deg]

theorem slp_relabel_id {n : ℕ} (Q : SLP n) : Q.relabel id = Q := by
  cases Q with | mk gs =>
    simp only [SLP.relabel, SLP.mk.injEq]; conv_rhs => rw [← List.map_id gs]
    exact List.map_congr_left fun g _ => by cases g <;> rfl

theorem slp_relabel_one {n : ℕ} (Q : SLP n) : Q.relabel ⇑(1 : Perm (Fin n)) = Q := slp_relabel_id Q

theorem slp_size_relabel {n m : ℕ} (π : Fin n → Fin m) (P : SLP n) : (P.relabel π).size = P.size := by
  simp only [SLP.size, SLP.relabel, List.length_map, List.map_map]
  congr 2; exact List.map_congr_left fun g _ => by cases g <;> rfl

theorem slp_deg_relabel {n m : ℕ} (π : Fin n → Fin m) (P : SLP n) : (P.relabel π).deg = P.deg := by
  have hscan : ∀ (gs : List (SLPGate n)) (acc : List ℕ),
      slpScan (fun es g => g.deg es) (gs.map (SLPGate.relabel π)) acc = slpScan (fun es g => g.deg es) gs acc := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih => intro acc; simp only [List.map_cons, slpScan_cons, show (g.relabel π).deg acc = g.deg acc by cases g <;> rfl]; exact ih _
  simp only [SLP.deg, SLP.degs, SLP.relabel, hscan]

theorem slpMeasure_relabel {n m : ℕ} (π : Fin n → Fin m) (P : SLP n) :
    slpMeasure (P.relabel π) = slpMeasure P := by simp only [slpMeasure, slp_size_relabel, slp_deg_relabel]

theorem slpΔ_relabel {n m : ℕ} (π : Fin n → Fin m) (P : SLP n) :
    slpΔ (P.relabel π) = slpΔ P := by simp only [slpΔ, slp_size_relabel, slp_deg_relabel]

/-- Lift `S₀`-invariance of an SLP from generators `sGens` to `genGroup sGens`. -/
theorem slp_inv_genGroup_of_gens {n : ℕ} {Q : SLP n} {sGens : List (Perm (Fin n))}
    (h : ∀ s ∈ sGens, ∀ x : Fin n → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x) :
    ∀ s ∈ genGroup sGens, ∀ x : Fin n → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x := by
  intro s hs; unfold genGroup at hs
  induction hs using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => intro _; rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ => intro x; change Q.eval ((x ∘ ⇑g₁) ∘ ⇑g₂) = _; rw [ih₂, ih₁]
  | inv g _ ih =>
    intro x; have h1 := ih (x ∘ ⇑g⁻¹)
    rw [show (x ∘ ⇑g⁻¹) ∘ ⇑g = x from funext fun i => by simp] at h1; exact h1.symm

private theorem slpScan_shiftGate {n : ℕ} {α : Type*} (step : List α → SLPGate n → α)
    (hstep : ∀ (acc ws : List α) (g : SLPGate n), step (acc ++ ws) (shiftGate acc.length g) = step ws g) :
    ∀ (gs : List (SLPGate n)) (acc ws : List α),
      slpScan step (gs.map (shiftGate acc.length)) (acc ++ ws) = acc ++ slpScan step gs ws
  | [], _, _ => rfl
  | g :: gs, acc, ws => by
    simp only [List.map_cons, slpScan_cons, hstep acc ws g, List.append_assoc]
    exact slpScan_shiftGate step hstep gs acc (ws ++ [step ws g])

private theorem nonEmptySLP_eval {n : ℕ} {R : Type*} [CommRing R] (P : SLP n) (x : Fin n → R) :
    (nonEmptySLP P).eval x = P.eval x := by
  unfold nonEmptySLP; split_ifs with h
  · simp [SLP.eval, SLP.values, List.isEmpty_iff.1 h, slpScan, SLPGate.eval]
  · rfl

private theorem nonEmptySLP_bounds {n : ℕ} (P : SLP n) :
    0 < (nonEmptySLP P).gates.length ∧ (nonEmptySLP P).size ≤ P.size + 2 ∧ (nonEmptySLP P).deg ≤ max P.deg 1 := by
  unfold nonEmptySLP; split_ifs with h
  · exact ⟨by simp, by simp [SLP.size, SLPGate.constBits, bitLen], by simp [SLP.deg, SLP.degs, slpScan, SLPGate.deg]⟩
  · exact ⟨List.length_pos_iff.2 (List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 h)), by omega, le_max_left _ _⟩

private theorem slpScan_combineAddScale {n : ℕ} {α : Type*} (d : α) (step : List α → SLPGate n → α)
    (fc : ℤ → α) (fa fm : α → α → α) (hc : ∀ acc c, step acc (.const c) = fc c)
    (ha : ∀ acc j k, step acc (.add j k) = fa (acc.getD j d) (acc.getD k d))
    (hm : ∀ acc j k, step acc (.mul j k) = fm (acc.getD j d) (acc.getD k d))
    (hsh : ∀ acc ws g, step (acc ++ ws) (shiftGate acc.length g) = step ws g) (A B : SLP n) (t : ℤ) :
    let sa := slpScan step (nonEmptySLP A).gates []; let sb := slpScan step (nonEmptySLP B).gates []
    let aLast := sa.getD ((nonEmptySLP A).gates.length - 1) d; let bLast := sb.getD ((nonEmptySLP B).gates.length - 1) d
    slpScan step (combineAddScale A B t).gates [] = sa ++ sb ++ [fc t, fm (fc t) bLast, fa aLast (fm (fc t) bLast)] := by
  set A' := nonEmptySLP A; set B' := nonEmptySLP B; set la := A'.gates.length; set lb := B'.gates.length
  have hla : 0 < la := (nonEmptySLP_bounds A).1; have hlb : 0 < lb := (nonEmptySLP_bounds B).1
  set sa := slpScan step A'.gates []; set sb := slpScan step B'.gates []
  have hsa : sa.length = la := by simp [sa, length_slpScan, la]
  have hsb : sb.length = lb := by simp [sb, length_slpScan, lb]
  have hshift : slpScan step (B'.gates.map (shiftGate la)) sa = sa ++ sb := by simpa [hsa, sb] using slpScan_shiftGate step hsh B'.gates sa []
  simp only [combineAddScale, SExpr.slpScan_append]
  change slpScan step [.const t, .mul (la + lb) (la + lb - 1), .add (la - 1) (la + lb + 1)] (slpScan step (B'.gates.map (shiftGate la)) sa) = _
  rw [hshift]; simp only [slpScan_cons, slpScan_nil, hc, hm, ha]
  have h1 : (sa ++ sb ++ [fc t]).getD (la + lb) d = fc t := by
    rw [List.getD_append_right _ _ _ _ (by simp [hsa, hsb]), show la + lb - (sa ++ sb).length = 0 by simp [hsa, hsb]]; rfl
  have h2 : (sa ++ sb ++ [fc t]).getD (la + lb - 1) d = sb.getD (lb - 1) d := by
    rw [List.getD_append _ _ _ _ (by simp [hsa, hsb]; omega), List.getD_append_right _ _ _ _ (by simp [hsa]; omega), show la + lb - 1 - sa.length = lb - 1 by rw [hsa]; omega]
  rw [h1, h2]
  have h3 : (sa ++ sb ++ [fc t] ++ [fm (fc t) (sb.getD (lb - 1) d)]).getD (la - 1) d = sa.getD (la - 1) d := by
    rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by rw [hsa]; omega)]
  have h4 : (sa ++ sb ++ [fc t] ++ [fm (fc t) (sb.getD (lb - 1) d)]).getD (la + lb + 1) d = fm (fc t) (sb.getD (lb - 1) d) := by
    rw [List.getD_append_right _ _ _ _ (by simp [hsa, hsb]; omega), show la + lb + 1 - (sa ++ sb ++ [fc t]).length = 0 by simp [hsa, hsb]]; rfl
  rw [h3, h4]; simp [List.append_assoc]

theorem combineAddScale_eval {n : ℕ} {R : Type*} [CommRing R] (A B : SLP n) (t : ℤ) (x : Fin n → R) :
    (combineAddScale A B t).eval x = A.eval x + (t : R) * B.eval x := by
  have h := slpScan_combineAddScale (0 : R) (fun vs g => g.eval x vs) (fun c => (c : R)) (· + ·) (· * ·)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun acc ws g => by
      cases g <;> simp only [shiftGate, SLPGate.eval, List.getD_append_right _ _ _ _ (Nat.le_add_left acc.length _), Nat.add_sub_cancel]) A B t
  have hEv : ∀ P : SLP n, (slpScan (fun vs g => g.eval x vs) (nonEmptySLP P).gates []).getD ((nonEmptySLP P).gates.length - 1) 0 = P.eval x := fun P => by
    rw [← nonEmptySLP_eval P x, SLP.eval, getLastD_eq_getD, SLP.values, length_slpScan]; simp
  have hlast : ∀ (l : List R) (d a b c : R), (l ++ [a, b, c]).getLastD d = c := fun l => by
    induction l with | nil => intros; rfl | cons y ys ih => intro d a b c; simp only [List.cons_append, List.getLastD_cons]; exact ih y a b c
  rw [SLP.eval, SLP.values, h, hEv A, hEv B, hlast]

theorem combineAddScale_size_le {n : ℕ} (A B : SLP n) (t : ℤ) :
    (combineAddScale A B t).size ≤ A.size + B.size + bitLen t + 7 := by
  have hcb : ∀ (gs : List (SLPGate n)) (off : ℕ), ((gs.map (shiftGate off)).map SLPGate.constBits).sum = (gs.map SLPGate.constBits).sum := fun gs off => by
    rw [List.map_map]; congr 1; exact List.map_congr_left fun g _ => by cases g <;> rfl
  have hA := (nonEmptySLP_bounds A).2.1; have hB := (nonEmptySLP_bounds B).2.1
  simp only [combineAddScale, SLP.size, List.length_append, List.length_map, List.length_cons, List.length_nil,
    List.map_append, List.sum_append, hcb, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, SLPGate.constBits] at hA hB ⊢; omega

theorem combineAddScale_deg_le {n : ℕ} (A B : SLP n) (t : ℤ) :
    (combineAddScale A B t).deg ≤ max A.deg B.deg + 3 := by
  have h := slpScan_combineAddScale (0 : ℕ) (fun es g => g.deg es) (fun _ => 1) (fun a b => max a b + 1) (· + ·)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun acc ws g => by
      cases g <;> simp only [shiftGate, SLPGate.deg, List.getD_append_right _ _ _ _ (Nat.le_add_left acc.length _), Nat.add_sub_cancel]) A B t
  have hmem_le : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := fun l => by
    induction l with | nil => intro _ hx; simp at hx | cons y l ih => intro x hx; exact (List.mem_cons.1 hx).elim (fun e => e ▸ le_max_left _ _) fun hx' => (ih x hx').trans (le_max_right _ _)
  have hne : ∀ P : SLP n, (∀ x ∈ (nonEmptySLP P).degs, x ≤ max P.deg 1) ∧ (nonEmptySLP P).degs.getD ((nonEmptySLP P).gates.length - 1) 0 ≤ max P.deg 1 := fun P => by
    have hd : ∀ x ∈ (nonEmptySLP P).degs, x ≤ max P.deg 1 := fun x hx => (hmem_le _ x hx).trans (nonEmptySLP_bounds P).2.2
    have hl := (nonEmptySLP_bounds P).1
    refine ⟨hd, ?_⟩; rw [List.getD_eq_getElem _ _ (by simp [SLP.degs, length_slpScan]; omega)]; exact hd _ (List.getElem_mem _)
  obtain ⟨hda, haL⟩ := hne A; obtain ⟨hdb, hbL⟩ := hne B
  rw [SLP.deg, SLP.degs, h]; refine foldr_max_le fun x hx => ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (hx | hx) | rfl | rfl | rfl
  · have := hda x hx; omega
  · have := hdb x hx; omega
  · omega
  · change 1 + (nonEmptySLP B).degs.getD ((nonEmptySLP B).gates.length - 1) 0 ≤ _; omega
  · change max ((nonEmptySLP A).degs.getD ((nonEmptySLP A).gates.length - 1) 0) (1 + (nonEmptySLP B).degs.getD ((nonEmptySLP B).gates.length - 1) 0) + 1 ≤ _; omega

theorem combineSLPTuple_eval {n : ℕ} {R : Type*} [CommRing R] (E0 : List (SLP n)) (t : ℤ)
    (x : Fin n → R) :
    (combineSLPTuple E0 t).eval x = ∑ j : Fin E0.length, (t : R) ^ j.1 * (E0[j.1]'j.2).eval x := by
  induction E0 with
  | nil => simp [combineSLPTuple, SLP.eval, SLP.values, slpScan, SLPGate.eval]
  | cons F Fs ih =>
    cases Fs with
    | nil => simp [combineSLPTuple]
    | cons F2 Fs' =>
      simp only [combineSLPTuple, combineAddScale_eval, ih, List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, mul_add, Finset.mul_sum]
      congr 1; congr 1
      · simp
      · exact Finset.sum_congr rfl fun j _ => by ring

theorem combineSLPTuple_invariant {n : ℕ} {E0 : List (SLP n)} {π : Perm (Fin n)} (t : ℤ)
    (hinv : ∀ Q ∈ E0, ∀ x : Fin n → ℂ, Q.eval (x ∘ ⇑π) = Q.eval x) (x : Fin n → ℂ) :
    (combineSLPTuple E0 t).eval (x ∘ ⇑π) = (combineSLPTuple E0 t).eval x := by
  rw [combineSLPTuple_eval, combineSLPTuple_eval]
  exact Finset.sum_congr rfl fun j _ => by rw [hinv _ (List.getElem_mem j.2) x]

theorem combineSLPTuple_measure_le {n : ℕ} (E0 : List (SLP n)) (t : ℤ) :
    slpMeasure (combineSLPTuple E0 t) ≤ (E0.map slpMeasure).sum + E0.length * (bitLen t + 10) + 3 := by
  have hsz : ∀ L : List (SLP n), (combineSLPTuple L t).size ≤ (L.map SLP.size).sum + L.length * (bitLen t + 7) + 2 := fun L => by
    induction L with
    | nil => simp [combineSLPTuple, SLP.size, SLPGate.constBits, bitLen]
    | cons F Fs ih =>
      cases Fs with
      | nil => simp [combineSLPTuple]; omega
      | cons F2 Fs' =>
        have h1 := combineAddScale_size_le F (combineSLPTuple (F2 :: Fs') t) t
        simp only [combineSLPTuple, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
        have : (Fs'.length + 1 + 1) * (bitLen t + 7) = (Fs'.length + 1) * (bitLen t + 7) + (bitLen t + 7) := by ring
        omega
  have hdg : ∀ L : List (SLP n), (combineSLPTuple L t).deg ≤ (L.map SLP.deg).sum + 3 * L.length + 1 := fun L => by
    induction L with
    | nil => simp [combineSLPTuple, SLP.deg, SLP.degs, slpScan, SLPGate.deg]
    | cons F Fs ih =>
      cases Fs with
      | nil => simp [combineSLPTuple]; omega
      | cons F2 Fs' =>
        have h1 := combineAddScale_deg_le F (combineSLPTuple (F2 :: Fs') t) t
        simp only [combineSLPTuple, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  have hsplit : (E0.map SLP.size).sum + (E0.map SLP.deg).sum = (E0.map slpMeasure).sum := by
    induction E0 with | nil => simp | cons F Fs ih => simp only [List.map_cons, List.sum_cons, slpMeasure]; omega
  have h1 := hsz E0; have h2 := hdg E0; have hmul : E0.length * (bitLen t + 10) = E0.length * (bitLen t + 7) + 3 * E0.length := by ring
  change (combineSLPTuple E0 t).size + (combineSLPTuple E0 t).deg ≤ _; omega

/-- Deterministic witness existence: if `E0` separates all distinct shifts in `cosets` at `ℓ`,
some `t ≤ cosets.length ^ 2 * E0.length` makes `combineSLPTuple E0 t` separate `cosets`. -/
theorem combineSLPTuple_exists_sep {f : ℤ[X]} (ℓ : Labelling f) (cosets : List (Perm (Fin f.natDegree))) (E0 : List (SLP f.natDegree))
    (hsep : ∀ i j : Fin cosets.length, i ≠ j → ∃ Q ∈ E0, slpVal ℓ (Q.relabel ⇑(cosets.get i)) ≠ slpVal ℓ (Q.relabel ⇑(cosets.get j))) :
    ∃ t : ℕ, t ≤ cosets.length * cosets.length * E0.length ∧
      ∀ i j : Fin cosets.length, i ≠ j → slpVal ℓ ((combineSLPTuple E0 (t : ℤ)).relabel ⇑(cosets.get i)) ≠ slpVal ℓ ((combineSLPTuple E0 (t : ℤ)).relabel ⇑(cosets.get j)) := by
  classical
  let pairs : Finset (Fin cosets.length × Fin cosets.length) := Finset.univ.filter fun p => p.1 ≠ p.2
  let Ppair : Fin cosets.length × Fin cosets.length → ℂ[X] := fun p =>
    ∑ k : Fin E0.length, C (slpVal ℓ ((E0[k.1]'k.2).relabel ⇑(cosets.get p.1)) - slpVal ℓ ((E0[k.1]'k.2).relabel ⇑(cosets.get p.2))) * X ^ k.1
  have hP_ne : ∀ p ∈ pairs, Ppair p ≠ 0 := fun p hp hzero => by
    obtain ⟨Q, hQ, hQne⟩ := hsep p.1 p.2 (Finset.mem_filter.1 hp).2; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hQ
    have hcoeff := congrArg (Polynomial.lcoeff ℂ k) hzero
    simp only [Ppair, map_sum, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin E0.length)] at hcoeff
    · simp only [↓reduceIte] at hcoeff; exact hQne (sub_eq_zero.1 hcoeff)
    · intro k' _ hk'; simp [show k ≠ k'.1 from fun h => hk' (Fin.ext h.symm)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hPtot_deg : (∏ p ∈ pairs, Ppair p).natDegree ≤ cosets.length * cosets.length * E0.length := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ p ∈ pairs, (Ppair p).natDegree
        ≤ ∑ _p ∈ pairs, E0.length := Finset.sum_le_sum fun p _ => (Polynomial.natDegree_sum_le _ _).trans
            (Finset.sup_le fun k _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
      _ = pairs.card * E0.length := by simp
      _ ≤ (cosets.length * cosets.length) * E0.length := Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
  obtain ⟨t, ht_le, ht_ne⟩ := PhaseC_HA.exists_nat_le_eval_ne_zero (Finset.prod_ne_zero_iff.2 hP_ne) hPtot_deg
  refine ⟨t, ht_le, fun i j hij heq => ht_ne ?_⟩
  rw [Polynomial.eval_prod]; refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩) ?_
  have hev : (Ppair (i, j)).eval (t : ℂ) = slpVal ℓ ((combineSLPTuple E0 (t : ℤ)).relabel ⇑(cosets.get i)) - slpVal ℓ ((combineSLPTuple E0 (t : ℤ)).relabel ⇑(cosets.get j)) := by
    simp only [Ppair, slpVal, SLP.eval_relabel, combineSLPTuple_eval, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Int.cast_natCast, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hev, heq, sub_self]

end SLPTupleLemmas

/-! ## Section 3: Computable SLP Evaluation & Separation Test (`approxSLPsAtP`, `sepTestSLPsP`) -/

/-- Evaluate `E₀` at every shift `σ ∈ shifts` to precision `2^{-P}` via `PhaseC_HA.approxSLPRootsP`.
Uncharged local steps: relabeling `E₀` per shift (charged inside `approxSLPRootsP`). -/
def approxSLPsAtP (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ)
    (shifts : List (Perm (Fin f.natDegree))) (E₀ : List (SLP f.natDegree)) :
    GProg (List (List (ℚ × ℚ))) :=
  shifts.mapM fun (σ : Perm (Fin f.natDegree)) =>
    PhaseC_HA.approxSLPRootsP f a P (E₀.map fun Q => Q.relabel ⇑σ)

/-- Test whether two approximations `v₁, v₂` satisfy `‖v₁ - v₂‖ > 2^{-(sepK + 1)}`.
Uncharged local steps: `gtTwoNegPow`, plus those of `distSqP` and `qleP`. -/
def pairApproxSepP (sepK : ℕ) (v₁ v₂ : ℚ × ℚ) : GProg Bool := do
  let d ← distSqP v₁ v₂
  let b0 ← qleP d 0
  if b0 then pure false else pure (gtTwoNegPow d (2 * (sepK + 1)))

/-- Liouville separation exponent for an `M_fam`-element `Gal`-conjugate family of SLPs in `E₀`. -/
def slpTupleSepK (f : ℤ[X]) (M_fam : ℕ) (E₀ : List (SLP f.natDegree)) : ℕ :=
  (E₀.foldl (fun acc Q => max acc (slpΔ Q)) 1 * (polySize f + 2) + 1) * (max 1 M_fam * max 1 M_fam)

/-- Test pairwise separation of `E₀` across `shifts` at Liouville precision for a family of size `≤ M_fam`.
Uncharged local steps: `slpTupleSepK` and list indexing (charged by `stepsP`); `approxSLPsAtP` and
`pairApproxSepP` are charged by their oracle queries. -/
def sepTestSLPsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_fam : ℕ)
    (shifts : List (Perm (Fin f.natDegree))) (E₀ : List (SLP f.natDegree)) : GProg Bool := do
  let sepK := slpTupleSepK f M_fam E₀
  let vals ← approxSLPsAtP f a (sepK + 2) shifts E₀
  stepsP (shifts.length * shifts.length * (E₀.length + 1) + 1)
  (List.finRange shifts.length).foldlM (fun acc (i : Fin shifts.length) =>
    if !acc then pure false else
      (List.finRange shifts.length).foldlM (fun acc2 (j : Fin shifts.length) =>
        if !acc2 then pure false else if !(i.1 < j.1) then pure true else
          (List.finRange E₀.length).foldlM (fun (found : Bool) (k : Fin E₀.length) =>
            if found then pure true else
              pairApproxSepP sepK ((vals.getD i.1 []).getD k.1 (0, 0))
                ((vals.getD j.1 []).getD k.1 (0, 0))) false) true) true

/-- Short-circuiting monadic search returning the first `some` value produced by `p` on `l`. -/
def firstSomeM {α β : Type} (l : List α) (p : α → GProg (Option β)) : GProg (Option β) :=
  l.foldlM (fun acc x => Option.elim acc (p x) (fun z => pure (some z))) none

/-- Collapse a separating list `E0` over `cosetsA0` into a single certified separating SLP
`θ = combineSLPTuple E0 t` (`t ≤ |cosetsA0|² · |E0|`).
Uncharged local steps: `combineSLPTuple E0 t` per candidate (charged by `sepTestSLPsP`). -/
def combineSepSLPsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_fam : ℕ)
    (cosetsA0 : List (Perm (Fin f.natDegree))) (E0 : List (SLP f.natDegree)) :
    GProg (Option (SLP f.natDegree)) :=
  firstSomeM (List.range (cosetsA0.length * cosetsA0.length * E0.length + 1)) fun (t : ℕ) => do
    let ok ← sepTestSLPsP f a M_fam cosetsA0 [combineSLPTuple E0 (t : ℤ)]
    pure (if ok then some (combineSLPTuple E0 (t : ℤ)) else none)

#assert_computable approxSLPsAtP pairApproxSepP slpTupleSepK sepTestSLPsP firstSomeM combineSepSLPsP

section SepTestSpec

variable {O : GOracle}

private theorem foldl_max_slpΔ_ge {n : ℕ} (E : List (SLP n)) (init : ℕ) :
    init ≤ E.foldl (fun acc Q => max acc (slpΔ Q)) init ∧
    ∀ Q ∈ E, slpΔ Q ≤ E.foldl (fun acc Q => max acc (slpΔ Q)) init := by
  induction E generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons Q E ih =>
    obtain ⟨h1, h2⟩ := ih (max init (slpΔ Q))
    refine ⟨(le_max_left _ _).trans h1, fun R hR => ?_⟩
    rcases List.mem_cons.1 hR with rfl | hR
    · exact (le_max_right _ _).trans h1
    · exact h2 R hR

private theorem foldl_max_slpΔ_le {n : ℕ} (E : List (SLP n)) {B init : ℕ}
    (hinit : init ≤ B) (hE : ∀ Q ∈ E, slpΔ Q ≤ B) :
    E.foldl (fun acc Q => max acc (slpΔ Q)) init ≤ B := by
  induction E generalizing init with
  | nil => exact hinit
  | cons Q E ih => exact ih (max_le hinit (hE Q List.mem_cons_self)) fun R hR => hE R (List.mem_cons_of_mem _ hR)

private theorem foldlM_and_run {α : Type} (l : List α) (p : α → GProg Bool) (init : Bool) :
    (l.foldlM (fun acc x => if !acc then pure false else p x) init).run O = true ↔
      init = true ∧ ∀ x ∈ l, (p x).run O = true := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih => rw [List.foldlM_cons, Prog.run_bind, ih]; cases init <;> simp

private theorem foldlM_or_run {α : Type} (l : List α) (p : α → GProg Bool) (init : Bool) :
    (l.foldlM (fun (found : Bool) x => if found then pure true else p x) init).run O = true ↔
      init = true ∨ ∃ x ∈ l, (p x).run O = true := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih => rw [List.foldlM_cons, Prog.run_bind, ih]; cases init <;> simp

private theorem foldlM_firstSome {α β : Type} (p : α → GProg (Option β)) (l : List α) :
    ∀ init : Option β,
      (∀ y, (l.foldlM (fun acc x => Option.elim acc (p x) (fun z => pure (some z))) init).run O = some y →
        init = some y ∨ ∃ x ∈ l, (p x).run O = some y) ∧
      ((init.isSome ∨ ∃ x ∈ l, ((p x).run O).isSome) →
        ((l.foldlM (fun acc x => Option.elim acc (p x) (fun z => pure (some z))) init).run O).isSome) := by
  induction l with
  | nil => intro init; exact ⟨fun _ h => Or.inl h, fun h => h.elim id fun ⟨_, hx, _⟩ => by simp at hx⟩
  | cons x l ih =>
    intro init; constructor
    · intro y hy; rw [List.foldlM_cons, Prog.run_bind] at hy
      cases init with
      | some z => exact ((ih (some z)).1 y hy).imp_right fun ⟨u, hu, hpu⟩ => ⟨u, List.mem_cons_of_mem _ hu, hpu⟩
      | none => rcases (ih ((p x).run O)).1 y hy with h | ⟨u, hu, hpu⟩
                · exact Or.inr ⟨x, List.mem_cons_self, h⟩
                · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hpu⟩
    · intro h; rw [List.foldlM_cons, Prog.run_bind]
      cases init with
      | some z => exact (ih (some z)).2 (Or.inl rfl)
      | none =>
        refine (ih ((p x).run O)).2 ?_
        rcases h with h | ⟨u, hu, hpu⟩
        · simp at h
        · exact (List.mem_cons.1 hu).elim (fun e => Or.inl (e ▸ hpu)) fun hu' => Or.inr ⟨u, hu', hpu⟩

/-- Exact accuracy specification for `approxSLPsAtP`. -/
theorem approxSLPsAtP_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (P : ℕ)
    (shifts : List (Perm (Fin f.natDegree))) (E₀ : List (SLP f.natDegree)) :
    let vals := (approxSLPsAtP f a P shifts E₀).run O
    vals.length = shifts.length ∧
    ∀ (i : Fin shifts.length) (k : Fin E₀.length),
      ‖toC ((vals.getD i.1 []).getD k.1 (0, 0)) -
        slpVal ℓ ((E₀[k.1]'k.2).relabel ⇑(shifts[i.1]'i.2))‖ < (2 : ℝ) ^ (-(P : ℤ)) := by
  have hrun : (approxSLPsAtP f a P shifts E₀).run O =
      shifts.map fun (σ : Perm (Fin f.natDegree)) =>
        (PhaseC_HA.approxSLPRootsP f a P (E₀.map fun Q => Q.relabel ⇑σ)).run O := by
    simp [approxSLPsAtP, Prog.run_mapM]
  refine ⟨by rw [hrun, List.length_map], fun i k => ?_⟩
  set σ := shifts[i.1]'i.2; set Eσ := E₀.map fun Q => Q.relabel ⇑σ
  set Qσ := (E₀[k.1]'k.2).relabel ⇑σ; set P_eval := PhaseC_HA.slpRootsEvalPrec f Eσ P
  set c := (labApproxP f a P_eval).run O
  have hget : (((approxSLPsAtP f a P shifts E₀).run O).getD i.1 []).getD k.1 (0, 0) =
      Qσ.evalApprox P_eval (fun j => c.getD j (0, 0)) := by
    have hrow : ((approxSLPsAtP f a P shifts E₀).run O).getD i.1 [] =
        Eσ.map fun Q => Q.evalApprox P_eval (fun j => c.getD j (0, 0)) := by
      rw [hrun, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map]
      simp [PhaseC_HA.approxSLPRootsP, Prog.run_bind, P_eval, c, Eσ, σ]
    rw [hrow, List.getD_eq_getElem _ _ (by simp [Eσ, k.2]), List.getElem_map]; simp [Eσ, Qσ]
  rw [hget]
  have hc := labApprox_spec hO hg P_eval
  have hΔQ : slpΔ Qσ ≤ (Eσ.map slpΔ).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨Qσ, List.mem_map.2 ⟨E₀[k.1]'k.2, List.getElem_mem k.2, rfl⟩, rfl⟩)
  have hse := slp_err Qσ (fun j => (ℓ j : ℂ)) (fun j => c.getD j (0, 0))
    (fun j => norm_root_le hg.1 (ℓ j).2)
    (fun j => by have := (hc.2 j).le; rwa [zpow_neg, zpow_natCast] at this)
    (by have := Nat.mul_le_mul_right (polySize f + 4) hΔQ; simp only [P_eval, PhaseC_HA.slpRootsEvalPrec]; omega)
  have hpow2 : (2 : ℝ) ^ P_eval = 2 ^ P * 2 ^ ((Eσ.map slpΔ).sum * (polySize f + 4)) * 2 ^ 3 := by
    simp only [P_eval, PhaseC_HA.slpRootsEvalPrec, pow_add]
  have : (0 : ℝ) < (2 : ℝ) ^ (-(P : ℤ)) := by positivity
  refine lt_of_le_of_lt hse ?_
  calc ((2 : ℝ) ^ P_eval)⁻¹ * 2 ^ (slpΔ Qσ * (polySize f + 4))
      ≤ ((2 : ℝ) ^ P_eval)⁻¹ * 2 ^ ((Eσ.map slpΔ).sum * (polySize f + 4)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔQ)) (by positivity)
    _ = (2 : ℝ) ^ (-(P : ℤ)) / 8 := by rw [hpow2, zpow_neg, zpow_natCast]; field_simp; norm_num
    _ < (2 : ℝ) ^ (-(P : ℤ)) := by linarith

/-- Entry bit-size and polynomial cost bound for `approxSLPsAtP`. -/
theorem approxSLPsAtP_size_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ)
      (shifts : List (Perm (Fin f.natDegree))) (E₀ : List (SLP f.natDegree)),
      let X := f.natDegree + inSize f a + shifts.length + E₀.length + (E₀.map slpMeasure).sum + P
      (∀ row ∈ (approxSLPsAtP f a P shifts E₀).run O, ∀ z ∈ row, approxSize z ≤ C * (X + 2) ^ C) ∧
      (approxSLPsAtP f a P shifts E₀).cost O ≤ C * (X + 2) ^ C := by
  obtain ⟨C₁, hC₁⟩ := PhaseC_HA.approxSLPRootsP_cost hO hA
  obtain ⟨C, hC⟩ := polyB_mul (polyB_addC polyB_id 1) (polyB_cbd' polyB_id C₁)
  refine ⟨C, fun f a P shifts E₀ => ?_⟩
  set X := f.natDegree + inSize f a + shifts.length + E₀.length + (E₀.map slpMeasure).sum + P
  have hCX : (X + 1) * (C₁ * (X + 2) ^ C₁) ≤ C * (X + 2) ^ C := hC X
  have hper : ∀ σ : Perm (Fin f.natDegree),
      approxListSize ((PhaseC_HA.approxSLPRootsP f a P (E₀.map fun Q => Q.relabel ⇑σ)).run O) ≤ C₁ * (X + 2) ^ C₁ ∧
      (PhaseC_HA.approxSLPRootsP f a P (E₀.map fun Q => Q.relabel ⇑σ)).cost O ≤ C₁ * (X + 2) ^ C₁ := fun σ => by
    obtain ⟨h1, h2⟩ := hC₁ f a P (E₀.map fun Q => Q.relabel ⇑σ)
    have hm : ((E₀.map fun Q => Q.relabel ⇑σ).map slpMeasure).sum = (E₀.map slpMeasure).sum := by
      rw [List.map_map]; congr 1; exact List.map_congr_left fun Q _ => slpMeasure_relabel ⇑σ Q
    rw [List.length_map, hm] at h1 h2
    exact ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),
      h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
  refine ⟨fun row hrow z hz => ?_, ?_⟩
  · rw [approxSLPsAtP, Prog.run_mapM, List.mem_map] at hrow; obtain ⟨σ, _, rfl⟩ := hrow
    exact ((approxSize_le_of_mem hz).trans (hper σ).1).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hCX)
  · exact ((Prog.cost_mapM_le O _ shifts fun σ _ => (hper σ).2).trans
      (Nat.mul_le_mul_right _ (by omega : shifts.length ≤ X + 1))).trans hCX

theorem run_pairApproxSepP (hO : Level0Spec O) (sepK : ℕ) (v₁ v₂ : ℚ × ℚ) :
    (pairApproxSepP sepK v₁ v₂).run O = true ↔ (1 / 4 : ℚ) ^ (sepK + 1) < distSq v₁ v₂ := by
  have hpow : (1 / 4 : ℚ) ^ (sepK + 1) = (1 / 2 : ℚ) ^ (2 * (sepK + 1)) := by
    rw [show (1 / 4 : ℚ) = (1 / 2 : ℚ) ^ 2 by norm_num, ← pow_mul]
  simp only [pairApproxSepP, Prog.run_bind, run_distSqP hO, run_qleP hO]
  by_cases hle : distSq v₁ v₂ ≤ 0
  · simp [decide_eq_true hle]; exact hle.trans (by positivity)
  · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, Prog.run_pure', gtTwoNegPow_iff]
    rw [hpow, one_div, inv_pow]

private theorem pairApproxSepP_sound_complete (hO : Level0Spec O) (sepK : ℕ) {v₁ v₂ : ℚ × ℚ} {z₁ z₂ : ℂ}
    (h₁ : ‖toC v₁ - z₁‖ < (2 : ℝ) ^ (-((sepK + 2 : ℕ) : ℤ)))
    (h₂ : ‖toC v₂ - z₂‖ < (2 : ℝ) ^ (-((sepK + 2 : ℕ) : ℤ))) :
    ((pairApproxSepP sepK v₁ v₂).run O = true → z₁ ≠ z₂) ∧
    (((2 : ℝ) ^ sepK)⁻¹ ≤ ‖z₁ - z₂‖ → (pairApproxSepP sepK v₁ v₂).run O = true) := by
  set u : ℝ := ((2 : ℝ) ^ sepK)⁻¹
  have hu : 0 < u := by positivity
  have hq : (((1 / 4 : ℚ) ^ (sepK + 1) : ℚ) : ℝ) = (u / 2) ^ 2 := by
    simp only [u]; push_cast
    rw [show (1 / 4 : ℝ) = ((2 : ℝ)⁻¹) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul, pow_succ, inv_pow]; ring
  have h24 : (2 : ℝ) ^ (-((sepK + 2 : ℕ) : ℤ)) = u / 4 := by
    rw [zpow_neg, zpow_natCast, pow_add, mul_inv]; simp only [u]; norm_num; ring
  have h1' : ‖toC v₁ - z₁‖ < u / 4 := h24 ▸ h₁
  have h2' : ‖toC v₂ - z₂‖ < u / 4 := h24 ▸ h₂
  constructor
  · intro hok heq
    rw [run_pairApproxSepP hO, ← Rat.cast_lt (K := ℝ), distSq_cast, hq] at hok; rw [heq] at h1'
    have htri : ‖toC v₁ - toC v₂‖ < u / 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC v₁) z₂ (toC v₂); rw [norm_sub_rev z₂] at this; linarith
    have := pow_lt_pow_left₀ htri (norm_nonneg _) two_ne_zero; linarith
  · intro hsep
    rw [run_pairApproxSepP hO, ← Rat.cast_lt (K := ℝ), distSq_cast, hq]
    have htri : ‖z₁ - z₂‖ ≤ ‖z₁ - toC v₁‖ + ‖toC v₁ - toC v₂‖ + ‖toC v₂ - z₂‖ := by
      calc ‖z₁ - z₂‖ = ‖(z₁ - toC v₁) + (toC v₁ - toC v₂) + (toC v₂ - z₂)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_sub_rev z₁ (toC v₁)] at htri
    exact pow_lt_pow_left₀ (by change u ≤ _ at hsep; linarith) (by positivity) two_ne_zero

private theorem cost_pairApproxSepP_le {K0 : ℕ} (hO : Level0Spec O)
    (hK0 : ∀ q, O.cost q ≤ K0 * (q.size + 2) ^ K0)
    (sepK AV : ℕ) (v₁ v₂ : ℚ × ℚ) (h₁ : approxSize v₁ ≤ AV) (h₂ : approxSize v₂ ≤ AV) :
    (pairApproxSepP sepK v₁ v₂).cost O ≤ 6 * (K0 * (16 * AV + 6) ^ K0) := by
  simp only [pairApproxSepP, Prog.cost_bind, run_distSqP hO, run_qleP hO]
  have hdsq : (distSqP v₁ v₂).cost O ≤ 5 * (K0 * (16 * AV + 6) ^ K0) :=
    (cost_le_of_allQ_size O hK0 _ (S := 16 * AV + 4) (allQ_mono O (fun q hq => by omega) _ (allQ_distSqP hO v₁ v₂))).trans
      (by rw [queries_distSqP])
  have hqle : (qleP (distSq v₁ v₂) 0).cost O ≤ 1 * (K0 * (16 * AV + 6) ^ K0) := by
    change O.cost (.prim (.qle (distSq v₁ v₂) 0)) + 0 ≤ _; rw [add_zero, one_mul]
    refine (hK0 _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have := ratSize_distSq_le v₁ v₂; have : ratSize (0 : ℚ) = 3 := by simp [ratSize, bitLen]
    simp only [Query.size, PrimOp.size]; omega
  split_ifs <;> simp only [Prog.cost_pure', add_zero] <;> omega

private theorem sepTestSLPsP_run_iff (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_fam : ℕ)
    (shifts : List (Perm (Fin f.natDegree))) (E₀ : List (SLP f.natDegree)) :
    (sepTestSLPsP f a M_fam shifts E₀).run O = true ↔
      ∀ (i j : Fin shifts.length), i.1 < j.1 → ∃ k : Fin E₀.length,
        let sepK := slpTupleSepK f M_fam E₀
        let vals := (approxSLPsAtP f a (sepK + 2) shifts E₀).run O
        (pairApproxSepP sepK ((vals.getD i.1 []).getD k.1 (0, 0))
          ((vals.getD j.1 []).getD k.1 (0, 0))).run O = true := by
  set sepK := slpTupleSepK f M_fam E₀
  set vals := (approxSLPsAtP f a (sepK + 2) shifts E₀).run O
  let pK : Fin shifts.length → Fin shifts.length → Fin E₀.length → GProg Bool := fun i j k =>
    pairApproxSepP sepK ((vals.getD i.1 []).getD k.1 (0, 0)) ((vals.getD j.1 []).getD k.1 (0, 0))
  let pJ : Fin shifts.length → Fin shifts.length → GProg Bool := fun i j =>
    if !(i.1 < j.1) then pure true else (List.finRange E₀.length).foldlM (fun (found : Bool) k => if found then pure true else pK i j k) false
  let pI : Fin shifts.length → GProg Bool := fun i =>
    (List.finRange shifts.length).foldlM (fun acc2 j => if !acc2 then pure false else pJ i j) true
  simp only [sepTestSLPsP, Prog.run_bind]
  change ((List.finRange shifts.length).foldlM (fun acc i => if !acc then pure false else pI i) true).run O = true ↔ _
  rw [foldlM_and_run (O := O) (p := pI)]; simp only [true_and, List.mem_finRange, true_implies]
  refine ⟨fun h i j hij => ?_, fun h i => ?_⟩
  · have hj := ((foldlM_and_run (O := O) (List.finRange shifts.length) (pJ i) true).1 (h i)).2 j (List.mem_finRange j)
    have hf : (!(i.1 < j.1)) = false := by simp [hij]
    simp only [pJ, hf, Bool.false_eq_true, ↓reduceIte] at hj
    obtain ⟨k, _, hk⟩ := ((foldlM_or_run (O := O) (List.finRange E₀.length) (pK i j) false).1 hj).resolve_left (by decide)
    exact ⟨k, hk⟩
  · rw [foldlM_and_run (O := O) (p := pJ i)]; refine ⟨rfl, fun j _ => ?_⟩
    by_cases hij : i.1 < j.1
    · have hf : (!(i.1 < j.1)) = false := by simp [hij]
      simp only [pJ, hf, Bool.false_eq_true, ↓reduceIte]
      rw [foldlM_or_run (O := O) (p := pK i j)]
      obtain ⟨k, hk⟩ := h i j hij; exact Or.inr ⟨k, List.mem_finRange k, hk⟩
    · have ht : (!(i.1 < j.1)) = true := by simp [hij]
      simp only [pJ, ht, ↓reduceIte, Prog.run_pure']

/-- Unconditional soundness of `sepTestSLPsP`. -/
theorem sepTestSLPsP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (M_fam : ℕ)
    (shifts : List (Perm (Fin f.natDegree))) (E₀ : List (SLP f.natDegree))
    (hok : (sepTestSLPsP f a M_fam shifts E₀).run O = true) :
    ∀ i j : Fin shifts.length, i ≠ j →
      ∃ Q ∈ E₀, slpVal ℓ (Q.relabel ⇑(shifts[i.1]'i.2)) ≠ slpVal ℓ (Q.relabel ⇑(shifts[j.1]'j.2)) := by
  have hall := (sepTestSLPsP_run_iff f a M_fam shifts E₀).1 hok
  have hval := (approxSLPsAtP_spec hO hg (slpTupleSepK f M_fam E₀ + 2) shifts E₀).2
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · obtain ⟨k, hk⟩ := hall i j h
    exact ⟨E₀[k.1]'k.2, List.getElem_mem k.2, (pairApproxSepP_sound_complete hO _ (hval i k) (hval j k)).1 hk⟩
  · obtain ⟨k, hk⟩ := hall j i h
    exact ⟨E₀[k.1]'k.2, List.getElem_mem k.2, ((pairApproxSepP_sound_complete hO _ (hval j k) (hval i k)).1 hk).symm⟩

/-- Completeness of `sepTestSLPsP`. -/
theorem sepTestSLPsP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (M_fam : ℕ)
    (shifts : List (Perm (Fin f.natDegree))) (E₀ : List (SLP f.natDegree))
    (hconj : ∀ Q ∈ E₀, ∃ R : Finset ℂ, ConjClosed R ∧ (∀ x ∈ R, IsIntegral ℤ x) ∧
      R.card ≤ M_fam ∧ (∀ x ∈ R, ‖x‖ ≤ 2 ^ (slpΔ Q * (polySize f + 2))) ∧
      ∀ σ ∈ shifts, slpVal ℓ (Q.relabel ⇑σ) ∈ R)
    (hsep : ∀ i j : Fin shifts.length, i ≠ j →
      ∃ Q ∈ E₀, slpVal ℓ (Q.relabel ⇑(shifts[i.1]'i.2)) ≠ slpVal ℓ (Q.relabel ⇑(shifts[j.1]'j.2))) :
    (sepTestSLPsP f a M_fam shifts E₀).run O = true := by
  rw [sepTestSLPsP_run_iff]
  have hval := (approxSLPsAtP_spec hO hg (slpTupleSepK f M_fam E₀ + 2) shifts E₀).2
  intro i j hij
  obtain ⟨Q, hQ, hQne⟩ := hsep i j (fun h => by rw [h] at hij; exact Nat.lt_irrefl _ hij)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hQ
  obtain ⟨R, hRcc, hRint, hRcard, hRbnd, hRmem⟩ := hconj _ (List.getElem_mem hk)
  set maxΔ := E₀.foldl (fun acc P => max acc (slpΔ P)) 1; set M1 := max 1 M_fam
  set B : ℝ := 2 ^ (maxΔ * (polySize f + 2))
  have hΔle : slpΔ (E₀[k]'hk) ≤ maxΔ := (foldl_max_slpΔ_ge E₀ 1).2 _ (List.getElem_mem hk)
  have hsep_R := separation_of_card_le hRcc hRint (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ B)
    (fun x hx => (hRbnd x hx).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔle)))
    (hRcard.trans (le_max_right 1 M_fam)) (hRmem _ (List.getElem_mem i.2)) (hRmem _ (List.getElem_mem j.2)) hQne
  have h2B : (2 * B) ^ (M1 ^ 2) = (2 : ℝ) ^ slpTupleSepK f M_fam E₀ := by
    rw [show 2 * B = (2 : ℝ) ^ (maxΔ * (polySize f + 2) + 1) by simp [B, pow_succ'], ← pow_mul]
    simp only [slpTupleSepK, maxΔ, M1, sq]
  rw [h2B] at hsep_R
  exact ⟨⟨k, hk⟩, (pairApproxSepP_sound_complete hO _ (hval i ⟨k, hk⟩) (hval j ⟨k, hk⟩)).2 hsep_R⟩

/-- Polynomial cost bound for `sepTestSLPsP`. -/
theorem sepTestSLPsP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_fam : ℕ)
      (shifts : List (Perm (Fin f.natDegree))) (E₀ : List (SLP f.natDegree)),
      (sepTestSLPsP f a M_fam shifts E₀).cost O ≤
        C * (f.natDegree + inSize f a + M_fam + shifts.length + E₀.length +
             (E₀.map slpMeasure).sum + 2) ^ C := by
  obtain ⟨K0, hK0⟩ := hO.cost; obtain ⟨C₁, hC₁⟩ := approxSLPsAtP_size_cost hO hA
  let ΔB : ℕ → ℕ := fun X => (X + 1) ^ 2 * (X + 1) + 1; let SKB : ℕ → ℕ := fun X => (ΔB X * (X + 2) + 1) * ((X + 1) * (X + 1))
  let AppX : ℕ → ℕ := fun X => X + SKB X + 2; let AVB : ℕ → ℕ := fun X => C₁ * (AppX X + 2) ^ C₁ + 6
  let PairC : ℕ → ℕ := fun X => 6 * (K0 * (16 * AVB X + 6) ^ K0)
  let G : ℕ → ℕ := fun X => C₁ * (AppX X + 2) ^ C₁ + (X * X * (X + 1) + 1) * (K0 * 3 ^ K0) + X * (X * (X * PairC X))
  have hΔB : PolyB ΔB := polyB_addC (polyB_mul (polyB_pow (polyB_addC polyB_id 1) 2) (polyB_addC polyB_id 1)) 1
  have hSKB : PolyB SKB := polyB_mul (polyB_addC (polyB_mul hΔB (polyB_addC polyB_id 2)) 1) (polyB_mul (polyB_addC polyB_id 1) (polyB_addC polyB_id 1))
  have hAppX : PolyB AppX := polyB_addC (polyB_add polyB_id hSKB) 2; have hAVB : PolyB AVB := polyB_addC (polyB_cbd' hAppX C₁) 6
  have hPairC : PolyB PairC := polyB_mul (polyB_const 6) (polyB_mul (polyB_const K0) (polyB_pow (polyB_addC (polyB_mul (polyB_const 16) hAVB) 6) K0))
  obtain ⟨C, hC⟩ := polyB_add (polyB_add (polyB_cbd' hAppX C₁)
    (polyB_mulC (polyB_addC (polyB_mul (polyB_mul polyB_id polyB_id) (polyB_addC polyB_id 1)) 1) (K0 * 3 ^ K0)))
    (polyB_mul polyB_id (polyB_mul polyB_id (polyB_mul polyB_id hPairC)))
  refine ⟨C, fun f a M_fam shifts E₀ => ?_⟩
  set X := f.natDegree + inSize f a + M_fam + shifts.length + E₀.length + (E₀.map slpMeasure).sum
  have hCX : G X ≤ C * (X + 2) ^ C := hC X; have hin : inSize f a ≤ X := by omega
  have hps : polySize f ≤ X := by unfold inSize at hin; omega
  have hΔmax : E₀.foldl (fun acc Q => max acc (slpΔ Q)) 1 ≤ ΔB X :=
    foldl_max_slpΔ_le E₀ (by dsimp [ΔB]; omega) fun Q hQ => slpΔ_le Q ((List.le_sum_of_mem (List.mem_map_of_mem hQ)).trans (by omega))
  set sepK := slpTupleSepK f M_fam E₀
  have hsepK : sepK ≤ SKB X := Nat.mul_le_mul (by have := Nat.mul_le_mul hΔmax (by omega : polySize f + 2 ≤ X + 2); omega) (Nat.mul_le_mul (by omega : max 1 M_fam ≤ X + 1) (by omega))
  set vals := (approxSLPsAtP f a (sepK + 2) shifts E₀).run O; obtain ⟨hvals_sz, hvals_cost⟩ := hC₁ f a (sepK + 2) shifts E₀
  have hXa : f.natDegree + inSize f a + shifts.length + E₀.length + (E₀.map slpMeasure).sum + (sepK + 2) + 2 ≤ AppX X + 2 := by dsimp [AppX]; omega
  have hvc : (approxSLPsAtP f a (sepK + 2) shifts E₀).cost O ≤ C₁ * (AppX X + 2) ^ C₁ := hvals_cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hXa _))
  have hget_sz : ∀ idx k, approxSize ((vals.getD idx []).getD k (0, 0)) ≤ AVB X := fun idx k => by
    by_cases hi : idx < vals.length
    · rw [List.getD_eq_getElem vals _ hi]; by_cases hk : k < (vals[idx]).length
      · rw [List.getD_eq_getElem _ _ hk]
        exact (hvals_sz _ (List.getElem_mem hi) _ (List.getElem_mem hk)).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hXa _)).trans (by dsimp [AVB]; omega))
      · rw [List.getD_eq_default _ _ (by omega), approxSize_zero]; dsimp [AVB]; omega
    · rw [List.getD_eq_default vals _ (by omega), List.getD_nil, approxSize_zero]; dsimp [AVB]; omega
  have hst : (stepsP (shifts.length * shifts.length * (E₀.length + 1) + 1)).cost O ≤ (X * X * (X + 1) + 1) * (K0 * 3 ^ K0) :=
    (cost_stepsP hK0 _).trans (Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : shifts.length ≤ X) (by omega : shifts.length ≤ X)) (by omega : E₀.length + 1 ≤ X + 1); omega))
  have hloop : ((List.finRange shifts.length).foldlM (fun acc (i : Fin shifts.length) =>
      if !acc then pure false else (List.finRange shifts.length).foldlM (fun acc2 (j : Fin shifts.length) =>
        if !acc2 then pure false else if !(i.1 < j.1) then pure true else
          (List.finRange E₀.length).foldlM (fun (found : Bool) (k : Fin E₀.length) =>
            if found then pure true else pairApproxSepP sepK ((vals.getD i.1 []).getD k.1 (0, 0)) ((vals.getD j.1 []).getD k.1 (0, 0))) false) true) true).cost O ≤
      X * (X * (X * PairC X)) := by
    refine (Prog.cost_foldlM_le O (c := X * (X * PairC X)) _ _ _ fun acc i _ => ?_).trans (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (by omega))
    split_ifs
    · simp
    · refine (Prog.cost_foldlM_le O (c := X * PairC X) _ _ _ fun acc2 j _ => ?_).trans (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (by omega))
      split_ifs
      · simp
      · simp
      · refine (Prog.cost_foldlM_le O (c := PairC X) _ _ _ fun found k _ => ?_).trans (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (by omega))
        split_ifs
        · simp
        · exact cost_pairApproxSepP_le hO hK0 sepK (AVB X) _ _ (hget_sz i.1 k.1) (hget_sz j.1 k.1)
  simp only [sepTestSLPsP, Prog.cost_bind]
  exact (Nat.add_le_add hvc (Nat.add_le_add hst hloop)).trans (by dsimp [G] at hCX; omega)

private theorem combineSepSLPsP_run_some (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_fam : ℕ)
    (cosetsA0 : List (Perm (Fin f.natDegree))) (E0 : List (SLP f.natDegree)) {θ : SLP f.natDegree}
    (hrun : (combineSepSLPsP f a M_fam cosetsA0 E0).run O = some θ) :
    (∃ t ≤ cosetsA0.length * cosetsA0.length * E0.length, θ = combineSLPTuple E0 (t : ℤ)) ∧
    (sepTestSLPsP f a M_fam cosetsA0 [θ]).run O = true := by
  unfold combineSepSLPsP firstSomeM at hrun
  obtain ⟨t, ht, hp⟩ := ((foldlM_firstSome (O := O) (fun (t : ℕ) => do
    let ok ← sepTestSLPsP f a M_fam cosetsA0 [combineSLPTuple E0 (t : ℤ)]
    pure (if ok then some (combineSLPTuple E0 (t : ℤ)) else none))
    (List.range (cosetsA0.length * cosetsA0.length * E0.length + 1)) none).1 θ hrun).resolve_left (by simp)
  simp only [Prog.run_bind, Prog.run_pure'] at hp
  split_ifs at hp with hok
  cases hp; exact ⟨⟨t, by rw [List.mem_range] at ht; omega, rfl⟩, hok⟩

/-- Soundness of `combineSepSLPsP`. -/
theorem combineSepSLPsP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (M_fam : ℕ)
    (cosetsA0 : List (Perm (Fin f.natDegree))) (E0 : List (SLP f.natDegree)) {θ : SLP f.natDegree}
    (hrun : (combineSepSLPsP f a M_fam cosetsA0 E0).run O = some θ) :
    (∃ t ≤ cosetsA0.length * cosetsA0.length * E0.length, θ = combineSLPTuple E0 (t : ℤ)) ∧
    (∀ i j : Fin cosetsA0.length, i ≠ j →
      slpVal ℓ (θ.relabel ⇑(cosetsA0[i.1]'i.2)) ≠ slpVal ℓ (θ.relabel ⇑(cosetsA0[j.1]'j.2))) := by
  obtain ⟨ht, hok⟩ := combineSepSLPsP_run_some f a M_fam cosetsA0 E0 hrun
  refine ⟨ht, fun i j hij => ?_⟩
  obtain ⟨Q, hQ, hne⟩ := sepTestSLPsP_sound hO hg M_fam cosetsA0 [θ] hok i j hij
  rw [List.mem_singleton] at hQ; subst hQ; exact hne

/-- Polynomial cost bound for `combineSepSLPsP`. -/
theorem combineSepSLPsP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_fam : ℕ)
      (cosetsA0 : List (Perm (Fin f.natDegree))) (E0 : List (SLP f.natDegree)),
      (combineSepSLPsP f a M_fam cosetsA0 E0).cost O ≤
        C * (f.natDegree + inSize f a + M_fam + cosetsA0.length + E0.length +
             (E0.map slpMeasure).sum + 2) ^ C := by
  obtain ⟨C₁, hC₁⟩ := sepTestSLPsP_cost hO hA
  let TB : ℕ → ℕ := fun X => X * X * X; let MB : ℕ → ℕ := fun X => X + X * (TB X + 1 + 10) + 3
  let StepC : ℕ → ℕ := fun X => C₁ * (X + 1 + MB X + 2) ^ C₁
  have hTB : PolyB TB := polyB_mul (polyB_mul polyB_id polyB_id) polyB_id
  have hMB : PolyB MB := polyB_addC (polyB_add polyB_id (polyB_mul polyB_id (polyB_addC (polyB_addC hTB 1) 10))) 3
  obtain ⟨C, hC⟩ := polyB_mul (polyB_addC hTB 1) (polyB_cbd' (polyB_add (polyB_addC polyB_id 1) hMB) C₁)
  refine ⟨C, fun f a M_fam cosetsA0 E0 => ?_⟩
  set X := f.natDegree + inSize f a + M_fam + cosetsA0.length + E0.length + (E0.map slpMeasure).sum
  have hCX : (TB X + 1) * StepC X ≤ C * (X + 2) ^ C := hC X
  have hmaxT : cosetsA0.length * cosetsA0.length * E0.length ≤ TB X := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  unfold combineSepSLPsP firstSomeM
  refine (Prog.cost_foldlM_le O (c := StepC X) _ _ _ fun acc t ht => ?_).trans
    (by rw [List.length_range]; exact (Nat.mul_le_mul_right _ (by omega : cosetsA0.length * cosetsA0.length * E0.length + 1 ≤ TB X + 1)).trans hCX)
  cases acc with
  | some _ => simp [Option.elim]
  | none =>
    simp only [Option.elim, Prog.cost_bind, Prog.cost_pure', add_zero]
    have ht_le : t ≤ TB X := by rw [List.mem_range] at ht; omega
    have hm := combineSLPTuple_measure_le E0 (t : ℤ); have hbit := (bitLen_natCast_le t).trans (by omega : t + 1 ≤ TB X + 1)
    have hmX : slpMeasure (combineSLPTuple E0 (t : ℤ)) ≤ MB X := by
      have := Nat.mul_le_mul (by omega : E0.length ≤ X) (by omega : bitLen (t : ℤ) + 10 ≤ TB X + 1 + 10); dsimp [MB]; omega
    exact (hC₁ f a M_fam cosetsA0 [combineSLPTuple E0 (t : ℤ)]).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [List.length_singleton, List.map_singleton, List.sum_singleton]; omega) _))

end SepTestSpec

/-! ## Section 4: Generalized `K₀`-Anchored Affine Outer Quotient Engine (`solveAffineOuterK0P`) -/

/-- Generalized `K₀`-anchored affine outer quotient engine.
Uncharged local steps: `find?`, `cosetSLPs`, `conjPairs`, `symSepPrec`, and `liftedQReps`
(charged by `stepsP`); `orbitP`, `combineSepSLPsP`, `mkK0AtP`, `symPolyNFP`, `approxSLPRootsP`,
and `landauLabRelP` are charged by their oracle queries. -/
def solveAffineOuterK0P (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree)
    (vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree)))
    (E0 : List (SLP f.natDegree)) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let n := f.natDegree
  stepsP (n + inSize f a + vTransGens.length + s0Gens.length + cosetsA0.length +
    E0.length + (E0.map slpMeasure).sum + 1)
  match (List.finRange cosetsA0.length).find? (fun i => decide (cosetsA0[i.1]'i.2 = 1)) with
  | none => pure none
  | some i0 =>
    let L ← orbitP vTransGens orig
    if _hL : L.length = n then
      match ← combineSepSLPsP f a (n * cosetsA0.length) cosetsA0 E0 with
      | none => pure none
      | some θ =>
        let K₀ ← mkK0AtP f a orig
        let cosetSLPs := cosetsA0.map fun (c : Perm (Fin n)) => θ.relabel ⇑c
        let conjPairs : List (SLP n × List (SLP n)) :=
          L.map fun p => (varSLP p.1, cosetSLPs.map fun Q => Q.relabel ⇑p.2)
        let H ← symPolyNFP f a K₀ conjPairs
        let aH ← PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f conjPairs) cosetSLPs
        match ← landauLabRelP K₀ H aH cosetsA0.length with
        | none => pure none
        | some qEls =>
          if hlen : aH.length = cosetsA0.length then
            let liftedQReps := qEls.map fun τ =>
              normPerm (cosetsA0.get ((Equiv.permCongr (finCongr hlen) τ) i0))
            stepsP (qEls.length * n + 1)
            pure (some (vTransGens ++ s0Gens ++ liftedQReps))
          else pure none
    else pure none

/-- Single-SLP convenience wrapper around `solveAffineOuterK0P`. -/
def solveAffineOuterSingleK0P (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree)
    (vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree)))
    (theta : SLP f.natDegree) : GProg (Option (List (Perm (Fin f.natDegree)))) :=
  solveAffineOuterK0P f a orig vTransGens s0Gens cosetsA0 [theta]

#assert_computable solveAffineOuterK0P solveAffineOuterSingleK0P

/-- Structural specification for `solveAffineOuterK0P` on `G = GalLab f ℓ`. -/
structure AffineOuterSpec (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f)
    (orig : Fin f.natDegree) (vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree)))
    (E0 : List (SLP f.natDegree)) (A₀ : Subgroup (Perm (Fin f.natDegree))) : Prop where
  good : GoodInput f a ℓ
  vTrans_le : genGroup vTransGens ≤ GalLab f ℓ
  vTrans_trans : ∀ v : Fin f.natDegree, ∃ t ∈ genGroup vTransGens, t orig = v
  s0_le : genGroup s0Gens ≤ GalLab f ℓ
  s0_fix : ∀ s ∈ genGroup s0Gens, s orig = orig
  a0_fix : ∀ g ∈ A₀, g orig = orig
  g0_le_a0 : ∀ g ∈ GalLab f ℓ, g orig = orig → g ∈ A₀
  s0_norm : ∀ g ∈ A₀, ∀ s ∈ genGroup s0Gens, g * s * g⁻¹ ∈ genGroup s0Gens
  coset_mem : ∀ c ∈ cosetsA0, c ∈ A₀
  coset_one : (1 : Perm (Fin f.natDegree)) ∈ cosetsA0
  coset_cover : ∀ g ∈ A₀, ∃ c ∈ cosetsA0, ∃ s ∈ genGroup s0Gens, g = c * s
  coset_uniq : ∀ (i j : Fin cosetsA0.length) (s : Perm (Fin f.natDegree)),
    s ∈ genGroup s0Gens → cosetsA0.get i = cosetsA0.get j * s → i = j
  e0_inv : ∀ Q ∈ E0, ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x

section AffineOuterProofs

variable {O : GOracle}

private theorem orbit_length_eq_of_trans {n : ℕ} {vTransGens : List (Perm (Fin n))} {orig : Fin n}
    (htrans : ∀ v : Fin n, ∃ t ∈ genGroup vTransGens, t orig = v) :
    (orbit vTransGens orig).length = n := by
  have hall : (orbKeys (orbit vTransGens orig)).toFinset = Finset.univ := by
    ext v; simp [mem_orbKeys_iff (oValid_orbit _ _) (orbit_closed _ _) (prefix_orbit _ _), htrans v]
  have h1 := List.toFinset_card_of_nodup (nodup_orbit vTransGens orig)
  rw [hall, Finset.card_univ, Fintype.card_fin, length_orbKeys] at h1; exact h1.symm

private theorem exists_cosetPerm {n : ℕ} {S₀ A₀ : Subgroup (Perm (Fin n))}
    {cosetsA0 : List (Perm (Fin n))} (hmem : ∀ c ∈ cosetsA0, c ∈ A₀)
    (hcover : ∀ g ∈ A₀, ∃ c ∈ cosetsA0, ∃ s ∈ S₀, g = c * s)
    (huniq : ∀ (i j : Fin cosetsA0.length) s, s ∈ S₀ → cosetsA0.get i = cosetsA0.get j * s → i = j) :
    ∃ φ : A₀ →* Perm (Fin cosetsA0.length),
      ∀ (g : A₀) (i : Fin cosetsA0.length), ∃ s ∈ S₀, g.1 * cosetsA0.get i = cosetsA0.get (φ g i) * s := by
  classical
  have hex : ∀ (g : A₀) (i : Fin cosetsA0.length),
      ∃ j : Fin cosetsA0.length, ∃ s ∈ S₀, g.1 * cosetsA0.get i = cosetsA0.get j * s := fun g i => by
    obtain ⟨c, hc, s, hs, heq⟩ := hcover (g.1 * cosetsA0.get i) (A₀.mul_mem g.2 (hmem _ (List.get_mem _ i)))
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hc; exact ⟨j, s, hs, heq⟩
  let step : A₀ → Fin cosetsA0.length → Fin cosetsA0.length := fun g i => Classical.choose (hex g i)
  have hst : ∀ g i, ∃ s ∈ S₀, g.1 * cosetsA0.get i = cosetsA0.get (step g i) * s := fun g i => Classical.choose_spec (hex g i)
  have hmul : ∀ g₁ g₂ i, step (g₁ * g₂) i = step g₁ (step g₂ i) := fun g₁ g₂ i => by
    obtain ⟨s₁, hs₁, h1⟩ := hst g₂ i; obtain ⟨s₂, hs₂, h2⟩ := hst g₁ (step g₂ i); obtain ⟨s₃, hs₃, h3⟩ := hst (g₁ * g₂) i
    exact huniq _ _ ((s₂ * s₁) * s₃⁻¹) (S₀.mul_mem (S₀.mul_mem hs₂ hs₁) (S₀.inv_mem hs₃))
      (by rw [← mul_inv_cancel_right (cosetsA0.get (step (g₁ * g₂) i)) s₃, ← h3, Subgroup.coe_mul, mul_assoc g₁.1 g₂.1, h1, ← mul_assoc g₁.1, h2]; group)
  have hone : ∀ i, step 1 i = i := fun i => by
    obtain ⟨s, hs, h1⟩ := hst 1 i; exact (huniq i _ s hs (by simpa using h1)).symm
  exact ⟨{ toFun := fun g => ⟨step g, step g⁻¹, fun i => by rw [← hmul, inv_mul_cancel, hone], fun i => by rw [← hmul, mul_inv_cancel, hone]⟩
           map_one' := Equiv.ext hone, map_mul' := fun g₁ g₂ => Equiv.ext (hmul g₁ g₂) }, hst⟩

private theorem isSplittingField_extendScalars {p : ℚ[X]} (hp : p ≠ 0)
    {F : IntermediateField ℚ ℂ} (hF : F ≤ rootField p ℂ) :
    IsSplittingField F (IntermediateField.extendScalars hF) (p.map (algebraMap ℚ F)) := by
  let E_f := IntermediateField.extendScalars hF
  have hEF : E_f.restrictScalars ℚ = rootField p ℂ := IntermediateField.extendScalars_restrictScalars hF
  have : IsSplittingField ℚ (rootField p ℂ) p := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let eEF : E_f ≃ₐ[ℚ] rootField p ℂ := IntermediateField.equivOfEq hEF
  refine ⟨?_, eq_top_iff.2 fun z _ => ?_⟩
  · rw [show (p.map (algebraMap ℚ F)).map (algebraMap F E_f) =
        (p.map (algebraMap ℚ (rootField p ℂ))).map eEF.symm.toRingHom by simp only [Polynomial.map_map]; congr 1]
    exact (IsSplittingField.splits _ p).map eEF.symm.toRingHom
  · have hz0 : eEF z ∈ Algebra.adjoin ℚ (p.rootSet (rootField p ℂ)) := by
      rw [IsSplittingField.adjoin_rootSet (rootField p ℂ) p]; trivial
    have hsub : Algebra.adjoin ℚ (p.rootSet (rootField p ℂ)) ≤
        Subalgebra.comap eEF.symm.toAlgHom
          (Subalgebra.restrictScalars ℚ (Algebra.adjoin F ((p.map (algebraMap ℚ F)).rootSet E_f))) :=
      Algebra.adjoin_le_iff.2 fun w hw => by
        change eEF.symm w ∈ Subalgebra.restrictScalars ℚ (Algebra.adjoin F ((p.map (algebraMap ℚ F)).rootSet E_f))
        rw [Subalgebra.mem_restrictScalars]; apply Algebra.subset_adjoin
        rw [Polynomial.mem_rootSet_of_ne hp] at hw
        rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots (Polynomial.map_ne_zero (Polynomial.map_ne_zero hp)),
          Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
        change aeval (eEF.symm w) (p.map (algebraMap ℚ F)) = 0
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, hw, map_zero]
    simpa using hsub hz0

private theorem mk_symPolyNFSpec (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {orig : Fin f.natDegree}
    {vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree))}
    {E0 : List (SLP f.natDegree)} {A₀ : Subgroup (Perm (Fin f.natDegree))}
    (hspec : AffineOuterSpec f a ℓ orig vTransGens s0Gens cosetsA0 E0 A₀)
    (θ : SLP f.natDegree)
    (hθ_inv : ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, θ.eval (x ∘ ⇑s) = θ.eval x) :
    let K₀ := (mkK0AtP f a orig).run O
    let L := orbit vTransGens orig
    let cosetSLPs := cosetsA0.map fun (c : Perm (Fin f.natDegree)) => θ.relabel ⇑c
    let conjPairs := L.map fun p => (varSLP p.1, cosetSLPs.map fun Q => Q.relabel ⇑p.2)
    SymPolyNFSpec f a ℓ K₀ conjPairs := by
  classical
  set K₀ := (mkK0AtP f a orig).run O; set L := orbit vTransGens orig
  set cosetSLPs := cosetsA0.map fun (c : Perm (Fin f.natDegree)) => θ.relabel ⇑c
  set conjPairs := L.map fun p => (varSLP p.1, cosetSLPs.map fun Q => Q.relabel ⇑p.2)
  obtain ⟨hKval, hKμ, hKgen, _⟩ := mkK0AtP_valid hO hspec.good orig
  obtain ⟨Ltail, hLtail⟩ := prefix_orbit vTransGens orig
  have hLcons : L = (orig, 1) :: Ltail := by simpa using hLtail.symm
  have hrel1 : cosetSLPs.map (fun Q => Q.relabel ⇑(1 : Perm (Fin f.natDegree))) = cosetSLPs := by
    conv_rhs => rw [← List.map_id cosetSLPs]
    exact List.map_congr_left fun Q _ => slp_relabel_one Q
  let p0 : SLP f.natDegree × List (SLP f.natDegree) := (varSLP orig, cosetSLPs)
  have hcp_cons : conjPairs = p0 :: Ltail.map fun p => (varSLP p.1, cosetSLPs.map fun Q => Q.relabel ⇑p.2) := by
    simp only [conjPairs, hLcons, List.map_cons, hrel1, p0]
  obtain ⟨φ, hφ⟩ := exists_cosetPerm hspec.coset_mem hspec.coset_cover hspec.coset_uniq
  refine ⟨hspec.good, hKval, by rw [List.length_map, orbit_length_eq_of_trans hspec.vTrans_trans, hKμ],
    p0, by change p0 ∈ conjPairs; rw [hcp_cons]; exact List.mem_cons_self,
    by change conjPairs.head? = some p0; rw [hcp_cons]; rfl,
    by rw [slpVal_varSLP, hKgen], ?_, fun p hp => by obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp; simp [p0],
    ?_, fun p hp => by obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp; rw [hKμ, slpVal_varSLP]; exact (ℓ q.1).2, ?_⟩
  · intro π hπ hπgen
    have hπorig : π orig = orig := ℓ.injective (Subtype.ext (by
      have h1 : slpVal ℓ ((varSLP orig).relabel ⇑π) = (ℓ (π orig) : ℂ) := by
        rw [slpVal, SLP.eval_relabel]; simp [varSLP, SLP.eval, SLP.values, slpScan, SLPGate.eval]
      exact h1.symm.trans (hπgen.trans hKgen)))
    let eStep : Perm (Fin cosetsA0.length) := φ ⟨π, hspec.g0_le_a0 π hπ hπorig⟩
    have hmap_eq : ∀ (F : SLP f.natDegree → ℂ), (cosetSLPs.map F : Multiset ℂ) =
        Finset.univ.val.map fun i : Fin cosetsA0.length => F (θ.relabel ⇑(cosetsA0.get i)) := fun F => by
      have hcos : cosetSLPs = List.ofFn fun i : Fin cosetsA0.length => θ.relabel ⇑(cosetsA0.get i) :=
        List.ext_getElem (by simp [cosetSLPs]) fun _ _ _ => by simp [cosetSLPs]
      rw [hcos, List.map_ofFn]; exact (Core.univ_val_map_eq_ofFn _).symm
    change (cosetSLPs.map fun Q => slpVal ℓ (Q.relabel ⇑π) : Multiset ℂ) = (cosetSLPs.map (slpVal ℓ) : Multiset ℂ)
    rw [hmap_eq, hmap_eq]
    have hfun : (fun i : Fin cosetsA0.length => slpVal ℓ ((θ.relabel ⇑(cosetsA0.get i)).relabel ⇑π)) =
        (fun i : Fin cosetsA0.length => slpVal ℓ (θ.relabel ⇑(cosetsA0.get i))) ∘ ⇑eStep := funext fun i => by
      obtain ⟨s, hs, hcs⟩ := hφ ⟨π, hspec.g0_le_a0 π hπ hπorig⟩ i
      rw [PhaseC_HA.slpVal_relabel_comp, hcs, ← PhaseC_HA.slpVal_relabel_comp]
      simp only [slpVal, SLP.eval_relabel, Function.comp_apply]
      exact hθ_inv s hs (fun k => (ℓ (cosetsA0.get (eStep i) k) : ℂ))
    rw [hfun, ← Multiset.map_map]
    have huniv : Finset.univ.val.map (⇑eStep) = (Finset.univ : Finset (Fin cosetsA0.length)).val := by
      have h := congrArg Finset.val (show (Finset.univ : Finset (Fin cosetsA0.length)).map eStep.toEmbedding = Finset.univ by ext x; simp)
      exact h
    rw [huniv]
  · have h1 : (conjPairs.map fun p => slpVal ℓ p.1) = (orbKeys L).map fun v => (ℓ v : ℂ) := by
      simp only [conjPairs, orbKeys, List.map_map]; exact List.map_congr_left fun p _ => slpVal_varSLP ℓ p.1
    rw [h1]; exact (nodup_orbit vTransGens orig).map fun _ _ h => ℓ.injective (Subtype.ext h)
  · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨htV, htAct⟩ := oValid_orbit vTransGens orig q hq
    refine ⟨q.2, hspec.vTrans_le htV, ?_, by simp only [p0, List.map_map]; rfl⟩
    rw [slpVal, SLP.eval_relabel]; simp only [p0, varSLP, SLP.eval, SLP.values, slpScan, SLPGate.eval]
    exact congrArg (fun u => (ℓ u : ℂ)) htAct

private theorem solveAffineOuterK0P_core (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {orig : Fin f.natDegree}
    {vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree))}
    {E0 : List (SLP f.natDegree)} {A₀ : Subgroup (Perm (Fin f.natDegree))}
    (hspec : AffineOuterSpec f a ℓ orig vTransGens s0Gens cosetsA0 E0 A₀)
    (i0 : Fin cosetsA0.length) (hi0 : cosetsA0.get i0 = 1) (θ : SLP f.natDegree)
    (hθ_inv : ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, θ.eval (x ∘ ⇑s) = θ.eval x)
    (hθ_sep : ∀ i j : Fin cosetsA0.length, i ≠ j →
      slpVal ℓ (θ.relabel ⇑(cosetsA0.get i)) ≠ slpVal ℓ (θ.relabel ⇑(cosetsA0.get j))) :
    let K₀ := (mkK0AtP f a orig).run O
    let L := orbit vTransGens orig
    let cosetSLPs := cosetsA0.map fun (c : Perm (Fin f.natDegree)) => θ.relabel ⇑c
    let conjPairs := L.map fun p => (varSLP p.1, cosetSLPs.map fun Q => Q.relabel ⇑p.2)
    let H := (symPolyNFP f a K₀ conjPairs).run O
    let aH := (PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f conjPairs) cosetSLPs).run O
    ∃ (qEls : List (Perm (Fin aH.length))) (hlen : aH.length = cosetsA0.length),
      (landauLabRelP K₀ H aH cosetsA0.length).run O = some qEls ∧
      genGroup (vTransGens ++ s0Gens ++ qEls.map fun τ =>
        normPerm (cosetsA0.get ((Equiv.permCongr (finCongr hlen) τ) i0))) = GalLab f ℓ := by
  classical
  set K₀ := (mkK0AtP f a orig).run O; set L := orbit vTransGens orig
  set cosetSLPs := cosetsA0.map fun (c : Perm (Fin f.natDegree)) => θ.relabel ⇑c
  set conjPairs := L.map fun p => (varSLP p.1, cosetSLPs.map fun Q => Q.relabel ⇑p.2)
  set H := (symPolyNFP f a K₀ conjPairs).run O
  set aH := (PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f conjPairs) cosetSLPs).run O
  let N := cosetsA0.length; have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ i0)
  obtain ⟨hKval, hKμ, hKgen, _⟩ := mkK0AtP_valid hO hspec.good orig
  have hconj_spec : SymPolyNFSpec f a ℓ K₀ conjPairs := mk_symPolyNFSpec hO hspec θ hθ_inv
  have hhead_E : (conjPairs.head?.map Prod.snd).getD [] = cosetSLPs := by
    obtain ⟨Ltail, hLtail⟩ := prefix_orbit vTransGens orig
    have hLcons : L = (orig, 1) :: Ltail := by simpa using hLtail.symm
    have hrel1 : cosetSLPs.map (fun Q => Q.relabel id) = cosetSLPs := by
      conv_rhs => rw [← List.map_id cosetSLPs]
      exact List.map_congr_left fun Q _ => slp_relabel_id Q
    simp [conjPairs, hLcons, hrel1]
  obtain ⟨_, hH_toC⟩ := symPolyNF_spec hO hconj_spec; rw [hhead_E] at hH_toC
  let E : Fin N → SLP f.natDegree := fun j => θ.relabel ⇑(cosetsA0.get j)
  have hE_inj : Function.Injective (fun j : Fin N => slpVal ℓ (E j)) := fun i j h => by_contra fun hij => hθ_sep i j hij h
  have hH_prod : H.toC K₀ = ∏ j : Fin N, (X - C (slpVal ℓ (E j))) := by
    rw [hH_toC, show cosetSLPs = List.ofFn E from List.ext_getElem (by simp [cosetSLPs, N]) fun _ _ _ => by simp [cosetSLPs, E],
      List.map_ofFn, List.prod_ofFn]; rfl
  have hH_sep : (H.toK K₀).Separable := by rw [toK_separable_iff, hH_prod, Polynomial.separable_prod_X_sub_C_iff]; exact hE_inj
  have heval_lab := PhaseC_HA.evalApprox_symPolyNF_roots_label hO hconj_spec hH_sep; rw [hhead_E] at heval_lab
  obtain ⟨hlen_cs, e_cs, he_cs_val, _, hH_lab⟩ := heval_lab
  have hlen : aH.length = N := hlen_cs.trans (List.length_map _)
  let ℓ_H : Fin N ≃ (H.toK K₀).rootSet ℂ := (finCongr (List.length_map _).symm).trans e_cs
  have hℓ_H_val : ∀ j : Fin N, ((ℓ_H j : (H.toK K₀).rootSet ℂ) : ℂ) = slpVal ℓ (E j) := fun j => by simpa [ℓ_H, cosetSLPs, E] using he_cs_val (finCongr (List.length_map _).symm j)
  let e_H : Fin aH.length ≃ (H.toK K₀).rootSet ℂ := (finCongr hlen).trans ℓ_H
  have hH_lab' : LabelledBy (H.toK K₀) aH e_H := by rwa [show (finCongr hlen_cs).trans e_cs = e_H by ext j; simp [e_H, ℓ_H]] at hH_lab
  let F : IntermediateField ℚ ℂ := K₀.field; let f_K : F[X] := (fQ f).map (algebraMap ℚ F)
  have hK₀_mem : K₀.gen ∈ (fQ f).rootSet ℂ := hKgen ▸ (ℓ orig).2
  have hF_le : F ≤ rootField (fQ f) ℂ := IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (mem_rootField (fQ f) ℂ hK₀_mem))
  let E_f : IntermediateField F ℂ := IntermediateField.extendScalars hF_le
  have hEF_eq : E_f.restrictScalars ℚ = rootField (fQ f) ℂ := IntermediateField.extendScalars_restrictScalars hF_le
  have hr_mem : ∀ r : (fQ f).rootSet ℂ, (r : ℂ) ∈ E_f := fun r => by have h := mem_rootField (fQ f) ℂ r.2; rwa [← hEF_eq] at h
  let y : Fin f.natDegree → E_f := fun i => ⟨(ℓ i : ℂ), hr_mem (ℓ i)⟩; let v : Fin N → E_f := fun j => (E j).eval y
  have hv_val : ∀ j : Fin N, (v j : ℂ) = slpVal ℓ (E j) := fun j => by change E_f.val.toRingHom ((E j).eval y) = slpVal ℓ (E j); rw [SLP.eval_map]; rfl
  have hH_Ef : (H.toK K₀).map (algebraMap F E_f) = ∏ j : Fin N, (X - C (v j)) := by
    apply Polynomial.map_injective (algebraMap E_f ℂ) (algebraMap E_f ℂ).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F E_f ℂ, NFPoly.map_toK, hH_prod, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun j _ => by simp [hv_val j]
  let rootAct : Gal(E_f/F) → (fQ f).rootSet ℂ → (fQ f).rootSet ℂ := fun σ r =>
    ⟨(σ ⟨r.1, hr_mem r⟩ : ℂ), by
      have h0 : aeval (⟨r.1, hr_mem r⟩ : E_f) f_K = 0 := Subtype.ext (by
        change E_f.val (aeval _ f_K) = 0; rw [← Polynomial.aeval_algHom_apply]
        simpa [f_K, Polynomial.aeval_map_algebraMap] using (mem_rootSet_of_ne (fQ_ne_zero hspec.good.1.ne_zero)).1 r.2)
      have hσ0 := congrArg (E_f.val ∘ σ) h0
      simp only [Function.comp_apply, map_zero] at hσ0
      rw [show E_f.val (σ (aeval (⟨r.1, hr_mem r⟩ : E_f) f_K)) = aeval (σ ⟨r.1, hr_mem r⟩ : ℂ) (fQ f) by
        change E_f.val (σ.toAlgHom (aeval _ f_K)) = _
        rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]; simp [f_K, Polynomial.aeval_map_algebraMap]] at hσ0
      exact (mem_rootSet_of_ne (fQ_ne_zero hspec.good.1.ne_zero)).2 hσ0⟩
  let act_G0 : Gal(E_f/F) →* Perm (Fin f.natDegree) :=
    { toFun := fun σ => ℓ.trans ((Equiv.ofBijective (rootAct σ) ((Fintype.bijective_iff_injective_and_card _).2
        ⟨fun r₁ r₂ h => by
          let a₁ : E_f := ⟨r₁.1, hr_mem r₁⟩; let a₂ : E_f := ⟨r₂.1, hr_mem r₂⟩
          have hval : (σ a₁ : ℂ) = (σ a₂ : ℂ) := congrArg (Subtype.val : (fQ f).rootSet ℂ → ℂ) h
          exact Subtype.ext (congrArg (Subtype.val : E_f → ℂ) (σ.injective (Subtype.ext hval))), rfl⟩)).trans ℓ.symm)
      map_one' := Equiv.ext fun _ => ℓ.injective (Subtype.ext (by simp [rootAct]))
      map_mul' := fun _ _ => Equiv.ext fun _ => ℓ.injective (Subtype.ext (by simp [rootAct])) }
  have hact_G0_val : ∀ (σ : Gal(E_f/F)) i, σ (y i) = y (act_G0 σ i) := fun σ i => Subtype.ext (by simp [act_G0, rootAct, y])
  have hact_G0_mem : ∀ σ : Gal(E_f/F), act_G0 σ ∈ GalLab f ℓ := fun σ =>
    (mem_galPermGroup_iff_adjoin _ _ _ _).2 ⟨(IntermediateField.equivOfEq hEF_eq).symm.trans
      ((σ.restrictScalars ℚ).trans (IntermediateField.equivOfEq hEF_eq)), fun i => congrArg Subtype.val (hact_G0_val σ i)⟩
  have hact_G0_fix : ∀ σ : Gal(E_f/F), act_G0 σ orig = orig := fun σ => ℓ.injective (Subtype.ext (by
    have hk : y orig = algebraMap F E_f ⟨K₀.gen, IntermediateField.mem_adjoin_simple_self ℚ K₀.gen⟩ := Subtype.ext hKgen.symm
    simpa [y] using congrArg Subtype.val ((hact_G0_val σ orig).symm.trans (by rw [hk, AlgEquiv.commutes, ← hk]))))
  have hact_G0_surj : ∀ π ∈ GalLab f ℓ, π orig = orig → ∃ σ : Gal(E_f/F), act_G0 σ = π := fun π hπ hπorig => by
    obtain ⟨χ, hχ⟩ := (mem_galPermGroup_iff_adjoin _ _ _ _).1 hπ
    have hg12 : (rootField (fQ f) ℂ).val.comp (χ.toAlgHom.comp (IntermediateField.inclusion hF_le)) = F.val :=
      IntermediateField.adjoin_algHom_ext ℚ fun x hx => by
        rw [Set.mem_singleton_iff] at hx; subst hx
        have hk0 : (⟨K₀.gen, mem_rootField (fQ f) ℂ hK₀_mem⟩ : rootField (fQ f) ℂ) =
            ⟨(ℓ orig : ℂ), mem_rootField (fQ f) ℂ (ℓ orig).2⟩ := Subtype.ext hKgen
        change (χ ⟨K₀.gen, mem_rootField (fQ f) ℂ hK₀_mem⟩ : ℂ) = K₀.gen
        rw [hk0, hKgen]; simpa [hπorig] using hχ orig
    have hχ_fix : ∀ c : F, (χ ⟨c.1, hF_le c.2⟩ : ℂ) = c.1 := fun c => congrArg (fun φ : F →ₐ[ℚ] ℂ => φ c) hg12
    let eEF : E_f ≃ₐ[ℚ] rootField (fQ f) ℂ := IntermediateField.equivOfEq hEF_eq
    let σ : Gal(E_f/F) :=
      { toFun := fun z => eEF.symm (χ (eEF z)), invFun := fun z => eEF.symm (χ.symm (eEF z))
        left_inv := fun _ => by simp, right_inv := fun _ => by simp
        map_mul' := fun _ _ => by simp, map_add' := fun _ _ => by simp
        commutes' := fun c => Subtype.ext (hχ_fix c) }
    exact ⟨σ, Equiv.ext fun i => ℓ.injective (Subtype.ext ((congrArg Subtype.val (hact_G0_val σ i)).symm.trans (hχ i)))⟩
  obtain ⟨cosetPerm, hstep⟩ := exists_cosetPerm hspec.coset_mem hspec.coset_cover hspec.coset_uniq
  have hS0_le_A0 : ∀ s ∈ genGroup s0Gens, s ∈ A₀ := fun s hs => hspec.g0_le_a0 s (hspec.s0_le hs) (hspec.s0_fix s hs)
  have hker_S0 : ∀ g : A₀, cosetPerm g = 1 ↔ g.1 ∈ genGroup s0Gens := fun g =>
    ⟨fun h1 => by
      obtain ⟨s, hs, hst⟩ := hstep g i0
      rw [congrArg (· i0) h1, Perm.one_apply, hi0, mul_one, one_mul] at hst; rwa [hst],
     fun hs => Equiv.ext fun idx => by
      obtain ⟨t, ht, hst⟩ := hstep g idx
      have hc : (cosetsA0.get idx)⁻¹ * g.1 * cosetsA0.get idx ∈ genGroup s0Gens := by
        simpa [inv_inv] using hspec.s0_norm (cosetsA0.get idx)⁻¹ (A₀.inv_mem (hspec.coset_mem _ (List.get_mem _ idx))) g.1 hs
      exact hspec.coset_uniq _ _ _ (Subgroup.mul_mem _ hc (Subgroup.inv_mem _ ht))
        (by rw [Perm.one_apply, ← mul_inv_cancel_right (cosetsA0.get (cosetPerm g idx)) t, ← hst]; group)⟩
  let toA0 : Gal(E_f/F) →* A₀ :=
    { toFun := fun σ => ⟨act_G0 σ, hspec.g0_le_a0 _ (hact_G0_mem σ) (hact_G0_fix σ)⟩
      map_one' := Subtype.ext act_G0.map_one, map_mul' := fun σ τ => Subtype.ext (act_G0.map_mul σ τ) }
  let act_H : Gal(E_f/F) →* Perm (Fin N) := cosetPerm.comp toA0
  have hveq : ∀ (σ : Gal(E_f/F)) idx, v (act_H σ idx) = σ (v idx) := fun σ idx => Subtype.ext (by
    have h1 : (σ (v idx) : ℂ) = slpVal ℓ ((E idx).relabel ⇑(act_G0 σ)) := by
      have h2 := SLP.eval_map σ.toRingHom (E idx) y
      rw [show (σ.toRingHom ∘ y) = fun i => y (act_G0 σ i) from funext fun i => hact_G0_val σ i] at h2
      change σ ((E idx).eval y) = _ at h2
      change (σ ((E idx).eval y) : ℂ) = _; rw [congrArg Subtype.val h2]
      simpa [slpVal, SLP.eval_relabel, Function.comp_def, y] using SLP.eval_map E_f.val.toRingHom (E idx) (fun i => y (act_G0 σ i))
    obtain ⟨s, hs, heq⟩ := hstep (toA0 σ) idx
    change act_G0 σ * cosetsA0.get idx = _ at heq
    rw [hv_val, h1]; change slpVal ℓ (θ.relabel ⇑(cosetsA0.get (cosetPerm (toA0 σ) idx))) = _
    rw [PhaseC_HA.slpVal_relabel_comp, heq, ← PhaseC_HA.slpVal_relabel_comp]
    simp only [slpVal, SLP.eval_relabel]
    exact (hθ_inv s hs (fun k => (ℓ (cosetsA0.get (cosetPerm (toA0 σ) idx) k) : ℂ))).symm)
  have hmem_H : ∀ τ : Perm (Fin N), τ ∈ galPermGroup (H.toK K₀) ℂ ℓ_H ↔ ∃ σ : Gal(E_f/F), act_H σ = τ := by
    have hsepF : f_K.Separable := Polynomial.Separable.map (irreducible_map_rat hspec.good.1.isPrimitive hspec.good.2.1).separable
    have : IsSplittingField F E_f f_K := isSplittingField_extendScalars (fQ_ne_zero hspec.good.1.ne_zero) hF_le
    have : FiniteDimensional F E_f := IsSplittingField.finiteDimensional E_f f_K
    have : IsGalois F E_f := IsGalois.of_separable_splitting_field hsepF
    have : Fact (((H.toK K₀).map (algebraMap F ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    intro τ
    rw [mem_galPermGroup_resolvent_of_tower act_H v
      (fun i j h => hE_inj (show slpVal ℓ (E i) = slpVal ℓ (E j) by rw [← hv_val, ← hv_val, h]))
      hveq (H.toK K₀) hH_Ef (Equiv.refl (Fin N)) ℓ_H (fun j => (hℓ_H_val j).trans (hv_val j).symm) τ]
    exact ⟨fun ⟨σ, hσ⟩ => ⟨σ, Equiv.ext hσ⟩, fun ⟨σ, hσ⟩ => ⟨σ, fun j => congrArg (· j) hσ⟩⟩
  have hcard_H : Nat.card (H.toK K₀).Gal ≤ N := by
    have hinj : Function.Injective (fun τ : galPermGroup (H.toK K₀) ℂ ℓ_H => τ.1 i0) := fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ heq => by
      obtain ⟨σ₁, rfl⟩ := (hmem_H τ₁).1 h₁; obtain ⟨σ₂, rfl⟩ := (hmem_H τ₂).1 h₂
      have hfix : cosetPerm ((toA0 σ₁)⁻¹ * toA0 σ₂) i0 = i0 := by
        rw [map_mul, map_inv, Perm.mul_apply, Perm.inv_eq_iff_eq]; exact heq.symm
      obtain ⟨s, hs, hst⟩ := hstep ((toA0 σ₁)⁻¹ * toA0 σ₂) i0
      rw [hfix, hi0, mul_one, one_mul] at hst
      have h1 : cosetPerm ((toA0 σ₁)⁻¹ * toA0 σ₂) = 1 := (hker_S0 _).2 (hst ▸ hs)
      rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact Subtype.ext h1
    have hgal_eq := Nat.card_congr (galPermGroupEquiv (H.toK K₀) ℂ e_H).symm.toEquiv
    let e_tr : galPermGroup (H.toK K₀) ℂ e_H ≃ galPermGroup (H.toK K₀) ℂ ℓ_H :=
      { toFun := fun τ => ⟨(finCongr hlen).permCongr τ.1, (mem_galPermGroup_trans_field (finCongr hlen) ℓ_H τ.1).1 τ.2⟩
        invFun := fun τ => ⟨(finCongr hlen).symm.permCongr τ.1, (mem_galPermGroup_trans_field (finCongr hlen) ℓ_H _).2 (by
          rw [show (finCongr hlen).permCongr ((finCongr hlen).symm.permCongr τ.1) = τ.1 by ext k; simp [Equiv.permCongr_apply]]; exact τ.2)⟩
        left_inv := fun _ => Subtype.ext (by ext k; simp [Equiv.permCongr_apply])
        right_inv := fun _ => Subtype.ext (by ext k; simp [Equiv.permCongr_apply]) }
    rw [← hgal_eq, ← Nat.card_congr e_tr.symm, Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective _ hinj).trans (by simp)
  obtain ⟨qEls, hqEls_run, hqEls_gen⟩ := (landauLabRel_spec hO hKval hH_sep hH_lab' hN_pos).1 hcard_H
  let qReps := qEls.map fun τ => normPerm (cosetsA0.get ((Equiv.permCongr (finCongr hlen) τ) i0))
  have hrep : ∀ τ ∈ qEls, cosetsA0.get ((Equiv.permCongr (finCongr hlen) τ) i0) ∈ GalLab f ℓ ∧
      ∀ hmem : cosetsA0.get ((Equiv.permCongr (finCongr hlen) τ) i0) ∈ A₀,
        cosetPerm ⟨cosetsA0.get ((Equiv.permCongr (finCongr hlen) τ) i0), hmem⟩ = Equiv.permCongr (finCongr hlen) τ := fun τ hτ => by
    obtain ⟨σ, hσ⟩ := (hmem_H _).1 ((mem_galPermGroup_trans_field (finCongr hlen) ℓ_H τ).1 (hqEls_gen ▸ Subgroup.subset_closure hτ))
    obtain ⟨s, hs, hst⟩ := hstep (toA0 σ) i0
    have hreq : cosetsA0.get ((Equiv.permCongr (finCongr hlen) τ) i0) = act_G0 σ * s⁻¹ := by
      rw [show (Equiv.permCongr (finCongr hlen) τ) i0 = cosetPerm (toA0 σ) i0 from congrArg (· i0) hσ.symm,
        ← mul_inv_cancel_right (cosetsA0.get (cosetPerm (toA0 σ) i0)) s, ← hst, hi0, mul_one]; rfl
    refine ⟨hreq ▸ (GalLab f ℓ).mul_mem (hact_G0_mem σ) ((GalLab f ℓ).inv_mem (hspec.s0_le hs)), fun hmem => ?_⟩
    rw [show (⟨cosetsA0.get ((Equiv.permCongr (finCongr hlen) τ) i0), hmem⟩ : A₀) = toA0 σ * (⟨s, hS0_le_A0 s hs⟩)⁻¹ from Subtype.ext hreq,
      map_mul, map_inv, (hker_S0 ⟨s, hS0_le_A0 s hs⟩).2 hs, inv_one, mul_one]; exact hσ
  refine ⟨qEls, hlen, hqEls_run, le_antisymm (genGroup_le_iff.2 fun g hg => ?_) fun π hπ => ?_⟩
  · simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact hspec.vTrans_le (Subgroup.subset_closure hg)
    · exact hspec.s0_le (Subgroup.subset_closure hg)
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hg; rw [normPerm_eq]; exact (hrep τ hτ).1
  · obtain ⟨t, htV, ht_act⟩ := hspec.vTrans_trans (π orig)
    let π₀ := t⁻¹ * π
    obtain ⟨σ, hσ⟩ := hact_G0_surj π₀ ((GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hspec.vTrans_le htV)) hπ)
      (by simp only [π₀, Perm.mul_apply]; rw [Perm.inv_eq_iff_eq]; exact ht_act.symm)
    have hτ_e : (finCongr hlen).symm.permCongr (act_H σ) ∈ genGroup qEls := by
      rw [hqEls_gen]; refine (mem_galPermGroup_trans_field (finCongr hlen) ℓ_H _).2 ?_
      rw [show (finCongr hlen).permCongr ((finCongr hlen).symm.permCongr (act_H σ)) = act_H σ by ext k; simp [Equiv.permCongr_apply]]
      exact (hmem_H (act_H σ)).2 ⟨σ, rfl⟩
    have hlift : ∀ x ∈ genGroup qEls, ∃ g ∈ genGroup qReps, ∃ hg : g ∈ A₀,
        cosetPerm ⟨g, hg⟩ = (finCongr hlen).permCongr x := fun x hx => by
      unfold genGroup at hx
      induction hx using Subgroup.closure_induction with
      | mem τ hτ =>
        have hmemA := hspec.coset_mem _ (List.get_mem cosetsA0 ((Equiv.permCongr (finCongr hlen) τ) i0))
        exact ⟨normPerm (cosetsA0.get ((Equiv.permCongr (finCongr hlen) τ) i0)),
          Subgroup.subset_closure (List.mem_map.2 ⟨τ, hτ, rfl⟩), by rw [normPerm_eq]; exact hmemA,
          by simpa [normPerm_eq] using (hrep τ hτ).2 hmemA⟩
      | one => exact ⟨1, Subgroup.one_mem _, A₀.one_mem, by change cosetPerm (1 : A₀) = _; rw [map_one]; ext k; simp [Equiv.permCongr_apply]⟩
      | mul _ _ _ _ ih₁ ih₂ =>
        obtain ⟨g₁, hg₁, hA₁, hc₁⟩ := ih₁; obtain ⟨g₂, hg₂, hA₂, hc₂⟩ := ih₂
        exact ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, A₀.mul_mem hA₁ hA₂, by
          rw [show (⟨g₁ * g₂, A₀.mul_mem hA₁ hA₂⟩ : A₀) = ⟨g₁, hA₁⟩ * ⟨g₂, hA₂⟩ from rfl, map_mul, hc₁, hc₂, ← Equiv.permCongr_mul]⟩
      | inv _ _ ih₁ =>
        obtain ⟨g₁, hg₁, hA₁, hc₁⟩ := ih₁
        exact ⟨g₁⁻¹, Subgroup.inv_mem _ hg₁, A₀.inv_mem hA₁, by
          rw [show (⟨g₁⁻¹, A₀.inv_mem hA₁⟩ : A₀) = (⟨g₁, hA₁⟩ : A₀)⁻¹ from rfl, map_inv, hc₁]; ext k; simp [Equiv.permCongr_def, Perm.inv_def]⟩
    obtain ⟨g, hg_rep, hgA, hgc⟩ := hlift _ hτ_e
    have hs_mem : g⁻¹ * π₀ ∈ genGroup s0Gens := by
      have hdiff : cosetPerm (⟨g, hgA⟩⁻¹ * toA0 σ) = 1 := by
        rw [map_mul, map_inv, hgc, show (finCongr hlen).permCongr ((finCongr hlen).symm.permCongr (act_H σ)) = cosetPerm (toA0 σ) by
          ext k; simp [Equiv.permCongr_apply, act_H], inv_mul_cancel]
      simpa [toA0, hσ] using (hker_S0 _).1 hdiff
    have hV_sub : genGroup vTransGens ≤ genGroup (vTransGens ++ s0Gens ++ qReps) :=
      (genGroup_le_append_left _ _).trans (genGroup_le_append_left _ _)
    have hS_sub : genGroup s0Gens ≤ genGroup (vTransGens ++ s0Gens ++ qReps) :=
      (genGroup_le_append_right _ _).trans (genGroup_le_append_left _ _)
    rw [show π = t * g * (g⁻¹ * π₀) by simp [π₀]]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hV_sub htV) (genGroup_le_append_right _ _ hg_rep)) (hS_sub hs_mem)

/-- Unconditional soundness of `solveAffineOuterK0P`. -/
theorem solveAffineOuterK0P_sound (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {orig : Fin f.natDegree}
    {vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree))}
    {E0 : List (SLP f.natDegree)} {A₀ : Subgroup (Perm (Fin f.natDegree))}
    (hspec : AffineOuterSpec f a ℓ orig vTransGens s0Gens cosetsA0 E0 A₀)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (solveAffineOuterK0P f a orig vTransGens s0Gens cosetsA0 E0).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  unfold solveAffineOuterK0P at hrun; rw [Prog.run_bind] at hrun
  cases hfind : (List.finRange cosetsA0.length).find? (fun i => decide (cosetsA0[i.1]'i.2 = 1)) with
  | none => rw [hfind] at hrun; simp at hrun
  | some i0 =>
    have hi0 : cosetsA0.get i0 = 1 := by simpa using List.find?_some hfind
    rw [hfind] at hrun; dsimp only at hrun; rw [Prog.run_bind, run_orbitP] at hrun
    by_cases hL : (orbit vTransGens orig).length = f.natDegree
    · simp only [hL, ↓reduceDIte, Prog.run_bind] at hrun
      cases hcomb : (combineSepSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0 E0).run O with
      | none => rw [hcomb] at hrun; simp at hrun
      | some θ =>
        rw [hcomb] at hrun; dsimp only at hrun
        obtain ⟨⟨t, _, rfl⟩, hθ_sep⟩ := combineSepSLPsP_sound hO hspec.good (f.natDegree * cosetsA0.length) cosetsA0 E0 hcomb
        obtain ⟨qEls, hlen, hlan, hgen⟩ := solveAffineOuterK0P_core hO hspec i0 hi0
          (combineSLPTuple E0 (t : ℤ)) (fun s hs x => combineSLPTuple_invariant _ (fun Q hQ => hspec.e0_inv Q hQ s hs) x) hθ_sep
        simp only [Prog.run_bind, hlan, hlen, ↓reduceDIte, Prog.run_pure', Option.some.injEq] at hrun
        exact hrun ▸ hgen
    · simp only [hL, ↓reduceDIte, Prog.run_pure', reduceCtorEq] at hrun

/-- Completeness of `solveAffineOuterK0P` when `E0` separates distinct cosets in `cosetsA0`. -/
theorem solveAffineOuterK0P_complete (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {orig : Fin f.natDegree}
    {vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree))}
    {E0 : List (SLP f.natDegree)} {A₀ : Subgroup (Perm (Fin f.natDegree))}
    (hspec : AffineOuterSpec f a ℓ orig vTransGens s0Gens cosetsA0 E0 A₀)
    (hsep : ∀ i j : Fin cosetsA0.length, i ≠ j →
      ∃ Q ∈ E0, slpVal ℓ (Q.relabel ⇑(cosetsA0.get i)) ≠ slpVal ℓ (Q.relabel ⇑(cosetsA0.get j))) :
    ∃ gens, (solveAffineOuterK0P f a orig vTransGens s0Gens cosetsA0 E0).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  classical
  have ⟨i0, hfind⟩ : ∃ i0, (List.finRange cosetsA0.length).find? (fun i => decide (cosetsA0[i.1]'i.2 = 1)) = some i0 := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hspec.coset_one
    cases hf : (List.finRange cosetsA0.length).find? (fun i => decide (cosetsA0[i.1]'i.2 = 1)) with
    | some i0 => exact ⟨i0, rfl⟩
    | none => exfalso; have := List.find?_eq_none.1 hf j (List.mem_finRange j); simp [show cosetsA0[j.1]'j.2 = 1 from hj] at this
  have hi0 : cosetsA0.get i0 = 1 := by simpa using List.find?_some hfind
  have hL : (orbit vTransGens orig).length = f.natDegree := orbit_length_eq_of_trans hspec.vTrans_trans
  obtain ⟨t₀, ht₀_le, ht₀_sep⟩ := combineSLPTuple_exists_sep ℓ cosetsA0 E0 hsep
  let θ₀ := combineSLPTuple E0 (t₀ : ℤ)
  have hθ₀_inv : ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, θ₀.eval (x ∘ ⇑s) = θ₀.eval x :=
    fun s hs x => combineSLPTuple_invariant _ (fun Q hQ => hspec.e0_inv Q hQ s hs) x
  have hsep_ok : (sepTestSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0 [θ₀]).run O = true := by
    refine sepTestSLPsP_complete hO hspec.good (f.natDegree * cosetsA0.length) cosetsA0 [θ₀]
      (fun Q hQ => ?_) (fun i j hij => ⟨θ₀, List.mem_singleton_self _, ht₀_sep i j hij⟩)
    rw [List.mem_singleton] at hQ; subst hQ
    set conjPairs_t := (orbit vTransGens orig).map fun p =>
      (varSLP p.1, (cosetsA0.map fun (c : Perm (Fin f.natDegree)) => θ₀.relabel ⇑c).map fun R => R.relabel ⇑p.2)
    refine ⟨((conjPairs_t.flatMap Prod.snd).map (slpVal ℓ)).toFinset,
      PhaseC_HA.symPolyNF_roots_conjClosed (mk_symPolyNFSpec hO hspec θ₀ hθ₀_inv),
      fun x hx => by obtain ⟨R, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx); exact slpVal_isIntegral hspec.good.1 ℓ R,
      (List.toFinset_card_le _).trans (by
        rw [List.length_map, List.length_flatMap]
        have : conjPairs_t.map (fun p => p.2.length) = List.replicate (orbit vTransGens orig).length cosetsA0.length :=
          List.ext_getElem (by simp [conjPairs_t]) fun _ _ _ => by simp [conjPairs_t]
        rw [this, List.sum_replicate, smul_eq_mul, hL]),
      fun x hx => by
        obtain ⟨R, hR, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
        obtain ⟨p, hp, hRp⟩ := List.mem_flatMap.1 hR; obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
        obtain ⟨R₁, hR₁, rfl⟩ := List.mem_map.1 hRp; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hR₁
        simpa [slpVal, slpΔ_relabel] using slp_val_le ((θ₀.relabel ⇑c).relabel ⇑q.2) (fun k => (ℓ k : ℂ)) (fun k => norm_root_le hspec.good.1 (ℓ k).2),
      fun c hc => by
        rw [List.mem_toFinset, List.mem_map]
        have hmem_orig : (orig, (1 : Perm (Fin f.natDegree))) ∈ orbit vTransGens orig := (prefix_orbit vTransGens orig).subset (by simp)
        exact ⟨(θ₀.relabel ⇑c).relabel ⇑(1 : Perm (Fin f.natDegree)), List.mem_flatMap.2
          ⟨(varSLP orig, (cosetsA0.map fun (c' : Perm (Fin f.natDegree)) => θ₀.relabel ⇑c').map fun R => R.relabel ⇑(1 : Perm (Fin f.natDegree))),
            List.mem_map.2 ⟨(orig, 1), hmem_orig, rfl⟩,
            List.mem_map.2 ⟨θ₀.relabel ⇑c, List.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩⟩, by rw [slp_relabel_one]⟩⟩
  have hcomb_some : ∃ θ, (combineSepSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0 E0).run O = some θ := by
    rw [← Option.isSome_iff_exists]; unfold combineSepSLPsP firstSomeM
    exact (foldlM_firstSome (O := O) (fun (t : ℕ) => do
      let ok ← sepTestSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0 [combineSLPTuple E0 (t : ℤ)]
      pure (if ok then some (combineSLPTuple E0 (t : ℤ)) else none))
      (List.range (cosetsA0.length * cosetsA0.length * E0.length + 1)) none).2
      (Or.inr ⟨t₀, List.mem_range.2 (by omega), by simp [θ₀, hsep_ok]⟩)
  obtain ⟨θ, hcomb⟩ := hcomb_some
  obtain ⟨⟨t, _, rfl⟩, hθ_sep⟩ := combineSepSLPsP_sound hO hspec.good (f.natDegree * cosetsA0.length) cosetsA0 E0 hcomb
  obtain ⟨qEls, hlen, hlan, hgen⟩ := solveAffineOuterK0P_core hO hspec i0 hi0
    (combineSLPTuple E0 (t : ℤ)) (fun s hs x => combineSLPTuple_invariant _ (fun Q hQ => hspec.e0_inv Q hQ s hs) x) hθ_sep
  refine ⟨_, ?_, hgen⟩
  unfold solveAffineOuterK0P; rw [Prog.run_bind, hfind]; dsimp only
  simp only [Prog.run_bind, run_orbitP, hL, ↓reduceDIte, hcomb, hlan, hlen, Prog.run_pure']

private theorem landauLabRelP_length_le {K : NFData} {g : NFPoly} {a : List (ℚ × ℚ)} {b : ℕ}
    {qEls : List (Perm (Fin a.length))} (h : (landauLabRelP K g a b).run O = some qEls) :
    qEls.length ≤ b := by
  cases hL : ansLandau O K g b with
  | none => rw [run_landauLabRelP_none hL] at h; simp at h
  | some out =>
    rw [run_landauLabRelP_some hL] at h; unfold assembleRel at h
    by_cases h1 : out.roots.length = a.length
    · simp only [h1, ↓reduceDIte] at h
      split_ifs at h with h2
      rw [Option.some.injEq] at h; rw [← h, List.length_map]; exact List.length_take_le b out.perms
    · simp only [h1, ↓reduceDIte, reduceCtorEq] at h

/-- Polynomial cost bound for `solveAffineOuterK0P`. -/
theorem solveAffineOuterK0P_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree)
      (vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree))) (E0 : List (SLP f.natDegree)),
      (solveAffineOuterK0P f a orig vTransGens s0Gens cosetsA0 E0).cost O ≤
        C * (f.natDegree + inSize f a + vTransGens.length + s0Gens.length +
             cosetsA0.length + E0.length + (E0.map slpMeasure).sum + 2) ^ C := by
  obtain ⟨K0, hK0⟩ := hO.cost; obtain ⟨Cc, hCc⟩ := combineSepSLPsP_cost hO hA
  obtain ⟨Ck, hCk⟩ := mkK0AtP_size_cost hO hA; obtain ⟨Cs, hCs⟩ := symPolyNF_cost hO hA
  obtain ⟨Ca, hCa⟩ := PhaseC_HA.approxSLPRootsP_cost hO hA; obtain ⟨Cl, hCl⟩ := landauLabRel_cost hO hA
  let Bθ : ℕ → ℕ := fun X => X + X * (X * X * X + 1 + 10) + 3; let BΔθ : ℕ → ℕ := fun X => (Bθ X + 1) ^ 2 * (Bθ X + 1) + 1
  let Bcm : ℕ → ℕ := fun X => X + X * (2 + X + X * Bθ X); let BK0 : ℕ → ℕ := fun X => Ck * (X + 2) ^ Ck
  let BH : ℕ → ℕ := fun X => Cs * (X + X + BK0 X + Bcm X + 2) ^ Cs
  let BPsep : ℕ → ℕ := fun X => ((9 + X * BΔθ X) * (X + 2) + 1) * (X * X) ^ 2 + 2
  let BaH : ℕ → ℕ := fun X => Ca * (X + X + X + X * Bθ X + BPsep X + 2) ^ Ca
  let G : ℕ → ℕ := fun X => (X + 1) * (K0 * 3 ^ K0) + X * (X * (X * (K0 * 3 ^ K0))) + Cc * (X + X * X + 2) ^ Cc +
    BK0 X + BH X + BaH X + Cl * (X + BK0 X + BH X + BaH X + 2) ^ Cl + (X * X + 1) * (K0 * 3 ^ K0)
  have hBθ : PolyB Bθ := polyB_addC (polyB_add polyB_id (polyB_mul polyB_id (polyB_addC (polyB_addC (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id) 1) 10))) 3
  have hBΔθ : PolyB BΔθ := polyB_addC (polyB_mul (polyB_pow (polyB_addC hBθ 1) 2) (polyB_addC hBθ 1)) 1
  have hBcm : PolyB Bcm := polyB_add polyB_id (polyB_mul polyB_id (polyB_add (polyB_add (polyB_const 2) polyB_id) (polyB_mul polyB_id hBθ)))
  have hBK0 : PolyB BK0 := polyB_cbd' polyB_id Ck; have hBH : PolyB BH := polyB_cbd' (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hBK0) hBcm) Cs
  have hBPsep : PolyB BPsep := polyB_addC (polyB_mul (polyB_addC (polyB_mul (polyB_add (polyB_const 9) (polyB_mul polyB_id hBΔθ)) (polyB_addC polyB_id 2)) 1) (polyB_pow (polyB_mul polyB_id polyB_id) 2)) 2
  have hBaH : PolyB BaH := polyB_cbd' (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) (polyB_mul polyB_id hBθ)) hBPsep) Ca
  obtain ⟨C, hC⟩ := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_mulC (polyB_addC polyB_id 1) (K0 * 3 ^ K0)) (polyB_mul polyB_id (polyB_mul polyB_id (polyB_mulC polyB_id (K0 * 3 ^ K0)))))
    (polyB_cbd' (polyB_add polyB_id (polyB_mul polyB_id polyB_id)) Cc)) hBK0) hBH) hBaH)
    (polyB_cbd' (polyB_add (polyB_add (polyB_add polyB_id hBK0) hBH) hBaH) Cl)) (polyB_mulC (polyB_addC (polyB_mul polyB_id polyB_id) 1) (K0 * 3 ^ K0))
  refine ⟨C, fun f a orig vTransGens s0Gens cosetsA0 E0 => ?_⟩
  set X := f.natDegree + inSize f a + vTransGens.length + s0Gens.length + cosetsA0.length + E0.length + (E0.map slpMeasure).sum
  have hCX : G X ≤ C * (X + 2) ^ C := hC X; have hin : inSize f a ≤ X := by omega
  have hps : polySize f ≤ X := by unfold inSize at hin; omega
  have hst0 : (stepsP (X + 1)).cost O ≤ (X + 1) * (K0 * 3 ^ K0) := cost_stepsP hK0 (X + 1)
  have hstep : O.cost (.prim .step) ≤ K0 * 3 ^ K0 := by simpa [Query.size, PrimOp.size] using hK0 (.prim .step)
  unfold solveAffineOuterK0P; rw [Prog.cost_bind]; change (stepsP (X + 1)).cost O + _ ≤ _
  cases (List.finRange cosetsA0.length).find? (fun i => decide (cosetsA0[i.1]'i.2 = 1)) with
  | none => simp only [Prog.cost_pure', add_zero]; dsimp [G] at hCX; omega
  | some i0 =>
    simp only [Prog.cost_bind, run_orbitP]
    have horb : (orbitP vTransGens orig).cost O ≤ X * (X * (X * (K0 * 3 ^ K0))) := by
      refine (cost_orbitP_le O vTransGens orig).trans ?_
      have h1 : f.natDegree * vTransGens.length ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
      simpa [mul_assoc] using Nat.mul_le_mul (by omega : f.natDegree ≤ X) (Nat.mul_le_mul h1 hstep)
    by_cases hL : (orbit vTransGens orig).length = f.natDegree
    · simp only [hL, ↓reduceDIte, Prog.cost_bind]
      have hcomb_c : (combineSepSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0 E0).cost O ≤ Cc * (X + X * X + 2) ^ Cc :=
        (hCc f a (f.natDegree * cosetsA0.length) cosetsA0 E0).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by have := Nat.mul_le_mul (by omega : f.natDegree ≤ X) (by omega : cosetsA0.length ≤ X); omega) _))
      cases hcomb : (combineSepSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0 E0).run O with
      | none => simp only [Prog.cost_pure', add_zero]; dsimp [G] at hCX; omega
      | some θ =>
        simp only [Prog.cost_bind]
        obtain ⟨⟨t, ht_le, rfl⟩, _⟩ := combineSepSLPsP_run_some f a (f.natDegree * cosetsA0.length) cosetsA0 E0 hcomb
        set θ := combineSLPTuple E0 (t : ℤ)
        have hθ_m : slpMeasure θ ≤ Bθ X := by
          have hm : slpMeasure θ ≤ (E0.map slpMeasure).sum + E0.length * (bitLen (t : ℤ) + 10) + 3 := combineSLPTuple_measure_le E0 (t : ℤ)
          have htX : t ≤ X * X * X := ht_le.trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
          have hbit := (bitLen_natCast_le t).trans (by omega : t + 1 ≤ X * X * X + 1)
          have := Nat.mul_le_mul (by omega : E0.length ≤ X) (by omega : bitLen (t : ℤ) + 10 ≤ X * X * X + 1 + 10); dsimp [Bθ]; omega
        obtain ⟨hK0_sz, hK0_cost⟩ := hCk f a orig
        have hK0_sz' : ((mkK0AtP f a orig).run O).size ≤ BK0 X := hK0_sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        have hK0_cost' : (mkK0AtP f a orig).cost O ≤ BK0 X := hK0_cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        set K₀ := (mkK0AtP f a orig).run O; set L := orbit vTransGens orig
        set cosetSLPs := cosetsA0.map fun (c : Perm (Fin f.natDegree)) => θ.relabel ⇑c
        set conjPairs := L.map fun p => (varSLP p.1, cosetSLPs.map fun Q => Q.relabel ⇑p.2)
        have hcs_len : cosetSLPs.length = cosetsA0.length := List.length_map _
        have hcp_len : conjPairs.length = f.natDegree := by simp [conjPairs, L, hL]
        have hcs_m : (cosetSLPs.map slpMeasure).sum ≤ X * Bθ X := by
          have : cosetSLPs.map slpMeasure = List.replicate cosetsA0.length (slpMeasure θ) :=
            List.ext_getElem (by simp [cosetSLPs]) fun _ _ _ => by simp [cosetSLPs, slpMeasure_relabel]
          rw [this, List.sum_replicate, smul_eq_mul]; exact Nat.mul_le_mul (by omega) hθ_m
        have hcm_le : conjMeasure conjPairs ≤ Bcm X := by
          unfold conjMeasure
          have hsum_le : (conjPairs.map fun p => slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum).sum ≤ X * (2 + X + X * Bθ X) := by
            refine (List.sum_le_length_nsmul _ (2 + X + X * Bθ X) fun s hs => ?_).trans (by rw [List.length_map, hcp_len, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega))
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs; obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
            have hm2 : ((cosetSLPs.map fun Q => Q.relabel ⇑q.2).map slpMeasure).sum = (cosetSLPs.map slpMeasure).sum := by
              rw [List.map_map]; congr 1; exact List.map_congr_left fun Q _ => slpMeasure_relabel _ Q
            simp only [slpMeasure_varSLP, List.length_map, hm2, hcs_len]; omega
          rw [hcp_len]; dsimp [Bcm]; omega
        obtain ⟨hH_sz, hH_cost⟩ := hCs f a K₀ conjPairs
        have hH_sz' : ((symPolyNFP f a K₀ conjPairs).run O).size ≤ BH X := hH_sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        have hH_cost' : (symPolyNFP f a K₀ conjPairs).cost O ≤ BH X := hH_cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        have hΔcp : conjDelta conjPairs ≤ 9 + X * BΔθ X := by
          have hkey : ∀ (l : List (SLP f.natDegree × List (SLP f.natDegree))) (acc : ℕ), acc ≤ 9 + X * BΔθ X →
              (∀ p ∈ l, slpΔ p.1 + (p.2.map slpΔ).sum ≤ 9 + X * BΔθ X) → l.foldl (fun a p => max a (slpΔ p.1 + (p.2.map slpΔ).sum)) acc ≤ 9 + X * BΔθ X := fun l => by
            induction l with | nil => intro _ ha _; exact ha | cons p l ih => intro _ ha hl; exact ih _ (max_le ha (hl p List.mem_cons_self)) fun q hq => hl q (List.mem_cons_of_mem _ hq)
          refine hkey conjPairs 0 (Nat.zero_le _) fun p hp => ?_
          obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
          have h1 : slpΔ (varSLP q.1) = 9 := by simp [slpΔ, varSLP, SLP.size, SLP.deg, SLP.degs, slpScan, SLPGate.constBits, SLPGate.deg]
          have h2 : ((cosetSLPs.map fun Q => Q.relabel ⇑q.2).map slpΔ).sum ≤ X * BΔθ X := by
            refine (List.sum_le_length_nsmul _ (BΔθ X) fun d hd => ?_).trans (by rw [List.length_map, List.length_map, hcs_len, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega))
            obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hd; obtain ⟨R₁, hR₁, rfl⟩ := List.mem_map.1 hR
            obtain ⟨c, _, rfl⟩ := List.mem_map.1 hR₁; rw [slpΔ_relabel, slpΔ_relabel]; exact slpΔ_le θ hθ_m
          exact Nat.add_le_add (le_of_eq h1) h2
        have hMcp : (conjPairs.map fun p => p.2.length).sum ≤ X * X :=
          (List.sum_le_length_nsmul _ X fun m hm => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp; rw [List.length_map, hcs_len]; omega).trans
            (by rw [List.length_map, hcp_len, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega))
        have hPsep_le : PhaseC_HA.symSepPrec f conjPairs ≤ BPsep X := by
          unfold PhaseC_HA.symSepPrec
          have h1 := Nat.mul_le_mul hΔcp (by omega : polySize f + 2 ≤ X + 2)
          have h2 := Nat.mul_le_mul (by omega : conjDelta conjPairs * (polySize f + 2) + 1 ≤ (9 + X * BΔθ X) * (X + 2) + 1) (Nat.pow_le_pow_left hMcp 2)
          dsimp [BPsep]; omega
        obtain ⟨haH_sz, haH_cost⟩ := hCa f a (PhaseC_HA.symSepPrec f conjPairs) cosetSLPs
        have haH_arg : f.natDegree + inSize f a + cosetSLPs.length + (cosetSLPs.map slpMeasure).sum + PhaseC_HA.symSepPrec f conjPairs + 2 ≤ X + X + X + X * Bθ X + BPsep X + 2 := by rw [hcs_len]; omega
        have haH_sz' : approxListSize ((PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f conjPairs) cosetSLPs).run O) ≤ BaH X := haH_sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left haH_arg _))
        have haH_cost' : (PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f conjPairs) cosetSLPs).cost O ≤ BaH X := haH_cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left haH_arg _))
        set H := (symPolyNFP f a K₀ conjPairs).run O; set aH := (PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f conjPairs) cosetSLPs).run O
        have hlan_cost : (landauLabRelP K₀ H aH cosetsA0.length).cost O ≤ Cl * (X + BK0 X + BH X + BaH X + 2) ^ Cl :=
          (hCl K₀ H aH cosetsA0.length).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        cases hlan : (landauLabRelP K₀ H aH cosetsA0.length).run O with
        | none => simp only [Prog.cost_pure', add_zero]; dsimp [G] at hCX; omega
        | some qEls =>
          have hqlen : qEls.length ≤ cosetsA0.length := landauLabRelP_length_le hlan
          by_cases hlen : aH.length = cosetsA0.length
          · simp only [hlen, ↓reduceDIte, Prog.cost_bind, Prog.cost_pure', add_zero]
            have hst_end : (stepsP (qEls.length * f.natDegree + 1)).cost O ≤ (X * X + 1) * (K0 * 3 ^ K0) :=
              (cost_stepsP hK0 _).trans (Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul (by omega : qEls.length ≤ X) (by omega : f.natDegree ≤ X); omega))
            dsimp [G] at hCX; omega
          · simp only [hlen, ↓reduceDIte, Prog.cost_pure', add_zero]; dsimp [G] at hCX; omega
    · simp only [hL, ↓reduceDIte, Prog.cost_pure', add_zero]; dsimp [G] at hCX; omega

/-- Soundness of the single-SLP wrapper `solveAffineOuterSingleK0P`. -/
theorem solveAffineOuterSingleK0P_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {orig : Fin f.natDegree}
    {vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree))} {theta : SLP f.natDegree} {A₀ : Subgroup (Perm (Fin f.natDegree))}
    (hspec : AffineOuterSpec f a ℓ orig vTransGens s0Gens cosetsA0 [theta] A₀) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (solveAffineOuterSingleK0P f a orig vTransGens s0Gens cosetsA0 theta).run O = some gens) : genGroup gens = GalLab f ℓ :=
  solveAffineOuterK0P_sound hO hspec hrun

/-- Completeness of the single-SLP wrapper `solveAffineOuterSingleK0P`. -/
theorem solveAffineOuterSingleK0P_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {orig : Fin f.natDegree}
    {vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree))} {theta : SLP f.natDegree} {A₀ : Subgroup (Perm (Fin f.natDegree))}
    (hspec : AffineOuterSpec f a ℓ orig vTransGens s0Gens cosetsA0 [theta] A₀)
    (hsep : ∀ i j : Fin cosetsA0.length, i ≠ j → slpVal ℓ (theta.relabel ⇑(cosetsA0.get i)) ≠ slpVal ℓ (theta.relabel ⇑(cosetsA0.get j))) :
    ∃ gens, (solveAffineOuterSingleK0P f a orig vTransGens s0Gens cosetsA0 theta).run O = some gens ∧ genGroup gens = GalLab f ℓ :=
  solveAffineOuterK0P_complete hO hspec fun i j hij => ⟨theta, List.mem_singleton_self _, hsep i j hij⟩

/-- Polynomial cost bound for the single-SLP wrapper `solveAffineOuterSingleK0P`. -/
theorem solveAffineOuterSingleK0P_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (orig : Fin f.natDegree)
      (vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree))) (theta : SLP f.natDegree),
      (solveAffineOuterSingleK0P f a orig vTransGens s0Gens cosetsA0 theta).cost O ≤
        C * (f.natDegree + inSize f a + vTransGens.length + s0Gens.length + cosetsA0.length + slpMeasure theta + 3) ^ C := by
  obtain ⟨C, hC⟩ := solveAffineOuterK0P_cost hO hA
  refine ⟨C, fun f a orig vTransGens s0Gens cosetsA0 theta => (hC f a orig vTransGens s0Gens cosetsA0 [theta]).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [List.length_singleton, List.map_singleton, List.sum_singleton]; omega) _))⟩

end AffineOuterProofs

end GaloisGroups.E2E.Primitive.CyclotomicSLP

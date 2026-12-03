import Mathlib
import GaloisGroups.E2E.Interface.Contracts2
import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Main.GiantRel
import GaloisGroups.E2E.TowersField.SqTestNF

/-!
# Relative number-field algorithms and tower helpers (`GaloisGroups.E2E.Primitive`)

This module supplies:
1. Computable `NFData` / `NFPoly` helpers (`qpolyAdd`, `qpolyScale`, `qpolyNeg`, `qpolyMul`,
   `qlistToNF`, `constNF`, `linNF`, `xSubNF`, `isIrredNFP`, `nfSquareTestP`, `giantRelTestP`) and
   tower lemmas for `K.field` and `galPermGroup`.
2. `approxNFGenP K P`: computable refinement of the approximation `K.approx` of `K.gen` to
   precision `2^{-P}` (`approxNFGen_spec`, `approxNFGen_size_cost`).
3. `landauLabRelP`: computable Landau's algorithm on labelled roots of `g ∈ K[X]` (`NFPoly`) over a
   number field `K : NFData`, satisfying `Contracts2.IsLandauLabRelAlg` (`landauLabRel_spec`,
   `landauLabRel_cost`, `landauLabRelP_isLandauLabRelAlg`).
-/

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core Equiv

/-! ### Computable `NFData` / `NFPoly` helpers and programs -/

/-- Addition of rational coefficient lists. -/
def qpolyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: qpolyAdd p q

/-- Scalar multiplication of a rational coefficient list. -/
def qpolyScale (c : ℚ) (p : List ℚ) : List ℚ := p.map fun a => c * a

/-- Negation of a rational coefficient list. -/
def qpolyNeg (p : List ℚ) : List ℚ := p.map fun a => -a

/-- Multiplication of rational coefficient lists. -/
def qpolyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => qpolyAdd (qpolyScale a q) (0 :: qpolyMul p q)

/-- Constant polynomial over `K` from a coefficient vector `c`. -/
def constNF (c : List ℚ) : NFPoly := [c]

/-- Linear polynomial `c₀ + c₁ X` over `K`. -/
def linNF (c₀ c₁ : List ℚ) : NFPoly := [c₀, c₁]

/-- `X - α` as a polynomial over `K`. -/
def xSubNF (α : List ℚ) : NFPoly := [qpolyNeg α, [1]]

/-- Embed a rational coefficient list as a polynomial over `K`. -/
def qlistToNF (l : List ℚ) : NFPoly := l.map fun q => [q]

/-- Irreducibility test for monic `g ∈ K[X]` via `factorNF`.

Uncharged local steps: comparing the length of the factor list with `1` (constant). -/
def isIrredNFP (K : NFData) (g : NFPoly) : GProg Bool := do
  let fs ← askFactorNF K g
  pure (decide (fs.length = 1))

/-- Square test in `K` via `factorNF` of `X² - x`.

Uncharged local steps: see `TowersField.squareTestNF`. -/
def nfSquareTestP (K : NFData) (x : List ℚ) : GProg Bool :=
  TowersField.squareTestNF K x

/-- Relative giant test wrapper (`Main.giantRelP`).

Uncharged local steps: see `chainTest`. -/
def giantRelTestP (stage : RootStageProg) (K : NFData) (g : NFPoly) : GProg Bool :=
  giantRelP stage K g

/-! ### Refining the primitive element `K.gen` -/

/-- Precision needed to disambiguate `K.gen` from all other roots of `K.μ` and reach `2^{-P}`. -/
def nfGenPrec (K : NFData) (P : ℕ) : ℕ :=
  max P (matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2) + 2)

/-- Refine `K.approx` to precision `2^{-P}`.

Uncharged local steps:
* `nfGenPrec K P`: arithmetic on `K.μ.natDegree`, `polySize K.μ`, `approxSize K.approx`, and `P`,
  charged by `stepsP (polySize K.μ + approxSize K.approx + P)`;
* `nearestP` search is charged by its primitive queries. -/
def approxNFGenP (K : NFData) (P : ℕ) : GProg (ℚ × ℚ) := do
  stepsP (polySize K.μ + approxSize K.approx + P)
  let b ← approxP K.μ (nfGenPrec K P)
  nearestP K.approx b

/-! ### Relative Landau's algorithm on labelled roots -/

/-- Exponent for the separation margin of the labelled roots `a` of `g ∈ K[X]`. -/
def relMatchExp (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) : ℕ :=
  let S := K.size + g.size
  let M_c := 2 * S + S ^ 2
  let M_card := 2 * (K.μ.natDegree * g.length) ^ 4 + 1
  let T := approxListSize a + S + M_c + M_c * S + 1
  let B_exp := 2 * M_c * S + 4 * T + 5
  (B_exp + 1) * M_card ^ 2 + 2 * M_c * S + 2 * approxListSize a + T + 4

/-- Precision for evaluating `out.embK` and `out.roots` at a root of `out.μM`. -/
def lanPrecRel (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (out : LandauOut) : ℕ :=
  let S_K := (polySize K.μ + 1) * K.μ.natDegree ^ 2
  let P_K := S_K + 4
  let M_K := relMatchExp K g a
  let P_res := max P_K (M_K + 2)
  landauOutSize out * landauOutSize out + 3 * landauOutSize out + 1 + P_res + 3

/-- One step of selecting a root approximation `z` of `out.μM` such that `out.embK(z)` matches
`θ_app`.

Uncharged local steps: `hornerR` of length `|embK|`, charged by `stepsP` in `selectRootP`. -/
def selectRootStepP (P : ℕ) (embK : List ℚ) (θ_app : ℚ × ℚ) (thresh : ℚ)
    (acc : Option (ℚ × ℚ)) (z : ℚ × ℚ) : GProg (Option (ℚ × ℚ)) :=
  match acc with
  | some w => pure (some w)
  | none => do
    let d ← distSqP (hornerR P embK z) θ_app
    let ok ← qleP d thresh
    pure (if ok then some z else none)

/-- Select a root approximation of `out.μM` compatible with `θ_app`.

Uncharged local steps: `hornerR` evaluations on `embK`, charged by `stepsP (rs.length * embK.length)`. -/
def selectRootP (P : ℕ) (embK : List ℚ) (θ_app : ℚ × ℚ) (thresh : ℚ) (rs : List (ℚ × ℚ)) :
    GProg (ℚ × ℚ) := do
  stepsP (rs.length * embK.length)
  let r ← rs.foldlM (selectRootStepP P embK θ_app thresh) none
  pure (r.getD (0, 0))

/-- Pure index of the nearest point in `l` to `z` (`0` if `l` is empty). -/
def nearestIdx (z : ℚ × ℚ) (l : List (ℚ × ℚ)) : ℕ :=
  match l with
  | [] => 0
  | w :: _ =>
    ((List.range l.length).foldl (fun st k =>
      let d := distSq z (l.getD k (0, 0))
      if st.2 ≤ d then st else (k, d)) (0, distSq z w)).1

/-- Index of the nearest point in `l` to `z` (`0` if `l` is empty).

Uncharged local steps: `List.range l.length` (`O(|l|)` list cells); each step is charged by the
queries of `distSqP` and `qleP`. -/
def nearestIdxP (z : ℚ × ℚ) (l : List (ℚ × ℚ)) : GProg ℕ :=
  match l with
  | [] => pure 0
  | w :: _ => do
    let d ← distSqP z w
    let r ← (List.range l.length).foldlM (fun st k => do
      let d' ← distSqP z (l.getD k (0, 0))
      let c ← qleP st.2 d'
      pure (if c then st else (k, d'))) (0, d)
    pure r.1

/-- Conjugate the permutations `perms` of `Fin out.roots.length` into permutations of
`Fin n` along the inverse matching `invLabs` (where `invLabs[i]` is the index in `out.roots`
corresponding to label `i : Fin n`). -/
def assembleRel (n : ℕ) (out : LandauOut) (perms : List (Equiv.Perm (Fin out.roots.length)))
    (invLabs : List ℕ) : Option (List (Equiv.Perm (Fin n))) :=
  if h : out.roots.length = n then
    if hb : Function.Bijective fun i : Fin n => (⟨invLabs.getD i 0 % n, by
        have := i.isLt; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) this)⟩ : Fin n) then
      some (perms.map fun π =>
        (bijEquiv _ hb).symm.permCongr ((finCongr h).permCongr π))
    else none
  else none

/-- **Landau's algorithm on labelled roots over a number field `K`.**

Uncharged local steps:
* `S_K`, `P_K`, `M_K`, `P_res`, `P` (integer arithmetic on input/answer sizes): charged by
  `stepsP (K.size + g.size + approxListSize a + landauOutSize out)`;
* `approxNFGenP`, `powQP`, `selectRootP`: charged by their respective queries;
* `wList := out.roots.map fun c => hornerR P c z`: `|out.roots|` Horner evaluations of length at
  most `landauOutSize out`, charged by `stepsP (out.roots.length * landauOutSize out)`;
* `invLabs` nearest-index searches: charged by `nearestIdxP` queries;
* `out.perms.take b` and `assembleRel` (`O(n^2 + min(|perms|, b) * n)` table operations): charged by
  `stepsP ((out.perms.take b).length * a.length + a.length ^ 2)`. -/
def landauLabRelP (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (b : ℕ) :
    GProg (Option (List (Equiv.Perm (Fin a.length)))) := do
  let r ← landauQ K g b
  match r with
  | none => pure none
  | some out => do
    let S_K := (polySize K.μ + 1) * K.μ.natDegree ^ 2
    let P_K := S_K + 4
    let P := lanPrecRel K g a out
    stepsP (K.size + g.size + approxListSize a + landauOutSize out)
    let θ_app ← approxNFGenP K P_K
    let thresh ← powQP (1 / 4) (S_K + 3)
    let rs ← approxP out.μM P
    let z ← selectRootP P out.embK θ_app thresh rs
    let wList := out.roots.map fun c => hornerR P c z
    stepsP (out.roots.length * landauOutSize out)
    let invLabs ← a.mapM fun z_a => nearestIdxP z_a wList
    stepsP ((out.perms.take b).length * a.length + a.length ^ 2)
    pure (assembleRel a.length out (out.perms.take b) invLabs)

/-! ### Algebraic helper lemmas for `NFData` / `NFPoly` and wrappers -/

section NFHelpers

theorem listToPoly_qpolyAdd (p q : List ℚ) :
    listToPoly (qpolyAdd p q) = listToPoly p + listToPoly q := by
  induction p generalizing q with
  | nil => simp [qpolyAdd, listToPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [qpolyAdd, listToPoly]
    | cons b q =>
      simp only [qpolyAdd, listToPoly, ih, map_add]
      ring

theorem listToPoly_qpolyScale (c : ℚ) (p : List ℚ) :
    listToPoly (qpolyScale c p) = C c * listToPoly p := by
  induction p with
  | nil => simp [qpolyScale, listToPoly]
  | cons a p ih =>
    change listToPoly (c * a :: qpolyScale c p) = C c * (C a + X * listToPoly p)
    rw [listToPoly, ih, map_mul]
    ring

theorem listToPoly_qpolyNeg (p : List ℚ) :
    listToPoly (qpolyNeg p) = -listToPoly p :=
  TowersField.listToPoly_neg p

theorem listToPoly_qpolyMul (p q : List ℚ) :
    listToPoly (qpolyMul p q) = listToPoly p * listToPoly q := by
  induction p with
  | nil => simp [qpolyMul, listToPoly]
  | cons a p ih =>
    simp only [qpolyMul, listToPoly_qpolyAdd, listToPoly_qpolyScale, listToPoly, ih, map_zero,
      zero_add]
    ring

theorem eltVal_qpolyAdd (K : NFData) (p q : List ℚ) :
    eltVal K (qpolyAdd p q) = eltVal K p + eltVal K q := by
  simp only [eltVal, listToPoly_qpolyAdd, map_add]

theorem eltVal_qpolyScale (K : NFData) (c : ℚ) (p : List ℚ) :
    eltVal K (qpolyScale c p) = (c : ℂ) * eltVal K p := by
  simp only [eltVal, listToPoly_qpolyScale, map_mul, aeval_C]
  rfl

theorem eltVal_qpolyNeg (K : NFData) (p : List ℚ) :
    eltVal K (qpolyNeg p) = -eltVal K p := by
  simp only [eltVal, listToPoly_qpolyNeg, map_neg]

theorem eltVal_qpolyMul (K : NFData) (p q : List ℚ) :
    eltVal K (qpolyMul p q) = eltVal K p * eltVal K q := by
  simp only [eltVal, listToPoly_qpolyMul, map_mul]

theorem toK_constNF (K : NFData) (c : List ℚ) :
    (constNF c).toK K = C ⟨eltVal K c, eltVal_mem K c⟩ := by
  simp [constNF, NFPoly.toK]

theorem toK_linNF (K : NFData) (c₀ c₁ : List ℚ) :
    (linNF c₀ c₁).toK K = C ⟨eltVal K c₀, eltVal_mem K c₀⟩ +
      C ⟨eltVal K c₁, eltVal_mem K c₁⟩ * X := by
  simp only [linNF, NFPoly.toK, mul_zero, add_zero]
  ring

theorem toK_xSubNF (K : NFData) (α : List ℚ) :
    (xSubNF α).toK K = X - C ⟨eltVal K α, eltVal_mem K α⟩ := by
  have h1 : (⟨eltVal K [1], eltVal_mem K [1]⟩ : K.field) = 1 := by
    apply Subtype.ext; simp [eltVal, listToPoly]
  have hn : (⟨eltVal K (qpolyNeg α), eltVal_mem K (qpolyNeg α)⟩ : K.field) =
      -⟨eltVal K α, eltVal_mem K α⟩ := Subtype.ext (eltVal_qpolyNeg K α)
  simp only [xSubNF, NFPoly.toK, mul_zero, add_zero, h1, hn, map_one, map_neg]
  ring

theorem toC_qlistToNF (K : NFData) (l : List ℚ) :
    (qlistToNF l).toC K = (listToPoly l).map (algebraMap ℚ ℂ) := by
  induction l with
  | nil => simp [qlistToNF, NFPoly.toC, listToPoly]
  | cons q l ih =>
    simp only [qlistToNF, List.map_cons, NFPoly.toC, listToPoly, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, eltVal_single]
    rw [show List.map (fun q => [q]) l = qlistToNF l from rfl, ih]
    simp only [eq_ratCast]

theorem toK_qlistToNF (K : NFData) (l : List ℚ) :
    (qlistToNF l).toK K = (listToPoly l).map (algebraMap ℚ K.field) := by
  apply Polynomial.map_injective (algebraMap K.field ℂ) (algebraMap K.field ℂ).injective
  rw [NFPoly.map_toK, toC_qlistToNF, Polynomial.map_map]
  rfl

theorem toK_separable_iff (K : NFData) (g : NFPoly) :
    (g.toK K).Separable ↔ (NFPoly.toC K g).Separable := by
  rw [← NFPoly.map_toK, Polynomial.separable_map]

theorem isIrredNFP_spec {O : GOracle} (hO : Level0Spec O) {K : NFData} {g : NFPoly}
    (hK : K.Valid) (hmon : (g.toK K).Monic) :
    (isIrredNFP K g).run O = true ↔ Irreducible (g.toK K) := by
  rw [isIrredNFP, Prog.run_bind, run_askFactorNF, Prog.run_pure', decide_eq_true_eq]
  exact length_ansFactorNF_eq_one_iff hO hK hmon

theorem isIrredNFP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ C : ℕ, ∀ K g, (isIrredNFP K g).cost O ≤ C * (K.size + g.size + 2) ^ C := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  refine ⟨K₀, fun K g => ?_⟩
  simp only [isIrredNFP, Prog.cost_bind, cost_askFactorNF, Prog.cost_pure', add_zero]
  exact hK₀ (.factorNF K g)

theorem nfSquareTestP_correct {O : GOracle} (hO : Level0Spec O) {K : NFData} (hK : K.Valid)
    (x : List ℚ) :
    (nfSquareTestP K x).run O = true ↔ ∃ y : K.field, y ^ 2 = ⟨eltVal K x, eltVal_mem K x⟩ :=
  TowersField.squareTestNF_correct hO hK x

theorem nfSquareTestP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ C : ℕ, ∀ K x, (nfSquareTestP K x).cost O ≤ C * (K.size + listSize x + 2) ^ C := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  refine ⟨K₀ * 4 ^ K₀ + K₀, fun K x => ?_⟩
  simp only [nfSquareTestP, TowersField.squareTestNF, Prog.cost_bind, Prog.cost_ask,
    Prog.cost_pure', add_zero]
  have hneg : listSize (TowersField.negList x) = listSize x := by
    simp only [listSize, TowersField.negList, List.map_map]
    congr 1; congr 1
    exact List.map_congr_left fun q _ => ratSize_neg q
  have h1 : ratSize (1 : ℚ) = 4 := by simp [ratSize, bitLen]
  have hnil : listSize ([] : List ℚ) = 1 := by simp [listSize]
  have h1l : listSize ([1] : List ℚ) = 5 := by simp [listSize, h1]
  have hsz : (TowersField.sqPoly x).size ≤ listSize x + 7 := by
    simp only [TowersField.sqPoly, NFPoly.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hneg, hnil, h1l]
    omega
  have hq : (Query.factorNF K (TowersField.sqPoly x)).size ≤ K.size + listSize x + 7 := by
    simp only [Query.size]; omega
  have hx1 : 1 ≤ listSize x := by simp only [listSize]; omega
  set T := K.size + listSize x + 2
  have hT : 1 ≤ T := by omega
  calc O.cost (.factorNF K (TowersField.sqPoly x))
      ≤ K₀ * ((Query.factorNF K (TowersField.sqPoly x)).size + 2) ^ K₀ := hK₀ _
    _ ≤ K₀ * (K.size + listSize x + 9) ^ K₀ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ K₀ * (4 * T) ^ K₀ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = K₀ * 4 ^ K₀ * T ^ K₀ := by rw [mul_pow]; ring
    _ ≤ (K₀ * 4 ^ K₀ + K₀) * T ^ (K₀ * 4 ^ K₀ + K₀) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hT (Nat.le_add_left _ _))

theorem giantRelTestP_isGiantTestRelAlg {stage : RootStageProg} (hS : IsRootStageAlg stage) :
    IsGiantTestRelAlg (giantRelTestP stage) :=
  giantRel_isAlg hS

theorem giantRelTestP_cost {stage : RootStageProg} (hS : IsRootStageAlg stage) {O : GOracle}
    (hO : Level0Spec O) :
    ∃ C : ℕ, ∀ K g, (giantRelTestP stage K g).cost O ≤ C * (K.size + g.size + 2) ^ C :=
  chainTest_cost hS hO 6

end NFHelpers

/-! ### Correctness and cost of `approxNFGenP` -/

section ApproxNFGen

variable {O : GOracle}

theorem run_approxNFGenP (hO : Level0Spec O) (K : NFData) (P : ℕ) :
    (approxNFGenP K P).run O =
      nearest K.approx (ansRoots O K.μ (nfGenPrec K P)) := by
  simp only [approxNFGenP, Prog.run_bind, run_nearestP hO]
  rfl

theorem approxNFGen_spec (hO : Level0Spec O) {K : NFData} (hK : K.Valid) (P : ℕ) :
    ‖toC ((approxNFGenP K P).run O) - K.gen‖ < (2 : ℝ) ^ (-(P : ℤ)) := by
  have hm := hK.1
  have hirr := hK.2.1
  have hsep : (fQ K.μ).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  rw [run_approxNFGenP hO]
  set P' := nfGenPrec K P
  set b := ansRoots O K.μ P' with hb
  obtain ⟨ℓ', hℓ'⟩ := hO.pan K.μ P' hm hsep
  have hbne : b ≠ [] := by
    intro h
    have hcard : Fintype.card (Fin b.length) = Fintype.card ((fQ K.μ).rootSet ℂ) :=
      Fintype.card_congr ℓ'
    rw [h, Fintype.card_fin, List.length_nil] at hcard
    have hdeg : 0 < (fQ K.μ).natDegree :=
      (irreducible_map_rat hm.isPrimitive hirr).natDegree_pos
    have hne : ((fQ K.μ).rootSet ℂ).Nonempty := by
      have hd : (fQ K.μ).degree ≠ 0 := by
        rw [degree_eq_natDegree (irreducible_map_rat hm.isPrimitive hirr).ne_zero]
        exact_mod_cast hdeg.ne'
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (fQ K.μ) hd
      exact ⟨α, (mem_rootSet_of_ne (irreducible_map_rat hm.isPrimitive hirr).ne_zero).2 hα⟩
    obtain ⟨α, hα⟩ := hne
    exact (Fintype.card_eq_zero_iff.1 hcard.symm).false ⟨α, hα⟩
  obtain ⟨w, ws, hbws⟩ := List.exists_cons_of_ne_nil hbne
  have hrmem : nearest K.approx b ∈ b := by rw [hbws]; exact nearest_mem K.approx w ws
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hrmem
  set θgen : (fQ K.μ).rootSet ℂ := ⟨K.gen, K.gen_isRoot hK⟩
  set k₀ := ℓ'.symm θgen
  have hmin := nearest_le K.approx b (b.get k₀) (List.get_mem b k₀)
  rw [distSq_le_iff] at hmin
  set ε : ℝ := (2 : ℝ) ^ (-(P' : ℤ))
  have hεk : ‖toC (b.get k) - ℓ' k‖ < ε := hℓ' k
  have hεk₀ : ‖toC (b.get k₀) - θgen‖ < ε := by
    have := hℓ' k₀
    rwa [Equiv.apply_symm_apply] at this
  have hP' : P ≤ P' := le_max_left _ _
  have hεP : ε ≤ (2 : ℝ) ^ (-(P : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  by_cases hki : ℓ' k = θgen
  · rw [← hk]
    rw [hki] at hεk
    exact lt_of_lt_of_le hεk hεP
  · exfalso
    have hne : ((ℓ' k : (fQ K.μ).rootSet ℂ) : ℂ) ≠ K.gen :=
      fun h => hki (Subtype.ext h)
    have hnotnear : (ℓ' k : ℂ) ∉ K.nearRoots := by
      intro hmem
      exact hne (hK.2.2.unique hmem (K.gen_mem_nearRoots hK))
    have hge : (2 : ℝ) ^ (-(K.radius : ℤ)) ≤ ‖toC K.approx - (ℓ' k : ℂ)‖ := by
      have h1 : ¬ ‖(ℓ' k : ℂ) - toC K.approx‖ < (2 : ℝ) ^ (-(K.radius : ℤ)) := by
        intro hlt
        exact hnotnear ⟨(ℓ' k).2, hlt⟩
      rw [norm_sub_rev]
      exact not_lt.1 h1
    have hltgen : ‖toC K.approx - K.gen‖ < (2 : ℝ) ^ (-(K.radius : ℤ)) := by
      rw [norm_sub_rev]
      exact (K.gen_mem_nearRoots hK).2
    have hlt : ‖toC K.approx - K.gen‖ < ‖toC K.approx - (ℓ' k : ℂ)‖ := lt_of_lt_of_le hltgen hge
    have hmarg := dist_margin hm hsep K.approx (K.gen_isRoot hK) (ℓ' k).2 hlt
      (T := polySize K.μ + 1 + approxSize K.approx + 2) (by omega)
    have hE : (2 : ℝ) * ε <
        ((2 : ℝ) ^ matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2))⁻¹ := by
      have hP2 : matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2) + 2 ≤ P' :=
        le_max_right _ _
      have : ε ≤ (2 : ℝ) ^ (-((matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2)
          + 2 : ℕ) : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_neg, zpow_natCast, pow_add] at this
      have h4 : ((2 : ℝ) ^ matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2) *
          2 ^ 2)⁻¹ =
          ((2 : ℝ) ^ matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2))⁻¹ / 4 := by
        rw [mul_inv]; norm_num; ring
      rw [h4] at this
      have hpos : (0 : ℝ) <
          ((2 : ℝ) ^ matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2))⁻¹ := by
        positivity
      linarith
    have t1 : ‖toC K.approx - (ℓ' k : ℂ)‖ - ε ≤ ‖toC K.approx - toC (b.get k)‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC K.approx) (toC (b.get k)) (ℓ' k : ℂ)
      linarith
    have t2 : ‖toC K.approx - toC (b.get k₀)‖ ≤ ‖toC K.approx - K.gen‖ + ε := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC K.approx) K.gen (toC (b.get k₀))
      rw [norm_sub_rev K.gen] at this
      linarith
    rw [← hk] at hmin
    linarith

theorem approxNFGen_mem (hO : Level0Spec O) (K : NFData) (P : ℕ) :
    (approxNFGenP K P).run O ∈ ansRoots O K.μ (nfGenPrec K P) ∨
      (approxNFGenP K P).run O = (0, 0) := by
  rw [run_approxNFGenP hO]
  cases hb : ansRoots O K.μ (nfGenPrec K P) with
  | nil => right; rfl
  | cons w ws => left; exact nearest_mem K.approx w ws

theorem approxNFGen_size_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ K P,
      approxSize ((approxNFGenP K P).run O) ≤ C * (K.size + P + 2) ^ C ∧
      (approxNFGenP K P).cost O ≤ C * (K.size + P + 2) ^ C := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let E : ℕ → ℕ := fun X => X + matchExp X (X + 3) + 2
  let Bs : ℕ → ℕ := fun X => KA * (X + E X + 2) ^ KA
  let S : ℕ → ℕ := fun X => 1 + (X + E X) + 16 * (X + Bs X)
  let G : ℕ → ℕ := fun X => (X + 1 + 6 * Bs X) * (K₀ * (S X + 2) ^ K₀) + (Bs X + 6)
  have hM : PolyB fun X => matchExp X (X + 3) := by
    unfold matchExp
    have h1 : PolyB fun X => 4 * (X + 3) + 5 :=
      polyB_add (polyB_mul (polyB_const 4) (polyB_add polyB_id (polyB_const 3))) (polyB_const 5)
    have h2 : PolyB fun X => (2 * X ^ 4 + 1) ^ 2 :=
      polyB_pow (polyB_add (polyB_mul (polyB_const 2) (polyB_pow polyB_id 4)) (polyB_const 1)) 2
    have h3 : PolyB fun X => 3 * (X + 3) + 3 :=
      polyB_add (polyB_mul (polyB_const 3) (polyB_add polyB_id (polyB_const 3))) (polyB_const 3)
    exact polyB_mono (polyB_add (polyB_mul h1 h2) h3) fun X => by omega
  have hE : PolyB E := polyB_add (polyB_add polyB_id hM) (polyB_const 2)
  have hBs : PolyB Bs := polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE) (polyB_const 2)) KA)
  have hS : PolyB S := polyB_add (polyB_add (polyB_const 1) (polyB_add polyB_id hE))
    (polyB_mul (polyB_const 16) (polyB_add polyB_id hBs))
  have hG : PolyB G := polyB_add
    (polyB_mul (polyB_add (polyB_add polyB_id (polyB_const 1)) (polyB_mul (polyB_const 6) hBs))
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hS (polyB_const 2)) K₀)))
    (polyB_add hBs (polyB_const 6))
  obtain ⟨C, hC⟩ := hG
  refine ⟨C, fun K P => ?_⟩
  set X := K.size + P
  have hCX := hC X
  have hμ : polySize K.μ ≤ X := by simp only [X, NFData.size]; omega
  have hdeg : K.μ.natDegree ≤ X := (natDegree_le_polySize K.μ).trans hμ
  have ha : approxSize K.approx ≤ X := by simp only [X, NFData.size]; omega
  have hμa : polySize K.μ + approxSize K.approx ≤ X := by simp only [X, NFData.size]; omega
  have hPX : P ≤ X := by omega
  set P' := nfGenPrec K P
  have hP' : P' ≤ E X := by
    have hm := matchExp_mono hdeg (by omega : polySize K.μ + 1 + approxSize K.approx + 2 ≤ X + 3)
    simp only [P', nfGenPrec, E]; omega
  set b := ansRoots O K.μ P'
  have hbsize : approxListSize b ≤ Bs X := by
    have := hKA (.approxRoots K.μ P')
    change approxListSize b ≤ KA * (polySize K.μ + P' + 2) ^ KA at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hblen : b.length ≤ Bs X := (length_le_approxListSize b).trans hbsize
  have hsz : approxSize ((approxNFGenP K P).run O) ≤ Bs X + 6 := by
    rcases approxNFGen_mem hO K P with hw | hw
    · exact (approxSize_le_of_mem hw).trans (hbsize.trans (by omega))
    · rw [hw, approxSize_zero]; omega
  have hq : (approxNFGenP K P).queries O ≤ X + 1 + 6 * Bs X := by
    have h1 := queries_nearestP (O := O) K.approx b
    have h2 : 6 * b.length ≤ 6 * Bs X := Nat.mul_le_mul_left 6 hblen
    have hq1 : (approxNFGenP K P).queries O =
        (stepsP (polySize K.μ + approxSize K.approx + P)).queries O +
        ((approxP K.μ P').queries O + (nearestP K.approx b).queries O) := by
      unfold approxNFGenP approxP
      erw [Prog.queries_bind, Prog.queries_bind, Prog.queries_ask]
      rfl
    have hKsz : K.size = polySize K.μ + approxSize K.approx + K.radius := rfl
    have hq_app : (approxP K.μ P').queries O = 1 := rfl
    rw [hq1, queries_stepsP (O := O), hq_app]
    omega
  have hall : (approxNFGenP K P).AllQ O fun q => q.size ≤ S X := by
    simp only [approxNFGenP, allQ_bind]
    refine ⟨allQ_mono O (fun q hq => by simp only [S]; omega) _ (allQ_stepsP O _), ?_, ?_⟩
    · change Query.size (.approxRoots K.μ P') ≤ S X ∧ True
      refine ⟨?_, trivial⟩
      simp only [Query.size, S]; omega
    · refine allQ_mono O (fun q hq => by simp only [S]; omega) _
        (allQ_nearestP hO K.approx b (W := Bs X) fun w hw =>
          (approxSize_le_of_mem hw).trans hbsize)
  have hcost : (approxNFGenP K P).cost O ≤ (X + 1 + 6 * Bs X) * (K₀ * (S X + 2) ^ K₀) :=
    (cost_le_of_allQ_size O hK₀ _ hall).trans (Nat.mul_le_mul_right _ hq)
  refine ⟨hsz.trans (le_trans (by simp only [G]; omega) hCX),
    hcost.trans (le_trans (by simp only [G]; omega) hCX)⟩

end ApproxNFGen

/-! ### Separation margin for `NFPoly` over `K : NFData` -/

section RelMargin

open Complex ComplexConjugate

private noncomputable def denomNF (g : NFPoly) : ℕ :=
  (g.map fun c => (c.map Rat.den).prod).prod

private theorem denomNF_pos (g : NFPoly) : 0 < denomNF g := by
  unfold denomNF
  apply List.prod_pos
  intro d hd
  rw [List.mem_map] at hd
  obtain ⟨c, -, rfl⟩ := hd
  apply List.prod_pos
  intro r hr
  rw [List.mem_map] at hr
  obtain ⟨q, -, rfl⟩ := hr
  exact q.den_pos

private theorem rat_den_le_two_pow (q : ℚ) : q.den ≤ 2 ^ ratSize q := by
  have h : (q.den : ℝ) ≤ 2 ^ ratSize q := den_le_two_pow_ratSize q
  exact_mod_cast h

private theorem prod_den_le_two_pow (c : List ℚ) :
    (c.map Rat.den).prod ≤ 2 ^ listSize c := by
  have key : (c.map Rat.den).prod ≤ 2 ^ (c.map ratSize).sum := by
    induction c with
    | nil => simp
    | cons q c ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      exact Nat.mul_le_mul (rat_den_le_two_pow q) ih
  exact key.trans (Nat.pow_le_pow_right (by norm_num) (by unfold listSize; omega))

private theorem denomNF_le_two_pow (g : NFPoly) : denomNF g ≤ 2 ^ g.size := by
  unfold denomNF NFPoly.size
  have key : (g.map fun c => (c.map Rat.den).prod).prod ≤ 2 ^ (g.map listSize).sum := by
    induction g with
    | nil => simp
    | cons c g ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      exact Nat.mul_le_mul (prod_den_le_two_pow c) ih
  exact key.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem dvd_denomNF {g : NFPoly} {c : List ℚ} (hc : c ∈ g) {q : ℚ} (hq : q ∈ c) :
    q.den ∣ denomNF g := by
  have h1 : q.den ∣ (c.map Rat.den).prod :=
    List.dvd_prod (List.mem_map.2 ⟨q, hq, rfl⟩)
  exact h1.trans (List.dvd_prod (List.mem_map.2 ⟨c, hc, rfl⟩))

private theorem isIntegral_listToPoly_scaled {D : ℕ} {c : List ℚ}
    (hdvd : ∀ q ∈ c, q.den ∣ D) {θ : ℂ} (hθ : IsIntegral ℤ θ) :
    IsIntegral ℤ ((D : ℂ) * aeval θ (listToPoly c)) := by
  induction c with
  | nil => simp [listToPoly, isIntegral_zero]
  | cons q c ih =>
    have hqmem : q ∈ q :: c := List.mem_cons_self
    obtain ⟨m, hm⟩ := hdvd q hqmem
    have hqint : ((D : ℂ) * (q : ℂ)) = ((m * q.num : ℤ) : ℂ) := by
      have hq1 : (q : ℚ) * q.den = q.num := Rat.mul_den_eq_num q
      have hq2 : (D : ℚ) * q = (m * q.num : ℤ) := by
        have hm' : (D : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
        rw [hm', mul_assoc, mul_comm (m : ℚ) q, ← mul_assoc, mul_comm (q.den : ℚ) q, hq1]
        push_cast; ring
      exact_mod_cast congrArg (fun x : ℚ => (x : ℂ)) hq2
    simp only [listToPoly, map_add, map_mul, aeval_C, aeval_X, eq_ratCast]
    rw [mul_add, hqint, mul_left_comm (D : ℂ) θ]
    refine IsIntegral.add (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := m * q.num)) ?_
    exact hθ.mul (ih fun r hr => hdvd r (List.mem_cons_of_mem q hr))

private theorem norm_scaled_coeff_le {K : NFData} (hK : K.Valid) {g : NFPoly} (k : ℕ)
    {θ : ℂ} (hθ : θ ∈ (fQ K.μ).rootSet ℂ) :
    ‖(denomNF g : ℂ) * aeval θ (listToPoly (g.getD k []))‖ ≤
      2 ^ (2 * (K.size + g.size) + (K.size + g.size) ^ 2) := by
  set c := g.getD k []
  have hc_size : listSize c ≤ g.size := by
    by_cases hk : k < g.length
    · dsimp only [c]
      rw [List.getD_eq_getElem _ _ hk]
      have hle := List.le_sum_of_mem (x := listSize g[k]) (xs := g.map listSize)
        (List.mem_map.2 ⟨g[k], List.getElem_mem hk, rfl⟩)
      unfold NFPoly.size; omega
    · dsimp only [c]
      rw [List.getD_eq_default _ _ (by omega)]
      simp [listSize, NFPoly.size]
  have hθnorm : ‖θ‖ ≤ 2 ^ polySize K.μ := norm_root_le hK.1 hθ
  have hR : (1 : ℝ) ≤ 2 ^ polySize K.μ := one_le_pow₀ (by norm_num)
  have haev := norm_aeval_listToPoly_le c θ hR hθnorm
  have hA : absSum c ≤ 2 ^ listSize c := absSum_le_two_pow c
  have hlen : c.length ≤ listSize c := length_le_listSize c
  have hDg : (denomNF g : ℝ) ≤ 2 ^ g.size := by exact_mod_cast denomNF_le_two_pow g
  have hS_μ : polySize K.μ ≤ K.size := by unfold NFData.size; omega
  set S := K.size + g.size
  calc ‖(denomNF g : ℂ) * aeval θ (listToPoly c)‖
      = (denomNF g : ℝ) * ‖aeval θ (listToPoly c)‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ 2 ^ g.size * (absSum c * (2 ^ polySize K.μ) ^ c.length) := by gcongr
    _ ≤ 2 ^ S * (2 ^ S * (2 ^ S) ^ S) := by
        have e1 : (2 : ℝ) ^ g.size ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) (by omega)
        have e2 : absSum c ≤ 2 ^ S :=
          hA.trans (pow_le_pow_right₀ (by norm_num) (hc_size.trans (by omega)))
        have e3 : (2 : ℝ) ^ polySize K.μ ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) (by omega)
        have e4 : (2 ^ polySize K.μ : ℝ) ^ c.length ≤ (2 ^ S) ^ S :=
          calc (2 ^ polySize K.μ : ℝ) ^ c.length
              ≤ (2 ^ S) ^ c.length := pow_le_pow_left₀ (by positivity) e3 _
            _ ≤ (2 ^ S) ^ S := pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
                (hlen.trans (hc_size.trans (by omega)))
        have : 0 ≤ absSum c := absSum_nonneg c
        gcongr
    _ = 2 ^ (2 * S + S ^ 2) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

private noncomputable def evalNFPolyAt (g : NFPoly) (θ : ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range g.length, C (aeval θ (listToPoly (g.getD k []))) * X ^ k

private theorem poly_finset_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem coeff_evalNFPolyAt (g : NFPoly) (θ : ℂ) (k : ℕ) :
    (evalNFPolyAt g θ).coeff k =
      if k < g.length then aeval θ (listToPoly (g.getD k [])) else 0 := by
  unfold evalNFPolyAt
  rw [poly_finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k < g.length
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hk'; exact absurd (Finset.mem_range.2 hk) hk'
  · simp only [hk, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hbr
    rw [Finset.mem_range] at hbr
    simp [show k ≠ b by omega]

private theorem evalNFPolyAt_gen (K : NFData) (g : NFPoly) :
    evalNFPolyAt g K.gen = NFPoly.toC K g := by
  ext k
  rw [coeff_evalNFPolyAt, coeff_NFPoly_toC]
  by_cases hk : k < g.length
  · simp [hk]; rfl
  · simp only [hk, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by omega), eltVal_nil]

private theorem isIntegral_of_monic_integralClosure {m : ℕ} (hm : 1 ≤ m)
    {a : ℕ → ℂ} (ha : ∀ k, IsIntegral ℤ (a k)) {am z : ℂ} (ham : IsIntegral ℤ am)
    (heq : am * z ^ m + ∑ k ∈ Finset.range m, a k * z ^ k = 0) :
    IsIntegral ℤ (am * z) := by
  let R := integralClosure ℤ ℂ
  have hmem : ∀ k, a k * am ^ (m - 1 - k) ∈ R := fun k =>
    (mem_integralClosure_iff ℤ ℂ).2 ((ha k).mul (ham.pow _))
  let c : ℕ → R := fun k => ⟨a k * am ^ (m - 1 - k), hmem k⟩
  let P : R[X] := X ^ m + ∑ k ∈ Finset.range m, C (c k) * X ^ k
  have hPmon : P.Monic := by
    refine (monic_X_pow m).add_of_left ?_
    refine (degree_sum_le _ _).trans_lt ?_
    rw [degree_X_pow]
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 hk)
  have hPzero : aeval (am * z) P = 0 := by
    have hmul := congrArg (· * am ^ (m - 1)) heq
    rw [zero_mul, add_mul, Finset.sum_mul] at hmul
    have h1 : (am * z ^ m) * am ^ (m - 1) = (am * z) ^ m := by
      calc (am * z ^ m) * am ^ (m - 1)
          = (am * am ^ (m - 1)) * z ^ m := by ring
        _ = am ^ m * z ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
        _ = (am * z) ^ m := by ring
    have h2 : ∑ k ∈ Finset.range m, (a k * z ^ k) * am ^ (m - 1) =
        ∑ k ∈ Finset.range m, (a k * am ^ (m - 1 - k)) * (am * z) ^ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [mul_pow]
      have hpow : am ^ (m - 1) = am ^ (m - 1 - k) * am ^ k := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      ring
    simp only [P, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    change (am * z) ^ m + ∑ k ∈ Finset.range m, (c k : ℂ) * (am * z) ^ k = 0
    rw [← h1, ← h2]
    exact hmul
  have hintR : IsIntegral R (am * z) := ⟨P, hPmon, hPzero⟩
  exact isIntegral_trans (R := ℤ) (A := R) (am * z) hintR

private theorem conj_of_mem_rootField {L : IntermediateField ℚ ℂ} [Normal ℚ L]
    {x : ℂ} (hxL : x ∈ L) (_hxint : IsIntegral ℚ x) {y : ℂ} (hy : aeval y (minpoly ℚ x) = 0) :
    ∃ σ : L ≃ₐ[ℚ] L, (σ ⟨x, hxL⟩ : ℂ) = y := by
  have hn : Normal ℚ L := inferInstance
  let xL : L := ⟨x, hxL⟩
  have hmx : minpoly ℚ xL = minpoly ℚ x := IntermediateField.minpoly_eq xL
  have hyL : y ∈ L := by
    have hy' : y ∈ (minpoly ℚ xL).rootSet ℂ := by
      rw [mem_rootSet]
      exact ⟨minpoly.ne_zero (hn.isIntegral xL), by rw [hmx]; exact hy⟩
    rw [← (hn.splits xL).image_rootSet_of_map_ne_zero (IntermediateField.val L)
      (map_ne_zero (minpoly.ne_zero (hn.isIntegral xL)))] at hy'
    obtain ⟨w, -, hw⟩ := hy'
    rw [← hw]
    exact w.2
  let yL : L := ⟨y, hyL⟩
  have hyL' : aeval yL (minpoly ℚ xL) = 0 := by
    apply Subtype.val_injective
    rw [← IntermediateField.aeval_coe, hmx]
    exact hy
  obtain ⟨σ, hσ⟩ := (isConjRoot_of_aeval_eq_zero (hn.isIntegral xL) hyL').symm.exists_algEquiv
  exact ⟨σ, congrArg Subtype.val hσ⟩

private theorem evalListToPoly_aut {g : NFPoly} {L : IntermediateField ℚ ℂ}
    {θ : ℂ} (hθL : θ ∈ L) (σ : L ≃ₐ[ℚ] L) (k : ℕ) :
    (σ (aeval (⟨θ, hθL⟩ : L) (listToPoly (g.getD k []))) : ℂ) =
      aeval (σ ⟨θ, hθL⟩ : ℂ) (listToPoly (g.getD k [])) := by
  change L.val (σ.toAlgHom (aeval (⟨θ, hθL⟩ : L) (listToPoly (g.getD k [])))) = _
  rw [← Polynomial.aeval_algHom_apply σ.toAlgHom, ← Polynomial.aeval_algHom_apply L.val]
  rfl

private theorem rel_roots_conjClosed {K : NFData} {g : NFPoly} (hirrQ_K : Irreducible (fQ K.μ))
    (_hgθ_ne : ∀ θ ∈ (fQ K.μ).rootSet ℂ, evalNFPolyAt g θ ≠ 0)
    (R_all : Finset ℂ) (hR_intQ : ∀ z ∈ R_all, IsIntegral ℚ z)
    (hR_iff : ∀ z, z ∈ R_all ↔ ∃ θ ∈ (fQ K.μ).rootSet ℂ, (evalNFPolyAt g θ).eval z = 0) :
    ConjClosed R_all := by
  classical
  intro z hz z' hz'
  obtain ⟨θ, hθ, heval0⟩ := (hR_iff z).1 hz
  set L_z := rootField (fQ K.μ * minpoly ℚ z) ℂ
  have hμmp0 : fQ K.μ * minpoly ℚ z ≠ 0 :=
    mul_ne_zero hirrQ_K.ne_zero (minpoly.ne_zero (hR_intQ z hz))
  have hθLz : θ ∈ L_z := mem_rootField _ ℂ ((mem_rootSet_of_ne hμmp0).2 (by
    rw [aeval_mul, (mem_rootSet_of_ne hirrQ_K.ne_zero).1 hθ, zero_mul]))
  have hzLz : z ∈ L_z := mem_rootField _ ℂ ((mem_rootSet_of_ne hμmp0).2 (by
    rw [aeval_mul, minpoly.aeval ℚ z, mul_zero]))
  obtain ⟨σ, hσ⟩ := conj_of_mem_rootField hzLz (hR_intQ z hz) hz'
  set θ' : ℂ := (σ ⟨θ, hθLz⟩ : ℂ)
  have hθ' : θ' ∈ (fQ K.μ).rootSet ℂ := by
    rw [mem_rootSet_of_ne hirrQ_K.ne_zero]
    exact algEquiv_root σ ⟨θ, hθLz⟩ ((mem_rootSet_of_ne hirrQ_K.ne_zero).1 hθ)
  have heval0L : ∑ k ∈ Finset.range g.length,
      aeval (⟨θ, hθLz⟩ : L_z) (listToPoly (g.getD k [])) * (⟨z, hzLz⟩ : L_z) ^ k = 0 := by
    apply Subtype.val_injective
    change ((∑ k ∈ Finset.range g.length,
        aeval (⟨θ, hθLz⟩ : L_z) (listToPoly (g.getD k [])) * (⟨z, hzLz⟩ : L_z) ^ k : L_z) : ℂ) = 0
    push_cast
    simp only [← IntermediateField.aeval_coe]
    have h := heval0
    unfold evalNFPolyAt at h
    rw [Polynomial.eval_finsetSum] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at h
    exact h
  have heval' := congrArg σ heval0L
  rw [map_sum, map_zero] at heval'
  have heval'' : (evalNFPolyAt g θ').eval z' = 0 := by
    have hval := congrArg Subtype.val heval'
    push_cast at hval
    unfold evalNFPolyAt
    rw [Polynomial.eval_finsetSum, ← hval]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, IntermediateField.coe_mul,
      IntermediateField.coe_pow, hσ, evalListToPoly_aut (g := g) hθLz σ k]
  exact (hR_iff z').2 ⟨θ', hθ', heval''⟩

private theorem rel_gap_conjClosed (D_lead : ℕ) (ai : ℚ × ℚ) (R_all : Finset ℂ)
    (hR_intQ : ∀ z ∈ R_all, IsIntegral ℚ z) (hR_cc : ConjClosed R_all) :
    ConjClosed (insert 0
      (((R_all ×ˢ R_all) ×ˢ (R_all ×ˢ R_all) ×ˢ ({true, false} : Finset Bool)).image
        fun p => (D_lead : ℂ) ^ 2 * gapExpr ai p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)) := by
  classical
  set E_rel : Finset ℂ := insert 0
    (((R_all ×ˢ R_all) ×ˢ (R_all ×ˢ R_all) ×ˢ ({true, false} : Finset Bool)).image
      fun p => (D_lead : ℂ) ^ 2 * gapExpr ai p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
  set P_tot : ℚ[X] := (X ^ 2 + 1) * ∏ z ∈ R_all, minpoly ℚ z
  have hP0 : P_tot ≠ 0 := mul_ne_zero (monic_X_pow_add_C (1 : ℚ) two_ne_zero).ne_zero
    (Finset.prod_ne_zero_iff.2 fun z hz => minpoly.ne_zero (hR_intQ z hz))
  set L_tot := rootField P_tot ℂ
  have hRL : ∀ z ∈ R_all, z ∈ L_tot := fun z hz => mem_rootField _ ℂ ((mem_rootSet_of_ne hP0).2 (by
    rw [aeval_mul, map_prod, Finset.prod_eq_zero hz (minpoly.aeval ℚ z), mul_zero]))
  have hIL : I ∈ L_tot := mem_rootField _ ℂ ((mem_rootSet_of_ne hP0).2 (by
    dsimp only [P_tot]; rw [aeval_mul]; simp))
  obtain ⟨m₁, m₂, hcB⟩ := cB_eq ai
  have hcBL : ∀ c, cB ai c ∈ L_tot := fun c => by
    rw [hcB]
    refine sub_mem (IntermediateField.intCast_mem _ _) (mul_mem ?_ hIL)
    split_ifs <;> [exact IntermediateField.intCast_mem _ _; exact neg_mem (IntermediateField.intCast_mem _ _)]
  have hEL : ∀ e ∈ E_rel, e ∈ L_tot := fun e he => by
    rcases Finset.mem_insert.1 he with rfl | he
    · exact zero_mem _
    · obtain ⟨⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩, c⟩, hp, rfl⟩ := Finset.mem_image.1 he
      simp only [Finset.mem_product] at hp
      refine mul_mem (pow_mem (IntermediateField.natCast_mem _ _) 2) ?_
      unfold gapExpr
      exact sub_mem (sub_mem (mul_mem (IntermediateField.natCast_mem _ _) (sub_mem (mul_mem (hRL u₃ hp.2.1.1)
        (hRL u₄ hp.2.1.2)) (mul_mem (hRL u₁ hp.1.1) (hRL u₂ hp.1.2))))
        (mul_mem (hcBL c) (sub_mem (hRL u₃ hp.2.1.1) (hRL u₁ hp.1.1))))
        (mul_mem (hcBL (!c)) (sub_mem (hRL u₄ hp.2.1.2) (hRL u₂ hp.1.2)))
  rw [conjClosed_iff_galStable L_tot hEL]
  intro σ w hw
  rcases Finset.mem_insert.1 hw with h0 | hw
  · have : w = 0 := Subtype.ext h0
    rw [this, map_zero]
    exact Finset.mem_insert_self _ _
  obtain ⟨⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩, c⟩, hp, hwe⟩ := Finset.mem_image.1 hw
  simp only [Finset.mem_product] at hp
  let τ : ∀ u ∈ R_all, { v : ℂ // v ∈ R_all } := fun u hu =>
    ⟨(σ ⟨u, hRL u hu⟩ : ℂ), hR_cc u hu _ (algEquiv_root σ ⟨u, hRL u hu⟩ (minpoly.aeval ℚ u))⟩
  let iL : L_tot := ⟨I, hIL⟩
  have hσI : σ iL = iL ∨ σ iL = -iL := by
    have h1 : (σ iL) ^ 2 = iL ^ 2 := by
      have hi2 : iL ^ 2 = -1 := Subtype.ext (by simp [iL])
      rw [← map_pow, hi2, map_neg, map_one]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h1
  let CB : Bool → L_tot := fun c => ⟨cB ai c, hcBL c⟩
  have hCB : ∀ c, CB c = (m₁ : L_tot) - (if c then (m₂ : L_tot) else -(m₂ : L_tot)) * iL :=
    fun c => by
      apply Subtype.ext
      rw [show ((CB c : L_tot) : ℂ) = cB ai c from rfl, hcB c]
      split_ifs <;> simp [iL]
  obtain ⟨c', hc'⟩ : ∃ c' : Bool, σ (CB c) = CB c' ∧ σ (CB (!c)) = CB (!c') := by
    rcases hσI with h | h
    · refine ⟨c, ?_, ?_⟩
      · cases c <;> simp [hCB, h]
      · cases c <;> simp [hCB, h]
    · refine ⟨!c, ?_, ?_⟩
      · cases c <;> simp [hCB, h, sub_eq_add_neg]
      · cases c <;> simp [hCB, h, sub_eq_add_neg]
  have hwL : w = (D_lead : L_tot) ^ 2 * ((scaleD ai : L_tot) * (⟨u₃, hRL u₃ hp.2.1.1⟩ *
      ⟨u₄, hRL u₄ hp.2.1.2⟩ - ⟨u₁, hRL u₁ hp.1.1⟩ * ⟨u₂, hRL u₂ hp.1.2⟩) -
      CB c * (⟨u₃, hRL u₃ hp.2.1.1⟩ - ⟨u₁, hRL u₁ hp.1.1⟩) -
      CB (!c) * (⟨u₄, hRL u₄ hp.2.1.2⟩ - ⟨u₂, hRL u₂ hp.1.2⟩)) := by
    apply Subtype.ext; rw [← hwe]
    dsimp only [gapExpr, CB]
    push_cast
    ring
  have key : ((σ w : L_tot) : ℂ) = (D_lead : ℂ) ^ 2 *
      gapExpr ai (τ u₁ hp.1.1).1 (τ u₂ hp.1.2).1 (τ u₃ hp.2.1.1).1 (τ u₄ hp.2.1.2).1 c' := by
    rw [hwL]
    simp only [map_sub, map_mul, map_pow, map_natCast, hc'.1, hc'.2]
    dsimp only [gapExpr, τ, CB]
    push_cast
    rfl
  rw [key]
  exact Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨(((τ u₁ hp.1.1).1, (τ u₂ hp.1.2).1), (((τ u₃ hp.2.1.1).1, (τ u₄ hp.2.1.2).1), c')),
      Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨(τ u₁ hp.1.1).2, (τ u₂ hp.1.2).2⟩,
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨(τ u₃ hp.2.1.1).2, (τ u₄ hp.2.1.2).2⟩,
          by cases c' <;> simp⟩⟩, rfl⟩)

private theorem rel_lead_denom_prop {K : NFData} (hK : K.Valid) {g : NFPoly}
    (hsep : (g.toK K).Separable) :
    ∃ (D_lead : ℕ) (L₀ : ℤ[X]),
      let m := (g.toK K).natDegree
      let Dg := denomNF g
      let a_m : ℂ := (Dg : ℂ) * eltVal K (g.getD m [])
      let L₀Q := minpoly ℚ a_m
      0 < D_lead ∧
      D_lead = (L₀.coeff 0).natAbs ∧
      L₀Q = L₀.map (algebraMap ℤ ℚ) ∧
      L₀Q.natDegree ≤ K.μ.natDegree ∧
      (D_lead : ℝ) = ‖(L₀Q.map (algebraMap ℚ ℂ)).roots.prod‖ ∧
      (D_lead : ℝ) ≤ (2 ^ (2 * (K.size + g.size) + (K.size + g.size) ^ 2)) ^ K.μ.natDegree ∧
      (∀ r ∈ (L₀Q.map (algebraMap ℚ ℂ)).roots,
        ‖r‖ ≤ 2 ^ (2 * (K.size + g.size) + (K.size + g.size) ^ 2)) ∧
      (L₀Q.map (algebraMap ℚ ℂ)).Splits ∧
      (L₀Q.map (algebraMap ℚ ℂ)).Monic := by
  classical
  have hgne : g.toK K ≠ 0 := hsep.ne_zero
  set m := (g.toK K).natDegree
  have hcoeff_eq : ∀ k, ((g.toK K).coeff k : ℂ) = eltVal K (g.getD k []) := fun k => by
    have := coeff_NFPoly_toC K g k
    rw [← NFPoly.map_toK, coeff_map] at this
    exact this
  set Dg := denomNF g
  have hDg_pos : 0 < Dg := denomNF_pos g
  have hdvd : ∀ k, ∀ q ∈ g.getD k [], q.den ∣ Dg := fun k q hq => by
    by_cases hk : k < g.length
    · rw [List.getD_eq_getElem _ _ hk] at hq
      exact dvd_denomNF (List.getElem_mem hk) hq
    · rw [List.getD_eq_default _ _ (by omega)] at hq
      simp at hq
  set S := K.size + g.size
  set M_c := 2 * S + S ^ 2
  set a_m : ℂ := (Dg : ℂ) * eltVal K (g.getD m [])
  have ham_mem : a_m ∈ K.field := mul_mem (IntermediateField.natCast_mem _ _) (eltVal_mem K _)
  have ham_ne : a_m ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.2 hDg_pos.ne') ?_
    rw [← hcoeff_eq m]
    exact (map_ne_zero_iff _ (algebraMap K.field ℂ).injective).2 (leadingCoeff_ne_zero.2 hgne)
  have hKgen_int : IsIntegral ℤ K.gen := isIntegral_root hK.1 ⟨K.gen, K.gen_isRoot hK⟩
  have ham_int : IsIntegral ℤ a_m := isIntegral_listToPoly_scaled (hdvd m) hKgen_int
  set L₀ := minpoly ℤ a_m
  set L₀Q := minpoly ℚ a_m
  have hL₀Q_eq : L₀Q = L₀.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ham_int
  have hL₀_monQ : L₀Q.Monic := minpoly.monic ham_int.tower_top
  have hL₀c0 : L₀.coeff 0 ≠ 0 := by
    intro h
    have h0 := minpoly.coeff_zero_ne_zero (ham_int.tower_top (A := ℚ)) ham_ne
    rw [← show L₀Q = minpoly ℚ a_m from rfl, hL₀Q_eq, coeff_map, h, map_zero] at h0
    exact h0 rfl
  set D_lead : ℕ := (L₀.coeff 0).natAbs
  have hDl_pos : 0 < D_lead := Int.natAbs_pos.2 hL₀c0
  have hirrQ_K : Irreducible (fQ K.μ) := irreducible_map_rat hK.1.isPrimitive hK.2.1
  have hmK : minpoly ℚ K.gen = fQ K.μ :=
    (minpoly.eq_of_irreducible_of_monic hirrQ_K ((mem_rootSet_of_ne hirrQ_K.ne_zero).1 (K.gen_isRoot hK))
      (hK.1.map _)).symm
  have hKfin : Module.finrank ℚ K.field = K.μ.natDegree := by
    have hintK : IsIntegral ℚ K.gen := hKgen_int.tower_top
    have h1 : K.field = ℚ⟮K.gen⟯ := rfl
    rw [h1, IntermediateField.adjoin.finrank hintK, hmK, natDegree_fQ]
  have hL₀deg : L₀Q.natDegree ≤ K.μ.natDegree := by
    have hsub : ℚ⟮a_m⟯ ≤ K.field :=
      IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 ham_mem)
    have : FiniteDimensional ℚ K.field :=
      Module.finite_of_finrank_pos (by rw [hKfin, ← natDegree_fQ (f := K.μ)]; exact hirrQ_K.natDegree_pos)
    have h1 := IntermediateField.adjoin.finrank (ham_int.tower_top (A := ℚ))
    have h3 : Module.finrank ℚ ℚ⟮a_m⟯ ≤ Module.finrank ℚ K.field :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (IntermediateField.inclusion hsub).toLinearMap) (IntermediateField.inclusion hsub).injective
    dsimp only [L₀Q]
    omega
  set L_K := rootField (fQ K.μ) ℂ
  have hgenLK : K.gen ∈ L_K := mem_rootField (fQ K.μ) ℂ (K.gen_isRoot hK)
  have hamLK : a_m ∈ L_K := by
    have hle : K.field ≤ L_K :=
      IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hgenLK)
    exact hle ham_mem
  have hL₀_root_norm : ∀ r : ℂ, aeval r L₀Q = 0 →
      ∃ θ ∈ (fQ K.μ).rootSet ℂ, r = (Dg : ℂ) * aeval θ (listToPoly (g.getD m [])) ∧
        ‖r‖ ≤ 2 ^ M_c := by
    intro r hr
    obtain ⟨σ, hσ⟩ := conj_of_mem_rootField hamLK ham_int.tower_top hr
    set θ : ℂ := (σ ⟨K.gen, hgenLK⟩ : ℂ)
    have hθ : θ ∈ (fQ K.μ).rootSet ℂ := by
      rw [mem_rootSet_of_ne hirrQ_K.ne_zero]
      exact algEquiv_root σ ⟨K.gen, hgenLK⟩ ((mem_rootSet_of_ne hirrQ_K.ne_zero).1 (K.gen_isRoot hK))
    have heq : r = (Dg : ℂ) * aeval θ (listToPoly (g.getD m [])) := by
      rw [← hσ]
      have h1 : (⟨a_m, hamLK⟩ : L_K) =
          (Dg : L_K) * aeval (⟨K.gen, hgenLK⟩ : L_K) (listToPoly (g.getD m [])) := by
        apply Subtype.ext
        rw [IntermediateField.coe_mul, ← IntermediateField.aeval_coe]
        rfl
      rw [h1, map_mul, map_natCast, IntermediateField.coe_mul]
      have hcoeDg : ((Dg : L_K) : ℂ) = (Dg : ℂ) := rfl
      rw [hcoeDg, evalListToPoly_aut hgenLK σ m]
    exact ⟨θ, hθ, heq, heq ▸ norm_scaled_coeff_le hK m hθ⟩
  have hL₀C_spl : (L₀Q.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hL₀C_mon : (L₀Q.map (algebraMap ℚ ℂ)).Monic := hL₀_monQ.map _
  have hL₀C_roots : ∀ r ∈ (L₀Q.map (algebraMap ℚ ℂ)).roots, ‖r‖ ≤ 2 ^ M_c := by
    intro r hr
    rw [mem_roots hL₀C_mon.ne_zero, IsRoot.def, eval_map_algebraMap] at hr
    obtain ⟨_, _, _, hnorm⟩ := hL₀_root_norm r hr
    exact hnorm
  have hDl_coe : (D_lead : ℝ) = ‖(L₀Q.map (algebraMap ℚ ℂ)).coeff 0‖ := by
    rw [coeff_map, hL₀Q_eq, coeff_map, ← IsScalarTower.algebraMap_apply ℤ ℚ ℂ, algebraMap_int_eq,
      eq_intCast, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
    norm_cast
  have hDl_prod : (D_lead : ℝ) = ‖(L₀Q.map (algebraMap ℚ ℂ)).roots.prod‖ := by
    rw [hDl_coe, hL₀C_spl.coeff_zero_eq_prod_roots_of_monic hL₀C_mon, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
  have hDl_le : (D_lead : ℝ) ≤ (2 ^ M_c) ^ K.μ.natDegree := by
    rw [hDl_prod]
    calc ‖(L₀Q.map (algebraMap ℚ ℂ)).roots.prod‖
        ≤ (2 ^ M_c : ℝ) ^ (L₀Q.map (algebraMap ℚ ℂ)).roots.card :=
          norm_multiset_prod_le_pow (by positivity) fun y hy => hL₀C_roots y hy
      _ = (2 ^ M_c : ℝ) ^ L₀Q.natDegree := by
          rw [← hL₀C_spl.natDegree_eq_card_roots, natDegree_map]
      _ ≤ (2 ^ M_c : ℝ) ^ K.μ.natDegree :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hL₀deg
  exact ⟨D_lead, L₀, hDl_pos, rfl, hL₀Q_eq, hL₀deg, hDl_prod, hDl_le, hL₀C_roots, hL₀C_spl, hL₀C_mon⟩

private theorem rel_roots_finset_prop {K : NFData} (hK : K.Valid) {g : NFPoly}
    (hsep : (g.toK K).Separable) (hm_pos : 1 ≤ (g.toK K).natDegree) :
    ∃ (D_lead : ℕ) (R_all : Finset ℂ),
      0 < D_lead ∧
      (D_lead : ℝ) ≤ (2 ^ (2 * (K.size + g.size) + (K.size + g.size) ^ 2)) ^ K.μ.natDegree ∧
      (∀ x ∈ (g.toK K).rootSet ℂ, x ∈ R_all) ∧
      R_all.card ≤ K.μ.natDegree * g.length ∧
      (∀ z ∈ R_all, IsIntegral ℤ ((D_lead : ℂ) * z) ∧
        ‖z‖ ≤ (2 ^ (2 * (K.size + g.size) + (K.size + g.size) ^ 2)) ^ K.μ.natDegree *
          (g.length * 2 ^ (2 * (K.size + g.size) + (K.size + g.size) ^ 2)) + 1) ∧
      ConjClosed R_all := by
  classical
  have hgne : g.toK K ≠ 0 := hsep.ne_zero
  set m := (g.toK K).natDegree
  have hcoeff_eq : ∀ k, ((g.toK K).coeff k : ℂ) = eltVal K (g.getD k []) := fun k => by
    have := coeff_NFPoly_toC K g k
    rw [← NFPoly.map_toK, coeff_map] at this
    exact this
  have hm_lt : m < g.length := by
    by_contra hge
    have h0 : (g.toK K).leadingCoeff = 0 := by
      apply Subtype.val_injective
      change ((g.toK K).coeff m : ℂ) = 0
      rw [hcoeff_eq m, List.getD_eq_default _ _ (by omega), eltVal_nil]
    exact hgne (leadingCoeff_eq_zero.1 h0)
  set Dg := denomNF g
  have hDg_pos : 0 < Dg := denomNF_pos g
  have hdvd : ∀ k, ∀ q ∈ g.getD k [], q.den ∣ Dg := fun k q hq => by
    by_cases hk : k < g.length
    · rw [List.getD_eq_getElem _ _ hk] at hq
      exact dvd_denomNF (List.getElem_mem hk) hq
    · rw [List.getD_eq_default _ _ (by omega)] at hq
      simp at hq
  set S := K.size + g.size
  set M_c := 2 * S + S ^ 2
  set a_m : ℂ := (Dg : ℂ) * eltVal K (g.getD m [])
  have ham_mem : a_m ∈ K.field := mul_mem (IntermediateField.natCast_mem _ _) (eltVal_mem K _)
  have ham_ne : a_m ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.2 hDg_pos.ne') ?_
    rw [← hcoeff_eq m]
    exact (map_ne_zero_iff _ (algebraMap K.field ℂ).injective).2 (leadingCoeff_ne_zero.2 hgne)
  have hKgen_int : IsIntegral ℤ K.gen := isIntegral_root hK.1 ⟨K.gen, K.gen_isRoot hK⟩
  set L₀Q := minpoly ℚ a_m
  obtain ⟨D_lead, L₀, hDl_pos, hDl_def, hL₀Q_eq, hL₀deg, hDl_prod, hDl_le, hL₀C_roots, hL₀C_spl, hL₀C_mon⟩ :=
    rel_lead_denom_prop hK hsep
  have hirrQ_K : Irreducible (fQ K.μ) := irreducible_map_rat hK.1.isPrimitive hK.2.1
  have hmK : minpoly ℚ K.gen = fQ K.μ :=
    (minpoly.eq_of_irreducible_of_monic hirrQ_K ((mem_rootSet_of_ne hirrQ_K.ne_zero).1 (K.gen_isRoot hK))
      (hK.1.map _)).symm
  set L_K := rootField (fQ K.μ) ℂ
  have hgenLK : K.gen ∈ L_K := mem_rootField (fQ K.μ) ℂ (K.gen_isRoot hK)
  have hamLK : a_m ∈ L_K := by
    have hle : K.field ≤ L_K :=
      IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hgenLK)
    exact hle ham_mem
  have hθ_vanish : ∀ θ ∈ (fQ K.μ).rootSet ℂ, ∀ k, m < k → k < g.length →
      aeval θ (listToPoly (g.getD k [])) = 0 := by
    intro θ hθ k hk hkl
    have hθmin : aeval θ (minpoly ℚ K.gen) = 0 := by
      rw [hmK]; exact (mem_rootSet_of_ne hirrQ_K.ne_zero).1 hθ
    obtain ⟨σ, hσ⟩ := conj_of_mem_rootField hgenLK hKgen_int.tower_top hθmin
    have h0 : ((g.toK K).coeff k : ℂ) = 0 := by
      rw [coeff_eq_zero_of_natDegree_lt hk, IntermediateField.coe_zero]
    rw [hcoeff_eq k] at h0
    have hk_LK : aeval (⟨K.gen, hgenLK⟩ : L_K) (listToPoly (g.getD k [])) = 0 := by
      apply Subtype.val_injective
      rw [IntermediateField.coe_zero, ← IntermediateField.aeval_coe]
      exact h0
    have h1 := evalListToPoly_aut (g := g) hgenLK σ k
    rw [hk_LK, map_zero, IntermediateField.coe_zero, hσ] at h1
    exact h1.symm
  have hθ_am_ne : ∀ θ ∈ (fQ K.μ).rootSet ℂ,
      (Dg : ℂ) * aeval θ (listToPoly (g.getD m [])) ≠ 0 := by
    intro θ hθ heq
    have hθmin : aeval θ (minpoly ℚ K.gen) = 0 := by
      rw [hmK]; exact (mem_rootSet_of_ne hirrQ_K.ne_zero).1 hθ
    obtain ⟨σ, hσ⟩ := conj_of_mem_rootField hgenLK hKgen_int.tower_top hθmin
    have h1 : (σ ⟨a_m, hamLK⟩ : ℂ) = 0 := by
      have h2 : (⟨a_m, hamLK⟩ : L_K) =
          (Dg : L_K) * aeval (⟨K.gen, hgenLK⟩ : L_K) (listToPoly (g.getD m [])) := by
        apply Subtype.ext
        rw [IntermediateField.coe_mul, ← IntermediateField.aeval_coe]
        rfl
      have hcoeDg : ((Dg : L_K) : ℂ) = (Dg : ℂ) := rfl
      rw [h2, map_mul, map_natCast, IntermediateField.coe_mul, hcoeDg,
        evalListToPoly_aut hgenLK σ m, hσ]
      exact heq
    exact ham_ne (congrArg Subtype.val (σ.map_eq_zero_iff.1 (Subtype.ext h1)))
  have hgθ_ne : ∀ θ ∈ (fQ K.μ).rootSet ℂ, evalNFPolyAt g θ ≠ 0 := by
    intro θ hθ hzero
    have hc := congrArg (fun p : ℂ[X] => p.coeff m) hzero
    rw [coeff_evalNFPolyAt, coeff_zero] at hc
    simp only [hm_lt, ↓reduceIte] at hc
    exact hθ_am_ne θ hθ (by rw [hc, mul_zero])
  set R_all : Finset ℂ :=
    ((fQ K.μ).rootSet ℂ).toFinset.biUnion fun θ => ((evalNFPolyAt g θ).aroots ℂ).toFinset
  have hR_roots : ∀ x ∈ (g.toK K).rootSet ℂ, x ∈ R_all := by
    intro x hx
    rw [Finset.mem_biUnion]
    refine ⟨K.gen, Set.mem_toFinset.2 (K.gen_isRoot hK), ?_⟩
    rw [Multiset.mem_toFinset, mem_aroots, evalNFPolyAt_gen]
    refine ⟨by rw [← evalNFPolyAt_gen]; exact hgθ_ne K.gen (K.gen_isRoot hK), ?_⟩
    have h := (mem_rootSet.1 hx).2
    rw [aeval_def, eval₂_eq_eval_map, NFPoly.map_toK] at h
    exact h
  have hR_card : R_all.card ≤ K.μ.natDegree * g.length := by
    refine Finset.card_biUnion_le.trans ?_
    have hdeg_le : ∀ θ, ((evalNFPolyAt g θ).aroots ℂ).toFinset.card ≤ g.length := fun θ => by
      refine (Multiset.toFinset_card_le _).trans ?_
      simp only [aroots_def, Algebra.algebraMap_self, Polynomial.map_id]
      refine (card_roots' _).trans ?_
      unfold evalNFPolyAt
      refine (natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    calc ∑ θ ∈ ((fQ K.μ).rootSet ℂ).toFinset, ((evalNFPolyAt g θ).aroots ℂ).toFinset.card
        ≤ ∑ _θ ∈ ((fQ K.μ).rootSet ℂ).toFinset, g.length :=
          Finset.sum_le_sum fun θ _ => hdeg_le θ
      _ = ((fQ K.μ).rootSet ℂ).toFinset.card * g.length := by simp
      _ ≤ K.μ.natDegree * g.length := by
          gcongr
          rw [Set.toFinset_card]
          have hsepK := hirrQ_K.separable
          rw [card_rootSet_eq_natDegree hsepK (IsAlgClosed.splits _), natDegree_fQ]
  have hR_prop : ∀ z ∈ R_all, IsIntegral ℤ ((D_lead : ℂ) * z) ∧
      ‖z‖ ≤ (2 ^ M_c) ^ K.μ.natDegree * (g.length * 2 ^ M_c) + 1 := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨θ, hθmem, hzθ⟩ := hz
    have hθ : θ ∈ (fQ K.μ).rootSet ℂ := Set.mem_toFinset.1 hθmem
    rw [Multiset.mem_toFinset, mem_aroots] at hzθ
    have heval0 : (evalNFPolyAt g θ).eval z = 0 := by simpa using hzθ.2
    have heval_m : ∑ k ∈ Finset.range (m + 1),
        (Dg : ℂ) * aeval θ (listToPoly (g.getD k [])) * z ^ k = 0 := by
      have h1 : evalNFPolyAt g θ = ∑ k ∈ Finset.range (m + 1),
          C (aeval θ (listToPoly (g.getD k []))) * X ^ k := by
        ext k
        rw [coeff_evalNFPolyAt, poly_finset_sum_coeff]
        simp only [coeff_C_mul_X_pow]
        by_cases hk : k < m + 1
        · have hk' : k < g.length := by omega
          simp only [hk', ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hk''; exact absurd (Finset.mem_range.2 hk) hk''
        · rw [Finset.sum_eq_zero (fun b hbr => by
              rw [Finset.mem_range] at hbr; simp [show k ≠ b by omega])]
          split_ifs with hkl
          · exact hθ_vanish θ hθ k (by omega) hkl
          · rfl
      have heval_sum : (∑ k ∈ Finset.range (m + 1),
          C (aeval θ (listToPoly (g.getD k []))) * X ^ k).eval z = 0 := by
        rw [← h1]; exact heval0
      rw [Polynomial.eval_finsetSum] at heval_sum
      have h2 := congrArg (fun w => (Dg : ℂ) * w) heval_sum
      rw [mul_zero, Finset.mul_sum] at h2
      simpa [eval_C, eval_X, eval_pow, mul_assoc] using h2
    set amθ : ℂ := (Dg : ℂ) * aeval θ (listToPoly (g.getD m []))
    have hamθ_ne : amθ ≠ 0 := hθ_am_ne θ hθ
    have hθ_int : IsIntegral ℤ θ := isIntegral_root hK.1 ⟨θ, hθ⟩
    have ha_int : ∀ k, IsIntegral ℤ ((Dg : ℂ) * aeval θ (listToPoly (g.getD k []))) := fun k =>
      isIntegral_listToPoly_scaled (hdvd k) hθ_int
    have h_amz_int : IsIntegral ℤ (amθ * z) := by
      rw [Finset.sum_range_succ, add_comm] at heval_m
      exact isIntegral_of_monic_integralClosure hm_pos ha_int (ha_int m) heval_m
    have hamθ_conj : aeval amθ L₀Q = 0 := by
      have hθmin : aeval θ (minpoly ℚ K.gen) = 0 := by
        rw [hmK]; exact (mem_rootSet_of_ne hirrQ_K.ne_zero).1 hθ
      obtain ⟨σ, hσ⟩ := conj_of_mem_rootField hgenLK hKgen_int.tower_top hθmin
      have h1 : (σ ⟨a_m, hamLK⟩ : ℂ) = amθ := by
        have h2 : (⟨a_m, hamLK⟩ : L_K) =
            (Dg : L_K) * aeval (⟨K.gen, hgenLK⟩ : L_K) (listToPoly (g.getD m [])) := by
          apply Subtype.ext
          rw [IntermediateField.coe_mul, ← IntermediateField.aeval_coe]
          rfl
        have hcoeDg : ((Dg : L_K) : ℂ) = (Dg : ℂ) := rfl
        rw [h2, map_mul, map_natCast, IntermediateField.coe_mul, hcoeDg,
          evalListToPoly_aut hgenLK σ m, hσ]
      rw [← h1]
      exact algEquiv_root σ ⟨a_m, hamLK⟩ (minpoly.aeval ℚ a_m)
    have hamθ_L₀ : aeval amθ L₀ = 0 := by
      have := hamθ_conj
      dsimp only [L₀Q, a_m, Dg, m] at this
      rwa [hL₀Q_eq, aeval_map_algebraMap] at this
    have h_div_int : IsIntegral ℤ ((D_lead : ℂ) / amθ) := by
      have hdivX := Polynomial.divX_mul_X_add L₀
      have hval := congrArg (aeval amθ) hdivX
      rw [hamθ_L₀, map_add, map_mul, aeval_X, aeval_C, eq_intCast] at hval
      have hc_div : (L₀.coeff 0 : ℂ) / amθ = -aeval amθ L₀.divX := by
        rw [div_eq_iff hamθ_ne]; linear_combination hval
      have hint_neg : IsIntegral ℤ (-aeval amθ L₀.divX) := by
        clear hc_div hval
        induction L₀.divX using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add, neg_add]; exact IsIntegral.add hp hq
        | monomial n c =>
          rw [aeval_monomial, eq_intCast, ← neg_mul]
          exact ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := -c)).mul ((ha_int m).pow n))
      rw [← hc_div] at hint_neg
      by_cases hsign : (0 : ℤ) ≤ L₀.coeff 0
      · have h : (D_lead : ℤ) = L₀.coeff 0 := by rw [hDl_def]; omega
        have heq : (D_lead : ℂ) = (L₀.coeff 0 : ℂ) := by
          rw [← Int.cast_natCast D_lead, h]
        rw [heq]; exact hint_neg
      · have h : (D_lead : ℤ) = -(L₀.coeff 0) := by rw [hDl_def]; omega
        have heq : (D_lead : ℂ) = -(L₀.coeff 0 : ℂ) := by
          rw [← Int.cast_natCast D_lead, h, Int.cast_neg]
        rw [heq, neg_div]; exact hint_neg.neg
    have hDl_z_int : IsIntegral ℤ ((D_lead : ℂ) * z) := by
      have heq : (D_lead : ℂ) * z = ((D_lead : ℂ) / amθ) * (amθ * z) := by
        field_simp
      rw [heq]
      exact h_div_int.mul h_amz_int
    refine ⟨hDl_z_int, ?_⟩
    have hdiv_le : (D_lead : ℝ) / ‖amθ‖ ≤ (2 ^ M_c) ^ K.μ.natDegree := by
      have hmem_amθ : amθ ∈ (L₀Q.map (algebraMap ℚ ℂ)).roots := by
        rw [mem_roots hL₀C_mon.ne_zero, IsRoot.def, eval_map_algebraMap]
        exact hamθ_conj
      have hnorm_pos : 0 < ‖amθ‖ := norm_pos_iff.2 hamθ_ne
      have hcard_erase : ((L₀Q.map (algebraMap ℚ ℂ)).roots.erase amθ).card ≤ K.μ.natDegree := by
        refine Multiset.card_erase_le.trans ?_
        rw [← hL₀C_spl.natDegree_eq_card_roots, natDegree_map]
        exact hL₀deg
      have hprod_eq : (D_lead : ℝ) =
          ‖amθ‖ * ‖((L₀Q.map (algebraMap ℚ ℂ)).roots.erase amθ).prod‖ := by
        rw [hDl_prod, ← Multiset.prod_erase hmem_amθ, norm_mul]
      have hmul_div : (D_lead : ℝ) / ‖amθ‖ =
          ‖((L₀Q.map (algebraMap ℚ ℂ)).roots.erase amθ).prod‖ := by
        rw [hprod_eq, mul_div_cancel_left₀ _ hnorm_pos.ne']
      rw [hmul_div]
      calc ‖((L₀Q.map (algebraMap ℚ ℂ)).roots.erase amθ).prod‖
          ≤ (2 ^ M_c : ℝ) ^ ((L₀Q.map (algebraMap ℚ ℂ)).roots.erase amθ).card :=
            norm_multiset_prod_le_pow (by positivity) fun w hw =>
              hL₀C_roots w (Multiset.mem_of_mem_erase hw)
        _ ≤ (2 ^ M_c : ℝ) ^ K.μ.natDegree :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hcard_erase
    by_cases hz1 : ‖z‖ ≤ 1
    · have : 0 ≤ (2 ^ M_c : ℝ) ^ K.μ.natDegree * (g.length * 2 ^ M_c) := by positivity
      linarith
    · have hz1' : 1 ≤ ‖z‖ := (not_le.1 hz1).le
      rw [Finset.sum_range_succ, add_comm] at heval_m
      have h1 : amθ * z ^ m = - ∑ k ∈ Finset.range m,
          (Dg : ℂ) * aeval θ (listToPoly (g.getD k [])) * z ^ k := eq_neg_of_add_eq_zero_left heval_m
      have h2 := congrArg norm h1
      rw [norm_mul, norm_pow, norm_neg] at h2
      have hsum : ‖∑ k ∈ Finset.range m, (Dg : ℂ) * aeval θ (listToPoly (g.getD k [])) * z ^ k‖ ≤
          (g.length : ℝ) * 2 ^ M_c * ‖z‖ ^ (m - 1) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ Finset.range m, ‖(Dg : ℂ) * aeval θ (listToPoly (g.getD k [])) * z ^ k‖
            ≤ ∑ _k ∈ Finset.range m, (2 ^ M_c : ℝ) * ‖z‖ ^ (m - 1) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [Finset.mem_range] at hk
              rw [norm_mul, norm_pow]
              exact mul_le_mul (norm_scaled_coeff_le hK k hθ)
                (pow_le_pow_right₀ hz1' (by omega)) (by positivity) (by positivity)
          _ = (m : ℝ) * (2 ^ M_c * ‖z‖ ^ (m - 1)) := by simp
          _ ≤ (g.length : ℝ) * 2 ^ M_c * ‖z‖ ^ (m - 1) := by
              have : (m : ℝ) ≤ g.length := by exact_mod_cast hm_lt.le
              have : 0 ≤ (2 : ℝ) ^ M_c * ‖z‖ ^ (m - 1) := by positivity
              nlinarith
      have hpow_z : ‖z‖ ^ m = ‖z‖ ^ (m - 1) * ‖z‖ := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      have hpow_pos : 0 < ‖z‖ ^ (m - 1) := pow_pos (by linarith) _
      have hnorm_le : ‖amθ‖ * ‖z‖ ≤ g.length * 2 ^ M_c := by
        rw [hpow_z] at h2
        have h4 : (‖amθ‖ * ‖z‖) * ‖z‖ ^ (m - 1) ≤ (g.length * 2 ^ M_c) * ‖z‖ ^ (m - 1) := by
          linarith [h2, hsum]
        exact le_of_mul_le_mul_right h4 hpow_pos
      have hDl1 : (1 : ℝ) ≤ D_lead := by exact_mod_cast hDl_pos
      have hamθ_pos : 0 < ‖amθ‖ := norm_pos_iff.2 hamθ_ne
      calc ‖z‖ ≤ D_lead * ‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hDl1
        _ = (D_lead / ‖amθ‖) * (‖amθ‖ * ‖z‖) := by field_simp
        _ ≤ (2 ^ M_c) ^ K.μ.natDegree * (g.length * 2 ^ M_c) :=
            mul_le_mul hdiv_le hnorm_le (by positivity) (by positivity)
        _ ≤ _ := le_add_of_nonneg_right zero_le_one
  have hR_intQ : ∀ z ∈ R_all, IsIntegral ℚ z := fun z hz => by
    have h1 : IsIntegral ℚ ((D_lead : ℂ) * z) := IsIntegral.tower_top (A := ℚ) (hR_prop z hz).1
    have h2 : z = algebraMap ℚ ℂ (D_lead : ℚ)⁻¹ * ((D_lead : ℂ) * z) := by
      rw [eq_ratCast]; push_cast
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hDl_pos.ne'), one_mul]
    rw [h2]
    exact IsIntegral.mul (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (D_lead : ℚ)⁻¹)) h1
  have hR_cc : ConjClosed R_all := rel_roots_conjClosed hirrQ_K hgθ_ne R_all hR_intQ fun z => by
    simp only [R_all, Finset.mem_biUnion, Set.mem_toFinset, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨θ, hθ, hne, hev⟩; exact ⟨θ, hθ, by simpa using hev⟩
    · rintro ⟨θ, hθ, hev⟩; exact ⟨θ, hθ, hgθ_ne θ hθ, by simpa using hev⟩
  exact ⟨D_lead, R_all, hDl_pos, hDl_le, hR_roots, hR_card, hR_prop, hR_cc⟩

private theorem rel_gap_integral (D_lead : ℕ) (ai : ℚ × ℚ) (R_all : Finset ℂ)
    (hR_int : ∀ z ∈ R_all, IsIntegral ℤ ((D_lead : ℂ) * z)) :
    ∀ e ∈ insert 0
      (((R_all ×ˢ R_all) ×ˢ (R_all ×ˢ R_all) ×ˢ ({true, false} : Finset Bool)).image
        fun p => (D_lead : ℂ) ^ 2 * gapExpr ai p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2),
      IsIntegral ℤ e := by
  classical
  obtain ⟨m₁, m₂, hcB⟩ := cB_eq ai
  have hI : IsIntegral ℤ I := ⟨X ^ 2 + 1, monic_X_pow_add_C _ two_ne_zero, by simp [I_sq]⟩
  have hcB_int : ∀ c, IsIntegral ℤ (cB ai c) := fun c => by
    rw [hcB c]
    refine (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := m₁)).sub (IsIntegral.mul ?_ hI)
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := -m₂)
    · exact isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := m₂)
  intro e he
  rcases Finset.mem_insert.1 he with rfl | he
  · exact isIntegral_zero
  · obtain ⟨⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩, c⟩, hp, rfl⟩ := Finset.mem_image.1 he
    simp only [Finset.mem_product] at hp
    have hu₁ := hR_int u₁ hp.1.1
    have hu₂ := hR_int u₂ hp.1.2
    have hu₃ := hR_int u₃ hp.2.1.1
    have hu₄ := hR_int u₄ hp.2.1.2
    have hexpr : (D_lead : ℂ) ^ 2 * gapExpr ai u₁ u₂ u₃ u₄ c =
        (scaleD ai : ℂ) * (((D_lead : ℂ) * u₃) * ((D_lead : ℂ) * u₄) -
          ((D_lead : ℂ) * u₁) * ((D_lead : ℂ) * u₂)) -
        ((D_lead : ℂ) * cB ai c) * ((D_lead : ℂ) * u₃ - (D_lead : ℂ) * u₁) -
        ((D_lead : ℂ) * cB ai (!c)) * ((D_lead : ℂ) * u₄ - (D_lead : ℂ) * u₂) := by
      unfold gapExpr; ring
    rw [hexpr]
    have hDl_int : IsIntegral ℤ (D_lead : ℂ) := isIntegral_algebraMap
    exact (((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (scaleD ai : ℤ))).mul
      ((hu₃.mul hu₄).sub (hu₁.mul hu₂))).sub ((hDl_int.mul (hcB_int c)).mul (hu₃.sub hu₁))).sub
      ((hDl_int.mul (hcB_int (!c))).mul (hu₄.sub hu₂))

private theorem rel_dist_margin {K : NFData} (hK : K.Valid) {g : NFPoly}
    (hsep : (g.toK K).Separable) (a : List (ℚ × ℚ)) (i : Fin a.length) {x y : ℂ}
    (hx : x ∈ (g.toK K).rootSet ℂ) (hy : y ∈ (g.toK K).rootSet ℂ)
    (hlt : ‖toC (a.getD i (0, 0)) - x‖ < ‖toC (a.getD i (0, 0)) - y‖) :
    ((2 : ℝ) ^ relMatchExp K g a)⁻¹ ≤
      ‖toC (a.getD i (0, 0)) - y‖ - ‖toC (a.getD i (0, 0)) - x‖ := by
  classical
  have hgne : g.toK K ≠ 0 := hsep.ne_zero
  set m := (g.toK K).natDegree
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    have h0 := (mem_rootSet.1 hx).2
    rw [eq_C_of_natDegree_eq_zero hm', aeval_C] at h0
    have hlc : (g.toK K).coeff 0 ≠ 0 := by rw [← hm']; exact leadingCoeff_ne_zero.2 hgne
    exact hlc ((map_eq_zero_iff _ (algebraMap K.field ℂ).injective).1 h0)
  obtain ⟨D_lead, R_all, hDl_pos, hDl_le, hR_roots, hR_card, hR_prop, hR_cc⟩ :=
    rel_roots_finset_prop hK hsep hm_pos
  set S := K.size + g.size
  set M_c := 2 * S + S ^ 2
  have hR_intQ : ∀ z ∈ R_all, IsIntegral ℚ z := fun z hz => by
    have h1 : IsIntegral ℚ ((D_lead : ℂ) * z) := IsIntegral.tower_top (A := ℚ) (hR_prop z hz).1
    have h2 : z = algebraMap ℚ ℂ (D_lead : ℚ)⁻¹ * ((D_lead : ℂ) * z) := by
      rw [eq_ratCast]; push_cast
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hDl_pos.ne'), one_mul]
    rw [h2]
    exact IsIntegral.mul (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (D_lead : ℚ)⁻¹)) h1
  set ai := a.getD i (0, 0)
  set E_rel : Finset ℂ := insert 0
    (((R_all ×ˢ R_all) ×ˢ (R_all ×ˢ R_all) ×ˢ ({true, false} : Finset Bool)).image
      fun p => (D_lead : ℂ) ^ 2 * gapExpr ai p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
  have hE_int : ∀ e ∈ E_rel, IsIntegral ℤ e :=
    rel_gap_integral D_lead ai R_all fun z hz => (hR_prop z hz).1
  have hE_cc : ConjClosed E_rel := rel_gap_conjClosed D_lead ai R_all hR_intQ hR_cc
  set T := approxListSize a + S + M_c + M_c * S + 1
  have hai_mem : ai ∈ a := by
    dsimp only [ai]; rw [List.getD_eq_getElem _ _ i.isLt]; exact List.getElem_mem i.isLt
  have hai_size : approxSize ai ≤ approxListSize a := approxSize_le_of_mem hai_mem
  have hai_le_T : approxSize ai ≤ T := by omega
  have hS_K : K.μ.natDegree ≤ S := by
    have h1 := natDegree_le_polySize K.μ
    have h2 : polySize K.μ ≤ K.size := by unfold NFData.size; omega
    omega
  have hS_g : g.length ≤ S := by
    have : g.length ≤ g.size := by
      unfold NFPoly.size
      have : ∀ c ∈ g, 1 ≤ listSize c := fun c _ => by unfold listSize; omega
      have := List.length_le_sum_of_one_le (g.map listSize)
        (fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact this c hc)
      rw [List.length_map] at this; omega
    omega
  set Rg : ℝ := 2 ^ T
  have hR0 : 0 ≤ Rg := by positivity
  have hR_norm : ∀ z ∈ R_all, ‖z‖ ≤ Rg := fun z hz => by
    have h1 := (hR_prop z hz).2
    have h2 : (2 ^ M_c : ℝ) ^ K.μ.natDegree ≤ 2 ^ (M_c * S) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hS_K)
    have h3 : (g.length : ℝ) ≤ 2 ^ S := by
      have : (g.length : ℝ) ≤ 2 ^ g.length := by exact_mod_cast Nat.lt_two_pow_self.le
      exact this.trans (pow_le_pow_right₀ (by norm_num) hS_g)
    calc ‖z‖ ≤ (2 ^ M_c) ^ K.μ.natDegree * (g.length * 2 ^ M_c) + 1 := h1
      _ ≤ 2 ^ (M_c * S) * (2 ^ S * 2 ^ M_c) + 1 := by gcongr
      _ = 2 ^ (S + M_c + M_c * S) + 1 := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ T := by
          have hpow : (1 : ℝ) ≤ 2 ^ (S + M_c + M_c * S) := one_le_pow₀ (by norm_num)
          have hTeq : T = (S + M_c + M_c * S) + (approxListSize a + 1) := by simp only [T]; ring
          have hsplit : (2 : ℝ) ^ T = 2 ^ (S + M_c + M_c * S) * 2 ^ (approxListSize a + 1) := by
            rw [hTeq, pow_add]
          rw [hsplit]
          have : (2 : ℝ) ≤ 2 ^ (approxListSize a + 1) := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (approxListSize a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
  set B_exp := 2 * M_c * S + 4 * T + 5
  set B : ℝ := 2 ^ B_exp
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hDl_pow : (D_lead : ℝ) ^ 2 ≤ 2 ^ (2 * M_c * S) := by
    calc (D_lead : ℝ) ^ 2 ≤ ((2 ^ M_c : ℝ) ^ K.μ.natDegree) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hDl_le 2
      _ = 2 ^ (2 * (M_c * K.μ.natDegree)) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (2 * M_c * S) := pow_le_pow_right₀ (by norm_num) (by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS_K))
  have hE_bound : ∀ e ∈ E_rel, ‖e‖ ≤ B := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · simp only [norm_zero]; linarith
    · obtain ⟨⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩, c⟩, hp, rfl⟩ := Finset.mem_image.1 he
      simp only [Finset.mem_product] at hp
      have hgap := norm_gapExpr_le ai hR0 (hR_norm u₁ hp.1.1) (hR_norm u₂ hp.1.2)
        (hR_norm u₃ hp.2.1.1) (hR_norm u₄ hp.2.1.2) c
      have hgb := gapBound_le ai hai_le_T hR0 (le_refl Rg)
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      calc (D_lead : ℝ) ^ 2 * ‖gapExpr ai u₁ u₂ u₃ u₄ c‖
          ≤ 2 ^ (2 * M_c * S) * 2 ^ (4 * T + 4) := mul_le_mul hDl_pow (hgap.trans hgb) (norm_nonneg _) (by positivity)
        _ = 2 ^ (2 * M_c * S + 4 * T + 4) := by rw [← pow_add, add_assoc]
        _ ≤ B := pow_le_pow_right₀ (by norm_num) (by simp only [B_exp]; omega)
  set M_card := 2 * (K.μ.natDegree * g.length) ^ 4 + 1
  have hE_card : E_rel.card ≤ M_card := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans ?_) 1)
    simp only [Finset.card_product]
    have h2 : ({true, false} : Finset Bool).card = 2 := by decide
    rw [h2]
    calc (R_all.card * R_all.card) * (R_all.card * R_all.card * 2)
        = 2 * R_all.card ^ 4 := by ring
      _ ≤ 2 * (K.μ.natDegree * g.length) ^ 4 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hR_card 4)
  have hxR := hR_roots x hx
  have hyR := hR_roots y hy
  have hconj_x : conj x ∈ R_all := hR_cc x hxR (conj x) (by
    have h := minpoly.aeval ℚ x
    have hc := congrArg (starRingEnd ℂ) h
    rw [map_zero, aeval_def, hom_eval₂] at hc
    rw [aeval_def]
    convert hc using 2
    exact RingHom.ext_rat _ _)
  have hconj_y : conj y ∈ R_all := hR_cc y hyR (conj y) (by
    have h := minpoly.aeval ℚ y
    have hc := congrArg (starRingEnd ℂ) h
    rw [map_zero, aeval_def, hom_eval₂] at hc
    rw [aeval_def]
    convert hc using 2
    exact RingHom.ext_rat _ _)
  set G : ℝ := ‖toC ai - y‖ ^ 2 - ‖toC ai - x‖ ^ 2
  have hGpos : 0 < G := by
    have := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    simp only [G]; linarith
  have hmem_gap : ((D_lead ^ 2 * scaleD ai * G : ℝ) : ℂ) ∈ E_rel := by
    have heq : ((D_lead ^ 2 * scaleD ai * G : ℝ) : ℂ) =
        (D_lead : ℂ) ^ 2 * gapExpr ai x (conj x) y (conj y) true := by
      rw [gapExpr_eq]
      dsimp only [G]; push_cast; ring
    rw [heq]
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨((x, conj x), (y, conj y), true), ?_, rfl⟩)
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, true_or, and_true]
    exact ⟨⟨hxR, hconj_x⟩, ⟨hyR, hconj_y⟩⟩
  have hsep_gap := separation_of_card_le hE_cc hE_int hB1 hE_bound hE_card
    hmem_gap (Finset.mem_insert_self 0 _) (by
      have hpos' : 0 < (D_lead : ℝ) ^ 2 * scaleD ai * G :=
        mul_pos (mul_pos (pow_pos (by exact_mod_cast hDl_pos) 2) (by exact_mod_cast scaleD_pos ai)) hGpos
      exact_mod_cast hpos'.ne')
  rw [sub_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (mul_pos (pow_pos (by exact_mod_cast hDl_pos) 2)
      (by exact_mod_cast scaleD_pos ai)) hGpos)] at hsep_gap
  have h2B : (2 * B) ^ (M_card ^ 2) = (2 : ℝ) ^ ((B_exp + 1) * M_card ^ 2) := by
    have : 2 * B = 2 ^ (B_exp + 1) := by simp only [B, pow_succ']
    rw [this, ← pow_mul]
  rw [h2B] at hsep_gap
  have hD_ai : (scaleD ai : ℝ) ≤ 2 ^ (2 * approxListSize a) :=
    (scaleD_le ai).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hsum_norm : ‖toC ai - y‖ + ‖toC ai - x‖ ≤ 2 ^ (T + 3) := by
    have ha := norm_toC_le ai
    have hx' := hR_norm x hxR
    have hy' := hR_norm y hyR
    have e1 : ‖toC ai - y‖ ≤ ‖toC ai‖ + ‖y‖ := norm_sub_le _ _
    have e2 : ‖toC ai - x‖ ≤ ‖toC ai‖ + ‖x‖ := norm_sub_le _ _
    have e3 : (2 : ℝ) ^ (approxSize ai + 1) ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) (by omega)
    have e5 : (2 : ℝ) ^ (T + 3) = 8 * 2 ^ T := by ring
    linarith
  have hspos : 0 < ‖toC ai - y‖ + ‖toC ai - x‖ := by
    have := norm_nonneg (toC ai - x); linarith
  have hdiff : ‖toC ai - y‖ - ‖toC ai - x‖ = G / (‖toC ai - y‖ + ‖toC ai - x‖) := by
    field_simp; ring
  have hprod_den : (D_lead : ℝ) ^ 2 * scaleD ai * (‖toC ai - y‖ + ‖toC ai - x‖) ≤
      2 ^ (2 * M_c * S + 2 * approxListSize a + T + 4) := by
    have e1 : (D_lead : ℝ) ^ 2 * scaleD ai ≤ 2 ^ (2 * M_c * S) * 2 ^ (2 * approxListSize a) :=
      mul_le_mul hDl_pow hD_ai (by positivity) (by positivity)
    have e2 := mul_le_mul e1 hsum_norm (by positivity) (by positivity)
    refine e2.trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hrel_eq : (2 : ℝ) ^ relMatchExp K g a =
      2 ^ ((B_exp + 1) * M_card ^ 2) * 2 ^ (2 * M_c * S + 2 * approxListSize a + T + 4) := by
    rw [← pow_add]
    congr 1
    dsimp only [relMatchExp, B_exp, M_card, T, M_c, S]
    ring
  rw [hdiff, hrel_eq, mul_inv]
  have hpos_den : 0 < (D_lead : ℝ) ^ 2 * scaleD ai :=
    mul_pos (pow_pos (by exact_mod_cast hDl_pos) 2) (by exact_mod_cast scaleD_pos ai)
  have hG_ge : ((2 : ℝ) ^ ((B_exp + 1) * M_card ^ 2))⁻¹ *
      (2 ^ (2 * M_c * S + 2 * approxListSize a + T + 4))⁻¹ * (‖toC ai - y‖ + ‖toC ai - x‖) ≤ G := by
    have hmul := mul_le_mul_of_nonneg_left hsep_gap (by positivity :
      0 ≤ (2 ^ (2 * M_c * S + 2 * approxListSize a + T + 4) : ℝ)⁻¹)
    have h1 : (2 ^ (2 * M_c * S + 2 * approxListSize a + T + 4) : ℝ)⁻¹ *
        ((D_lead : ℝ) ^ 2 * scaleD ai * (‖toC ai - y‖ + ‖toC ai - x‖)) ≤ 1 := by
      rw [inv_mul_le_one₀ (by positivity)]
      exact hprod_den
    calc ((2 : ℝ) ^ ((B_exp + 1) * M_card ^ 2))⁻¹ *
          (2 ^ (2 * M_c * S + 2 * approxListSize a + T + 4))⁻¹ * (‖toC ai - y‖ + ‖toC ai - x‖)
        = (2 ^ (2 * M_c * S + 2 * approxListSize a + T + 4))⁻¹ *
            ((2 : ℝ) ^ ((B_exp + 1) * M_card ^ 2))⁻¹ * (‖toC ai - y‖ + ‖toC ai - x‖) := by ring
      _ ≤ (2 ^ (2 * M_c * S + 2 * approxListSize a + T + 4))⁻¹ *
            ((D_lead : ℝ) ^ 2 * scaleD ai * G) * (‖toC ai - y‖ + ‖toC ai - x‖) := by
            gcongr
      _ = ((2 ^ (2 * M_c * S + 2 * approxListSize a + T + 4) : ℝ)⁻¹ *
            ((D_lead : ℝ) ^ 2 * scaleD ai * (‖toC ai - y‖ + ‖toC ai - x‖))) * G := by ring
      _ ≤ 1 * G := mul_le_mul_of_nonneg_right h1 hGpos.le
      _ = G := one_mul G
  rw [le_div_iff₀ hspos]
  exact hG_ge

end RelMargin

/-! ### Relative Landau labelling theorem -/

section RelLabels

theorem galPermGroup_eq_of_aut_field {F : Type*} [Field F] [Algebra F ℂ]
    {p : F[X]} [Fact ((p.map (algebraMap F ℂ)).Splits)] {ι : Type*}
    (e e' : ι ≃ p.rootSet ℂ) (ψ : rootField p ℂ ≃ₐ[F] rootField p ℂ)
    (hψ : ∀ i, ψ ⟨e i, mem_rootField p ℂ (e i).2⟩ = ⟨e' i, mem_rootField p ℂ (e' i).2⟩) :
    galPermGroup p ℂ e = galPermGroup p ℂ e' := by
  ext π
  rw [mem_galPermGroup_iff_adjoin, mem_galPermGroup_iff_adjoin]
  have hψ' : ∀ i, ψ.symm ⟨e' i, mem_rootField p ℂ (e' i).2⟩ = ⟨e i, mem_rootField p ℂ (e i).2⟩ :=
    fun i => by rw [← hψ i, AlgEquiv.symm_apply_apply]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨(ψ.symm.trans χ).trans ψ, fun i => ?_⟩
    have hχ' : χ ⟨e i, mem_rootField p ℂ (e i).2⟩ = ⟨e (π i), mem_rootField p ℂ (e (π i)).2⟩ :=
      Subtype.ext (hχ i)
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hψ' i, hχ', hψ (π i)]
  · rintro ⟨χ, hχ⟩
    refine ⟨(ψ.trans χ).trans ψ.symm, fun i => ?_⟩
    have hχ' : χ ⟨e' i, mem_rootField p ℂ (e' i).2⟩ =
        ⟨e' (π i), mem_rootField p ℂ (e' (π i)).2⟩ := Subtype.ext (hχ i)
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hψ i, hχ', hψ' (π i)]

theorem mem_galPermGroup_trans_field {F : Type*} [Field F] [Algebra F ℂ]
    {p : F[X]} [Fact ((p.map (algebraMap F ℂ)).Splits)] {ι κ : Type*}
    (lam : ι ≃ κ) (ℓ : κ ≃ p.rootSet ℂ) (π : Equiv.Perm ι) :
    π ∈ galPermGroup p ℂ (lam.trans ℓ) ↔ lam.permCongr π ∈ galPermGroup p ℂ ℓ := by
  rw [mem_galPermGroup_iff_adjoin, mem_galPermGroup_iff_adjoin]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, fun k => ?_⟩
    have := hχ (lam.symm k)
    simpa [Equiv.permCongr_apply] using this
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, fun i => ?_⟩
    have := hχ (lam i)
    simpa [Equiv.permCongr_apply] using this

theorem restrictScalars_rootField_eq (K : NFData) (g : NFPoly) :
    (rootField (g.toK K) ℂ).restrictScalars ℚ =
      IntermediateField.adjoin ℚ (insert K.gen ((g.toK K).rootSet ℂ)) := by
  unfold rootField
  rw [restrictScalars_adjoin]
  refine le_antisymm (adjoin_le_iff.2 (Set.union_subset ?_ ?_)) (adjoin_le_iff.2 ?_)
  · intro x hx
    have hsub : K.field ≤ IntermediateField.adjoin ℚ (insert K.gen ((g.toK K).rootSet ℂ)) :=
      adjoin_le_iff.2 (Set.singleton_subset_iff.2 (subset_adjoin ℚ _ (Set.mem_insert _ _)))
    exact hsub hx
  · intro x hx
    exact subset_adjoin ℚ _ (Set.mem_insert_of_mem _ hx)
  · rintro x (rfl | hx)
    · exact subset_adjoin ℚ _ (Or.inl (subset_adjoin ℚ _ rfl))
    · exact subset_adjoin ℚ _ (Or.inr hx)

theorem exists_aut_of_embeddings_rel {M : Type*} [Field M] [Algebra ℚ M]
    (K : NFData) (g : NFPoly) (embK : M) (φ φ' : M →ₐ[ℚ] ℂ)
    (hφrange : φ.range = (IntermediateField.adjoin ℚ (insert K.gen ((g.toK K).rootSet ℂ))).toSubalgebra)
    (hφK : φ embK = K.gen) (hφ'K : φ' embK = K.gen) :
    ∃ ψ : rootField (g.toK K) ℂ ≃ₐ[K.field] rootField (g.toK K) ℂ,
      ∀ (m : M) (h : φ m ∈ rootField (g.toK K) ℂ),
        (ψ ⟨φ m, h⟩ : ℂ) = φ' m := by
  set L := rootField (g.toK K) ℂ
  have hφL : φ.fieldRange = L.restrictScalars ℚ := by
    apply IntermediateField.toSubalgebra_injective
    rw [AlgHom.fieldRange_toSubalgebra, hφrange, restrictScalars_rootField_eq]
  let φ₀ : M ≃ₐ[ℚ] L.restrictScalars ℚ :=
    (AlgEquiv.ofInjectiveField φ).trans (IntermediateField.equivOfEq hφL)
  let χ₀ : L.restrictScalars ℚ →ₐ[ℚ] ℂ := φ'.comp φ₀.symm.toAlgHom
  have hχ₀_gen : χ₀ ⟨K.gen, by rw [restrictScalars_rootField_eq]; exact subset_adjoin ℚ _ (Set.mem_insert _ _)⟩ = K.gen := by
    have h1 : φ₀ embK = ⟨K.gen, by rw [restrictScalars_rootField_eq]; exact subset_adjoin ℚ _ (Set.mem_insert _ _)⟩ := by
      apply Subtype.ext; exact hφK
    rw [← h1]
    change φ' (φ₀.symm (φ₀ embK)) = K.gen
    rw [AlgEquiv.symm_apply_apply]
    exact hφ'K
  have hχ₀_fix : ∀ c : K.field, χ₀ ⟨(c : ℂ), by
      have hsub : K.field ≤ L.restrictScalars ℚ := by
        rw [restrictScalars_rootField_eq]
        exact adjoin_le_iff.2 (Set.singleton_subset_iff.2 (subset_adjoin ℚ _ (Set.mem_insert _ _)))
      exact hsub c.2⟩ = (c : ℂ) := by
    have hsub : K.field ≤ L.restrictScalars ℚ := by
      rw [restrictScalars_rootField_eq]
      exact adjoin_le_iff.2 (Set.singleton_subset_iff.2 (subset_adjoin ℚ _ (Set.mem_insert _ _)))
    let g₁ : K.field →ₐ[ℚ] ℂ := χ₀.comp (IntermediateField.inclusion hsub)
    let g₂ : K.field →ₐ[ℚ] ℂ := K.field.val
    have heq : g₁ = g₂ := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      rintro x rfl
      exact hχ₀_gen
    intro c
    exact congrArg (fun f : K.field →ₐ[ℚ] ℂ => f c) heq
  let χ : L →ₐ[K.field] ℂ :=
    { toRingHom := χ₀.toRingHom
      commutes' := fun c => hχ₀_fix c }
  have hχ : χ.fieldRange = L := AlgHom.fieldRange_of_normal χ
  refine ⟨χ.equivFieldRange.trans (IntermediateField.equivOfEq hχ), fun m h => ?_⟩
  change ((IntermediateField.equivOfEq hχ (χ.equivFieldRange ⟨φ m, h⟩) : L) : ℂ) = φ' m
  have h1 : ((IntermediateField.equivOfEq hχ (χ.equivFieldRange ⟨φ m, h⟩) : L) : ℂ) =
      χ ⟨φ m, h⟩ := rfl
  rw [h1]
  have h2 : φ₀ m = ⟨φ m, h⟩ := Subtype.ext (AlgHom.equivFieldRange_apply_coe φ m)
  change χ₀ ⟨φ m, h⟩ = φ' m
  rw [← h2]
  simp [χ₀]

theorem landau_labels_rel {K : NFData} {g : NFPoly} (hsep : (g.toK K).Separable)
    {n : ℕ} (e : Fin n ≃ (g.toK K).rootSet ℂ) {out : LandauOut} (hspec : out.Spec K g)
    (ρ' : ℂ) (hρ' : aeval ρ' (fQ out.μM) = 0)
    (hfix : aeval ρ' (listToPoly out.embK) = K.gen) :
    ∃ lam : Fin out.roots.length ≃ Fin n,
      (∀ r, (e (lam r) : ℂ) = aeval ρ' (listToPoly (out.roots.get r))) ∧
      ∀ π, π ∈ out.perms ↔ lam.permCongr π ∈ galPermGroup (g.toK K) ℂ e := by
  obtain ⟨hμm, hμi, φ, hφemb, hφrange, e_out, he_out, -, hperm⟩ := hspec
  have : Fact (Irreducible (fQ out.μM)) := ⟨irreducible_map_rat hμm.isPrimitive hμi⟩
  have hρ2 : (fQ out.μM).eval₂ (Algebra.ofId ℚ ℂ : ℚ →ₐ[ℚ] ℂ) ρ' = 0 := by
    rw [← hρ', aeval_def]; rfl
  let φ' : AdjoinRoot (fQ out.μM) →ₐ[ℚ] ℂ :=
    AdjoinRoot.liftAlgHom (fQ out.μM) (Algebra.ofId ℚ ℂ) ρ' hρ2
  have hφ'emb : φ' (mElt out.μM out.embK) = K.gen := by
    change aeval ρ' (listToPoly out.embK) = K.gen
    exact hfix
  obtain ⟨ψ, hψ⟩ := exists_aut_of_embeddings_rel K g (mElt out.μM out.embK) φ φ'
    hφrange hφemb hφ'emb
  have heL : ∀ r, φ (mElt out.μM (out.roots.get r)) ∈ rootField (g.toK K) ℂ := fun r => by
    rw [← he_out r]; exact mem_rootField (g.toK K) ℂ (e_out r).2
  set v : Fin out.roots.length → ℂ := fun r => aeval ρ' (listToPoly (out.roots.get r))
  have hv : ∀ r, (ψ ⟨φ (mElt out.μM (out.roots.get r)), heL r⟩ : ℂ) = v r := fun r => by
    rw [hψ]
    simp only [φ', mElt, AdjoinRoot.liftAlgHom_mk, v, aeval_def]
    rfl
  have hvroot : ∀ r, v r ∈ (g.toK K).rootSet ℂ := fun r => by
    have hy : aeval ((⟨φ (mElt out.μM (out.roots.get r)), heL r⟩ : rootField (g.toK K) ℂ) : ℂ)
        (g.toK K) = 0 := by
      have h1 := (mem_rootSet.1 (e_out r).2).2
      show aeval (φ (mElt out.μM (out.roots.get r))) (g.toK K) = 0
      rw [← he_out r]; exact h1
    have h_alg : aeval (ψ ⟨φ (mElt out.μM (out.roots.get r)), heL r⟩ : ℂ) (g.toK K) = 0 := by
      have hyL : aeval (⟨φ (mElt out.μM (out.roots.get r)), heL r⟩ : rootField (g.toK K) ℂ)
          (g.toK K) = 0 := by
        apply Subtype.val_injective
        rw [IntermediateField.coe_zero, ← IntermediateField.aeval_coe]
        exact hy
      have hψ' := Polynomial.aeval_algHom_apply ψ.toAlgHom
        ⟨φ (mElt out.μM (out.roots.get r)), heL r⟩ (g.toK K)
      rw [hyL, map_zero] at hψ'
      have hcoe := Polynomial.aeval_algHom_apply (rootField (g.toK K) ℂ).val
        (ψ ⟨φ (mElt out.μM (out.roots.get r)), heL r⟩) (g.toK K)
      erw [hψ', map_zero] at hcoe
      exact hcoe
    rw [hv] at h_alg
    exact (mem_rootSet_of_ne hsep.ne_zero).2 h_alg
  let f₁ : Fin out.roots.length → Fin n := fun r => e.symm ⟨v r, hvroot r⟩
  have hf₁ : ∀ r, (e (f₁ r) : ℂ) = v r := fun r => by simp [f₁]
  have hinj : Function.Injective f₁ := by
    intro r s hrs
    have h1 : v r = v s := by rw [← hf₁, ← hf₁, hrs]
    rw [← hv r, ← hv s] at h1
    have h2 := congrArg Subtype.val (ψ.injective (Subtype.ext h1))
    have h3 : (e_out r : ℂ) = e_out s := by rw [he_out, he_out]; exact h2
    exact e_out.injective (Subtype.ext h3)
  have hcard : Fintype.card (Fin out.roots.length) = Fintype.card (Fin n) :=
    (Fintype.card_congr e_out).trans (Fintype.card_congr e).symm
  let lam : Fin out.roots.length ≃ Fin n :=
    Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).2 ⟨hinj, hcard⟩)
  have hlam : ∀ r, lam r = f₁ r := fun r => rfl
  refine ⟨lam, fun r => by rw [hlam]; exact hf₁ r, fun π => ?_⟩
  rw [hperm π]
  have hval : ∀ r, ψ ⟨(e_out r : ℂ), mem_rootField (g.toK K) ℂ (e_out r).2⟩ =
      ⟨((lam.trans e) r : ℂ), mem_rootField (g.toK K) ℂ ((lam.trans e) r).2⟩ := by
    intro r
    apply Subtype.ext
    have h1 : (⟨(e_out r : ℂ), mem_rootField (g.toK K) ℂ (e_out r).2⟩ : rootField (g.toK K) ℂ) =
        ⟨φ (mElt out.μM (out.roots.get r)), heL r⟩ := Subtype.ext (he_out r)
    rw [h1, hv, Equiv.trans_apply, hlam, hf₁]
  rw [galPermGroup_eq_of_aut_field e_out (lam.trans e) ψ hval, mem_galPermGroup_trans_field]

end RelLabels

/-! ### `selectRootP` and `nearestIdxP`: correctness and query bounds -/

section Subroutines

variable {O : GOracle}

theorem run_selectRootStepP (hO : Level0Spec O) (P : ℕ) (embK : List ℚ) (θ_app : ℚ × ℚ)
    (thresh : ℚ) (acc : Option (ℚ × ℚ)) (z : ℚ × ℚ) :
    (selectRootStepP P embK θ_app thresh acc z).run O =
      match acc with
      | some w => some w
      | none => if distSq (hornerR P embK z) θ_app ≤ thresh then some z else none := by
  cases acc with
  | some w => rfl
  | none =>
    simp only [selectRootStepP, Prog.run_bind, run_distSqP hO, run_qleP hO, Prog.run_pure',
      decide_eq_true_eq]

private def selStep {α : Type*} (p : α → Bool) (acc : Option α) (x : α) : Option α :=
  match acc with | some w => some w | none => if p x then some x else none

private theorem foldl_select_prop {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (acc : Option α),
      (∀ w, l.foldl (selStep p) acc = some w → (acc = some w) ∨ (w ∈ l ∧ p w = true)) ∧
      ((∃ x ∈ l, p x = true) → ∃ w, l.foldl (selStep p) acc = some w)
  | [], acc =>
    ⟨fun _ hw => Or.inl hw, fun ⟨_, hx, _⟩ => by simp at hx⟩
  | a :: l, acc => by
    have ih := foldl_select_prop p l (selStep p acc a)
    simp only [List.foldl_cons]
    constructor
    · intro w hw
      rcases ih.1 w hw with h | ⟨hwl, hpw⟩
      · cases acc with
        | some w₀ => exact Or.inl (by simpa [selStep] using h)
        | none =>
          simp only [selStep] at h
          split_ifs at h with hp
          · obtain rfl := Option.some.inj h
            exact Or.inr ⟨List.mem_cons_self, hp⟩
      · exact Or.inr ⟨List.mem_cons_of_mem a hwl, hpw⟩
    · rintro ⟨x, hx, hpx⟩
      rcases List.mem_cons.1 hx with rfl | hxl
      · cases acc with
        | some w₀ =>
          have hconst : ∀ (l' : List α) (w' : α), l'.foldl (selStep p) (some w') = some w' := by
            intro l'
            induction l' with
            | nil => intro w'; rfl
            | cons b l' ih' => intro w'; simp [List.foldl_cons, selStep, ih']
          exact ⟨w₀, by simpa [selStep] using hconst l w₀⟩
        | none =>
          have hstep : selStep p none x = some x := by simp [selStep, hpx]
          rw [hstep]
          have hconst : ∀ (l' : List α) (w' : α), l'.foldl (selStep p) (some w') = some w' := by
            intro l'
            induction l' with
            | nil => intro w'; rfl
            | cons b l' ih' => intro w'; simp [List.foldl_cons, selStep, ih']
          exact ⟨x, hconst l x⟩
      · exact ih.2 ⟨x, hxl, hpx⟩

theorem selectRootP_spec (hO : Level0Spec O) (P : ℕ) (embK : List ℚ) (θ_app : ℚ × ℚ)
    (thresh : ℚ) (rs : List (ℚ × ℚ))
    (hex : ∃ z ∈ rs, distSq (hornerR P embK z) θ_app ≤ thresh) :
    let z := (selectRootP P embK θ_app thresh rs).run O
    z ∈ rs ∧ distSq (hornerR P embK z) θ_app ≤ thresh := by
  let p : ℚ × ℚ → Bool := fun z => decide (distSq (hornerR P embK z) θ_app ≤ thresh)
  simp only [selectRootP, Prog.run_bind, run_foldlM, Prog.run_pure']
  have hfold : rs.foldl (fun acc z => (selectRootStepP P embK θ_app thresh acc z).run O) none =
      rs.foldl (selStep p) none := by
    congr 1; funext acc z; rw [run_selectRootStepP hO]; cases acc <;> simp [selStep, p]
  rw [hfold]
  have hprop := foldl_select_prop p rs none
  obtain ⟨z₀, hz₀⟩ := hex
  obtain ⟨w, hw⟩ := hprop.2 ⟨z₀, hz₀.1, decide_eq_true hz₀.2⟩
  rcases hprop.1 w hw with hnil | ⟨hwrs, hpw⟩
  · simp at hnil
  · rw [hw]
    exact ⟨hwrs, of_decide_eq_true hpw⟩

theorem selectRootP_mem (hO : Level0Spec O) (P : ℕ) (embK : List ℚ) (θ_app : ℚ × ℚ)
    (thresh : ℚ) (rs : List (ℚ × ℚ)) :
    (selectRootP P embK θ_app thresh rs).run O ∈ rs ∨
      (selectRootP P embK θ_app thresh rs).run O = (0, 0) := by
  let p : ℚ × ℚ → Bool := fun z => decide (distSq (hornerR P embK z) θ_app ≤ thresh)
  simp only [selectRootP, Prog.run_bind, run_foldlM, Prog.run_pure']
  have hfold : rs.foldl (fun acc z => (selectRootStepP P embK θ_app thresh acc z).run O) none =
      rs.foldl (selStep p) none := by
    congr 1; funext acc z; rw [run_selectRootStepP hO]; cases acc <;> simp [selStep, p]
  rw [hfold]
  cases hres : rs.foldl (selStep p) none with
  | none => right; rfl
  | some w =>
    left
    rcases (foldl_select_prop p rs none).1 w hres with hnil | ⟨hwrs, _⟩
    · simp at hnil
    · exact hwrs

theorem queries_selectRootP (P : ℕ) (embK : List ℚ) (θ_app : ℚ × ℚ)
    (thresh : ℚ) (rs : List (ℚ × ℚ)) :
    (selectRootP P embK θ_app thresh rs).queries O ≤ rs.length * embK.length + rs.length * 6 := by
  have hqp : ∀ {α : Type} (x : α), (Pure.pure x : GProg α).queries O = 0 := fun _ => rfl
  simp only [selectRootP, Prog.queries_bind, queries_stepsP, hqp, add_zero]
  have h := queries_foldlM_le O (selectRootStepP P embK θ_app thresh) rs none (c := 6) fun acc z _ => by
    cases acc with
    | some w => simp [selectRootStepP]
    | none => simp [selectRootStepP, queries_distSqP]
  omega

theorem allQ_selectRootP (hO : Level0Spec O) (P : ℕ) (embK : List ℚ) (θ_app : ℚ × ℚ)
    (thresh : ℚ) (rs : List (ℚ × ℚ)) {HB : ℕ}
    (hHB : ∀ z ∈ rs, approxSize (hornerR P embK z) ≤ HB) :
    (selectRootP P embK θ_app thresh rs).AllQ O fun q =>
      q.size ≤ max 1 (8 * (HB + approxSize θ_app) + ratSize thresh) := by
  simp only [selectRootP, allQ_bind]
  refine ⟨allQ_mono O (fun q hq => by omega) _ (allQ_stepsP O _), ?_, trivial⟩
  refine allQ_foldlM O (selectRootStepP P embK θ_app thresh) rs none fun acc z hz => ?_
  cases acc with
  | some w => trivial
  | none =>
    simp only [selectRootStepP, allQ_bind, allQ_qleP, allQ_pure, and_true, run_distSqP hO]
    refine ⟨allQ_mono O (fun q hq => ?_) _ (allQ_distSqP hO (hornerR P embK z) θ_app), ?_⟩
    · have := hHB z hz; omega
    · simp only [Query.size, PrimOp.size]
      have := ratSize_distSq_le (hornerR P embK z) θ_app
      have := hHB z hz
      omega

theorem run_nearestIdxP (hO : Level0Spec O) (z : ℚ × ℚ) (l : List (ℚ × ℚ)) :
    (nearestIdxP z l).run O = nearestIdx z l := by
  cases l with
  | nil => rfl
  | cons w ws =>
    simp only [nearestIdxP, Prog.run_bind, run_distSqP hO, run_foldlM, Prog.run_pure', nearestIdx]
    congr 1; congr 1
    funext st k
    simp only [run_qleP hO, decide_eq_true_eq]

theorem foldl_nearestIdx (z : ℚ × ℚ) (l : List (ℚ × ℚ)) (idxs : List ℕ)
    (hidxs : ∀ k ∈ idxs, k < l.length) (st : ℕ × ℚ) (hst1 : st.1 < l.length)
    (hst2 : st.2 = distSq z (l.getD st.1 (0, 0))) :
    let r := idxs.foldl (fun st k =>
      let d := distSq z (l.getD k (0, 0))
      if st.2 ≤ d then st else (k, d)) st
    r.1 < l.length ∧ r.2 = distSq z (l.getD r.1 (0, 0)) ∧ r.2 ≤ st.2 ∧
      ∀ k ∈ idxs, r.2 ≤ distSq z (l.getD k (0, 0)) := by
  induction idxs generalizing st with
  | nil => simp [hst1, hst2]
  | cons k idxs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    have hk : k < l.length := hidxs k List.mem_cons_self
    have hidxs' : ∀ j ∈ idxs, j < l.length := fun j hj => hidxs j (List.mem_cons_of_mem k hj)
    by_cases h : st.2 ≤ distSq z (l.getD k (0, 0))
    · simp only [h, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih hidxs' st hst1 hst2
      exact ⟨h1, h2, h3, h3.trans h, h4⟩
    · simp only [h, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih hidxs' (k, distSq z (l.getD k (0, 0))) hk rfl
      exact ⟨h1, h2, h3.trans (le_of_lt (not_le.1 h)), h3, h4⟩

theorem nearestIdx_spec {z : ℚ × ℚ} {l : List (ℚ × ℚ)} (hne : l ≠ []) :
    nearestIdx z l < l.length ∧
      ∀ k < l.length, distSq z (l.getD (nearestIdx z l) (0, 0)) ≤ distSq z (l.getD k (0, 0)) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons w ws =>
    have h := foldl_nearestIdx z (w :: ws) (List.range (w :: ws).length)
      (fun k hk => List.mem_range.1 hk) (0, distSq z w) (by simp) rfl
    simp only [nearestIdx]
    refine ⟨h.1, fun k hk => ?_⟩
    rw [← h.2.1]
    exact h.2.2.2 k (List.mem_range.2 hk)

theorem nearestIdx_unique {z : ℚ × ℚ} {l : List (ℚ × ℚ)} (hne : l ≠ []) {r₀ : ℕ}
    (hr₀ : r₀ < l.length)
    (hstrict : ∀ k < l.length, k ≠ r₀ → distSq z (l.getD r₀ (0, 0)) < distSq z (l.getD k (0, 0))) :
    nearestIdx z l = r₀ := by
  obtain ⟨h1, h2⟩ := nearestIdx_spec (z := z) hne
  by_contra hne'
  have hlt := hstrict (nearestIdx z l) h1 hne'
  have hle := h2 r₀ hr₀
  linarith

theorem queries_nearestIdxP (z : ℚ × ℚ) (l : List (ℚ × ℚ)) :
    (nearestIdxP z l).queries O ≤ 5 + 6 * l.length := by
  have hqp : ∀ {α : Type} (x : α), (Pure.pure x : GProg α).queries O = 0 := fun _ => rfl
  cases l with
  | nil => simp [nearestIdxP]
  | cons w ws =>
    simp only [nearestIdxP, Prog.queries_bind, queries_distSqP, hqp, add_zero]
    have h := queries_foldlM_le O (fun st k => do
      let d' ← distSqP z (List.getD (w :: ws) k (0, 0))
      let c ← qleP st.2 d'
      pure (if c then st else (k, d'))) (List.range (w :: ws).length) (0, (distSqP z w).run O)
      (c := 6) fun st k _ => by simp [queries_distSqP]
    rw [List.length_range] at h
    omega

theorem allQ_nearestIdxP (hO : Level0Spec O) (z : ℚ × ℚ) (l : List (ℚ × ℚ)) {W : ℕ}
    (hW : ∀ w ∈ l, approxSize w ≤ W) :
    (nearestIdxP z l).AllQ O fun q => q.size ≤ 16 * (approxSize z + (W + 6)) := by
  cases l with
  | nil => trivial
  | cons w ws =>
    have hw0 : approxSize w ≤ W := hW w List.mem_cons_self
    have hlW : ∀ k, approxSize ((w :: ws).getD k (0, 0)) ≤ W + 6 := approxSize_getD_le hW
    simp only [nearestIdxP, allQ_bind, allQ_pure, and_true]
    refine ⟨allQ_mono O (fun q hq => by omega) _ (allQ_distSqP hO z w), ?_⟩
    refine allQ_foldlM_inv _ (List.range (w :: ws).length)
      (fun st => st.2 = distSq z ((w :: ws).getD st.1 (0, 0)) ∧ st.1 < (w :: ws).length)
      (0, (distSqP z w).run O) ⟨run_distSqP hO z w, by simp⟩ ?_ ?_
    · rintro st k ⟨h1, h2⟩ hk
      simp only [Prog.run_bind, run_distSqP hO, run_qleP hO, Prog.run_pure', decide_eq_true_eq]
      split_ifs
      · exact ⟨h1, h2⟩
      · exact ⟨rfl, List.mem_range.1 hk⟩
    · rintro st k ⟨h1, _⟩ _
      simp only [allQ_bind, allQ_qleP, allQ_pure, and_true, run_distSqP hO]
      refine ⟨allQ_mono O (fun q hq => by have := hlW k; omega) _
        (allQ_distSqP hO z ((w :: ws).getD k (0, 0))), ?_⟩
      simp only [Query.size, PrimOp.size, h1]
      have := ratSize_distSq_le z ((w :: ws).getD st.1 (0, 0))
      have := ratSize_distSq_le z ((w :: ws).getD k (0, 0))
      have := hlW st.1
      have := hlW k
      omega

end Subroutines

/-! ### Correctness of `landauLabRelP` -/

section Correct

variable {O : GOracle}

theorem run_landauLabRelP_none {K : NFData} {g : NFPoly} {a : List (ℚ × ℚ)} {b : ℕ}
    (h : ansLandau O K g b = none) : (landauLabRelP K g a b).run O = none := by
  unfold landauLabRelP
  rw [Prog.run_bind]
  change (match ansLandau O K g b with
    | none => pure none
    | some out => _ : GProg (Option (List (Equiv.Perm (Fin a.length))))).run O = none
  rw [h]
  rfl

theorem run_landauLabRelP_some {K : NFData} {g : NFPoly} {a : List (ℚ × ℚ)} {b : ℕ}
    {out : LandauOut} (h : ansLandau O K g b = some out) :
    (landauLabRelP K g a b).run O =
      let S_K := (polySize K.μ + 1) * K.μ.natDegree ^ 2
      let P_K := S_K + 4
      let P := lanPrecRel K g a out
      let θ_app := (approxNFGenP K P_K).run O
      let thresh := (powQP (1 / 4) (S_K + 3)).run O
      let rs := ansRoots O out.μM P
      let z := (selectRootP P out.embK θ_app thresh rs).run O
      let wList := out.roots.map fun c => hornerR P c z
      let invLabs := a.map fun z_a => (nearestIdxP z_a wList).run O
      assembleRel a.length out (out.perms.take b) invLabs := by
  unfold landauLabRelP
  rw [Prog.run_bind]
  change (match ansLandau O K g b with
    | none => pure none
    | some out => _ : GProg (Option (List (Equiv.Perm (Fin a.length))))).run O = _
  rw [h]
  simp only [Prog.run_bind, Prog.run_mapM, Prog.run_pure']
  rfl

theorem assembleRel_eq {n : ℕ} (out : LandauOut) (perms : List (Equiv.Perm (Fin out.roots.length)))
    (invLabs : List ℕ) (lam : Fin out.roots.length ≃ Fin n)
    (hlabs : ∀ i : Fin n, invLabs.getD i 0 = (lam.symm i : ℕ)) :
    assembleRel n out perms invLabs = some (perms.map fun π => lam.permCongr π) := by
  have h : out.roots.length = n := by simpa using Fintype.card_congr lam
  have hfun : (fun i : Fin n => (⟨invLabs.getD i 0 % n, by
        have := i.isLt; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) this)⟩ : Fin n)) =
      fun i => (finCongr h) (lam.symm i) := by
    funext i
    apply Fin.ext
    have hi := hlabs i
    have hmod : (lam.symm i : ℕ) < n := by
      have := (lam.symm i).isLt; omega
    simp only [hi, Nat.mod_eq_of_lt hmod]
    rfl
  have hb : Function.Bijective (fun i : Fin n => (⟨invLabs.getD i 0 % n, by
      have := i.isLt; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) this)⟩ : Fin n)) := by
    rw [hfun]
    exact (finCongr h).bijective.comp lam.symm.bijective
  unfold assembleRel
  simp only [h, ↓reduceDIte, hb]
  congr 1
  refine List.map_congr_left fun π _ => ?_
  apply Equiv.Perm.ext; intro x
  set σ := fun i : Fin n => (⟨invLabs.getD i 0 % n, by
    have := i.isLt; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) this)⟩ : Fin n)
  have hσ_eq : ∀ i : Fin n, σ i = (finCongr h) (lam.symm i) := fun i => congrFun hfun i
  have hbij_eq : bijEquiv σ hb = lam.symm.trans (finCongr h) := by
    ext i; exact congrArg Fin.val (hσ_eq i)
  have hsymm_eq : (bijEquiv σ hb).symm = (finCongr h).symm.trans lam := by
    rw [hbij_eq]; rfl
  change ((bijEquiv σ hb).symm.permCongr ((finCongr h).permCongr π)) x = lam.permCongr π x
  rw [Equiv.permCongr_apply, Equiv.permCongr_apply, hsymm_eq]
  simp

private theorem landau_rel_approx (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (out : LandauOut)
    (hμm : out.μM.Monic) (c : List ℚ) (hc : listSize c ≤ landauOutSize out)
    (z : ℚ × ℚ) {ρ' : ℂ} (hρ : ρ' ∈ (fQ out.μM).rootSet ℂ)
    (hz : ‖toC z - ρ'‖ < (2 : ℝ) ^ (-(lanPrecRel K g a out : ℤ))) :
    ‖toC (hornerR (lanPrecRel K g a out) c z) - aeval ρ' (listToPoly c)‖ ≤
      ((2 : ℝ) ^ (max ((polySize K.μ + 1) * K.μ.natDegree ^ 2 + 4) (relMatchExp K g a + 2)))⁻¹ / 8 := by
  set L₀ := landauOutSize out
  set P := lanPrecRel K g a out
  set P_res := max ((polySize K.μ + 1) * K.μ.natDegree ^ 2 + 4) (relMatchExp K g a + 2)
  set s' := polySize out.μM
  set R : ℝ := 2 ^ (s' + 1)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hρR : ‖ρ'‖ ≤ 2 ^ s' := norm_root_le hμm hρ
  have hzR : ‖toC z‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' (toC z) ρ'
    have h2 : (2 : ℝ) ^ s' + 1 ≤ R := by
      have : (1 : ℝ) ≤ 2 ^ s' := one_le_pow₀ (by norm_num)
      simp only [R, pow_succ]; linarith
    have hεP : (2 : ℝ) ^ (-(P : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    linarith
  have herr := hornerR_err P c z ρ' hR (hρR.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    hzR hz.le (by positivity)
  refine herr.trans ?_
  have hA := absSum_le_two_pow c
  have hlen := length_le_listSize c
  have hs' : s' ≤ L₀ := polySize_μM_le out
  set ε : ℝ := (2 : ℝ) ^ (-(P : ℤ))
  have hε0 : 0 ≤ ε := by positivity
  have h1 : (c.length : ℝ) ≤ 2 ^ L₀ := by
    have : (c.length : ℝ) ≤ 2 ^ c.length := by exact_mod_cast Nat.lt_two_pow_self.le
    exact this.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h2 : R ^ c.length ≤ 2 ^ ((L₀ + 1) * L₀) := by
    simp only [R]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) (by omega))
  have h3 : ε + ε * absSum c ≤ ε * 2 ^ (L₀ + 1) := by
    have : absSum c ≤ 2 ^ L₀ := hA.trans (pow_le_pow_right₀ (by norm_num) hc)
    have h1' : (1 : ℝ) ≤ 2 ^ L₀ := one_le_pow₀ (by norm_num)
    rw [pow_succ]; nlinarith
  have hprod : (c.length : ℝ) * R ^ c.length * (ε + ε * absSum c) ≤
      2 ^ L₀ * 2 ^ ((L₀ + 1) * L₀) * (ε * 2 ^ (L₀ + 1)) := by
    have := absSum_nonneg c
    have : 0 ≤ ε + ε * absSum c := by positivity
    gcongr
  refine hprod.trans (le_of_eq ?_)
  have hP : P = (L₀ * L₀ + 3 * L₀ + 1) + (P_res + 3) := by
    simp only [P, lanPrecRel, L₀, P_res]; ring
  simp only [ε]
  rw [hP, zpow_neg, zpow_natCast]
  have hexp : L₀ * L₀ + 3 * L₀ + 1 = L₀ + (L₀ + 1) * L₀ + (L₀ + 1) := by ring
  rw [pow_add, hexp, pow_add, pow_add, pow_add (2 : ℝ) P_res 3]
  field_simp
  norm_num

private theorem quarter_pow_cast_rel (K : ℕ) : (((1 / 4 : ℚ) ^ K : ℚ) : ℝ) = (((2 : ℝ) ^ K)⁻¹) ^ 2 := by
  push_cast; rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [one_div, inv_pow]

theorem landauLabRel_spec (hO : Level0Spec O) {K : NFData} {g : NFPoly} {a : List (ℚ × ℚ)}
    {b : ℕ} {e : Fin a.length ≃ (g.toK K).rootSet ℂ}
    (hK : K.Valid) (hsep : (g.toK K).Separable) (hl : LabelledBy (g.toK K) a e) (hb : 1 ≤ b) :
    (Nat.card (g.toK K).Gal ≤ b →
      ∃ gens, (landauLabRelP K g a b).run O = some gens ∧
        genGroup gens = galPermGroup (g.toK K) ℂ e) ∧
    (b < Nat.card (g.toK K).Gal → (landauLabRelP K g a b).run O = none) := by
  obtain ⟨hL1, hL2⟩ := hO.landau K g b hK hsep hb
  refine ⟨fun hle => ?_, fun hlt => run_landauLabRelP_none (hL2 hlt)⟩
  obtain ⟨out, hout, hspec⟩ := hL1 hle
  have hspec' := hspec
  obtain ⟨hμm, hμi, φ, hφemb, hφrange, e_out, he_out, hnd, hperm⟩ := hspec'
  have hirrμ : Irreducible (fQ out.μM) := irreducible_map_rat hμm.isPrimitive hμi
  have hsepμ : (fQ out.μM).Separable := hirrμ.separable
  have hirrK : Irreducible (fQ K.μ) := irreducible_map_rat hK.1.isPrimitive hK.2.1
  have hsepK : (fQ K.μ).Separable := hirrK.separable
  set S_K := (polySize K.μ + 1) * K.μ.natDegree ^ 2
  set P_K := S_K + 4
  set M_K := relMatchExp K g a
  set P_res := max P_K (M_K + 2)
  set P := lanPrecRel K g a out
  set rs := ansRoots O out.μM P
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : Fin rs.length ≃ (fQ out.μM).rootSet ℂ,
      ∀ i, ‖toC (rs.get i) - e₂ i‖ < (2 : ℝ) ^ (-(P : ℤ)) := hO.pan out.μM P hμm hsepμ
  set θ_app := (approxNFGenP K P_K).run O
  have hθ_app : ‖toC θ_app - K.gen‖ < (2 : ℝ) ^ (-(P_K : ℤ)) := approxNFGen_spec hO hK P_K
  set thresh : ℚ := (1 / 4 : ℚ) ^ (S_K + 3)
  have hex_root : ∃ z ∈ rs, distSq (hornerR P out.embK z) θ_app ≤ thresh := by
    have : Fact (Irreducible (fQ out.μM)) := ⟨hirrμ⟩
    set ρ₀ : ℂ := φ (AdjoinRoot.root (fQ out.μM))
    have hρ₀_root : ρ₀ ∈ (fQ out.μM).rootSet ℂ := by
      rw [mem_rootSet_of_ne hirrμ.ne_zero]
      have h0 : aeval (AdjoinRoot.root (fQ out.μM)) (fQ out.μM) = 0 := by
        erw [AdjoinRoot.aeval_eq]
        exact AdjoinRoot.mk_self
      rw [show ρ₀ = φ (AdjoinRoot.root (fQ out.μM)) from rfl, Polynomial.aeval_algHom_apply,
        h0, map_zero]
    have hρ₀_fix : aeval ρ₀ (listToPoly out.embK) = K.gen := by
      have hmk_eval : ∀ c : List ℚ,
          aeval (AdjoinRoot.root (fQ out.μM)) (listToPoly c) = mElt out.μM c := by
        intro c
        induction c with
        | nil => simp [listToPoly, mElt]
        | cons q c ih =>
          simp only [listToPoly, map_add, map_mul, aeval_C, aeval_X, ih, mElt]
          rfl
      rw [← hφemb, show ρ₀ = φ (AdjoinRoot.root (fQ out.μM)) from rfl,
        Polynomial.aeval_algHom_apply, hmk_eval]
    set i₀ := e₂.symm ⟨ρ₀, hρ₀_root⟩
    set z₀ := rs.get i₀
    refine ⟨z₀, List.get_mem rs i₀, ?_⟩
    have hz₀ : ‖toC z₀ - ρ₀‖ < (2 : ℝ) ^ (-(P : ℤ)) := by
      have := he₂ i₀
      rwa [Equiv.apply_symm_apply] at this
    have hemb_sz : listSize out.embK ≤ landauOutSize out := by
      unfold landauOutSize; omega
    have happ := landau_rel_approx K g a out hμm out.embK hemb_sz z₀ hρ₀_root hz₀
    rw [hρ₀_fix] at happ
    have hPK_le : P_K ≤ P_res := le_max_left _ _
    have hpow1 : ((2 : ℝ) ^ P_res)⁻¹ / 8 ≤ ((2 : ℝ) ^ P_K)⁻¹ / 8 := by
      have : (2 : ℝ) ^ P_K ≤ (2 : ℝ) ^ P_res := pow_le_pow_right₀ (by norm_num) hPK_le
      gcongr
    have htri : ‖toC (hornerR P out.embK z₀) - toC θ_app‖ < (2 : ℝ) ^ (-(S_K + 3 : ℤ)) := by
      have h1 : ‖toC (hornerR P out.embK z₀) - toC θ_app‖ ≤
          ‖toC (hornerR P out.embK z₀) - K.gen‖ + ‖toC θ_app - K.gen‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (toC (hornerR P out.embK z₀)) K.gen (toC θ_app)
        rw [norm_sub_rev K.gen (toC θ_app)] at this
        exact this
      have h2 : (2 : ℝ) ^ (-(P_K : ℤ)) = ((2 : ℝ) ^ P_K)⁻¹ := by rw [zpow_neg, zpow_natCast]
      have h3 : (2 : ℝ) ^ (-(S_K + 3 : ℤ)) = 2 * ((2 : ℝ) ^ P_K)⁻¹ := by
        rw [show (-(S_K + 3 : ℤ)) = -((S_K + 3 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
        have : P_K = (S_K + 3) + 1 := by simp [P_K]
        rw [this, pow_succ, mul_inv]
        ring
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ P_K)⁻¹ := by positivity
      linarith
    rw [← Rat.cast_le (K := ℝ), distSq_cast]
    have hth_cast : ((thresh : ℚ) : ℝ) = ((2 : ℝ) ^ (-(S_K + 3 : ℤ))) ^ 2 := by
      rw [quarter_pow_cast_rel, show (-(S_K + 3 : ℤ)) = -((S_K + 3 : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast]
    rw [hth_cast]
    exact (pow_lt_pow_left₀ htri (norm_nonneg _) two_ne_zero).le
  set z := (selectRootP P out.embK θ_app thresh rs).run O
  have hz_spec := selectRootP_spec hO P out.embK θ_app thresh rs hex_root
  change z ∈ rs ∧ distSq (hornerR P out.embK z) θ_app ≤ thresh at hz_spec
  obtain ⟨iz, hiz⟩ := List.mem_iff_get.1 hz_spec.1
  set ρ' : ℂ := ((e₂ iz : (fQ out.μM).rootSet ℂ) : ℂ)
  have hρ' : ρ' ∈ (fQ out.μM).rootSet ℂ := (e₂ iz).2
  have hρ'_eval : aeval ρ' (fQ out.μM) = 0 := ((mem_rootSet).1 hρ').2
  have hz_close : ‖toC z - ρ'‖ < (2 : ℝ) ^ (-(P : ℤ)) := by
    rw [← hiz]; exact he₂ iz
  have hfix : aeval ρ' (listToPoly out.embK) = K.gen := by
    have : Fact (Irreducible (fQ out.μM)) := ⟨hirrμ⟩
    have hρ2 : (fQ out.μM).eval₂ (Algebra.ofId ℚ ℂ : ℚ →ₐ[ℚ] ℂ) ρ' = 0 := by
      rw [← hρ'_eval, aeval_def]; rfl
    let φ' : AdjoinRoot (fQ out.μM) →ₐ[ℚ] ℂ :=
      AdjoinRoot.liftAlgHom (fQ out.μM) (Algebra.ofId ℚ ℂ) ρ' hρ2
    have hconj_root : aeval ρ' (listToPoly out.embK) ∈ (fQ K.μ).rootSet ℂ := by
      have h0 : φ (aeval (mElt out.μM out.embK) (fQ K.μ)) = 0 := by
        rw [← Polynomial.aeval_algHom_apply, hφemb]
        exact (mem_rootSet.1 (K.gen_isRoot hK)).2
      have h0M : aeval (mElt out.μM out.embK) (fQ K.μ) = 0 := φ.injective (by simpa using h0)
      have h0' : aeval (φ' (mElt out.μM out.embK)) (fQ K.μ) = 0 := by
        rw [Polynomial.aeval_algHom_apply, h0M, map_zero]
      have hφ'e : φ' (mElt out.μM out.embK) = aeval ρ' (listToPoly out.embK) := by
        simp only [φ', mElt]
        erw [AdjoinRoot.liftAlgHom_mk]
      rw [hφ'e] at h0'
      exact (mem_rootSet_of_ne hirrK.ne_zero).2 h0'
    by_contra hne
    have hsep_K := rootSep hK.1 hsepK (K.gen_isRoot hK) hconj_root (Ne.symm hne)
    have hemb_sz : listSize out.embK ≤ landauOutSize out := by unfold landauOutSize; omega
    have happ := landau_rel_approx K g a out hμm out.embK hemb_sz z hρ' hz_close
    have hPK_le : P_K ≤ P_res := le_max_left _ _
    have hpow1 : ((2 : ℝ) ^ P_res)⁻¹ / 8 ≤ ((2 : ℝ) ^ P_K)⁻¹ / 8 := by
      have : (2 : ℝ) ^ P_K ≤ (2 : ℝ) ^ P_res := pow_le_pow_right₀ (by norm_num) hPK_le
      gcongr
    have h1 : ‖toC (hornerR P out.embK z) - aeval ρ' (listToPoly out.embK)‖ ≤
        ((2 : ℝ) ^ S_K)⁻¹ / 128 := by
      have h16 : (2 : ℝ) ^ P_K = (2 : ℝ) ^ S_K * 16 := by
        simp only [P_K, pow_add]; norm_num
      rw [h16, mul_inv] at hpow1
      linarith
    have h2 : ‖toC θ_app - K.gen‖ < ((2 : ℝ) ^ S_K)⁻¹ / 16 := by
      have h16 : (2 : ℝ) ^ P_K = (2 : ℝ) ^ S_K * 16 := by
        simp only [P_K, pow_add]; norm_num
      rw [zpow_neg, zpow_natCast, h16, mul_inv] at hθ_app
      linarith
    have htri : ((2 : ℝ) ^ S_K)⁻¹ / 2 < ‖toC (hornerR P out.embK z) - toC θ_app‖ := by
      have h_eq : K.gen - aeval ρ' (listToPoly out.embK) =
          (K.gen - toC θ_app) + (toC θ_app - toC (hornerR P out.embK z)) +
            (toC (hornerR P out.embK z) - aeval ρ' (listToPoly out.embK)) := by ring
      have hle : ‖K.gen - aeval ρ' (listToPoly out.embK)‖ ≤
          ‖toC θ_app - K.gen‖ + ‖toC (hornerR P out.embK z) - toC θ_app‖ +
            ‖toC (hornerR P out.embK z) - aeval ρ' (listToPoly out.embK)‖ := by
        rw [h_eq]
        calc ‖(K.gen - toC θ_app) + (toC θ_app - toC (hornerR P out.embK z)) +
              (toC (hornerR P out.embK z) - aeval ρ' (listToPoly out.embK))‖
            ≤ ‖(K.gen - toC θ_app) + (toC θ_app - toC (hornerR P out.embK z))‖ +
              ‖toC (hornerR P out.embK z) - aeval ρ' (listToPoly out.embK)‖ := norm_add_le _ _
          _ ≤ (‖K.gen - toC θ_app‖ + ‖toC θ_app - toC (hornerR P out.embK z)‖) +
              ‖toC (hornerR P out.embK z) - aeval ρ' (listToPoly out.embK)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ = _ := by
            rw [norm_sub_rev K.gen (toC θ_app), norm_sub_rev (toC θ_app) (toC (hornerR P out.embK z))]
      change ((2 : ℝ) ^ S_K)⁻¹ ≤ _ at hsep_K
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ S_K)⁻¹ := by positivity
      linarith
    have hsq : ((2 : ℝ) ^ (S_K + 3))⁻¹ < ‖toC (hornerR P out.embK z) - toC θ_app‖ := by
      have h8 : ((2 : ℝ) ^ (S_K + 3) : ℝ)⁻¹ = ((2 : ℝ) ^ S_K)⁻¹ / 8 := by
        rw [pow_add, mul_inv]; norm_num; ring
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ S_K)⁻¹ := by positivity
      linarith
    have hle_th : distSq (hornerR P out.embK z) θ_app ≤ thresh := hz_spec.2
    rw [← Rat.cast_le (K := ℝ), distSq_cast, quarter_pow_cast_rel] at hle_th
    have hlt_th : (((2 : ℝ) ^ (S_K + 3))⁻¹) ^ 2 < ‖toC (hornerR P out.embK z) - toC θ_app‖ ^ 2 :=
      pow_lt_pow_left₀ hsq (by positivity) two_ne_zero
    linarith
  obtain ⟨lam, hlam, hmem⟩ := landau_labels_rel hsep e hspec ρ' hρ'_eval hfix
  have hcard : out.roots.length = a.length := by simpa using Fintype.card_congr lam
  set wList := out.roots.map fun c => hornerR P c z
  have happrox_r : ∀ r : Fin out.roots.length,
      ‖toC (wList.getD r (0, 0)) - (e (lam r) : ℂ)‖ ≤ ((2 : ℝ) ^ (M_K + 2))⁻¹ / 8 := fun r => by
    have hget : wList.getD r (0, 0) = hornerR P (out.roots.get r) z := by
      simp [wList]
    rw [hget, hlam r]
    have h1 := landau_rel_approx K g a out hμm (out.roots.get r) (listSize_root_le out r) z hρ' hz_close
    have hMK_le : M_K + 2 ≤ P_res := le_max_right _ _
    have hpow : ((2 : ℝ) ^ P_res)⁻¹ / 8 ≤ ((2 : ℝ) ^ (M_K + 2))⁻¹ / 8 := by
      have : (2 : ℝ) ^ (M_K + 2) ≤ (2 : ℝ) ^ P_res := pow_le_pow_right₀ (by norm_num) hMK_le
      gcongr
    exact h1.trans hpow
  have hinvLabs : ∀ i : Fin a.length,
      (a.map fun z_a => (nearestIdxP z_a wList).run O).getD i 0 = (lam.symm i : ℕ) := by
    intro i
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, run_nearestIdxP hO]
    have hi_lt : (i : ℕ) < a.length := i.isLt
    have hpos_r : 0 < out.roots.length := by omega
    have hne_w : wList ≠ [] := List.ne_nil_of_length_pos (by simp [wList, hpos_r])
    set r₀ : Fin out.roots.length := lam.symm i
    have hlam_r₀ : lam r₀ = i := Equiv.apply_symm_apply lam i
    refine nearestIdx_unique hne_w (r₀ := r₀) (by simp [wList]) ?_
    intro k hk hne_k
    have hk' : k < out.roots.length := by simp only [wList, List.length_map] at hk; exact hk
    set rk : Fin out.roots.length := ⟨k, hk'⟩
    have hne_rk : lam rk ≠ i := fun h => hne_k (by
      have := congrArg lam.symm h
      rw [Equiv.symm_apply_apply, ← hlam_r₀, Equiv.symm_apply_apply] at this
      exact congrArg Fin.val this)
    have hlt := hl.2 i (lam rk) hne_rk.symm
    have hmarg := rel_dist_margin hK hsep a i (e i).2 (e (lam rk)).2 hlt
    have he₁ := happrox_r r₀
    rw [hlam_r₀] at he₁
    have he₂ := happrox_r rk
    have h32 : ((2 : ℝ) ^ (M_K + 2))⁻¹ / 8 = ((2 : ℝ) ^ M_K)⁻¹ / 32 := by
      rw [pow_add, mul_inv]; norm_num; ring
    rw [h32] at he₁ he₂
    have t1 : ‖toC (a.getD i (0, 0)) - toC (wList.getD r₀ (0, 0))‖ ≤
        ‖toC (a.getD i (0, 0)) - e i‖ + ((2 : ℝ) ^ M_K)⁻¹ / 32 := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC (a.getD i (0, 0))) (e i : ℂ)
        (toC (wList.getD r₀ (0, 0)))
      rw [norm_sub_rev (e i : ℂ)] at this
      linarith
    have t2 : ‖toC (a.getD i (0, 0)) - e (lam rk)‖ - ((2 : ℝ) ^ M_K)⁻¹ / 32 ≤
        ‖toC (a.getD i (0, 0)) - toC (wList.getD rk (0, 0))‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC (a.getD i (0, 0)))
        (toC (wList.getD rk (0, 0))) (e (lam rk) : ℂ)
      linarith
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ M_K)⁻¹ := by positivity
    have hlt_norm : ‖toC (a.getD i (0, 0)) - toC (wList.getD r₀ (0, 0))‖ <
        ‖toC (a.getD i (0, 0)) - toC (wList.getD rk (0, 0))‖ := by
      change ((2 : ℝ) ^ M_K)⁻¹ ≤ _ at hmarg
      linarith
    rw [← List.getD_eq_getElem _ _ i.isLt, ← Rat.cast_lt (K := ℝ), distSq_cast, distSq_cast]
    exact pow_lt_pow_left₀ hlt_norm (norm_nonneg _) two_ne_zero
  have hperms_nd : (out.perms.map lam.permCongr).Nodup := hnd.map lam.permCongr.injective
  have hperms_mem : ∀ π, π ∈ out.perms.map lam.permCongr ↔ π ∈ galPermGroup (g.toK K) ℂ e := by
    intro π
    constructor
    · rintro hπ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hπ
      exact (hmem σ).1 hσ
    · intro hπ
      refine List.mem_map.2 ⟨lam.permCongr.symm π, (hmem _).2 ?_, Equiv.apply_symm_apply _ _⟩
      rwa [Equiv.apply_symm_apply]
  have hlen : out.perms.length ≤ b := by
    have hcardG := (genGroup_eq_and_card_of_elements hperms_nd hperms_mem).2
    rw [List.length_map] at hcardG
    have hgal_eq : Nat.card (galPermGroup (g.toK K) ℂ e) = Nat.card (g.toK K).Gal :=
      Nat.card_congr (galPermGroupEquiv (g.toK K) ℂ e).symm.toEquiv
    omega
  rw [run_landauLabRelP_some hout]
  dsimp only
  rw [run_powQP hO, List.take_of_length_le hlen, assembleRel_eq out out.perms _ lam hinvLabs]
  exact ⟨_, rfl, (genGroup_eq_and_card_of_elements hperms_nd hperms_mem).1⟩

end Correct

/-! ### Cost of `landauLabRelP` and the `IsLandauLabRelAlg` contract -/

section Cost

variable {O : GOracle}

theorem landauLabRel_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ K g a b, (landauLabRelP K g a b).cost O ≤
      C * (b + K.size + g.size + approxListSize a + 2) ^ C := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  obtain ⟨C₁, hC₁⟩ := approxNFGen_size_cost hO ⟨KA, hKA⟩
  let SKB : ℕ → ℕ := fun Y => (Y + 1) * Y ^ 2
  let PKB : ℕ → ℕ := fun Y => SKB Y + 4
  let MCB : ℕ → ℕ := fun Y => 2 * (Y + Y) + (Y + Y) ^ 2
  let MCB2 : ℕ → ℕ := fun Y => 2 * (Y * Y) ^ 4 + 1
  let TB : ℕ → ℕ := fun Y => Y + (Y + Y) + MCB Y + MCB Y * (Y + Y) + 1
  let BEB : ℕ → ℕ := fun Y => 2 * MCB Y * (Y + Y) + 4 * TB Y + 5
  let MB : ℕ → ℕ := fun Y => (BEB Y + 1) * MCB2 Y ^ 2 + 2 * MCB Y * (Y + Y) + 2 * Y + TB Y + 4
  let LB : ℕ → ℕ := fun Y => KA * (Y + 2) ^ KA
  let PB : ℕ → ℕ := fun Y => LB Y * LB Y + 3 * LB Y + 1 + (PKB Y + MB Y + 2) + 3
  let QAB : ℕ → ℕ := fun Y => LB Y + PB Y
  let RSB : ℕ → ℕ := fun Y => KA * (QAB Y + 2) ^ KA
  let θB : ℕ → ℕ := fun Y => C₁ * (Y + PKB Y + 2) ^ C₁
  let HB_sel : ℕ → ℕ := fun Y => 2 * (LB Y + 1 + (RSB Y + 1) * LB Y + 2 * PB Y + 4)
  let ZB : ℕ → ℕ := fun Y => RSB Y + 6
  let WB : ℕ → ℕ := fun Y => 2 * (LB Y + 1 + (ZB Y + 1) * LB Y + 2 * PB Y + 4)
  let SelSize : ℕ → ℕ := fun Y => max 1 (8 * (HB_sel Y + θB Y) + (4 * (SKB Y + 3) + 4))
  let G : ℕ → ℕ := fun Y =>
    K₀ * (Y + 2) ^ K₀ +
    ((Y + LB Y) * (K₀ * 3 ^ K₀) +
     θB Y +
     (SKB Y + 3) * (K₀ * ((SKB Y + 4) * 6 + 4 + 2) ^ K₀) +
     K₀ * (QAB Y + 2) ^ K₀ +
     (RSB Y * LB Y + RSB Y * 6) * (K₀ * (SelSize Y + 2) ^ K₀) +
     (LB Y * LB Y) * (K₀ * 3 ^ K₀) +
     Y * ((5 + 6 * LB Y) * (K₀ * (16 * (Y + (WB Y + 6)) + 2) ^ K₀)) +
     (Y * Y + Y ^ 2) * (K₀ * 3 ^ K₀))
  have hSKB : PolyB SKB := polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_pow polyB_id 2)
  have hPKB : PolyB PKB := polyB_add hSKB (polyB_const 4)
  have h2Y : PolyB fun Y => Y + Y := polyB_add polyB_id polyB_id
  have hMCB : PolyB MCB := polyB_add (polyB_mul (polyB_const 2) h2Y) (polyB_pow h2Y 2)
  have hMCB2 : PolyB MCB2 := polyB_add (polyB_mul (polyB_const 2) (polyB_pow (polyB_mul polyB_id polyB_id) 4)) (polyB_const 1)
  have hTB : PolyB TB := polyB_add (polyB_add (polyB_add (polyB_add polyB_id h2Y) hMCB) (polyB_mul hMCB h2Y)) (polyB_const 1)
  have hBEB : PolyB BEB := polyB_add (polyB_add (polyB_mul (polyB_mul (polyB_const 2) hMCB) h2Y) (polyB_mul (polyB_const 4) hTB)) (polyB_const 5)
  have hMB : PolyB MB := polyB_add (polyB_add (polyB_add (polyB_add (polyB_mul (polyB_add hBEB (polyB_const 1)) (polyB_pow hMCB2 2)) (polyB_mul (polyB_mul (polyB_const 2) hMCB) h2Y)) (polyB_mul (polyB_const 2) polyB_id)) hTB) (polyB_const 4)
  have hLB : PolyB LB := polyB_mul (polyB_const KA) (polyB_pow (polyB_add polyB_id (polyB_const 2)) KA)
  have hPB : PolyB PB := polyB_add (polyB_add (polyB_add (polyB_add (polyB_mul hLB hLB) (polyB_mul (polyB_const 3) hLB)) (polyB_const 1)) (polyB_add (polyB_add hPKB hMB) (polyB_const 2))) (polyB_const 3)
  have hQAB : PolyB QAB := polyB_add hLB hPB
  have hRSB : PolyB RSB := polyB_mul (polyB_const KA) (polyB_pow (polyB_add hQAB (polyB_const 2)) KA)
  have hθB : PolyB θB := polyB_mul (polyB_const C₁) (polyB_pow (polyB_add (polyB_add polyB_id hPKB) (polyB_const 2)) C₁)
  have hHB_sel : PolyB HB_sel := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add (polyB_add hLB (polyB_const 1)) (polyB_mul (polyB_add hRSB (polyB_const 1)) hLB)) (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))
  have hZB : PolyB ZB := polyB_add hRSB (polyB_const 6)
  have hWB : PolyB WB := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add (polyB_add hLB (polyB_const 1)) (polyB_mul (polyB_add hZB (polyB_const 1)) hLB)) (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))
  have hSelSize : PolyB SelSize := polyB_mono (polyB_add (polyB_const 1) (polyB_add (polyB_mul (polyB_const 8) (polyB_add hHB_sel hθB)) (polyB_add (polyB_mul (polyB_const 4) (polyB_add hSKB (polyB_const 3))) (polyB_const 4)))) (fun _ => Nat.max_le.2 ⟨by omega, by omega⟩)
  have hG : PolyB G := polyB_add
    (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₀))
    (polyB_add
      (polyB_add
        (polyB_add
          (polyB_add
            (polyB_add
              (polyB_add
                (polyB_add
                  (polyB_mul (polyB_add polyB_id hLB) (polyB_const _))
                  hθB)
                (polyB_mul (polyB_add hSKB (polyB_const 3)) (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_add hSKB (polyB_const 4)) (polyB_const 6)) (polyB_const 4)) (polyB_const 2)) K₀))))
              (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hQAB (polyB_const 2)) K₀)))
            (polyB_mul (polyB_add (polyB_mul hRSB hLB) (polyB_mul hRSB (polyB_const 6))) (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hSelSize (polyB_const 2)) K₀))))
          (polyB_mul (polyB_mul hLB hLB) (polyB_const _)))
        (polyB_mul polyB_id (polyB_mul (polyB_add (polyB_const 5) (polyB_mul (polyB_const 6) hLB)) (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_mul (polyB_const 16) (polyB_add polyB_id (polyB_add hWB (polyB_const 6)))) (polyB_const 2)) K₀)))))
      (polyB_mul (polyB_add (polyB_mul polyB_id polyB_id) (polyB_pow polyB_id 2)) (polyB_const _)))
  obtain ⟨C, hC⟩ := hG
  refine ⟨C, fun K g a b => le_trans ?_ (hC (b + K.size + g.size + approxListSize a))⟩
  set Y := b + K.size + g.size + approxListSize a
  have hc1 : (landauQ K g b).cost O ≤ K₀ * (Y + 2) ^ K₀ := by
    change O.cost (.landau K g b) + 0 ≤ _
    rw [add_zero]
    exact (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [Query.size]; omega) _))
  unfold landauLabRelP
  rw [Prog.cost_bind]
  change (landauQ K g b).cost O + (match ansLandau O K g b with
    | none => pure none
    | some out => _ : GProg (Option (List (Equiv.Perm (Fin a.length))))).cost O ≤ G Y
  cases hL : ansLandau O K g b with
  | none =>
    simp only [Prog.cost_pure', add_zero, G]
    omega
  | some out =>
    simp only
    set lsz := landauOutSize out
    have hlsz : lsz ≤ LB Y := by
      have h := hKA (.landau K g b)
      have hans : ansSize (.landau K g b) (O.ans (.landau K g b)) = lsz := by
        change ansSize (.landau K g b) (ansLandau O K g b) = lsz
        rw [hL]; rfl
      rw [hans] at h
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [Query.size]; omega) _))
    have hμK : polySize K.μ ≤ Y := by simp only [Y, NFData.size]; omega
    have hdegK : K.μ.natDegree ≤ Y := (natDegree_le_polySize K.μ).trans hμK
    have hglen : g.length ≤ Y := by
      have : g.length ≤ g.size := by
        unfold NFPoly.size
        have : ∀ c ∈ g, 1 ≤ listSize c := fun c _ => by unfold listSize; omega
        have := List.length_le_sum_of_one_le (g.map listSize)
          (fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact this c hc)
        rw [List.length_map] at this; omega
      omega
    have hSK : (polySize K.μ + 1) * K.μ.natDegree ^ 2 ≤ SKB Y := by
      have e1 : K.μ.natDegree ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hdegK 2
      exact Nat.mul_le_mul (by omega) e1
    have hPK : (polySize K.μ + 1) * K.μ.natDegree ^ 2 + 4 ≤ PKB Y := by simp only [PKB]; omega
    have hMK : relMatchExp K g a ≤ MB Y := by
      unfold relMatchExp
      set S := K.size + g.size
      have hSY : S ≤ Y := by omega
      have hS2 : S + S ≤ Y + Y := by omega
      have hMc : 2 * S + S ^ 2 ≤ MCB Y := by
        have : S ^ 2 ≤ (Y + Y) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        simp only [MCB]; omega
      have hMc2 : 2 * (K.μ.natDegree * g.length) ^ 4 + 1 ≤ MCB2 Y := by
        have e1 : K.μ.natDegree * g.length ≤ Y * Y := Nat.mul_le_mul hdegK hglen
        have e2 : (K.μ.natDegree * g.length) ^ 4 ≤ (Y * Y) ^ 4 := Nat.pow_le_pow_left e1 4
        simp only [MCB2]; omega
      have hT : approxListSize a + S + (2 * S + S ^ 2) + (2 * S + S ^ 2) * S + 1 ≤ TB Y := by
        have e1 : (2 * S + S ^ 2) * S ≤ MCB Y * (Y + Y) := Nat.mul_le_mul hMc (by omega)
        simp only [TB]; omega
      have hB : 2 * (2 * S + S ^ 2) * S + 4 * (approxListSize a + S + (2 * S + S ^ 2) +
          (2 * S + S ^ 2) * S + 1) + 5 ≤ BEB Y := by
        have e1 : 2 * (2 * S + S ^ 2) * S ≤ 2 * MCB Y * (Y + Y) := by
          rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hMc (by omega))
        simp only [BEB]; omega
      have e1 : (2 * (2 * S + S ^ 2) * S + 4 * (approxListSize a + S + (2 * S + S ^ 2) +
          (2 * S + S ^ 2) * S + 1) + 5 + 1) * (2 * (K.μ.natDegree * g.length) ^ 4 + 1) ^ 2 ≤
          (BEB Y + 1) * MCB2 Y ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hMc2 2)
      have e2 : 2 * (2 * S + S ^ 2) * S ≤ 2 * MCB Y * (Y + Y) := by
        rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hMc (by omega))
      simp only [MB]; omega
    have hP : lanPrecRel K g a out ≤ PB Y := by
      change lsz * lsz + 3 * lsz + 1 +
          max ((polySize K.μ + 1) * K.μ.natDegree ^ 2 + 4) (relMatchExp K g a + 2) + 3 ≤ PB Y
      have e1 : lsz * lsz ≤ LB Y * LB Y := Nat.mul_le_mul hlsz hlsz
      have hmax : max ((polySize K.μ + 1) * K.μ.natDegree ^ 2 + 4) (relMatchExp K g a + 2) ≤
          PKB Y + MB Y + 2 := by omega
      simp only [PB]; omega
    set P := lanPrecRel K g a out
    set S_K := (polySize K.μ + 1) * K.μ.natDegree ^ 2
    set P_K := S_K + 4
    have hc_st1 : (stepsP (K.size + g.size + approxListSize a + lsz)).cost O ≤
        (Y + LB Y) * (K₀ * 3 ^ K₀) :=
      (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨hθ_sz, hθ_cost⟩ := hC₁ K P_K
    have hθ_sz' : approxSize ((approxNFGenP K P_K).run O) ≤ θB Y :=
      hθ_sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc_θ : (approxNFGenP K P_K).cost O ≤ θB Y :=
      hθ_cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hr14 : ratSize (1 / 4 : ℚ) = 6 := by simp [ratSize, bitLen]; decide
    have hr1 : ratSize (1 : ℚ) = 4 := by simp [ratSize, bitLen]
    have hc_pow : (powQP (1 / 4) (S_K + 3)).cost O ≤
        (SKB Y + 3) * (K₀ * ((SKB Y + 4) * 6 + 4 + 2) ^ K₀) := by
      have h := cost_powQP hO hK₀ (1 / 4) (S_K + 3)
      rw [hr14, hr1] at h
      refine h.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      have := Nat.mul_le_mul_right 6 (by omega : S_K + 3 + 1 ≤ SKB Y + 4)
      omega
    have hμM : polySize out.μM ≤ lsz := polySize_μM_le out
    have hc_app : (approxP out.μM P).cost O ≤ K₀ * (QAB Y + 2) ^ K₀ := by
      change O.cost (.approxRoots out.μM P) + 0 ≤ _
      rw [add_zero]
      exact (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by simp only [Query.size, QAB]; omega) _))
    set rs := ansRoots O out.μM P
    have hrs_sz : approxListSize rs ≤ RSB Y := by
      have h := hKA (.approxRoots out.μM P)
      change approxListSize rs ≤ KA * (polySize out.μM + P + 2) ^ KA at h
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [QAB]; omega) _))
    have hrs_len : rs.length ≤ RSB Y := (length_le_approxListSize rs).trans hrs_sz
    have hemb_sz : listSize out.embK ≤ lsz := by unfold lsz landauOutSize; omega
    have hemb_len : out.embK.length ≤ lsz := (length_le_listSize out.embK).trans hemb_sz
    set θ_app := (approxNFGenP K P_K).run O
    set thresh := (powQP (1 / 4) (S_K + 3)).run O
    have hthresh_val : thresh = (1 / 4 : ℚ) ^ (S_K + 3) := run_powQP hO _ _
    have hthresh_sz : ratSize thresh ≤ 4 * (SKB Y + 3) + 4 := by
      rw [hthresh_val]
      have := ratSize_quarter_pow (S_K + 3)
      omega
    have hHB_sel : ∀ w ∈ rs, approxSize (hornerR P out.embK w) ≤ HB_sel Y := by
      intro w hw
      have hw_sz := (approxSize_le_of_mem hw).trans hrs_sz
      have hsz := approxSize_hornerR_le P out.embK w
      have e1 : (approxSize w + 1) * listSize out.embK ≤ (RSB Y + 1) * LB Y :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [HB_sel]; omega
    have hc_sel : (selectRootP P out.embK θ_app thresh rs).cost O ≤
        (RSB Y * LB Y + RSB Y * 6) * (K₀ * (SelSize Y + 2) ^ K₀) := by
      have hq := queries_selectRootP (O := O) P out.embK θ_app thresh rs
      have hq_le : (selectRootP P out.embK θ_app thresh rs).queries O ≤ RSB Y * LB Y + RSB Y * 6 := by
        have e1 : rs.length * out.embK.length ≤ RSB Y * LB Y :=
          Nat.mul_le_mul hrs_len (hemb_len.trans hlsz)
        have e2 : rs.length * 6 ≤ RSB Y * 6 := Nat.mul_le_mul_right 6 hrs_len
        omega
      have hall := allQ_selectRootP hO P out.embK θ_app thresh rs hHB_sel
      refine (cost_le_of_allQ_size O hK₀ _ (allQ_mono O (fun q hq' => ?_) _ hall)).trans
        (Nat.mul_le_mul_right _ hq_le)
      refine hq'.trans (le_trans ?_ (Nat.le_max_right _ _))
      have := Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.add_le_add_left hθ_sz' (HB_sel Y)))
        hthresh_sz
      omega
    set z_sel := (selectRootP P out.embK θ_app thresh rs).run O
    have hz_sel_sz : approxSize z_sel ≤ ZB Y := by
      rcases selectRootP_mem hO P out.embK θ_app thresh rs with hzmem | hzero
      · exact (approxSize_le_of_mem hzmem).trans (hrs_sz.trans (by simp only [ZB]; omega))
      · change z_sel = (0, 0) at hzero
        rw [hzero, approxSize_zero]; simp only [ZB]; omega
    have hc_st2 : (stepsP (out.roots.length * lsz)).cost O ≤ (LB Y * LB Y) * (K₀ * 3 ^ K₀) := by
      refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
      exact Nat.mul_le_mul ((length_roots_le out).trans hlsz) hlsz
    set wList := out.roots.map fun c => hornerR P c z_sel
    have hwList_len : wList.length ≤ LB Y := by
      simp only [wList, List.length_map]; exact (length_roots_le out).trans hlsz
    have hwList_sz : ∀ w ∈ wList, approxSize w ≤ WB Y := by
      intro w hw
      rw [List.mem_map] at hw
      obtain ⟨c, hc, rfl⟩ := hw
      obtain ⟨r, rfl⟩ := List.get_of_mem hc
      have hlc := listSize_root_le out r
      have hsz := approxSize_hornerR_le P (out.roots.get r) z_sel
      have e1 : (approxSize z_sel + 1) * listSize (out.roots.get r) ≤ (ZB Y + 1) * LB Y :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [WB]; omega
    have hc_map : (a.mapM fun z_a => nearestIdxP z_a wList).cost O ≤
        Y * ((5 + 6 * LB Y) * (K₀ * (16 * (Y + (WB Y + 6)) + 2) ^ K₀)) := by
      refine (Prog.cost_mapM_le O _ a fun z_a hza => ?_).trans
        (Nat.mul_le_mul_right _ ((length_le_approxListSize a).trans (by omega)))
      have hza_sz : approxSize z_a ≤ Y := (approxSize_le_of_mem hza).trans (by omega)
      have hq := (queries_nearestIdxP (O := O) z_a wList).trans (by omega : 5 + 6 * wList.length ≤ 5 + 6 * LB Y)
      have hall := allQ_nearestIdxP hO z_a wList hwList_sz
      refine (cost_le_of_allQ_size O hK₀ _ (allQ_mono O (fun q hq' => ?_) _ hall)).trans
        (Nat.mul_le_mul_right _ hq)
      omega
    have hc_st3 : (stepsP ((out.perms.take b).length * a.length + a.length ^ 2)).cost O ≤
        (Y * Y + Y ^ 2) * (K₀ * 3 ^ K₀) := by
      refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
      have e1 : (out.perms.take b).length ≤ Y := (List.length_take_le _ _).trans (by omega)
      have e2 : a.length ≤ Y := (length_le_approxListSize a).trans (by omega)
      have e3 := Nat.mul_le_mul e1 e2
      have e4 := Nat.pow_le_pow_left e2 2
      omega
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    change (landauQ K g b).cost O + ((stepsP (K.size + g.size + approxListSize a + lsz)).cost O +
      ((approxNFGenP K P_K).cost O + ((powQP (1 / 4) (S_K + 3)).cost O +
      ((approxP out.μM P).cost O + ((selectRootP P out.embK θ_app thresh rs).cost O +
      ((stepsP (out.roots.length * lsz)).cost O + ((a.mapM fun z_a => nearestIdxP z_a wList).cost O +
      (stepsP ((out.perms.take b).length * a.length + a.length ^ 2)).cost O))))))) ≤ G Y
    simp only [G]
    omega

/-- **Contract `IsLandauLabRelAlg`** for `landauLabRelP`. -/
theorem landauLabRelP_isLandauLabRelAlg : IsLandauLabRelAlg landauLabRelP := fun _ hO =>
  ⟨fun _ _ _ _ _ hK hsep hl hb => landauLabRel_spec hO hK hsep hl hb,
    fun hA => landauLabRel_cost hO hA⟩

end Cost

end GaloisGroups.E2E.Primitive

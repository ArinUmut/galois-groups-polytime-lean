import GaloisGroups.E2E.Primitive.ComplexA4Bridge.DispatchAlpha0
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamYSep
import GaloisGroups.E2E.Geometry.CompAff8

/-!
# Family `(L)` geometric `4`-tuple family, punctured projective lines, and power SLPs

Provides the computable geometric primitives for Family `(L)` (`ASL_a(q) ≤ G ≤ AΓL_a(q)`,
`a ≥ 3, q ≥ 3`) together with their combinatorial, SLP, and affine-coordinatization proofs:
* `powFeN`, `famLSet`, `famLFam`: `4`-tuple affine ratio sets invariant under `AGL_a(q)` whose
  parameters separate Frobenius automorphisms (`famLSet_agammaL_map`, `famLSet_inj_on_params`);
* `lineEquivB`, `canonLineRep`, `lineReps`, `linePt`: canonical representatives of all `[a]_q`
  punctured lines through the origin and cyclic enumeration `prim^r • v₀` (`lineReps_mem_iff`,
  `linePt_spec`, `linePt_inj`, `lineReps_card_mul_qm1`);
* `powVarSLP`, `powBase`: linear-size power SLPs `[1, X_v, …, X_v^{n-1}]` (`eval_powVarSLP`,
  `size_deg_powBase_le`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.OuterSubs
open scoped LinearAlgebra.Projectivization

/-! ### Computable geometric primitives and power SLPs -/

/-- Repeated multiplication in `FeN Lb bs` using `mP`, starting at `oP`. -/
def powFeN {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (c : FeN Lb bs) : ℕ → FeN Lb bs
  | 0 => Geometry.oP Lb bs (k := k)
  | r + 1 => Geometry.mP Lb bs (k := k) (powFeN Lb bs k c r) c

/-- `4`-tuples `(v₀, v₁, v₂, v₃)` with `v₀ ≠ v₁`, non-collinear `(v₀, v₁, v₂)`, and
`v₃ = v₂ + c • (v₁ - v₀)` in affine coordinates. -/
def famLSet {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (c : FeN Lb bs) : List (Fin 4 → Fin n) :=
  (List.finRange n).flatMap fun v₀ =>
    (List.finRange n).flatMap fun v₁ =>
      (List.finRange n).filterMap fun v₂ =>
        if decide (v₀ ≠ v₁) && !Lb v₀ v₁ v₂ then
          let v₃ := Geometry.labelOfA Lb bs (k := k) (fun j =>
            Geometry.aP Lb bs (k := k) (Geometry.acoord Lb bs (k := k) v₂ j)
              (Geometry.mP Lb bs (k := k) c
                (subFeN Lb bs k (Geometry.acoord Lb bs (k := k) v₁ j)
                  (Geometry.acoord Lb bs (k := k) v₀ j))))
          some ![v₀, v₁, v₂, v₃]
        else none

/-- Family of `4`-tuple sets `famLSet` indexed by nonzero base-line elements `famYNz`. -/
def famLFam {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ) :
    List (List (Fin 4 → Fin n)) :=
  (famYNz Lb bs k).map (famLSet Lb bs k)

/-- Same punctured projective line through `o`: `w = v ∨ Lb o v w`. -/
def lineEquivB {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) (o v w : Fin n) : Bool :=
  decide (w = v) || Lb o v w

/-- Canonical representative of the punctured projective line through `o` and `v`. -/
def canonLineRep {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) (o v : Fin n) : Fin n :=
  ((List.finRange n).find? fun w => decide (w ≠ o) && lineEquivB Lb o v w).getD v

/-- Canonical representatives of all `[a]_q` punctured projective lines through `o`. -/
def lineReps {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) (o : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (v ≠ o) && decide (canonLineRep Lb o v = v)

/-- The point `prim^r • v₀` on the punctured line of `v₀`. -/
def linePt {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (prim : FeN Lb bs) (v₀ : Fin n) (r : ℕ) : Fin n :=
  Geometry.labelOfA Lb bs (k := k) (fun j =>
    Geometry.mP Lb bs (k := k) (powFeN Lb bs k prim r) (Geometry.acoord Lb bs (k := k) v₀ j))

/-- Gates computing `X_v ^ (d + 1)` directly. -/
def powGates {n : ℕ} (v : Fin n) : ℕ → List (SLPGate n)
  | 0 => [.var v]
  | d + 1 => powGates v d ++ [.mul d 0]

/-- `SLP n` evaluating `X_v ^ d`. -/
def powVarSLP (n : ℕ) (v : Fin n) : ℕ → SLP n
  | 0 => ⟨[.const 1]⟩
  | d + 1 => ⟨powGates v d⟩

/-- List `[1, X_v, X_v^2, ..., X_v^(n-1)]` of `SLP n` powers at `v`. -/
def powBase (n : ℕ) (v : Fin n) : List (SLP n) :=
  (List.range n).map (powVarSLP n v)

#assert_computable powFeN famLSet famLFam lineEquivB canonLineRep lineReps linePt
  powGates powVarSLP powBase

/-! ### `Nodup`, length, and power-SLP bounds -/

lemma powFeN_spec {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n}
    {k : ℕ} {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {c : FeN Lb bs} (hc : Bse (Lb := Lb) (bs := bs) (k := k) c) (r : ℕ) :
    Bse (Lb := Lb) (bs := bs) (k := k) (powFeN Lb bs k c r) ∧
      σ (powFeN Lb bs k c r) = σ c ^ r := by
  induction r with
  | zero => simp [powFeN, oP_base D, σ_oP D]
  | succ r ih =>
    simp only [powFeN]
    refine ⟨mP_base D ih.1 hc, ?_⟩
    rw [σ_mP D ih.1 hc, ih.2, pow_succ]

lemma famLSet_nodup {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n)
    (k : ℕ) (c : FeN Lb bs) : (famLSet Lb bs k c).Nodup := by
  unfold famLSet
  refine nodup_flatMap_disjoint (List.nodup_finRange n) ?_ ?_
  · intro v₀ _
    refine nodup_flatMap_disjoint (List.nodup_finRange n) ?_ ?_
    · intro v₁ _
      refine nodup_filterMap_of_inj _ (List.nodup_finRange n) fun v₂₁ v₂₂ b h1 h2 => ?_
      split_ifs at h1; split_ifs at h2
      have h1' := Option.some.inj h1
      have h2' := Option.some.inj h2
      simpa using congrArg (fun g : Fin 4 → Fin n => g 2) (h1'.trans h2'.symm)
    · intro a₁ _ a₂ _ hne b hb₁ hb₂
      simp only [List.mem_filterMap] at hb₁ hb₂
      obtain ⟨_, _, h1⟩ := hb₁
      obtain ⟨_, _, h2⟩ := hb₂
      split_ifs at h1; split_ifs at h2
      have h1' := Option.some.inj h1
      have h2' := Option.some.inj h2
      exact hne (by simpa using congrArg (fun g : Fin 4 → Fin n => g 1) (h1'.trans h2'.symm))
  · intro a₁ _ a₂ _ hne b hb₁ hb₂
    simp only [List.mem_flatMap] at hb₁ hb₂
    obtain ⟨v₁₁, _, hv₁⟩ := hb₁
    obtain ⟨v₁₂, _, hv₂⟩ := hb₂
    simp only [List.mem_filterMap] at hv₁ hv₂
    obtain ⟨_, _, h1⟩ := hv₁
    obtain ⟨_, _, h2⟩ := hv₂
    split_ifs at h1; split_ifs at h2
    have h1' := Option.some.inj h1
    have h2' := Option.some.inj h2
    exact hne (by simpa using congrArg (fun g : Fin 4 → Fin n => g 0) (h1'.trans h2'.symm))

lemma famLSet_length_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n)
    (k : ℕ) (c : FeN Lb bs) : (famLSet Lb bs k c).length ≤ n ^ 4 := by
  have hsub : (famLSet Lb bs k c).length ≤ Fintype.card (Fin 4 → Fin n) :=
    (famLSet_nodup Lb bs k c).length_le_card
  simpa [Fintype.card_fun, Fintype.card_fin] using hsub

lemma famLFam_length_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n)
    (k : ℕ) : (famLFam Lb bs k).length ≤ 2 * n := by
  unfold famLFam
  rw [List.length_map]
  exact famYNz_length_le Lb bs k

lemma lineReps_nodup {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) (o : Fin n) :
    (lineReps Lb o).Nodup := by
  unfold lineReps
  exact (List.nodup_finRange n).filter _

lemma lineReps_length_le {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) (o : Fin n) :
    (lineReps Lb o).length ≤ n := by
  unfold lineReps
  calc ((List.finRange n).filter _).length ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange

private lemma slpScan_eval_powGates {n : ℕ} (v : Fin n) (x : Fin n → ℂ) :
    ∀ d : ℕ, (slpScan (fun vs g => g.eval x vs) (powGates v d) []).length = d + 1 ∧
      ∀ k ≤ d, (slpScan (fun vs g => g.eval x vs) (powGates v d) []).getD k 0 = (x v) ^ (k + 1)
  | 0 => by
    simp only [powGates, slpScan_cons, slpScan_nil]
    refine ⟨rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp [SLPGate.eval]
  | d + 1 => by
    obtain ⟨hlen, hget⟩ := slpScan_eval_powGates v x d
    have hap : slpScan (fun vs g => g.eval x vs) (powGates v (d + 1)) [] =
        slpScan (fun vs g => g.eval x vs) (powGates v d) [] ++
          [(SLPGate.mul d 0).eval x (slpScan (fun vs g => g.eval x vs) (powGates v d) [])] := by
      simp only [powGates, slpScan_append, slpScan_cons, slpScan_nil]
    rw [hap]
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hk' : k ≤ d := Nat.lt_succ_iff.1 hlt
      rw [List.getD, List.getElem?_append_left (by rw [hlen]; omega)]
      exact hget k hk'
    · rw [List.getD, List.getElem?_append_right (by rw [hlen])]
      have hs : ([((SLPGate.mul d 0 : SLPGate n).eval x (slpScan (fun vs g => g.eval x vs) (powGates v d) []))][0]?.getD 0) =
          (slpScan (fun vs g => g.eval x vs) (powGates v d) []).getD d 0 *
            (slpScan (fun vs g => g.eval x vs) (powGates v d) []).getD 0 0 := rfl
      rw [show d + 1 - (slpScan (fun vs g => g.eval x vs) (powGates v d) []).length = 0 by omega, hs]
      rw [hget d le_rfl, hget 0 (Nat.zero_le d)]
      ring

private lemma slpScan_deg_powGates {n : ℕ} (v : Fin n) :
    ∀ d : ℕ, (slpScan (fun ds g => g.deg ds) (powGates v d) []).length = d + 1 ∧
      ∀ k ≤ d, (slpScan (fun ds g => g.deg ds) (powGates v d) []).getD k 0 = k + 1
  | 0 => by
    simp only [powGates, slpScan_cons, slpScan_nil]
    refine ⟨rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp [SLPGate.deg]
  | d + 1 => by
    obtain ⟨hlen, hget⟩ := slpScan_deg_powGates v d
    have hap : slpScan (fun ds g => g.deg ds) (powGates v (d + 1)) [] =
        slpScan (fun ds g => g.deg ds) (powGates v d) [] ++
          [((SLPGate.mul d 0 : SLPGate n).deg (slpScan (fun ds g => g.deg ds) (powGates v d) []))] := by
      simp only [powGates, slpScan_append, slpScan_cons, slpScan_nil]
    rw [hap]
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hk' : k ≤ d := Nat.lt_succ_iff.1 hlt
      rw [List.getD, List.getElem?_append_left (by rw [hlen]; omega)]
      exact hget k hk'
    · rw [List.getD, List.getElem?_append_right (by rw [hlen])]
      have hs : ([((SLPGate.mul d 0 : SLPGate n).deg (slpScan (fun ds g => g.deg ds) (powGates v d) []))][0]?.getD 0) =
          (slpScan (fun ds g => g.deg ds) (powGates v d) []).getD d 0 +
            (slpScan (fun ds g => g.deg ds) (powGates v d) []).getD 0 0 := rfl
      rw [show d + 1 - (slpScan (fun ds g => g.deg ds) (powGates v d) []).length = 0 by omega, hs]
      rw [hget d le_rfl, hget 0 (Nat.zero_le d)]

private lemma getLastD_eq_getD_len {α : Type*} (l : List α) (a : α) (hl : 0 < l.length) :
    l.getLastD a = l.getD (l.length - 1) a := by
  induction l with
  | nil => simp at hl
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons y ys =>
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      have hl' : 0 < (y :: ys).length := by simp
      have ih' := ih hl'
      change (y :: ys).getLastD a = (x :: y :: ys).getD (ys.length + 1) a
      rw [ih']
      simp [List.getD]

lemma eval_powVarSLP {n : ℕ} (v : Fin n) (d : ℕ) (x : Fin n → ℂ) :
    (powVarSLP n v d).eval x = (x v) ^ d := by
  cases d with
  | zero => simp [powVarSLP, SLP.eval, SLP.values, SLPGate.eval]
  | succ d =>
    obtain ⟨hlen, hget⟩ := slpScan_eval_powGates v x d
    have hlt : 0 < (slpScan (fun vs g => g.eval x vs) (powGates v d) []).length := by omega
    change (slpScan (fun vs g => g.eval x vs) (powGates v d) []).getLastD 0 = (x v) ^ (d + 1)
    rw [getLastD_eq_getD_len _ 0 hlt, hlen]
    simpa using hget d le_rfl

lemma relabel_powGates {n : ℕ} (s : Perm (Fin n)) (v : Fin n) :
    ∀ d : ℕ, (powGates v d).map (SLPGate.relabel s) = powGates (s v) d
  | 0 => rfl
  | d + 1 => by
    simp only [powGates, List.map_append, List.map_singleton, relabel_powGates s v d,
      SLPGate.relabel]

lemma relabel_powVarSLP {n : ℕ} (s : Perm (Fin n)) (v : Fin n) (d : ℕ) :
    (powVarSLP n v d).relabel s = powVarSLP n (s v) d := by
  cases d with
  | zero => rfl
  | succ d => simp only [powVarSLP, SLP.relabel, relabel_powGates]

lemma relabel_powBase {n : ℕ} (s : Perm (Fin n)) (v : Fin n) :
    (powBase n v).map (·.relabel s) = powBase n (s v) := by
  simp only [powBase, List.map_map]
  exact List.map_congr_left fun d _ => relabel_powVarSLP s v d

lemma size_powVarSLP_le {n : ℕ} (v : Fin n) (d : ℕ) :
    (powVarSLP n v d).size ≤ d + 3 := by
  have hcb : ∀ m : ℕ, ((powGates v m).map SLPGate.constBits).sum = 0 ∧
      (powGates v m).length = m + 1 := by
    intro m
    induction m with
    | zero => simp [powGates, SLPGate.constBits]
    | succ m ih => simp [powGates, SLPGate.constBits, ih.1, ih.2]
  cases d with
  | zero => simp [powVarSLP, SLP.size, SLPGate.constBits, bitLen]
  | succ d =>
    simp only [powVarSLP, SLP.size, (hcb d).1, (hcb d).2]
    omega

lemma deg_powVarSLP_le {n : ℕ} (v : Fin n) (d : ℕ) :
    (powVarSLP n v d).deg ≤ max d 1 := by
  cases d with
  | zero => simp [powVarSLP, SLP.deg, SLP.degs, SLPGate.deg]
  | succ d =>
    obtain ⟨hlen, hget⟩ := slpScan_deg_powGates v d
    have hlt : ∀ z ∈ slpScan (fun ds g => g.deg ds) (powGates v d) [], z ≤ d + 1 := by
      intro z hz
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hz
      have hidx' : idx ≤ d := by omega
      have hg := hget idx hidx'
      rw [List.getD_eq_getElem _ _ (by omega)] at hg
      omega
    exact (foldr_max_le hlt).trans (le_max_left _ _)

lemma size_deg_powBase_le {n : ℕ} [NeZero n] (v : Fin n) :
    ((powBase n v).map SLP.size).sum ≤ n * (n + 3) ∧
      ((powBase n v).map SLP.deg).foldr max 0 ≤ n := by
  refine ⟨?_, foldr_max_le fun d hd => ?_⟩
  · have hsum := List.sum_le_length_nsmul ((powBase n v).map SLP.size) (n + 3) fun s hs => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hs
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hP
      have hdlt : d < n := List.mem_range.1 hd
      exact (size_powVarSLP_le v d).trans (by omega)
    simpa [powBase, List.length_map, List.length_range, smul_eq_mul] using hsum
  · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hd
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hP
    have hdlt : d < n := List.mem_range.1 hd'
    have hn1 : 1 ≤ n := NeZero.pos n
    exact (deg_powVarSLP_le v d).trans (max_le (by omega) hn1)

/-! ### Origin identification, `famLSet` equivalence, and punctured-line bijection -/

private lemma spanC_empty {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) :
    spanC Lb (∅ : Finset (Fin n)) = ∅ := by
  have hstep : spanStep Lb (∅ : Finset (Fin n)) = ∅ := by
    ext z; simp [spanStep]
  have hiter : ∀ m : ℕ, (spanStep Lb)^[m] (∅ : Finset (Fin n)) = ∅ := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hstep]
  exact hiter n

/-- The greedy frame origin `gseq Lb 0` is always `Geometry.dflt = 0`. -/
lemma gseq_zero_eq_dflt {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) :
    Geometry.gseq Lb 0 = Geometry.dflt := by
  rw [gseq_def]
  simp only [Finset.range_zero, Finset.image_empty]
  unfold firstOut
  rw [spanC_empty]
  have hn : 0 < n := NeZero.pos n
  have hfr : (List.finRange n).find? (fun z => decide (z ∉ (∅ : Finset (Fin n)))) =
      some ⟨0, hn⟩ := by
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ m => simp [List.finRange_succ]
  rw [hfr]
  rfl

lemma mem_famLSet_iff {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    {c : FeN Lb bs} (hc : Bse (Lb := Lb) (bs := bs) (k := k) c)
    (u : Fin 4 → Fin n) :
    u ∈ famLSet Lb bs k c ↔
      (u 0 ≠ u 1 ∧ Lb (u 0) (u 1) (u 2) = false) ∧
      κ (u 3) = κ (u 2) + σ c • (κ (u 1) - κ (u 0)) := by
  have hac_inj : ∀ x y : Fin n, acoord (k := k) Lb bs x = acoord (k := k) Lb bs y → x = y :=
    fun x y h => κ.injective (by rw [hκ, hκ, h])
  have hlabel : ∀ v₀ v₁ v₂ : Fin n,
      (Geometry.labelOfA Lb bs (k := k) (fun j =>
        Geometry.aP Lb bs (k := k) (acoord Lb bs (k := k) v₂ j)
          (Geometry.mP Lb bs (k := k) c
            (subFeN Lb bs k (acoord Lb bs (k := k) v₁ j) (acoord Lb bs (k := k) v₀ j)))) = u 3) ↔
      κ (u 3) = κ v₂ + σ c • (κ v₁ - κ v₀) := fun v₀ v₁ v₂ => by
    let target := κ v₂ + σ c • (κ v₁ - κ v₀)
    let w₀ := κ.symm target
    have hw₀_ac : acoord Lb bs (k := k) w₀ = fun j =>
        Geometry.aP Lb bs (k := k) (acoord Lb bs (k := k) v₂ j)
          (Geometry.mP Lb bs (k := k) c
            (subFeN Lb bs k (acoord Lb bs (k := k) v₁ j) (acoord Lb bs (k := k) v₀ j))) := by
      funext j
      have h1 : Bse (Lb := Lb) (bs := bs) (k := k) (acoord Lb bs (k := k) w₀ j) :=
        D.base (ptN Lb bs w₀) j.succ
      have h2v : Bse (Lb := Lb) (bs := bs) (k := k) (acoord Lb bs (k := k) v₂ j) :=
        D.base (ptN Lb bs v₂) j.succ
      have h1v : Bse (Lb := Lb) (bs := bs) (k := k) (acoord Lb bs (k := k) v₁ j) :=
        D.base (ptN Lb bs v₁) j.succ
      have h0v : Bse (Lb := Lb) (bs := bs) (k := k) (acoord Lb bs (k := k) v₀ j) :=
        D.base (ptN Lb bs v₀) j.succ
      have hsub := subFeN_spec D h1v h0v
      have hm := mP_base D hc hsub.1
      have ha := aP_base D h2v hm
      refine D.inj _ _ h1 ha ?_
      rw [σ_aP D h2v hm, σ_mP D hc hsub.1, hsub.2]
      have hkw : σ (acoord Lb bs (k := k) w₀ j) = κ w₀ j := by simp [hκ, sva]
      have hkv2 : σ (acoord Lb bs (k := k) v₂ j) = κ v₂ j := by simp [hκ, sva]
      have hkv1 : σ (acoord Lb bs (k := k) v₁ j) = κ v₁ j := by simp [hκ, sva]
      have hkv0 : σ (acoord Lb bs (k := k) v₀ j) = κ v₀ j := by simp [hκ, sva]
      rw [hkw, Equiv.apply_symm_apply]
      simp [target, hkv2, hkv1, hkv0]
    have hlab_eq : Geometry.labelOfA Lb bs (k := k) (fun j =>
        Geometry.aP Lb bs (k := k) (acoord Lb bs (k := k) v₂ j)
          (Geometry.mP Lb bs (k := k) c
            (subFeN Lb bs k (acoord Lb bs (k := k) v₁ j) (acoord Lb bs (k := k) v₀ j)))) = w₀ := by
      unfold Geometry.labelOfA
      cases hf : (List.finRange n).find? fun y =>
          decide (acoord Lb bs (k := k) y = fun j =>
            Geometry.aP Lb bs (k := k) (acoord Lb bs (k := k) v₂ j)
              (Geometry.mP Lb bs (k := k) c
                (subFeN Lb bs k (acoord Lb bs (k := k) v₁ j) (acoord Lb bs (k := k) v₀ j)))) with
      | none =>
        exfalso
        have hf0 := List.find?_eq_none.1 hf w₀ (List.mem_finRange w₀)
        simp [hw₀_ac] at hf0
      | some y =>
        have hpy := List.find?_some (p := fun y => decide (acoord Lb bs (k := k) y = fun j =>
            Geometry.aP Lb bs (k := k) (acoord Lb bs (k := k) v₂ j)
              (Geometry.mP Lb bs (k := k) c
                (subFeN Lb bs k (acoord Lb bs (k := k) v₁ j) (acoord Lb bs (k := k) v₀ j))))) hf
        exact hac_inj y w₀ ((of_decide_eq_true hpy).trans hw₀_ac.symm)
    rw [hlab_eq]
    constructor
    · intro h; rw [← h]; exact κ.apply_symm_apply target
    · intro h; exact κ.injective (by rw [κ.apply_symm_apply]; exact h.symm)
  constructor
  · intro hu
    unfold famLSet at hu
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hu
    obtain ⟨v₀, v₁, hu'⟩ := hu
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hu'
    obtain ⟨v₂, hv₂⟩ := hu'
    split_ifs at hv₂ with hcond
    · have hvec : ![v₀, v₁, v₂, _] = u := Option.some.inj hv₂
      subst hvec
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      exact ⟨hcond, (hlabel v₀ v₁ v₂).1 rfl⟩
  · intro ⟨hcond, hlin⟩
    unfold famLSet
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨u 0, u 1, ?_⟩
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    refine ⟨u 2, ?_⟩
    have hcondB : (decide (u 0 ≠ u 1) && !Lb (u 0) (u 1) (u 2)) = true := by
      simp [hcond.1, hcond.2]
    simp only [hcondB, ↓reduceIte]
    have hl := (hlabel (u 0) (u 1) (u 2)).2 hlin
    congr 1
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact hl

lemma famLSet_inj_on_params {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) κ)
    {c₁ c₂ : FeN Lb bs} (hc₁ : Bse (Lb := Lb) (bs := bs) (k := k) c₁)
    (hc₂ : Bse (Lb := Lb) (bs := bs) (k := k) c₂)
    (heq : (famLSet Lb bs k c₁).toFinset = (famLSet Lb bs k c₂).toFinset) :
    c₁ = c₂ := by
  let v₀ := κ.symm 0
  let v₁ := κ.symm (Pi.single ⟨0, by omega⟩ 1)
  let v₂ := κ.symm (Pi.single ⟨1, by omega⟩ 1)
  let v₃ := κ.symm (Pi.single ⟨1, by omega⟩ 1 + σ c₁ • Pi.single ⟨0, by omega⟩ 1)
  let tup : Fin 4 → Fin n := ![v₀, v₁, v₂, v₃]
  have h01 : v₀ ≠ v₁ := fun h => by
    have := congrFun (congrArg κ h) ⟨0, by omega⟩
    simp [v₀, v₁] at this
  have hnoncol : Lb v₀ v₁ v₂ = false := by
    by_contra ht
    have htb : Lb v₀ v₁ v₂ = true := Bool.eq_true_of_not_eq_false ht
    have haff : AffOnLine (K := K) (κ v₀) (κ v₁) (κ v₂) := (hι _ _ _ h01).1 htb
    obtain ⟨t, ht'⟩ := haff
    have he1 := congrFun ht' ⟨1, by omega⟩
    simp [v₀, v₁, v₂] at he1
  have hmem1 : tup ∈ famLSet Lb bs k c₁ := by
    rw [mem_famLSet_iff D κ hκ hc₁]
    exact ⟨⟨h01, hnoncol⟩, by simp [tup, v₀, v₁, v₂, v₃]⟩
  have hmem2 : tup ∈ famLSet Lb bs k c₂ := by
    rw [← List.mem_toFinset, ← heq, List.mem_toFinset]; exact hmem1
  rw [mem_famLSet_iff D κ hκ hc₂] at hmem2
  have hlin := hmem2.2
  rw [show tup 3 = v₃ from rfl, show tup 2 = v₂ from rfl, show tup 1 = v₁ from rfl,
    show tup 0 = v₀ from rfl] at hlin
  simp only [v₀, v₁, v₂, v₃, Equiv.apply_symm_apply, sub_zero] at hlin
  have hne10 : (⟨1, by omega⟩ : Fin (k + 2)) ≠ ⟨0, by omega⟩ := fun h =>
    Nat.one_ne_zero (congrArg Fin.val h)
  have h0 := congrFun hlin ⟨0, by omega⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hne10.symm,
    ↓reduceIte, zero_add, mul_one] at h0
  exact D.inj _ _ hc₁ hc₂ h0

lemma famLSet_agammaL_map {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Finite K]
    {σ : FeN Lb bs → K} {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) κ)
    {g : Perm (Fin n)} (hg : g ∈ tr κ.symm (AGammaL K (Fin (k + 2) → K))) :
    ∃ (σg : K ≃+* K) (Lg : Perm (Fin (k + 2) → K)) (bg : Fin (k + 2) → K),
      (∀ x y, Lg (x + y) = Lg x + Lg y) ∧
      (∀ r x, Lg (r • x) = σg r • Lg x) ∧
      (∀ x, κ (g x) = Lg (κ x) + bg) ∧
      ∀ {c : FeN Lb bs}, Bse (Lb := Lb) (bs := bs) (k := k) c → c ∈ famYNz Lb bs k →
        ∃ c' ∈ famYNz Lb bs k,
          Bse (Lb := Lb) (bs := bs) (k := k) c' ∧ σ c' = σg (σ c) ∧
          ∀ u : Fin 4 → Fin n,
            u ∈ famLSet Lb bs k c ↔ (fun r => g (u r)) ∈ famLSet Lb bs k c' := by
  obtain ⟨h, hh, hg_eq⟩ := hg
  obtain ⟨Lg, ⟨σg, hadd, hsmul⟩, bg, hbg⟩ := hh
  have hκg : ∀ x, κ (g x) = Lg (κ x) + bg := fun x => by
    rw [← hg_eq]
    change κ (κ.symm (h (κ x))) = Lg (κ x) + bg
    rw [κ.apply_symm_apply, hbg (κ x)]
  refine ⟨σg, Lg, bg, hadd, hsmul, hκg, fun {c} hcB hc_mem => ?_⟩
  have hne0 : σ c ≠ 0 := ((famYNz_mem_iff D c).1 hc_mem).2
  have hne' : σg (σ c) ≠ 0 := by simp [hne0]
  obtain ⟨c', hc'B, hc'σ⟩ := D.surj (σg (σ c))
  have hc'm : c' ∈ famYNz Lb bs k := (famYNz_mem_iff D c').2 ⟨hc'B, hc'σ ▸ hne'⟩
  refine ⟨c', hc'm, hc'B, hc'σ, fun u => ?_⟩
  have hLg_sub : ∀ x y, Lg (x - y) = Lg x - Lg y := fun x y => by
    have := hadd (x - y) y; rw [sub_add_cancel] at this; rw [this, add_sub_cancel_right]
  have hL_aff : ∀ a b d : Fin n, a ≠ b → Lb (g a) (g b) (g d) = Lb a b d := fun a b d hab => by
    apply Bool.eq_iff_iff.2
    show LR Lb (g a) (g b) (g d) ↔ LR Lb a b d
    have hgab : g a ≠ g b := g.injective.ne hab
    rw [hι (g a) (g b) (g d) hgab, hι a b d hab]
    have hh_mem : h ∈ AGammaL K (Fin (k + 2) → K) := ⟨Lg, ⟨σg, hadd, hsmul⟩, bg, hbg⟩
    have hga : κ (g a) = h (κ a) := by rw [hκg a, hbg (κ a)]
    have hgb : κ (g b) = h (κ b) := by rw [hκg b, hbg (κ b)]
    have hgd : κ (g d) = h (κ d) := by rw [hκg d, hbg (κ d)]
    rw [hga, hgb, hgd]
    constructor
    · intro ha'
      have := affOnLine_of_mem_AGammaL ((AGammaL K _).inv_mem hh_mem) ha'
      simpa using this
    · exact affOnLine_of_mem_AGammaL hh_mem
  rw [mem_famLSet_iff D κ hκ hcB, mem_famLSet_iff D κ hκ hc'B]
  rw [g.injective.ne_iff]
  have h3_eq : κ (g (u 3)) = Lg (κ (u 3)) + bg := hκg (u 3)
  have h2_eq : κ (g (u 2)) = Lg (κ (u 2)) + bg := hκg (u 2)
  have h10_eq : κ (g (u 1)) - κ (g (u 0)) = Lg (κ (u 1) - κ (u 0)) := by
    rw [hκg (u 1), hκg (u 0), hLg_sub]; abel
  rw [h3_eq, h2_eq, h10_eq, hc'σ, ← hsmul]
  constructor
  · rintro ⟨⟨hne, hnb⟩, heq⟩
    refine ⟨⟨hne, ?_⟩, ?_⟩
    · rw [hL_aff (u 0) (u 1) (u 2) hne]; exact hnb
    · rw [heq, hadd]; abel
  · rintro ⟨⟨hne, hnb⟩, heq⟩
    refine ⟨⟨hne, ?_⟩, ?_⟩
    · rw [← hL_aff (u 0) (u 1) (u 2) hne]; exact hnb
    · have heq' : Lg (κ (u 3)) = Lg (κ (u 2) + σ c • (κ (u 1) - κ (u 0))) := by
        rw [hadd]
        rw [add_assoc (Lg (κ (u 2))) bg, add_comm bg _, ← add_assoc] at heq
        exact add_right_cancel heq
      exact Lg.injective heq'

lemma lineEquivB_iff {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {K : Type} [Field K] {k : ℕ} (κ : Fin n ≃ (Fin (k + 2) → K))
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) κ)
    {o : Fin n} (ho : κ o = 0) {v w : Fin n} (hv : v ≠ o) (hw : w ≠ o) :
    lineEquivB Lb o v w = true ↔ ∃ c : Kˣ, κ w = (c : K) • κ v := by
  unfold lineEquivB
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (rfl | hlb)
    · exact ⟨1, by simp⟩
    · obtain ⟨t, ht⟩ := (hι o v w hv.symm).1 hlb
      rw [ho, sub_zero, zero_add] at ht
      have ht0 : t ≠ 0 := by
        intro hz
        rw [hz, zero_smul] at ht
        exact hw (κ.injective (ht.trans ho.symm))
      exact ⟨Units.mk0 t ht0, ht⟩
  · rintro ⟨c, hc⟩
    right
    apply (hι o v w hv.symm).2
    refine ⟨(c : K), ?_⟩
    rw [ho, sub_zero, zero_add]
    exact hc

lemma lineReps_mem_iff {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {K : Type} [Field K] {k : ℕ} (κ : Fin n ≃ (Fin (k + 2) → K))
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) κ)
    {o : Fin n} (ho : κ o = 0) :
    (∀ v₀ ∈ lineReps Lb o, v₀ ≠ o ∧
      ∀ v₁ ∈ lineReps Lb o, (∃ c : Kˣ, κ v₁ = (c : K) • κ v₀) → v₁ = v₀) ∧
    (∀ v : Fin n, v ≠ o → ∃! v₀ ∈ lineReps Lb o, ∃ c : Kˣ, κ v = (c : K) • κ v₀) := by
  have hcan : ∀ v : Fin n, v ≠ o →
      canonLineRep Lb o v ≠ o ∧
      (∃ c : Kˣ, κ (canonLineRep Lb o v) = (c : K) • κ v) ∧
      (∀ w : Fin n, w ≠ o → (∃ c : Kˣ, κ w = (c : K) • κ v) →
        canonLineRep Lb o w = canonLineRep Lb o v) := by
    intro v hv
    have hex : ∃ w ∈ List.finRange n, (decide (w ≠ o) && lineEquivB Lb o v w) = true :=
      ⟨v, List.mem_finRange v, by simp [hv, lineEquivB]⟩
    cases hf : (List.finRange n).find? (fun w => decide (w ≠ o) && lineEquivB Lb o v w) with
    | none =>
      exfalso
      obtain ⟨w, hw, hwt⟩ := hex
      exact (List.find?_eq_none.1 hf w hw) hwt
    | some c₀ =>
      have hc₀_p : (decide (c₀ ≠ o) && lineEquivB Lb o v c₀) = true :=
        List.find?_some (p := fun w => decide (w ≠ o) && lineEquivB Lb o v w) hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc₀_p
      have hcan_eq : canonLineRep Lb o v = c₀ := by
        change ((List.finRange n).find? fun w => decide (w ≠ o) && lineEquivB Lb o v w).getD v = c₀
        rw [hf]; rfl
      rw [hcan_eq]
      obtain ⟨u₀, hu₀⟩ := (lineEquivB_iff κ hι ho hv hc₀_p.1).1 hc₀_p.2
      refine ⟨hc₀_p.1, ⟨u₀, hu₀⟩, fun w hw ⟨cw, hcw⟩ => ?_⟩
      have hpred : (fun x => decide (x ≠ o) && lineEquivB Lb o w x) =
          (fun x => decide (x ≠ o) && lineEquivB Lb o v x) := by
        ext x
        by_cases hx : x = o
        · simp [hx]
        · simp only [hx, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
          apply Bool.eq_iff_iff.2
          rw [lineEquivB_iff κ hι ho hw hx, lineEquivB_iff κ hι ho hv hx]
          constructor
          · rintro ⟨d, hd⟩; exact ⟨d * cw, by rw [hd, hcw, smul_smul, Units.val_mul]⟩
          · rintro ⟨d, hd⟩
            exact ⟨d * cw⁻¹, by rw [hcw, smul_smul, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one, hd]⟩
      simp only [canonLineRep, hpred, hf, Option.getD_some]
  refine ⟨?_, ?_⟩
  · intro v₀ hv₀
    simp only [lineReps, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hv₀
    refine ⟨hv₀.1, fun v₁ hv₁ hrel => ?_⟩
    simp only [lineReps, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hv₁
    have hsame := (hcan v₀ hv₀.1).2.2 v₁ hv₁.1 hrel
    rw [hv₀.2, hv₁.2] at hsame
    exact hsame
  · intro v hv
    refine ⟨canonLineRep Lb o v, ⟨?_, ?_⟩, ?_⟩
    · simp only [lineReps, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      obtain ⟨c, hc⟩ := (hcan v hv).2.1
      exact ⟨(hcan v hv).1, (hcan v hv).2.2 (canonLineRep Lb o v) (hcan v hv).1 ⟨c, hc⟩⟩
    · obtain ⟨c, hc⟩ := (hcan v hv).2.1
      exact ⟨c⁻¹, by rw [hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]⟩
    · rintro v₁ ⟨hv₁m, c₁, hc₁⟩
      simp only [lineReps, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hv₁m
      have hsame := (hcan v hv).2.2 v₁ hv₁m.1
        ⟨c₁⁻¹, by rw [hc₁, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]⟩
      rw [← hsame, hv₁m.2]

lemma linePt_spec {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    {prim : FeN Lb bs} (hprim : Bse (Lb := Lb) (bs := bs) (k := k) prim)
    (v₀ : Fin n) (r : ℕ) :
    κ (linePt Lb bs k prim v₀ r) = (σ prim ^ r) • κ v₀ := by
  have hac_inj : ∀ x y : Fin n, acoord (k := k) Lb bs x = acoord (k := k) Lb bs y → x = y :=
    fun x y h => κ.injective (by rw [hκ, hκ, h])
  let target := (σ prim ^ r) • κ v₀
  let w₀ := κ.symm target
  have hpow := powFeN_spec D hprim r
  have hw₀_ac : acoord Lb bs (k := k) w₀ = fun j =>
      Geometry.mP Lb bs (k := k) (powFeN Lb bs k prim r) (acoord Lb bs (k := k) v₀ j) := by
    funext j
    have h1 : Bse (Lb := Lb) (bs := bs) (k := k) (acoord Lb bs (k := k) w₀ j) :=
      D.base (ptN Lb bs w₀) j.succ
    have h2 : Bse (Lb := Lb) (bs := bs) (k := k) (acoord Lb bs (k := k) v₀ j) :=
      D.base (ptN Lb bs v₀) j.succ
    have hm := mP_base D hpow.1 h2
    refine D.inj _ _ h1 hm ?_
    rw [σ_mP D hpow.1 h2, hpow.2]
    have hkw : σ (acoord Lb bs (k := k) w₀ j) = κ w₀ j := by simp [hκ, sva]
    have hkv : σ (acoord Lb bs (k := k) v₀ j) = κ v₀ j := by simp [hκ, sva]
    rw [hkw, Equiv.apply_symm_apply]
    simp [target, hkv]
  unfold linePt Geometry.labelOfA
  cases hf : (List.finRange n).find? fun y =>
      decide (acoord Lb bs (k := k) y = fun j =>
        Geometry.mP Lb bs (k := k) (powFeN Lb bs k prim r) (acoord Lb bs (k := k) v₀ j)) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf w₀ (List.mem_finRange w₀)
    simp [hw₀_ac] at this
  | some y =>
    have hpy := List.find?_some (p := fun y => decide (acoord Lb bs (k := k) y = fun j =>
        Geometry.mP Lb bs (k := k) (powFeN Lb bs k prim r) (acoord Lb bs (k := k) v₀ j))) hf
    have hy : y = w₀ := hac_inj y w₀ ((of_decide_eq_true hpy).trans hw₀_ac.symm)
    rw [hy]
    exact κ.apply_symm_apply target

lemma linePt_inj {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {σ : FeN Lb bs → K} {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) κ)
    {o : Fin n} (ho : κ o = 0)
    {prim : FeN Lb bs} (hprim : Bse (Lb := Lb) (bs := bs) (k := k) prim)
    (hprim_ne : σ prim ≠ 0)
    (hprim_gen : Subgroup.zpowers (Units.mk0 (σ prim) hprim_ne) = ⊤) :
    (∀ v₀ ∈ lineReps Lb o, ∀ r₁ r₂ : Fin (Fintype.card Kˣ),
      linePt Lb bs k prim v₀ r₁ = linePt Lb bs k prim v₀ r₂ → r₁ = r₂) ∧
    (∀ v₁ ∈ lineReps Lb o, ∀ v₂ ∈ lineReps Lb o, ∀ r₁ r₂ : Fin (Fintype.card Kˣ),
      linePt Lb bs k prim v₁ r₁ = linePt Lb bs k prim v₂ r₂ → v₁ = v₂ ∧ r₁ = r₂) := by
  let primU := Units.mk0 (σ prim) hprim_ne
  have hord : orderOf primU = Fintype.card Kˣ :=
    (orderOf_eq_card_of_forall_mem_zpowers fun u => hprim_gen ▸ Subgroup.mem_top u).trans
      Nat.card_eq_fintype_card
  have hreps := lineReps_mem_iff κ hι ho
  have hpair : ∀ v₁ ∈ lineReps Lb o, ∀ v₂ ∈ lineReps Lb o, ∀ r₁ r₂ : Fin (Fintype.card Kˣ),
      linePt Lb bs k prim v₁ r₁ = linePt Lb bs k prim v₂ r₂ → v₁ = v₂ ∧ r₁ = r₂ := by
    intro v₁ hv₁ v₂ hv₂ r₁ r₂ heq
    have hk := congrArg κ heq
    rw [linePt_spec D κ hκ hprim, linePt_spec D κ hκ hprim] at hk
    have hv10 : v₁ ≠ o := (hreps.1 v₁ hv₁).1
    have hkv1 : κ v₁ ≠ 0 := fun h => hv10 (κ.injective (h.trans ho.symm))
    have hu1 : (σ prim ^ r₁.1) ≠ 0 := pow_ne_zero _ hprim_ne
    have hu2 : (σ prim ^ r₂.1) ≠ 0 := pow_ne_zero _ hprim_ne
    have hkv2_rel : κ v₂ = ((Units.mk0 _ hu2)⁻¹ * Units.mk0 _ hu1 : Kˣ).val • κ v₁ := by
      have h' := congrArg ((σ prim ^ r₂.1)⁻¹ • ·) hk.symm
      rw [smul_smul, inv_mul_cancel₀ hu2, one_smul, smul_smul] at h'
      simpa [Units.val_mul] using h'
    have hv12 : v₂ = v₁ := (hreps.1 v₁ hv₁).2 v₂ hv₂ ⟨_, hkv2_rel⟩
    subst hv12
    refine ⟨rfl, ?_⟩
    have hsm : (σ prim ^ r₁.1 - σ prim ^ r₂.1) • κ v₂ = 0 := by
      rw [sub_smul, hk, sub_self]
    have hsc : σ prim ^ r₁.1 = σ prim ^ r₂.1 :=
      sub_eq_zero.1 ((smul_eq_zero.1 hsm).resolve_right hkv1)
    have hpow : primU ^ r₁.1 = primU ^ r₂.1 := Units.ext hsc
    have hdiv : (primU ^ (r₁.1 : ℤ) * (primU ^ (r₂.1 : ℤ))⁻¹ : Kˣ) = 1 := by
      simp [zpow_natCast, hpow]
    have hzp : primU ^ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) = 1 := by rwa [_root_.zpow_sub]
    have hdvd : (orderOf primU : ℤ) ∣ (r₁.1 : ℤ) - (r₂.1 : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.2 hzp
    have hordZ : (orderOf primU : ℤ) = (Fintype.card Kˣ : ℤ) := by exact_mod_cast hord
    rw [hordZ] at hdvd
    have hlt1 : (r₁.1 : ℤ) < Fintype.card Kˣ := by exact_mod_cast r₁.2
    have hlt2 : (r₂.1 : ℤ) < Fintype.card Kˣ := by exact_mod_cast r₂.2
    have h01 : (0 : ℤ) ≤ r₁.1 := by positivity
    have h02 : (0 : ℤ) ≤ r₂.1 := by positivity
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m = 0 := by nlinarith
    have hreq : (r₁.1 : ℤ) = r₂.1 := by nlinarith
    exact Fin.ext (Int.ofNat.inj hreq)
  exact ⟨fun v₀ hv₀ r₁ r₂ h => (hpair v₀ hv₀ v₀ hv₀ r₁ r₂ h).2, hpair⟩

lemma lineReps_card_mul_qm1 {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {k : ℕ} (κ : Fin n ≃ (Fin (k + 2) → K))
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) κ) {o : Fin n} (ho : κ o = 0) :
    (lineReps Lb o).length * Fintype.card Kˣ = n - 1 := by
  classical
  have hreps := lineReps_mem_iff κ hι ho
  let PSub := {v : Fin n // v ≠ o}
  let e : (↥(lineReps Lb o).toFinset × Kˣ) ≃ PSub :=
    { toFun := fun ⟨⟨v₀, hv₀⟩, c⟩ =>
        ⟨κ.symm ((c : K) • κ v₀), fun h => by
          have hv0 := (hreps.1 v₀ (List.mem_toFinset.1 hv₀)).1
          have hkv0 : κ v₀ ≠ 0 := fun h0 => hv0 (κ.injective (h0.trans ho.symm))
          have hk := congrArg κ h
          rw [Equiv.apply_symm_apply, ho, smul_eq_zero] at hk
          exact hkv0 (hk.resolve_left c.ne_zero)⟩
      invFun := fun ⟨v, hv⟩ =>
        let huniq := hreps.2 v hv
        let v₀ := Classical.choose huniq.exists
        let hv₀m := Classical.choose_spec huniq.exists
        let c := Classical.choose hv₀m.2
        ⟨⟨v₀, List.mem_toFinset.2 hv₀m.1⟩, c⟩
      left_inv := fun ⟨⟨v₀, hv₀⟩, c⟩ => by
        dsimp only
        set v := κ.symm ((c : K) • κ v₀)
        have hv : v ≠ o := fun h => by
          have hv0 := (hreps.1 v₀ (List.mem_toFinset.1 hv₀)).1
          have hkv0 : κ v₀ ≠ 0 := fun h0 => hv0 (κ.injective (h0.trans ho.symm))
          have hk := congrArg κ h
          rw [Equiv.apply_symm_apply, ho, smul_eq_zero] at hk
          exact hkv0 (hk.resolve_left c.ne_zero)
        have huniq := hreps.2 v hv
        set v₁ := Classical.choose huniq.exists
        have hv₁m := Classical.choose_spec huniq.exists
        set c₁ := Classical.choose hv₁m.2
        have hc₁ : κ v = (c₁ : K) • κ v₁ := Classical.choose_spec hv₁m.2
        have hv_eq : κ v = (c : K) • κ v₀ := κ.apply_symm_apply _
        have hv10 : v₁ = v₀ := huniq.unique hv₁m ⟨List.mem_toFinset.1 hv₀, c, hv_eq⟩
        have hc10 : c₁ = c := by
          apply Units.ext
          have hkv0 : κ v₀ ≠ 0 := fun h0 =>
            (hreps.1 v₀ (List.mem_toFinset.1 hv₀)).1 (κ.injective (h0.trans ho.symm))
          have hsm : ((c₁ : K) - (c : K)) • κ v₀ = 0 := by
            rw [sub_smul, ← hv_eq, ← hv10, hc₁, sub_self]
          exact sub_eq_zero.1 ((smul_eq_zero.1 hsm).resolve_right hkv0)
        exact Prod.ext (Subtype.ext hv10) hc10
      right_inv := fun ⟨v, hv⟩ => by
        dsimp only
        have huniq := hreps.2 v hv
        have hc := Classical.choose_spec (Classical.choose_spec huniq.exists).2
        ext1
        exact κ.symm_apply_eq.2 hc.symm }
  have hc1 : Fintype.card PSub = n - 1 := by
    have hcompl := Fintype.card_subtype_compl (fun v : Fin n => v = o)
    have h1 : Fintype.card {v : Fin n // v = o} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨o, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
    rw [h1, Fintype.card_fin] at hcompl
    exact hcompl
  rw [← hc1, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
    List.toFinset_card_of_nodup (lineReps_nodup Lb o)]

end GaloisGroups.E2E.Primitive.ComplexA4Bridge

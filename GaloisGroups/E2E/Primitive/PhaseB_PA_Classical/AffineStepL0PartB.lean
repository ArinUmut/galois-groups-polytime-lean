import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineStepL0PartA
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSpec

set_option autoImplicit false

/-!
# Tier-1 Affine `PA` Step `L0` Part B (`PhaseB_PA_Classical.AffineStepL0PartB`)

Part B of step `L0` of the affine `PA` branch (`notes/M2_TheoremB4_PA_HA.md` §4.2): the reduction
`G_0 -> G_top^{(0)} ≤ (N_1 / Z_Q) wr P` through the tensor-factor polynomials `H_{B,c}`, and the
lifting of `G_top^{(0)}` to `G_0` along the prime-order chain `Z_Q = Z_0 > Z_1 > ... > Z_t = 1`.

Contents: the tensor-factor data (`L0HBRow`, `L0HBData`, `L0HBRedOut`, `l0HBOutB`), the reduction
`paStepL0HBReduceP`, one prime level (`L0KummerData`, `L0KummerStepOut`, `paStepL0PrimeKummerStepP`),
the chain (`L0KummerChainOut`, `l0ChainCertB`, `l0ChainFinalOrd`, `paStepL0KummerChainP`), the
combined driver (`L0PartBOut`, `paStepL0PartBP`), the giant-core invariant bound
`paStepL0PrimeKummerStepP_zSLP_bounds`, and the ambient bounds `l0_hbOrder_le_ambient`,
`l0_kummerRank_le_coords`, `l0_kummerLevels_le_ambient`, `l0_partBLevels_le_inSize`,
`paStepL0PartBP_cost_ambient`.  Every loop is capped: the chain is truncated at `tCap`.

## Interface status

Three engines of this step are not programs of the repository: the separation by `H_{B,c}`
(`notes/Full_B_Algorithm.md` §3, Case 2 and Remark 3.3), the cyclotomic factorization of
`Phi_{p_z}` with the Kummer extraction `xi_w^{p_z} = gamma_w`, and the non-circular linear system
for the lifted generators (`R2-4`).  Their outputs enter as fields of `L0HBRow` and `L0KummerData`;
the theorems decide the reduction from that data, certify the decision, and bound the cost.  The
giant-core engine is a program of the repository and is called directly (`giantCoreSLPP`), with its
invariant size bound taken from `giantCoreSLPP_spec`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore

/-! ## Section 1: Tensor-factor (`H_B`) data -/

section TensorFactorData

/-- One coordinate row of the tensor-factor reduction (§4.2 item 1, `b ≥ 2`): the degree `[b]_q` of
`H_{B,c}(X) = ∏_{<r> ∈ PG(B_c)} (X - y_{c,<r>})`, the recovered outer order `|PΓL_b(q)|`, the
compiled invariant `z_{W_pre}` of the lifted `W_0 ≤ P^*`, and the separation verdict. -/
structure L0HBRow (n : ℕ) where
  hDeg : ℕ
  outOrd : ℕ
  zSLP : SLP n
  faithful : Bool

/-- Data of the tensor-factor reduction: the block size `b`, the order `|Z_Q|` of the scalar group
(`F_Q^×` for `F3.cl`, `F_p^×` for `F3.alt`), and one row per coordinate. -/
structure L0HBData (n : ℕ) where
  b : ℕ
  zq : ℕ
  rows : List (L0HBRow n)

/-- The product `|PΓL_b(q)|^l` of the recovered outer orders; `1` for an empty family. -/
def hbProd {n : ℕ} (d : L0HBData n) : ℕ :=
  d.rows.foldl (fun acc r => acc * r.outOrd) 1

/-- Faithfulness of every `H_{B,c}`. -/
def hbFaithfulB {n : ℕ} (d : L0HBData n) : Bool :=
  d.rows.all fun r => r.faithful

/-- Admissibility of the tensor-factor data: `b ≥ 2`, at least one coordinate, every `H_{B,c}`
faithful, and the recovered outer order sub-quadratic, `|PΓL_b(q)|^{2l} ≤ n`. -/
def l0HBAdmB {n : ℕ} (d : L0HBData n) : Bool :=
  decide (2 ≤ d.b) && decide (0 < d.rows.length) && hbFaithfulB d &&
    decide (hbProd d * hbProd d ≤ n)

/-- Output of the tensor-factor reduction. -/
inductive L0HBRedOut (n : ℕ) where
  /-- The reduced data: extension order, scalar order, and the per-coordinate invariants. -/
  | reduced (ord zq : ℕ) (zs : List (SLP n))
  /-- The tensor-factor data does not support the reduction. -/
  | fail

/-- The decision of the tensor-factor reduction, as a pure function of the data.  The `b = 1`
branch is the degenerate reduction `G_top^{(0)} = im ψ ≅ P`, `Z_Q = 1` (§4.2 item 1). -/
def l0HBOutB {n : ℕ} (d : L0HBData n) : L0HBRedOut n :=
  if l0HBAdmB d = true then .reduced (hbProd d) d.zq (d.rows.map fun r => r.zSLP)
  else if d.b = 1 then .reduced 1 1 []
  else .fail

/-- Arithmetic reading of `l0HBAdmB`. -/
theorem l0HBAdmB_eq_true_iff {n : ℕ} {d : L0HBData n} :
    l0HBAdmB d = true ↔
      2 ≤ d.b ∧ 0 < d.rows.length ∧ hbFaithfulB d = true ∧ hbProd d * hbProd d ≤ n := by
  simp only [l0HBAdmB, Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-- Reading of `hbFaithfulB`. -/
theorem hbFaithfulB_eq_true_iff {n : ℕ} {d : L0HBData n} :
    hbFaithfulB d = true ↔ ∀ r ∈ d.rows, r.faithful = true := by
  simp only [hbFaithfulB, List.all_eq_true]

end TensorFactorData

/-! ## Section 2: The tensor-factor reduction program -/

section HBProg

/-- **Tensor-factor reduction (`paStepL0HBReduceP`)** (§4.2 item 1).  Charges one pass over the
`l` coordinate rows with per-row budget `b + 1` and returns `l0HBOutB`.
Uncharged local steps: the `hbProd` fold, the `hbFaithfulB` scan, and two inequality tests. -/
def paStepL0HBReduceP (f : ℤ[X]) (_a : List (ℚ × ℚ)) (d : L0HBData f.natDegree) :
    GProg (L0HBRedOut f.natDegree) := do
  stepsLinP (d.rows.length * (d.b + 1) + 1)
  pure (l0HBOutB d)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.hbProd
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.hbFaithfulB
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0HBAdmB
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0HBOutB
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0HBReduceP

end HBProg

/-! ## Section 3: Prime Kummer step data and program -/

section KummerData

/-- One level `j` of the prime-order chain `Z_{j-1} / Z_j ≅ C_{p_z}` (§4.2 items 2–4):
`l` coordinates, the prime `p_z`, the orbit count `mOrb = |M_{c,j-1}| < m`, the Kummer rank
`d = dim R_kum ≤ l`, the extension orders `cycOrd`, `nextOrd` of `G_top^{(j-1)}` and `G_top^{(j)}`
over `P`, the solvability verdict `kumOK` of the cyclotomic factorization and the linear system
(`R2-4`), and the generators for the giant-core call. -/
structure L0KummerData (n : ℕ) where
  l : ℕ
  pz : ℕ
  mOrb : ℕ
  kumRank : ℕ
  cycOrd : ℕ
  nextOrd : ℕ
  kumOK : Bool
  giantGens : List (Perm (Fin n))

/-- Output of one prime Kummer level. -/
inductive L0KummerStepOut (n : ℕ) where
  /-- The level is lifted: its prime, the new extension order, and `z_{W_v}`. -/
  | stepped (pz ord : ℕ) (z : SLP n)
  /-- The level is not lifted. -/
  | fail

/-- Admissibility of one Kummer level: `p_z ≥ 2`, `R_kum ⊆ F_{p_z}^l`, the extension order grows
by at most the kernel bound `p_z^l`, and the Kummer system is solvable. -/
def l0KummerAdmB {n : ℕ} (d : L0KummerData n) : Bool :=
  decide (2 ≤ d.pz) && decide (d.kumRank ≤ d.l) &&
    decide (d.nextOrd ≤ d.pz ^ d.l * d.cycOrd) && d.kumOK

/-- The decision of one prime Kummer level, given the invariant `z_{W_v}` of the giant-core call. -/
def l0KummerStepB {n : ℕ} (d : L0KummerData n) (z : SLP n) : L0KummerStepOut n :=
  if l0KummerAdmB d = true then .stepped d.pz d.nextOrd z else .fail

/-- Arithmetic reading of `l0KummerAdmB`. -/
theorem l0KummerAdmB_eq_true_iff {n : ℕ} {d : L0KummerData n} :
    l0KummerAdmB d = true ↔
      2 ≤ d.pz ∧ d.kumRank ≤ d.l ∧ d.nextOrd ≤ d.pz ^ d.l * d.cycOrd ∧ d.kumOK = true := by
  simp only [l0KummerAdmB, Bool.and_eq_true, decide_eq_true_eq]
  tauto

end KummerData

section KummerProg

/-- **Prime Kummer step (`paStepL0PrimeKummerStepP`)** (§4.2 items 2–4).  Runs `giantCoreSLPP` on
the top-group generators for `z_{W_v}`, charges the `l` coordinate orbits and the prime system, and
returns `l0KummerStepB`.  Uncharged local steps: the Kummer tables and the solve over `F_{p_z}`. -/
def paStepL0PrimeKummerStepP (f : ℤ[X]) (a : List (ℚ × ℚ)) (d : L0KummerData f.natDegree) :
    GProg (L0KummerStepOut f.natDegree) := do
  let gc ← giantCoreSLPP f a d.giantGens
  stepsLinP (d.l * (d.kumRank + d.pz + 1) + 1)
  pure (l0KummerStepB d gc.zSLPOf)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0KummerAdmB
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0KummerStepB
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PrimeKummerStepP

end KummerProg

/-! ## Section 4: The prime-level chain -/

section KummerChain

/-- Output of the chain of prime levels. -/
inductive L0KummerChainOut (n : ℕ) where
  /-- Every level was lifted: final extension order and the lifted primes. -/
  | done (ord : ℕ) (ps : List ℕ)
  /-- Some level failed. -/
  | fail

/-- The chain certificate: the levels link (`cycOrd` is the running order), each is admissible,
and the last `nextOrd` is the final order. -/
def l0ChainCertB {n : ℕ} (cur : ℕ) : List (L0KummerData n) → Bool
  | [] => true
  | d :: ds => decide (d.cycOrd = cur) && l0KummerAdmB d && l0ChainCertB d.nextOrd ds

/-- The final extension order of a certified chain. -/
def l0ChainFinalOrd {n : ℕ} (cur : ℕ) : List (L0KummerData n) → ℕ
  | [] => cur
  | d :: ds => l0ChainFinalOrd d.nextOrd ds

/-- The `cons` equation of `l0ChainFinalOrd`, definitional by structural recursion. -/
theorem l0ChainFinalOrd_cons {n : ℕ} (cur : ℕ) (d : L0KummerData n)
    (ds : List (L0KummerData n)) :
    l0ChainFinalOrd cur (d :: ds) = l0ChainFinalOrd d.nextOrd ds := rfl

/-- **Prime-level chain (`paStepL0KummerChainP`)**.  Lifts the levels one by one; a level whose
`cycOrd` does not match the running order, or whose step fails, fails the chain. -/
def paStepL0KummerChainP (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    ℕ → List (L0KummerData f.natDegree) → GProg (L0KummerChainOut f.natDegree)
  | cur, [] => pure (.done cur [])
  | cur, d :: ds =>
      (if d.cycOrd = cur then
        paStepL0PrimeKummerStepP f a d >>= fun s =>
          match s with
          | .fail => pure .fail
          | .stepped _ ord _ =>
              paStepL0KummerChainP f a ord ds >>= fun t =>
                match t with
                | .fail => pure .fail
                | .done ord' ps => pure (.done ord' (d.pz :: ps))
       else pure .fail)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0ChainCertB
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0ChainFinalOrd
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP

/-- The `cons` equation of the chain program, definitional by structural recursion. -/
theorem paStepL0KummerChainP_cons (f : ℤ[X]) (a : List (ℚ × ℚ)) (cur : ℕ)
    (d : L0KummerData f.natDegree) (ds : List (L0KummerData f.natDegree)) :
    paStepL0KummerChainP f a cur (d :: ds) =
      (if d.cycOrd = cur then
        paStepL0PrimeKummerStepP f a d >>= fun s =>
          match s with
          | .fail => pure .fail
          | .stepped _ ord _ =>
              paStepL0KummerChainP f a ord ds >>= fun t =>
                match t with
                | .fail => pure .fail
                | .done ord' ps => pure (.done ord' (d.pz :: ps))
       else pure .fail) := rfl

end KummerChain

/-! ## Section 5: The combined Part B driver -/

section PartBDriver

/-- Output of the combined Part B driver. -/
inductive L0PartBOut (n : ℕ) where
  /-- The reduced extension order, the scalar order `|Z_Q|`, the per-coordinate tensor-factor
  invariants, and the lifted primes. -/
  | done (ord zq : ℕ) (zs : List (SLP n)) (ps : List ℕ)
  /-- Either the reduction or a Kummer level failed. -/
  | fail

/-- **Step `L0`, Part B (`paStepL0PartBP`)**.  Runs the tensor-factor reduction and then the
prime-level chain on the first `tCap` levels of `chain`, the hard cap on the Kummer levels
(`t < log_2 m`, §4.2 item 2).  Uncharged local steps: the `List.take` and the result pairing. -/
def paStepL0PartBP (f : ℤ[X]) (a : List (ℚ × ℚ)) (tCap : ℕ) (d : L0HBData f.natDegree)
    (chain : List (L0KummerData f.natDegree)) : GProg (L0PartBOut f.natDegree) := do
  match ← paStepL0HBReduceP f a d with
  | .fail => pure .fail
  | .reduced ord zq zs =>
    match ← paStepL0KummerChainP f a ord (chain.take tCap) with
    | .fail => pure .fail
    | .done ord' ps => pure (.done ord' zq zs ps)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP

end PartBDriver

/-! ## Section 6: Run equations, soundness, completeness and cost -/

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

variable {O : GOracle}

/-! ### 6.1 Run equations and decisions of the tensor-factor reduction -/

/-- Run equation of `paStepL0HBReduceP`. -/
theorem paStepL0HBReduceP_run (f : ℤ[X]) (a : List (ℚ × ℚ)) (d : L0HBData f.natDegree) :
    (paStepL0HBReduceP f a d).run O = l0HBOutB d := by
  simp only [paStepL0HBReduceP, Prog.run_bind, Prog.run_pure']

/-- Soundness of `paStepL0HBReduceP`: a reduction is the tensor-factor reduction of an admissible
`b ≥ 2` family, the degenerate `b = 1` reduction `(1, 1, [])`, or failure on inadmissible data. -/
theorem paStepL0HBReduceP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) (d : L0HBData f.natDegree)
    {out : L0HBRedOut f.natDegree}
    (hrun : (paStepL0HBReduceP f a d).run O = out) :
    (∀ ord zq zs, out = .reduced ord zq zs →
        (l0HBAdmB d = true ∧ ord = hbProd d ∧ zq = d.zq ∧
          zs = d.rows.map (fun r => r.zSLP) ∧ 2 ≤ d.b ∧ 0 < d.rows.length ∧
          (∀ r ∈ d.rows, r.faithful = true) ∧ hbProd d * hbProd d ≤ f.natDegree) ∨
        (d.b = 1 ∧ ord = 1 ∧ zq = 1 ∧ zs = [])) ∧
    (out = .fail → l0HBAdmB d = false ∧ d.b ≠ 1) := by
  rw [paStepL0HBReduceP_run] at hrun
  unfold l0HBOutB at hrun
  by_cases hadm : l0HBAdmB d = true
  · rw [ite_eq_left hadm] at hrun
    refine ⟨?_, ?_⟩
    · intro ord zq zs h
      rw [← hrun] at h
      cases h
      obtain ⟨hb2, hpos, hf, hsq⟩ := l0HBAdmB_eq_true_iff.1 hadm
      exact Or.inl ⟨hadm, rfl, rfl, rfl, hb2, hpos, hbFaithfulB_eq_true_iff.1 hf, hsq⟩
    · intro hf
      rw [← hrun] at hf
      cases hf
  · rw [ite_eq_right hadm] at hrun
    have hbad : l0HBAdmB d = false := by
      cases hb : l0HBAdmB d with
      | false => rfl
      | true => exact absurd hb hadm
    by_cases hb1 : d.b = 1
    · rw [ite_eq_left hb1] at hrun
      refine ⟨?_, ?_⟩
      · intro ord zq zs h
        rw [← hrun] at h
        cases h
        exact Or.inr ⟨hb1, rfl, rfl, rfl⟩
      · intro hf
        rw [← hrun] at hf
        cases hf
    · rw [ite_eq_right hb1] at hrun
      refine ⟨?_, fun _ => ⟨hbad, hb1⟩⟩
      intro ord zq zs h
      rw [← hrun] at h
      cases h

/-- Completeness of `paStepL0HBReduceP`: admissible `b ≥ 2` data or the `b = 1` branch reduces. -/
theorem paStepL0HBReduceP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) (d : L0HBData f.natDegree)
    (h : (2 ≤ d.b ∧ 0 < d.rows.length ∧ hbFaithfulB d = true ∧
        hbProd d * hbProd d ≤ f.natDegree) ∨ d.b = 1) :
    ∃ ord zq zs, (paStepL0HBReduceP f a d).run O = .reduced ord zq zs := by
  rw [paStepL0HBReduceP_run]
  rcases h with ⟨hb2, hpos, hf, hsq⟩ | hb1
  · have hadm : l0HBAdmB d = true :=
      l0HBAdmB_eq_true_iff.2 ⟨hb2, hpos, hf, hsq⟩
    exact ⟨hbProd d, d.zq, d.rows.map (fun r => r.zSLP), by
      unfold l0HBOutB
      rw [ite_eq_left hadm]⟩
  · have hbad : l0HBAdmB d = false := by
      cases hb : l0HBAdmB d with
      | false => rfl
      | true => exact absurd (l0HBAdmB_eq_true_iff.1 hb).1 (by omega)
    exact ⟨1, 1, [], by
      unfold l0HBOutB
      rw [ite_eq_right (by rw [hbad]; exact Bool.false_ne_true), ite_eq_left hb1]⟩

/-! ### 6.2 Cost of the tensor-factor reduction -/

/-- Uniform `PolyB` cost bound for `paStepL0HBReduceP`. -/
theorem paStepL0HBReduceP_cost (hO : Level0Spec O) {B_r B_b : ℕ → ℕ} (hB_r : PolyB B_r)
    (hB_b : PolyB B_b) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (d : L0HBData f.natDegree),
      d.rows.length ≤ B_r (inSize f a) → d.b ≤ B_b (inSize f a) →
      (paStepL0HBReduceP f a d).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  let S : ℕ → ℕ := fun X => B_r X * (B_b X + 2) + 1
  let G : ℕ → ℕ := fun X => S X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a d hr hb => ?_⟩
  have hk : d.rows.length * (d.b + 1) + 1 ≤ S (inSize f a) := by
    have h1 : d.rows.length * (d.b + 1) ≤
        B_r (inSize f a) * (B_b (inSize f a) + 1) :=
      Nat.mul_le_mul hr (Nat.add_le_add_right hb 1)
    have h2 : B_r (inSize f a) * (B_b (inSize f a) + 1) ≤
        B_r (inSize f a) * (B_b (inSize f a) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [S]
    omega
  have hcost : (stepsLinP (d.rows.length * (d.b + 1) + 1)).cost O ≤ G (inSize f a) :=
    (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ hk)
  calc (paStepL0HBReduceP f a d).cost O
      ≤ (stepsLinP (d.rows.length * (d.b + 1) + 1)).cost O := by
        unfold paStepL0HBReduceP
        rw [Prog.cost_bind]
        simp
    _ ≤ G (inSize f a) := hcost
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-! ### 6.3 Run equations, soundness and completeness of the prime Kummer step -/

/-- Run equation of `paStepL0PrimeKummerStepP`. -/
theorem paStepL0PrimeKummerStepP_run (f : ℤ[X]) (a : List (ℚ × ℚ))
    (d : L0KummerData f.natDegree) :
    (paStepL0PrimeKummerStepP f a d).run O =
      l0KummerStepB d ((giantCoreSLPP f a d.giantGens).run O).zSLPOf := by
  simp only [paStepL0PrimeKummerStepP, Prog.run_bind, Prog.run_pure']

/-- Soundness of `paStepL0PrimeKummerStepP`: a lifted level carries its data's prime and extension
order and the giant-core invariant; failure certifies inadmissibility. -/
theorem paStepL0PrimeKummerStepP_sound (f : ℤ[X]) (a : List (ℚ × ℚ))
    (d : L0KummerData f.natDegree) {out : L0KummerStepOut f.natDegree}
    (hrun : (paStepL0PrimeKummerStepP f a d).run O = out) :
    (∀ pz ord z, out = .stepped pz ord z →
        pz = d.pz ∧ ord = d.nextOrd ∧
          z = ((giantCoreSLPP f a d.giantGens).run O).zSLPOf ∧ l0KummerAdmB d = true) ∧
    (out = .fail → l0KummerAdmB d = false) := by
  rw [paStepL0PrimeKummerStepP_run] at hrun
  unfold l0KummerStepB at hrun
  by_cases hadm : l0KummerAdmB d = true
  · rw [ite_eq_left hadm] at hrun
    refine ⟨?_, ?_⟩
    · intro pz ord z h
      rw [← hrun] at h
      cases h
      exact ⟨rfl, rfl, rfl, hadm⟩
    · intro hf
      rw [← hrun] at hf
      cases hf
  · rw [ite_eq_right hadm] at hrun
    have hbad : l0KummerAdmB d = false := by
      cases hb : l0KummerAdmB d with
      | false => rfl
      | true => exact absurd hb hadm
    refine ⟨?_, fun _ => hbad⟩
    intro pz ord z h
    rw [← hrun] at h
    cases h

/-- Completeness of `paStepL0PrimeKummerStepP`: an admissible level is lifted. -/
theorem paStepL0PrimeKummerStepP_complete (f : ℤ[X]) (a : List (ℚ × ℚ))
    (d : L0KummerData f.natDegree) (h : l0KummerAdmB d = true) :
    ∃ pz ord z, (paStepL0PrimeKummerStepP f a d).run O = .stepped pz ord z := by
  refine ⟨d.pz, d.nextOrd, ((giantCoreSLPP f a d.giantGens).run O).zSLPOf, ?_⟩
  rw [paStepL0PrimeKummerStepP_run]
  unfold l0KummerStepB
  rw [ite_eq_left h]

/-- **The giant-core invariant read by the prime step.**  Under `giantCoreSLPP_spec`'s hypotheses
the invariant `z_{W_v}` has `30 n³` gates and formal degree `14 n²` (`O2_GiantCoreTree.md` Thm 2.4). -/
theorem paStepL0PrimeKummerStepP_zSLP_bounds {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hO : Level0Spec O) (hPS : PraegerSaxl1980) (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {H_gens : List (Perm (Fin f.natDegree))} (hHG : genGroup H_gens = GalLab f ℓ) :
    let z := ((giantCoreSLPP f a H_gens).run O).zSLPOf
    z.gates.length ≤ 30 * f.natDegree ^ 3 ∧ z.deg ≤ 14 * f.natDegree ^ 2 := by
  have hspec := giantCoreSLPP_spec (O := O) hO hPS hg hn hHG
  dsimp only at hspec
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hgates, hdeg, -, -, -⟩ := hspec
  exact ⟨hgates, hdeg⟩

/-! ### 6.4 Cost of the prime Kummer step -/

/-- Uniform `PolyB` cost bound for `paStepL0PrimeKummerStepP`, conditional on a `PolyB` bound for
the giant-core call (`giantCoreSLPP_cost` supplies its single-exponential bound). -/
theorem paStepL0PrimeKummerStepP_cost (hO : Level0Spec O) {B_gc B_l : ℕ → ℕ}
    (hB_gc : PolyB B_gc) (hB_l : PolyB B_l) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (d : L0KummerData f.natDegree),
      (giantCoreSLPP f a d.giantGens).cost O ≤ B_gc (inSize f a) →
      d.l + d.kumRank + d.pz ≤ B_l (inSize f a) →
      (paStepL0PrimeKummerStepP f a d).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  let S : ℕ → ℕ := fun X => B_l X * (B_l X + 1) + 1
  let G : ℕ → ℕ := fun X => B_gc X + S X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a d hgc hl => ?_⟩
  have hk : d.l * (d.kumRank + d.pz + 1) + 1 ≤ S (inSize f a) := by
    have h1 : d.l ≤ B_l (inSize f a) := by omega
    have h2 : d.kumRank + d.pz + 1 ≤ B_l (inSize f a) + 1 := by omega
    have h3 : d.l * (d.kumRank + d.pz + 1) ≤
        B_l (inSize f a) * (B_l (inSize f a) + 1) := Nat.mul_le_mul h1 h2
    dsimp only [S]
    omega
  have hsteps : (stepsLinP (d.l * (d.kumRank + d.pz + 1) + 1)).cost O ≤
      S (inSize f a) * (K0 * 3 ^ K0) :=
    (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ hk)
  calc (paStepL0PrimeKummerStepP f a d).cost O
      = (giantCoreSLPP f a d.giantGens).cost O +
          (stepsLinP (d.l * (d.kumRank + d.pz + 1) + 1)).cost O := by
        unfold paStepL0PrimeKummerStepP
        rw [Prog.cost_bind, Prog.cost_bind]
        simp
    _ ≤ B_gc (inSize f a) + S (inSize f a) * (K0 * 3 ^ K0) :=
        Nat.add_le_add hgc hsteps
    _ = G (inSize f a) := rfl
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-! ### 6.5 The chain: run equations -/

/-- The chain fails when the head level does not link to the running order. -/
theorem paStepL0KummerChainP_run_link_fail (f : ℤ[X]) (a : List (ℚ × ℚ)) (cur : ℕ)
    (d : L0KummerData f.natDegree) (ds : List (L0KummerData f.natDegree))
    (h : ¬ d.cycOrd = cur) :
    (paStepL0KummerChainP f a cur (d :: ds)).run O = .fail := by
  rw [paStepL0KummerChainP_cons, ite_eq_right h]
  rfl

/-- The chain fails when the head level's step fails. -/
theorem paStepL0KummerChainP_run_step_fail (f : ℤ[X]) (a : List (ℚ × ℚ)) (cur : ℕ)
    (d : L0KummerData f.natDegree) (ds : List (L0KummerData f.natDegree))
    (h : d.cycOrd = cur)
    (hs : (paStepL0PrimeKummerStepP f a d).run O = .fail) :
    (paStepL0KummerChainP f a cur (d :: ds)).run O = .fail := by
  rw [paStepL0KummerChainP_cons, ite_eq_left h]
  simp only [Prog.run_bind, hs, Prog.run_pure']

/-- The chain fails when the tail chain fails. -/
theorem paStepL0KummerChainP_run_rec_fail (f : ℤ[X]) (a : List (ℚ × ℚ)) (cur : ℕ)
    (d : L0KummerData f.natDegree) (ds : List (L0KummerData f.natDegree))
    (h : d.cycOrd = cur) {pz ord : ℕ} {z : SLP f.natDegree}
    (hs : (paStepL0PrimeKummerStepP f a d).run O = .stepped pz ord z)
    (hr : (paStepL0KummerChainP f a ord ds).run O = .fail) :
    (paStepL0KummerChainP f a cur (d :: ds)).run O = .fail := by
  rw [paStepL0KummerChainP_cons, ite_eq_left h]
  simp only [Prog.run_bind, hs, hr, Prog.run_pure']

/-- The chain succeeds when the head step and the tail chain succeed, collecting the primes. -/
theorem paStepL0KummerChainP_run_done (f : ℤ[X]) (a : List (ℚ × ℚ)) (cur : ℕ)
    (d : L0KummerData f.natDegree) (ds : List (L0KummerData f.natDegree))
    (h : d.cycOrd = cur) {pz ord : ℕ} {z : SLP f.natDegree}
    (hs : (paStepL0PrimeKummerStepP f a d).run O = .stepped pz ord z)
    {ord' : ℕ} {ps : List ℕ}
    (hr : (paStepL0KummerChainP f a ord ds).run O = .done ord' ps) :
    (paStepL0KummerChainP f a cur (d :: ds)).run O = .done ord' (d.pz :: ps) := by
  rw [paStepL0KummerChainP_cons, ite_eq_left h]
  simp only [Prog.run_bind, hs, hr, Prog.run_pure']

/-- Arithmetic reading of the chain certificate. -/
theorem l0ChainCertB_cons {n : ℕ} {cur : ℕ} {d : L0KummerData n}
    {ds : List (L0KummerData n)} :
    l0ChainCertB cur (d :: ds) = true ↔
      d.cycOrd = cur ∧ l0KummerAdmB d = true ∧ l0ChainCertB d.nextOrd ds = true := by
  simp only [l0ChainCertB, Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-! ### 6.6 The chain: soundness and completeness -/

/-- Soundness of the chain: a `done` run certifies every level and returns the final order and
the lifted primes. -/
theorem paStepL0KummerChainP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    ∀ (cur : ℕ) (ds : List (L0KummerData f.natDegree)) {ord : ℕ} {ps : List ℕ},
      (paStepL0KummerChainP f a cur ds).run O = .done ord ps →
      l0ChainCertB cur ds = true ∧ ord = l0ChainFinalOrd cur ds ∧
        ps = ds.map (fun e => e.pz) := by
  intro cur ds
  induction ds generalizing cur with
  | nil =>
      intro ord ps hrun
      have hnil : (paStepL0KummerChainP f a cur []).run O = .done cur [] := rfl
      rw [hnil] at hrun
      cases hrun
      exact ⟨rfl, rfl, rfl⟩
  | cons d ds ih =>
      intro ord ps hrun
      by_cases hlink : d.cycOrd = cur
      · cases hs : (paStepL0PrimeKummerStepP f a d).run O with
        | fail =>
            rw [paStepL0KummerChainP_run_step_fail f a cur d ds hlink hs] at hrun
            cases hrun
        | stepped pz e z =>
            cases hr : (paStepL0KummerChainP f a e ds).run O with
            | fail =>
                rw [paStepL0KummerChainP_run_rec_fail f a cur d ds hlink hs hr] at hrun
                cases hrun
            | done ord' ps' =>
                rw [paStepL0KummerChainP_run_done f a cur d ds hlink hs hr] at hrun
                cases hrun
                obtain ⟨hsound, -⟩ :=
                  paStepL0PrimeKummerStepP_sound (O := O) f a d hs
                obtain ⟨-, hstepOrd, -, hadmStep⟩ := hsound pz e z rfl
                obtain ⟨hcert, hfin, hps⟩ := ih e hr
                refine ⟨?_, ?_, ?_⟩
                · rw [l0ChainCertB_cons]
                  exact ⟨hlink, hadmStep, by rw [← hstepOrd]; exact hcert⟩
                · rw [l0ChainFinalOrd_cons, ← hstepOrd]
                  exact hfin
                · rw [List.map_cons, ← hps]
      · rw [paStepL0KummerChainP_run_link_fail f a cur d ds hlink] at hrun
        cases hrun

/-- Completeness of the chain: a certified list of levels is lifted. -/
theorem paStepL0KummerChainP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    ∀ (cur : ℕ) (ds : List (L0KummerData f.natDegree)),
      l0ChainCertB cur ds = true →
      ∃ ord ps, (paStepL0KummerChainP f a cur ds).run O = .done ord ps := by
  intro cur ds
  induction ds generalizing cur with
  | nil =>
      intro _
      exact ⟨cur, [], rfl⟩
  | cons d ds ih =>
      intro hcert
      obtain ⟨hlink, hadm, hrest⟩ := l0ChainCertB_cons.1 hcert
      obtain ⟨pz, ord, z, hstep⟩ := paStepL0PrimeKummerStepP_complete f a d hadm
      obtain ⟨hsound, -⟩ := paStepL0PrimeKummerStepP_sound (O := O) f a d hstep
      obtain ⟨-, hord, -, -⟩ := hsound pz ord z rfl
      obtain ⟨ord', ps, hrec⟩ := ih ord (by rw [hord]; exact hrest)
      exact ⟨ord', d.pz :: ps, paStepL0KummerChainP_run_done f a cur d ds hlink hstep hrec⟩

/-- A failing chain is not certified: the contrapositive of completeness. -/
theorem paStepL0KummerChainP_fail_cert (f : ℤ[X]) (a : List (ℚ × ℚ)) (cur : ℕ)
    (ds : List (L0KummerData f.natDegree))
    (h : (paStepL0KummerChainP f a cur ds).run O = .fail) :
    l0ChainCertB cur ds = false := by
  cases hc : l0ChainCertB cur ds with
  | false => rfl
  | true =>
      obtain ⟨ord, ps, hdone⟩ := paStepL0KummerChainP_complete f a cur ds hc
      rw [h] at hdone
      cases hdone

/-! ### 6.7 The chain: cost -/

/-- A `b` bounded by `B` is bounded by `B * (k + 1)`. -/
theorem l0_le_mul_succ {a b k : ℕ} (h : a ≤ b) : a ≤ b * (k + 1) :=
  h.trans (Nat.le_mul_of_pos_right b (by omega))

/-- Per-level cost bound for the chain: `n` levels cost at most `n` times the per-level bound. -/
theorem paStepL0KummerChainP_cost_le (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    ∀ (cur : ℕ) (ds : List (L0KummerData f.natDegree)) (X : ℕ) {B : ℕ → ℕ},
      (∀ d ∈ ds, (paStepL0PrimeKummerStepP f a d).cost O ≤ B X) →
      (paStepL0KummerChainP f a cur ds).cost O ≤ ds.length * B X := by
  intro cur ds
  induction ds generalizing cur with
  | nil =>
      intro X B _
      have hnil : paStepL0KummerChainP f a cur [] = pure (.done cur []) := rfl
      rw [hnil]
      simp
  | cons d ds ih =>
      intro X B hB
      have hstep : (paStepL0PrimeKummerStepP f a d).cost O ≤ B X := hB d List.mem_cons_self
      have htail : ∀ e ∈ ds, (paStepL0PrimeKummerStepP f a e).cost O ≤ B X :=
        fun e he => hB e (List.mem_cons_of_mem d he)
      rw [paStepL0KummerChainP_cons]
      by_cases hlink : d.cycOrd = cur
      · rw [ite_eq_left hlink, Prog.cost_bind]
        cases hs : (paStepL0PrimeKummerStepP f a d).run O with
        | fail =>
            simp only [Prog.cost_pure', Nat.add_zero]
            have heq : B X * (ds.length + 1) = (d :: ds).length * B X := by
              rw [List.length_cons, Nat.mul_comm]
            exact (l0_le_mul_succ hstep).trans heq.le
        | stepped pz ord z =>
            dsimp only
            rw [Prog.cost_bind]
            cases hr : (paStepL0KummerChainP f a ord ds).run O with
            | fail =>
                simp only [Prog.cost_pure', Nat.add_zero]
                have heq : B X + ds.length * B X = (d :: ds).length * B X := by
                  rw [List.length_cons]; ring
                exact (Nat.add_le_add hstep (ih ord X htail)).trans heq.le
            | done ord' ps =>
                simp only [Prog.cost_pure', Nat.add_zero]
                have heq : B X + ds.length * B X = (d :: ds).length * B X := by
                  rw [List.length_cons]; ring
                exact (Nat.add_le_add hstep (ih ord X htail)).trans heq.le
      · rw [ite_eq_right hlink]
        simp

/-- Uniform `PolyB` cost bound for the chain, conditional on a `PolyB` bound on the level count
and on the per-level cost. -/
theorem paStepL0KummerChainP_cost (_hO : Level0Spec O) {B_step B_n : ℕ → ℕ}
    (hB_step : PolyB B_step) (hB_n : PolyB B_n) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cur : ℕ)
      (ds : List (L0KummerData f.natDegree)),
      ds.length ≤ B_n (inSize f a) →
      (∀ d ∈ ds, (paStepL0PrimeKummerStepP f a d).cost O ≤ B_step (inSize f a)) →
      (paStepL0KummerChainP f a cur ds).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ : PolyB fun X => B_n X * B_step X := polyB_mul hB_n hB_step
  refine ⟨K, fun f a cur ds hlen hstep => ?_⟩
  calc (paStepL0KummerChainP f a cur ds).cost O
      ≤ ds.length * B_step (inSize f a) :=
        paStepL0KummerChainP_cost_le f a cur ds (inSize f a) hstep
    _ ≤ B_n (inSize f a) * B_step (inSize f a) := Nat.mul_le_mul_right _ hlen
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-! ### 6.8 Run equations of the combined driver -/

/-- The driver fails when the tensor-factor reduction fails. -/
theorem paStepL0PartBP_run_hb_fail (f : ℤ[X]) (a : List (ℚ × ℚ)) (tCap : ℕ)
    (d : L0HBData f.natDegree) (chain : List (L0KummerData f.natDegree))
    (hhb : (paStepL0HBReduceP f a d).run O = .fail) :
    (paStepL0PartBP f a tCap d chain).run O = .fail := by
  simp only [paStepL0PartBP, Prog.run_bind, hhb, Prog.run_pure']

/-- The driver fails when the chain fails. -/
theorem paStepL0PartBP_run_chain_fail (f : ℤ[X]) (a : List (ℚ × ℚ)) (tCap : ℕ)
    (d : L0HBData f.natDegree) (chain : List (L0KummerData f.natDegree))
    {ord zq : ℕ} {zs : List (SLP f.natDegree)}
    (hhb : (paStepL0HBReduceP f a d).run O = .reduced ord zq zs)
    (hch : (paStepL0KummerChainP f a ord (chain.take tCap)).run O = .fail) :
    (paStepL0PartBP f a tCap d chain).run O = .fail := by
  simp only [paStepL0PartBP, Prog.run_bind, hhb, hch, Prog.run_pure']

/-- The driver succeeds when both the reduction and the chain succeed. -/
theorem paStepL0PartBP_run_done (f : ℤ[X]) (a : List (ℚ × ℚ)) (tCap : ℕ)
    (d : L0HBData f.natDegree) (chain : List (L0KummerData f.natDegree))
    {ord zq : ℕ} {zs : List (SLP f.natDegree)}
    (hhb : (paStepL0HBReduceP f a d).run O = .reduced ord zq zs)
    {ord' : ℕ} {ps : List ℕ}
    (hch : (paStepL0KummerChainP f a ord (chain.take tCap)).run O = .done ord' ps) :
    (paStepL0PartBP f a tCap d chain).run O = .done ord' zq zs ps := by
  simp only [paStepL0PartBP, Prog.run_bind, hhb, hch, Prog.run_pure']

/-! ### 6.9 The driver: soundness and completeness -/

/-- Soundness of `paStepL0PartBP`: a `done` run is justified by a reduction together with a
certified prefix of the chain; a `fail` run certifies that no such pair exists. -/
theorem paStepL0PartBP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) (tCap : ℕ)
    (d : L0HBData f.natDegree) (chain : List (L0KummerData f.natDegree))
    {out : L0PartBOut f.natDegree}
    (hrun : (paStepL0PartBP f a tCap d chain).run O = out) :
    (∀ ord zq zs ps, out = .done ord zq zs ps →
        ∃ (e0 zq0 : ℕ) (zs0 : List (SLP f.natDegree)),
          (paStepL0HBReduceP f a d).run O = .reduced e0 zq0 zs0 ∧
          (l0HBAdmB d = true ∨ d.b = 1) ∧
          l0ChainCertB e0 (chain.take tCap) = true ∧
          ord = l0ChainFinalOrd e0 (chain.take tCap) ∧
          zq = zq0 ∧ zs = zs0 ∧
          ps = (chain.take tCap).map (fun e => e.pz)) ∧
    (out = .fail →
        (l0HBAdmB d = false ∧ d.b ≠ 1) ∨
        ∃ (e0 zq0 : ℕ) (zs0 : List (SLP f.natDegree)),
          (paStepL0HBReduceP f a d).run O = .reduced e0 zq0 zs0 ∧
          l0ChainCertB e0 (chain.take tCap) = false) := by
  cases hhb : (paStepL0HBReduceP f a d).run O with
  | fail =>
      rw [paStepL0PartBP_run_hb_fail f a tCap d chain hhb] at hrun
      obtain ⟨-, hbad⟩ := paStepL0HBReduceP_sound (O := O) f a d hhb
      refine ⟨?_, fun _ => Or.inl (hbad rfl)⟩
      intro ord zq zs ps h
      rw [← hrun] at h
      cases h
  | reduced e0 zq0 zs0 =>
      obtain ⟨hsound, -⟩ := paStepL0HBReduceP_sound (O := O) f a d hhb
      have hred : l0HBAdmB d = true ∨ d.b = 1 := by
        rcases hsound e0 zq0 zs0 rfl with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1
      cases hch : (paStepL0KummerChainP f a e0 (chain.take tCap)).run O with
      | fail =>
          rw [paStepL0PartBP_run_chain_fail f a tCap d chain hhb hch] at hrun
          have hbadch := paStepL0KummerChainP_fail_cert f a e0 (chain.take tCap) hch
          refine ⟨?_, fun _ => Or.inr ⟨e0, zq0, zs0, rfl, hbadch⟩⟩
          intro ord zq zs ps h
          rw [← hrun] at h
          cases h
      | done ord' ps' =>
          rw [paStepL0PartBP_run_done f a tCap d chain hhb hch] at hrun
          obtain ⟨hcert, hfin, hps⟩ := paStepL0KummerChainP_sound f a e0 (chain.take tCap) hch
          refine ⟨?_, fun hf => ?_⟩
          · intro ord zq zs ps h
            rw [← hrun] at h
            cases h
            exact ⟨e0, zq0, zs0, rfl, hred, hcert, hfin, rfl, rfl, hps⟩
          · rw [← hrun] at hf
            cases hf

/-- Completeness of `paStepL0PartBP`: a reduction to `(e0, zq, zs)` plus a certified chain from
`e0` makes the driver succeed. -/
theorem paStepL0PartBP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) (tCap : ℕ)
    (d : L0HBData f.natDegree) (chain : List (L0KummerData f.natDegree))
    {e0 zq : ℕ} {zs : List (SLP f.natDegree)}
    (hhb : (paStepL0HBReduceP f a d).run O = .reduced e0 zq zs)
    (hch : l0ChainCertB e0 (chain.take tCap) = true) :
    ∃ ord zq' zs' ps, (paStepL0PartBP f a tCap d chain).run O = .done ord zq' zs' ps := by
  obtain ⟨ord', ps, hrec⟩ := paStepL0KummerChainP_complete f a e0 (chain.take tCap) hch
  exact ⟨ord', zq, zs, ps, paStepL0PartBP_run_done f a tCap d chain hhb hrec⟩

/-! ### 6.10 The driver: cost -/

/-- Uniform `PolyB` cost bound for `paStepL0PartBP`, given `PolyB` bounds for the row count, block
size, capped chain length, and per-level cost. -/
theorem paStepL0PartBP_cost (hO : Level0Spec O) {B_r B_b B_n B_step : ℕ → ℕ}
    (hB_r : PolyB B_r) (hB_b : PolyB B_b) (hB_n : PolyB B_n) (hB_step : PolyB B_step) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (tCap : ℕ) (d : L0HBData f.natDegree)
      (chain : List (L0KummerData f.natDegree)),
      d.rows.length ≤ B_r (inSize f a) → d.b ≤ B_b (inSize f a) →
      chain.length ≤ B_n (inSize f a) →
      (∀ e ∈ chain.take tCap,
        (paStepL0PrimeKummerStepP f a e).cost O ≤ B_step (inSize f a)) →
      (paStepL0PartBP f a tCap d chain).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Khb, hKhb⟩ := paStepL0HBReduceP_cost (O := O) hO hB_r hB_b
  obtain ⟨Kch, hKch⟩ := paStepL0KummerChainP_cost (O := O) hO hB_step hB_n
  let G : ℕ → ℕ := fun X => Khb * (X + 2) ^ Khb + Kch * (X + 2) ^ Kch
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a tCap d chain hr hb hn hs => ?_⟩
  have htake : (chain.take tCap).length ≤ B_n (inSize f a) :=
    (List.length_take_le' tCap chain).trans hn
  have hhb := hKhb f a d hr hb
  have hchAll : ∀ cur : ℕ,
      (paStepL0KummerChainP f a cur (chain.take tCap)).cost O ≤
        Kch * (inSize f a + 2) ^ Kch :=
    fun cur => hKch f a cur (chain.take tCap) htake hs
  have hmain : (paStepL0PartBP f a tCap d chain).cost O ≤
      (paStepL0HBReduceP f a d).cost O + Kch * (inSize f a + 2) ^ Kch := by
    unfold paStepL0PartBP
    rw [Prog.cost_bind]
    cases hhbr : (paStepL0HBReduceP f a d).run O with
    | fail =>
        simp only [Prog.cost_pure', Nat.add_zero]
        exact Nat.le_add_right _ _
    | reduced e0 zq zs =>
        simp only [Prog.cost_bind]
        cases hchr : (paStepL0KummerChainP f a e0 (chain.take tCap)).run O <;>
          simp only [Prog.cost_pure', Nat.add_zero] <;>
          exact Nat.add_le_add_left (hchAll e0) _
  calc (paStepL0PartBP f a tCap d chain).cost O
      ≤ (paStepL0HBReduceP f a d).cost O + Kch * (inSize f a + 2) ^ Kch := hmain
    _ ≤ Khb * (inSize f a + 2) ^ Khb + Kch * (inSize f a + 2) ^ Kch :=
        Nat.add_le_add_right hhb _
    _ = G (inSize f a) := rfl
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-! ### 6.11 Ambient-degree bounds -/

/-- The recovered outer order of the tensor-factor reduction is at most the ambient degree:
`e² ≤ n` and `0 < e` give `e ≤ n`. -/
theorem l0_hbOrder_le_ambient {e n : ℕ} (he : 0 < e) (h : e * e ≤ n) : e ≤ n :=
  (Nat.le_mul_of_pos_right e he).trans h

/-- The Kummer rank is at most the number of coordinates, `R_kum ⊆ F_{p_z}^l`. -/
theorem l0_kummerRank_le_coords {n : ℕ} {d : L0KummerData n} (h : l0KummerAdmB d = true) :
    d.kumRank ≤ d.l :=
  (l0KummerAdmB_eq_true_iff.1 h).2.1

/-- The number of prime levels is at most `m` when `2^k ≤ m` (the levels are distinct primes). -/
theorem l0_kummerLevels_le_ambient {k m : ℕ} (h : 2 ^ k ≤ m) : k ≤ m :=
  (Nat.lt_two_pow_self (n := k)).le.trans h

/-- The number of prime levels is at most `inSize f a`, for `2^k ≤ deg f`. -/
theorem l0_partBLevels_le_inSize {f : ℤ[X]} {a : List (ℚ × ℚ)} {k : ℕ}
    (h : 2 ^ k ≤ f.natDegree) : k ≤ inSize f a :=
  (l0_kummerLevels_le_ambient h).trans
    ((natDegree_le_polySize f).trans (Nat.le_add_right _ _))

/-- Ambient-degree cost bound for the combined driver of a Cartesian candidate `cand`: with row
count and block size at most the candidate's `l` and `m`, and the chain capped at `m`, the cost is
polynomial in `inSize f a` given a `PolyB` per-level bound. -/
theorem paStepL0PartBP_cost_ambient (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (cand : CartProdCand f.natDegree) (d : L0HBData f.natDegree)
    (chain : List (L0KummerData f.natDegree)) {B_step : ℕ → ℕ} (hB_step : PolyB B_step)
    (hrows : d.rows.length ≤ cand.l) (hb : d.b ≤ cand.m) (hlen : chain.length ≤ cand.m)
    (hstep : ∀ e ∈ chain, (paStepL0PrimeKummerStepP f a e).cost O ≤ B_step (inSize f a)) :
    ∃ K : ℕ, (paStepL0PartBP f a cand.m d chain).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := paStepL0PartBP_cost (O := O) hO
    (B_r := fun _ => cand.l) (B_b := fun _ => cand.m) (B_n := fun _ => cand.m)
    (B_step := B_step) (polyB_const _) (polyB_const _) (polyB_const _) hB_step
  refine ⟨K, hK f a cand.m d chain hrows hb hlen ?_⟩
  intro e he
  exact hstep e ((List.take_prefix cand.m chain).subset he)

end Proofs

/-! ## Section 7: Audit -/

#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0HBAdmB_eq_true_iff
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.hbFaithfulB_eq_true_iff
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0HBReduceP_run
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0HBReduceP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0HBReduceP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0HBReduceP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0KummerAdmB_eq_true_iff
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PrimeKummerStepP_run
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PrimeKummerStepP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PrimeKummerStepP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PrimeKummerStepP_zSLP_bounds
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PrimeKummerStepP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_cons
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_run_link_fail
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_run_step_fail
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_run_rec_fail
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_run_done
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0ChainCertB_cons
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0ChainFinalOrd_cons
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_le_mul_succ
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_fail_cert
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_cost_le
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP_run_hb_fail
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP_run_chain_fail
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP_run_done
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_hbOrder_le_ambient
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_kummerRank_le_coords
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_kummerLevels_le_ambient
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_partBLevels_le_inSize
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP_cost_ambient

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPBranch

/-!
# Program, Unconditional Length/Cost Helpers, and Step-2 Unconditional Cost (`SubgroupInvSLPReduce`)

Splits the recursive `ConstructInv` (`Full_B_Algorithm.md` Theorem 2.2) engine and its
unconditional structural/cost helpers into a focused <= 1,500-line module imported by
`SubgroupInvSLP.lean`:
1. `constructInvPerfAuxP`, `constructInvSLPP` (+ `#assert_computable`).
2. Unconditional length/measure/cost helpers (`slp_const0_meas`, `actionStabP_lens_le`,
   `cosetSubgroupBFSP_lens_le`, `constructInvStep1ReduceP_lens_le`, `bfsSubP_cost_uncond`,
   `symmetrizeSLPP_meas_uncond`, `constructInvPrimLeafP_wf_uncond`).
3. Unconditional Step-2 body invariant & single-exponential cost (`step2_body_wf_cost_uncond`),
   plus recursion combination helpers (`rec_cost_combine_le`, `aux_loc_term_le`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core OuterShared

/-! ## 1. Programs (`constructInvPerfAuxP`, `constructInvSLPP`) -/

section Programs

/-- Fueled recursive perfect-core invariant builder for `ConstructInv`. -/
def constructInvPerfAuxP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_amb : ℕ) :
    ℕ → List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
      List (Fin f.natDegree) → GProg (SLP f.natDegree)
  | 0, _, _, _ => pure ⟨[.const 0]⟩
  | fuel + 1, gGens, m1Gens, pts => do
    let n := f.natDegree
    let r := pts.length
    if _hbad : r < 5 ∨ n < r ∨ n * n < gGens.length ∨ n * n < m1Gens.length then
      pure ⟨[.const 0]⟩
    else do
      let orbs ← computeOrbitsP r (gGens.map (restrictPerm pts))
      if _h2 : 2 ≤ orbs.length then do
        let oPts ← constructInvSelectOrbitP n pts orbs gGens m1Gens
        if _hlt : oPts.length < r then
          constructInvPerfAuxP f a M_amb fuel gGens m1Gens oPts
        else
          pure ⟨[.const 0]⟩
      else do
        let mb ← findMaximalBlocksP r (gGens.map (restrictPerm pts))
        match mb with
        | none =>
          let B := pts.map fun x => [x]
          constructInvPrimLeafP f a M_amb B gGens
            (gGens.map (blockPermOf B)) (m1Gens.map (blockPermOf B))
        | some B0 =>
          match B0.map fun b => b.map fun i => pts[i] with
          | [] => pure ⟨[.const 0]⟩
          | b0 :: rest =>
            let B := b0 :: rest
            if _hBok : 2 ≤ B.length ∧ B.length < r ∧ 2 ≤ b0.length ∧
                b0.length * B.length = r ∧ (B.all fun b => decide (b.length ≤ r)) = true then do
              let bSurj ← isSubgroupGenP B.length
                (gGens.map (blockPermOf B)) (m1Gens.map (blockPermOf B))
              if bSurj then
                constructInvStep2BodyP f a M_amb
                  (constructInvPerfAuxP f a M_amb fuel) b0 rest gGens m1Gens
              else
                constructInvPrimLeafP f a M_amb B gGens
                  (gGens.map (blockPermOf B)) (m1Gens.map (blockPermOf B))
            else
              pure ⟨[.const 0]⟩

/-- info: GaloisGroups.E2E.Primitive.constructInvPerfAuxP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.constructInvPerfAuxP

/-- Top-level `ConstructInv(H, K₁, pts)` program (`Full_B_Algorithm.md` Theorem 2.2):
reduces to `G = H^∞`, `M₁ = G ⊓ K₁`, calls `constructInvPerfAuxP`, and lifts via
`symmetrizeSLPP` over `M₁ \ K₁`. -/
def constructInvSLPP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (hGens k1Gens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)) :
    GProg (SLP f.natDegree) := do
  let n := f.natDegree
  if _hpts : pts.length < 5 ∨ n < pts.length then
    pure ⟨[.const 0]⟩
  else do
    let red ← constructInvStep1ReduceP n pts hGens k1Gens
    let M_amb := 6 ^ (3 * pts.length) * M
    let w_p ← constructInvPerfAuxP f a M_amb pts.length red.gGens red.m1Gens pts
    symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1

/-- info: GaloisGroups.E2E.Primitive.constructInvSLPP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.constructInvSLPP

end Programs

/-! ## 2. Unconditional Structural, Length, and Cost Helpers -/

section UnconditionalHelpers

lemma slp_const0_wf (n B : ℕ) (hB2 : 2 ≤ B) :
    (⟨[.const 0]⟩ : SLP n).WellFormed ∧
    (⟨[.const 0]⟩ : SLP n).ConstBitsLe B ∧
    (⟨[.const 0]⟩ : SLP n).gates.length = 1 ∧
    (⟨[.const 0]⟩ : SLP n).deg = 1 := by
  refine ⟨⟨by simp, fun m hm => ?_⟩, fun g hg => ?_, by simp, ?_⟩
  · simp only [List.length_singleton] at hm
    have hm0 : m = 0 := by omega
    subst hm0; simp [SLPGate.refsLt]
  · simp only [List.mem_singleton] at hg
    subst hg
    have hbl : bitLen (0 : ℤ) ≤ 2 := by unfold bitLen; simp
    exact hbl.trans hB2
  · simp [SLP.deg, SLP.degs, slpScan, SLPGate.deg]

lemma slp_const0_meas (n M_amb q p : ℕ) (hq : 1 ≤ q) :
    let w : SLP n := ⟨[.const 0]⟩
    w.WellFormed ∧
    w.ConstBitsLe (10 * n + 4 * Nat.size (M_amb + 2) + 20) ∧
    w.gates.length + 3 ≤ 100 * q * 6 ^ p * (n + 2) ∧
    w.deg ≤ 100 * q * 6 ^ p * (n + 2) := by
  have hw := slp_const0_wf n (10 * n + 4 * Nat.size (M_amb + 2) + 20) (by omega)
  have h6 : 1 ≤ 6 ^ p := Nat.one_le_pow p 6 (by omega)
  have hg : 1 + 3 ≤ 100 * q * 6 ^ p * (n + 2) := by
    calc 1 + 3 = 4 := by decide
      _ ≤ 100 * 1 * 1 * 2 := by decide
      _ ≤ 100 * q * 6 ^ p * (n + 2) := by gcongr; omega
  exact ⟨hw.1, hw.2.1, hw.2.2.1 ▸ hg, hw.2.2.2 ▸ (Nat.le_add_right 1 3).trans hg⟩

lemma actionStabP_lens_le (O : GOracle) {n : ℕ} {α : Type} [DecidableEq α]
    (act : Perm (Fin n) → α → α) (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ) :
    ((actionStabP act gens x₀ cap).run O).1.length ≤ n * n ∧
    ((actionStabP act gens x₀ cap).run O).2.length ≤ max cap 1 := by
  let reds := (simsReduceP gens).run O
  let orb := (actionOrbitBFSP act reds x₀ cap).run O
  have h1 : ((actionStabP act gens x₀ cap).run O).1 = (simsReduceP (actionSchreierGens act reds orb)).run O := by
    simp [actionStabP, reds, orb]
  refine ⟨h1 ▸ (simsReduceP_spec O (actionSchreierGens act reds orb)).2, ?_⟩
  have hexp : ∀ (syms : List (Perm (Fin n))) (l : List (α × Perm (Fin n))),
      l.length ≤ max cap 1 → (actionOrbitExpand act syms cap l).length ≤ max cap 1 := by
    intro syms l hl
    have hstep : ∀ (ps : List (α × Perm (Fin n))) (acc : List (α × Perm (Fin n))),
        acc.length ≤ max cap 1 →
        (ps.foldl (fun acc p => syms.foldl (fun acc' g =>
          let y := act g p.1
          if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
            acc' ++ [(y, normPerm (g * p.2))]
          else acc') acc) acc).length ≤ max cap 1 := by
      intro ps; induction ps with
      | nil => intro acc ha; exact ha
      | cons p tl ih =>
        intro acc ha; simp only [List.foldl_cons]; refine ih _ ?_
        have hgs : ∀ (gs : List (Perm (Fin n))) (a : List (α × Perm (Fin n))),
            a.length ≤ max cap 1 →
            (gs.foldl (fun acc' g =>
              let y := act g p.1
              if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
                acc' ++ [(y, normPerm (g * p.2))]
              else acc') a).length ≤ max cap 1 := by
          intro gs; induction gs with
          | nil => intro a ha'; exact ha'
          | cons g tlg ihg =>
            intro a ha'; simp only [List.foldl_cons]
            split_ifs with hc
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              refine ihg _ ?_
              simp only [List.length_append, List.length_singleton]
              have := le_max_left cap 1
              omega
            · exact ihg _ ha'
        exact hgs syms acc ha
    exact hstep l l hl
  have hiter : ∀ (syms : List (Perm (Fin n))) (k : ℕ) (l : List (α × Perm (Fin n))),
      l.length ≤ max cap 1 → (actionOrbitIter act syms cap k l).length ≤ max cap 1 := by
    intro syms k; induction k with
    | zero => intro l hl; exact hl
    | succ k ih =>
      intro l hl; simp only [actionOrbitIter]
      split_ifs; · exact hl
      · exact ih _ (hexp syms l hl)
  simp only [actionStabP, Prog.run_bind, run_simsReduceP, Prog.run_pure', actionOrbitBFSP]
  exact hiter _ cap [(x₀, 1)] (by simp)

lemma cosetSubgroupBFSP_lens_le (O : GOracle) {n : ℕ}
    (A_gens : List (Perm (Fin n))) (memK : Perm (Fin n) → GProg Bool) (cap : ℕ) :
    ((cosetSubgroupBFSP n A_gens memK cap).run O).1.length ≤ n * n ∧
    ((cosetSubgroupBFSP n A_gens memK cap).run O).2.length ≤ max cap 1 := by
  let reds := (simsReduceP A_gens).run O
  let syms := reds ++ reds.map fun g => normPerm g⁻¹
  let cosets := (cosetBFSIterP memK syms (max cap 1) (max cap 1) [1] 0).run O
  let sch := (cosetSchreierGensP memK reds cosets).run O
  have h1 : ((cosetSubgroupBFSP n A_gens memK cap).run O).1 = (simsReduceP sch).run O := by
    simp [cosetSubgroupBFSP, reds, syms, cosets, sch]
  refine ⟨h1 ▸ (simsReduceP_spec O sch).2, ?_⟩
  let cap' := max cap 1
  have hexp : ∀ (syms' : List (Perm (Fin n))) (orb : List (Perm (Fin n))) (newIdx : ℕ),
      orb.length ≤ cap' →
      ((cosetExpandFrontierP memK syms' cap' orb newIdx).run O).1.length ≤ cap' := by
    intro syms' orb newIdx horb
    simp only [cosetExpandFrontierP, Prog.run_bind, Prog.run_pure']
    have houter : ∀ (ps : List (Perm (Fin n))) (acc : List (Perm (Fin n))),
        acc.length ≤ cap' →
        ((ps.foldlM (fun (acc : List (Perm (Fin n))) (p : Perm (Fin n)) =>
          syms'.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
            if acc'.length < cap' then do
              let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
              pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
            else pure acc') acc) acc).run O).length ≤ cap' := by
      intro ps; induction ps with
      | nil => intro acc ha; simp [Prog.run_pure', ha]
      | cons p tl ih =>
        intro acc ha; simp only [List.foldlM_cons, Prog.run_bind]; refine ih _ ?_
        have hinner : ∀ (gs : List (Perm (Fin n))) (a : List (Perm (Fin n))),
            a.length ≤ cap' →
            ((gs.foldlM (fun (acc' : List (Perm (Fin n))) (s : Perm (Fin n)) => do
              if acc'.length < cap' then do
                let rep? ← cosetFindRepP memK acc' (normPerm (s * p))
                pure (if rep?.isSome then acc' else acc' ++ [normPerm (s * p)])
              else pure acc') a).run O).length ≤ cap' := by
          intro gs; induction gs with
          | nil => intro a ha'; simp [Prog.run_pure', ha']
          | cons s tlg ihg =>
            intro a ha'; simp only [List.foldlM_cons, Prog.run_bind]; refine ihg _ ?_
            split_ifs with hc
            · simp only [Prog.run_bind, Prog.run_pure']
              split_ifs
              · exact ha'
              · simp only [List.length_append, List.length_singleton]; omega
            · simpa [Prog.run_pure'] using ha'
        exact hinner syms' acc ha
    exact houter (orb.drop newIdx) orb horb
  have hiter : ∀ (syms' : List (Perm (Fin n))) (k : ℕ) (orb : List (Perm (Fin n))) (newIdx : ℕ),
      orb.length ≤ cap' → ((cosetBFSIterP memK syms' cap' k orb newIdx).run O).length ≤ cap' := by
    intro syms' k; induction k with
    | zero => intro orb _ horb; simpa [cosetBFSIterP] using horb
    | succ k ih =>
      intro orb newIdx horb; simp only [cosetBFSIterP]
      split_ifs
      · simpa [Prog.run_pure'] using horb
      · simp only [Prog.run_bind]
        exact ih _ _ (hexp syms' orb newIdx horb)
  simp only [cosetSubgroupBFSP, Prog.run_bind, run_simsReduceP, Prog.run_pure']
  exact hiter _ cap' [1] 0 (by simp [cap'])

lemma constructInvStep1ReduceP_lens_le (O : GOracle) {n : ℕ}
    (pts : List (Fin n)) (hGens k1Gens : List (Perm (Fin n))) :
    let out := (constructInvStep1ReduceP n pts hGens k1Gens).run O
    out.gGens.length ≤ n * n ∧
    out.m1Gens.length ≤ n * n ∧
    out.ts_K1M1.length ≤ max (6 ^ (pts.length - 1)) 1 ∧
    out.ts_HK1.length ≤ max pts.length 1 := by
  let gPts := (perfCorePtsP pts.length (hGens.map (restrictPerm pts))).run O
  let ch := (stabChainP pts.length gPts).run O
  let prG := (cosetSubgroupBFSP n hGens (fun g => memChainP ch (restrictPerm pts g))
    (6 ^ (pts.length - 1))).run O
  have h1 := cosetSubgroupBFSP_lens_le O hGens (fun g => memChainP ch (restrictPerm pts g))
    (6 ^ (pts.length - 1))
  have h2 := cosetSubgroupBFSP_lens_le O k1Gens (fun k => isSubgroupGenP n [k] prG.1)
    (6 ^ (pts.length - 1))
  have h3 := cosetSubgroupBFSP_lens_le O hGens (fun h => isSubgroupGenP n [h] k1Gens)
    pts.length
  simp only [constructInvStep1ReduceP, homPreimageP, Prog.run_bind, Prog.run_pure']
  exact ⟨h1.1, h2.1, h2.2, h3.2⟩

lemma bfsSubP_cost_uncond {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n M : ℕ) (gGens uGens : List (Perm (Fin n))),
      (bfsSubP n M gGens uGens).cost O ≤ K * (M + n + gGens.length + uGens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Ks, hKs⟩ := cost_stabChainP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  let C : ℕ := Ks + 4 * Kr + 20 * (K₀ * 3 ^ K₀) + 20
  refine ⟨C, fun n M gGens uGens => ?_⟩
  let X := M + n + gGens.length + uGens.length + 2
  have hX1 : 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  simp only [bfsSubP, Prog.cost_bind]
  let uChain := (stabChainP n uGens).run O
  have hc1 : (stabChainP n uGens).cost O ≤ Ks * X ^ Ks :=
    (hKs n uGens).trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left (by omega) Ks))
  obtain ⟨hlen, hL⟩ := chainInv_length_le (stabChain_spec n uGens)
  rw [List.length_finRange] at hlen
  have huChain_L : ∀ p ∈ uChain, p.2.length ≤ n := by simpa [uChain, run_stabChainP] using hL
  have huChain_len : uChain.length = n := by simpa [uChain, run_stabChainP] using hlen
  have hmem_cost : ∀ g : Perm (Fin n), (memChainP uChain g).cost O ≤ X ^ 3 * (K₀ * 3 ^ K₀) := fun g => by
    have h1 := cost_memChainP_le O uChain g huChain_L
    rw [huChain_len] at h1
    have hnn : n * n + 1 ≤ X ^ 3 := by
      have hsq : n * n ≤ X ^ 2 := (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq X).symm
      have h1x : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX1
      calc n * n + 1 ≤ X ^ 2 + X ^ 2 := by omega
        _ = 2 * X ^ 2 := by ring
        _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ hX2
        _ = X ^ 3 := by ring
    exact h1.trans (Nat.mul_le_mul hnn (hK₀ (.prim .step)))
  have hc2 := cosetSubgroupBFSP_cost_le O gGens (fun g => memChainP uChain g) M
    (X ^ 3 * (K₀ * 3 ^ K₀)) Kr (fun _ gs => hKr _ gs) hmem_cost
  have hcap_X : max M 1 ≤ X := by omega
  have hNsch : n + max M 1 * (n * n) + 2 ≤ X ^ 4 := by
    have hsq : n * n ≤ X ^ 2 := (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq X).symm
    have hmul : max M 1 * (n * n) ≤ X ^ 3 := (Nat.mul_le_mul hcap_X hsq).trans_eq (by ring)
    have hX_3 : X ≤ X ^ 3 := le_self_pow₀ hX1 (by omega)
    calc n + max M 1 * (n * n) + 2 ≤ X + X ^ 3 := by omega
      _ ≤ X ^ 3 + X ^ 3 := by omega
      _ = 2 * X ^ 3 := by ring
      _ ≤ X * X ^ 3 := Nat.mul_le_mul_right _ hX2
      _ = X ^ 4 := by ring
  let YC := X ^ C
  have hA1 : Kr * (n + gGens.length + 2) ^ Kr ≤ Kr * YC :=
    Nat.mul_le_mul_left Kr ((Nat.pow_le_pow_left (by omega) Kr).trans
      (Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)))
  have hA2 : Kr * (n + max M 1 * (n * n) + 2) ^ Kr ≤ Kr * YC := by
    refine Nat.mul_le_mul_left Kr ?_
    calc (n + max M 1 * (n * n) + 2) ^ Kr ≤ (X ^ 4) ^ Kr := Nat.pow_le_pow_left hNsch Kr
      _ = X ^ (4 * Kr) := by rw [← pow_mul]
      _ ≤ YC := Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
  have hnn : n * n ≤ X ^ 2 := (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq X).symm
  have hpow : X ^ 7 ≤ YC := Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
  let T₀ := K₀ * 3 ^ K₀
  have hb1 : max M 1 * (2 * (n * n) * (max M 1 * (X ^ 3 * T₀))) ≤ 2 * T₀ * X ^ 7 := by
    calc max M 1 * (2 * (n * n) * (max M 1 * (X ^ 3 * T₀)))
        ≤ X * (2 * X ^ 2 * (X * (X ^ 3 * T₀))) := by gcongr
      _ = 2 * T₀ * X ^ 7 := by ring
  have hb2 : max M 1 * (n * n) * (max M 1 * (X ^ 3 * T₀)) ≤ T₀ * X ^ 7 := by
    calc max M 1 * (n * n) * (max M 1 * (X ^ 3 * T₀))
        ≤ X * X ^ 2 * (X * (X ^ 3 * T₀)) := by gcongr
      _ = T₀ * X ^ 7 := by ring
  have hA3 : max M 1 * (2 * (n * n) * (max M 1 * (X ^ 3 * T₀))) +
      max M 1 * (n * n) * (max M 1 * (X ^ 3 * T₀)) ≤ 3 * T₀ * YC := by
    have hsum12 : 2 * T₀ * X ^ 7 + T₀ * X ^ 7 = 3 * T₀ * X ^ 7 := by ring
    exact (Nat.add_le_add hb1 hb2).trans (by rw [hsum12]; exact Nat.mul_le_mul_left _ hpow)
  have hc2' : (cosetSubgroupBFSP n gGens (fun g => memChainP uChain g) M).cost O ≤
      (2 * Kr + 3 * T₀) * YC := by
    have h12 : ∀ a b y : ℕ, a * y + a * y + 3 * b * y = (2 * a + 3 * b) * y := fun a b y => by ring
    exact (hc2.trans (Nat.add_le_add (Nat.add_le_add hA1 hA2) hA3)).trans_eq (h12 Kr T₀ YC)
  have hc1' : (stabChainP n uGens).cost O ≤ Ks * YC :=
    hc1.trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)))
  have hC_ge : Ks + (2 * Kr + 3 * T₀) ≤ C := by dsimp only [C, T₀]; omega
  calc _ ≤ Ks * YC + (2 * Kr + 3 * T₀) * YC := Nat.add_le_add hc1' hc2'
    _ = (Ks + (2 * Kr + 3 * T₀)) * YC := (add_mul _ _ _).symm
    _ ≤ C * YC := Nat.mul_le_mul_right YC hC_ge

lemma bitLen_le_Mamb_sep_plus1 {n M_amb c : ℕ}
    (hc : c ≤ 1 + n * (M_amb + 1) * (M_amb + 1)) :
    bitLen (c : ℤ) ≤ 10 * n + 4 * Nat.size (M_amb + 2) + 20 := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hM : M_amb + 2 < 2 ^ Nat.size (M_amb + 2) := Nat.size_le.1 le_rfl
  have hM' : M_amb + 1 < 2 ^ Nat.size (M_amb + 2) := by omega
  have hlt : c < 2 ^ (n + 2 * Nat.size (M_amb + 2) + 2) := by
    have hmul : n * (M_amb + 1) * (M_amb + 1) <
        2 ^ n * 2 ^ Nat.size (M_amb + 2) * 2 ^ Nat.size (M_amb + 2) :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hn hM') hM'
    have hpow : 2 ^ n * 2 ^ Nat.size (M_amb + 2) * 2 ^ Nat.size (M_amb + 2) =
        2 ^ (n + 2 * Nat.size (M_amb + 2)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_ge1 : 1 ≤ 2 ^ (n + 2 * Nat.size (M_amb + 2)) := Nat.one_le_pow _ _ (by omega)
    calc c ≤ 1 + n * (M_amb + 1) * (M_amb + 1) := hc
      _ ≤ 2 * 2 ^ (n + 2 * Nat.size (M_amb + 2)) := by omega
      _ < 4 * 2 ^ (n + 2 * Nat.size (M_amb + 2)) := by omega
      _ = 2 ^ (n + 2 * Nat.size (M_amb + 2) + 2) := by rw [pow_add]; ring
  unfold bitLen; rw [Int.natAbs_natCast]
  have := Nat.size_le.2 hlt; omega

lemma symmetrizeSLPP_meas_uncond (O : GOracle) {f : ℤ[X]} {a : List (ℚ × ℚ)} {M : ℕ}
    {z : SLP f.natDegree} (hzW : z.WellFormed) (ts_KW ts_AK : List (Perm (Fin f.natDegree))) :
    let w := (symmetrizeSLPP f a M z ts_KW ts_AK).run O
    w.WellFormed ∧
    w.gates.length = 2 + ts_KW.length * (z.gates.length + 2) ∧
    w.deg ≤ 1 + ts_KW.length * (max z.deg 1 + 1) ∧
    (∀ {B : ℕ}, 2 ≤ B → bitLen ((ts_KW.length * ts_AK.tail.length : ℕ) : ℤ) ≤ B →
      z.ConstBitsLe B → w.ConstBitsLe B) := by
  intro w
  let zs := ts_KW.map fun (c : Perm (Fin f.natDegree)) => z.relabel (⇑c)
  have hzsW : ∀ u ∈ zs, u.WellFormed := fun u hu => by
    rcases List.mem_map.1 hu with ⟨c, _, rfl⟩; exact slp_wellFormed_relabel hzW c
  let t0 := (findSepIntP 0 (ts_KW.length * ts_AK.tail.length) fun t =>
    sepFromOneP f a M (prodShiftSLP f.natDegree t zs) ts_AK.tail).run O
  have hw_eq : w = prodShiftSLP f.natDegree t0 zs := by simp [w, symmetrizeSLPP, t0, zs]
  have hsp := prodShiftSLP_spec.{0} f.natDegree t0 zs hzsW
  have hsumG : (zs.map fun u => u.gates.length + 2).sum = ts_KW.length * (z.gates.length + 2) := by
    have hrep : zs.map (fun u => u.gates.length + 2) =
        List.replicate ts_KW.length (z.gates.length + 2) := by
      apply List.ext_getElem (by simp [zs])
      intro i _ _; simp [zs, SLP.relabel]
    rw [hrep, List.sum_replicate, smul_eq_mul]
  have hsumD : (zs.map fun u => max u.deg 1 + 1).sum = ts_KW.length * (max z.deg 1 + 1) := by
    have hrep : zs.map (fun u => max u.deg 1 + 1) =
        List.replicate ts_KW.length (max z.deg 1 + 1) := by
      apply List.ext_getElem (by simp [zs])
      intro i _ _; simp [zs, slp_deg_relabel]
    rw [hrep, List.sum_replicate, smul_eq_mul]
  refine ⟨hw_eq ▸ hsp.1, hw_eq ▸ hsp.2.2.1.trans (congrArg (2 + ·) hsumG),
    hw_eq ▸ hsp.2.2.2.1.trans_eq (congrArg (1 + ·) hsumD), fun {B} hB2 hbit hzCB => ?_⟩
  have htb := findSepIntP_run_bounds O 0 (ts_KW.length * ts_AK.tail.length)
    (fun t => sepFromOneP f a M (prodShiftSLP f.natDegree t zs) ts_AK.tail)
  have ht0_lo : 0 ≤ t0 := htb.1
  have ht0_hi : t0 ≤ ((ts_KW.length * ts_AK.tail.length : ℕ) : ℤ) := by simpa [t0] using htb.2
  have ht0_bit : bitLen t0 ≤ B := by
    have hnat : t0.natAbs ≤ ts_KW.length * ts_AK.tail.length := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg ht0_lo]; exact ht0_hi
    have hmono : bitLen t0 ≤ bitLen ((ts_KW.length * ts_AK.tail.length : ℕ) : ℤ) := by
      unfold bitLen; rw [Int.natAbs_natCast]; exact Nat.add_le_add_right (Nat.size_le_size hnat) 1
    exact hmono.trans hbit
  rw [hw_eq]
  refine prodShiftSLP_constBitsLe ht0_bit hB2 zs fun u hu => ?_
  rcases List.mem_map.1 hu with ⟨c, _, rfl⟩
  exact (SLP.constBitsLe_relabel c B).2 hzCB

lemma constructInv_rec_meas_le_b2 {r d b n kts wpg wpd : ℕ}
    (hd2 : 2 ≤ d) (hb2 : 2 ≤ b) (hdbr : d * b = r) (hkts : kts ≤ 6 ^ (b - 1))
    (hwpg : wpg + 3 ≤ 100 * b * 6 ^ b * (n + 2)) (hwpd : wpd ≤ 100 * b * 6 ^ b * (n + 2)) :
    let w1g := 2 + kts * (wpg + 2); let w1d := 1 + kts * (max wpd 1 + 1)
    let w1'g := w1g + (3 * b + 2) + 3; let w1'd := max w1d (2 * b + 1) + 2
    let wg := 2 + d * (w1'g + 2); let wd := 1 + d * (max w1'd 1 + 1)
    wg + 3 ≤ 100 * r * 6 ^ r * (n + 2) ∧ wd ≤ 100 * r * 6 ^ r * (n + 2) := by
  intro w1g w1d w1'g w1'd wg wd
  have hb6_1 : 1 ≤ 6 ^ (b - 1) := Nat.one_le_pow (b - 1) 6 (by omega)
  have h6b : 1 ≤ 6 ^ b := Nat.one_le_pow b 6 (by omega)
  have h2b_r : 2 * b ≤ r := by nlinarith only [hd2, hdbr]
  have hpow_drop : 6 * 6 ^ (2 * b - 1) ≤ 6 ^ r := by
    rw [show 6 * 6 ^ (2 * b - 1) = 6 ^ (2 * b) from by
      conv_rhs => rw [show 2 * b = (2 * b - 1) + 1 by omega, pow_succ']]
    exact Nat.pow_le_pow_right (by omega) h2b_r
  have h6_split : 6 ^ (b - 1) * 6 ^ b = 6 ^ (2 * b - 1) := by rw [← pow_add]; congr 1; omega
  have h6p : 1 ≤ 6 ^ (2 * b - 1) := Nat.one_le_pow _ 6 (by omega)
  have hmain_bound : d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) =
      100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
    calc d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2))
        = 100 * (d * b) * (6 ^ (b - 1) * 6 ^ b) * (n + 2) := by ring
      _ = 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by rw [hdbr, h6_split]
  have hslack : 100 * r * 6 ^ (2 * b - 1) * (n + 2) * 6 ≤ 100 * r * 6 ^ r * (n + 2) := by
    calc 100 * r * 6 ^ (2 * b - 1) * (n + 2) * 6 = 100 * r * (6 * 6 ^ (2 * b - 1)) * (n + 2) := by ring
      _ ≤ 100 * r * 6 ^ r * (n + 2) := by gcongr
  have hbase_r : 1 ≤ r := by nlinarith only [hd2, hb2, hdbr]
  have hdr : d ≤ r := by nlinarith only [hb2, hdbr]
  have h6b1_r : 6 ^ (b - 1) ≤ 6 ^ (2 * b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hw1g_le : w1g + (3 * b + 7) ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 3 * b + 9 := by
    dsimp only [w1g]; have := Nat.mul_le_mul hkts (show wpg + 2 ≤ 100 * b * 6 ^ b * (n + 2) by omega); omega
  have hg_final : wg + 3 ≤ d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + (3 * r + 9 * d + 5) := by
    dsimp only [wg, w1'g]; have hmul := Nat.mul_le_mul_left d hw1g_le
    have h2db : d * (3 * b + 9) = 3 * r + 9 * d := by rw [← hdbr]; ring
    linarith only [hmul, h2db]
  have hadd_g : 3 * r + 9 * d + 5 ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
    calc 3 * r + 9 * d + 5 ≤ 3 * r + 9 * r + 5 * r := by gcongr; omega
      _ = 17 * r * 1 * 1 := by ring
      _ ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by gcongr; omega; omega
  refine ⟨by linarith only [hg_final, hmain_bound, hadd_g, hslack], ?_⟩
  have h1le : 1 ≤ 100 * b * 6 ^ b * (n + 2) := by
    calc 1 ≤ 100 * 2 * 1 * 2 := by norm_num
      _ ≤ 100 * b * 6 ^ b * (n + 2) := by gcongr; omega
  have hw1d_le : w1d ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 1 := by
    dsimp only [w1d]; have := Nat.mul_le_mul hkts (show max wpd 1 + 1 ≤ 100 * b * 6 ^ b * (n + 2) + 1 by omega); linarith only [this]
  have h2b_le : 2 * b + 1 ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 1 := by
    have h_b : 2 * b ≤ 100 * b * 6 ^ b * (n + 2) := by
      calc 2 * b = 2 * b * 1 * 1 := by ring
        _ ≤ 100 * b * 6 ^ b * (n + 2) := by gcongr; omega; omega
    have h2b_m := h_b.trans (Nat.le_mul_of_pos_left _ hb6_1); omega
  have hwd_le : wd ≤ d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + (d * 6 ^ (b - 1) + 4 * d + 1) := by
    dsimp only [wd]; have h1 : max w1'd 1 + 1 ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 4 := by dsimp only [w1'd]; omega
    linarith only [Nat.mul_le_mul_left d h1]
  have hadd_d : d * 6 ^ (b - 1) + 4 * d + 1 ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
    have h1 := Nat.mul_le_mul hdr h6b1_r
    have h2 : 4 * d + 1 ≤ 5 * r * 6 ^ (2 * b - 1) := by
      calc 4 * d + 1 ≤ 4 * r + r := by omega
        _ = 5 * r * 1 := by ring
        _ ≤ 5 * r * 6 ^ (2 * b - 1) := by gcongr
    have h3 : 6 * r * 6 ^ (2 * b - 1) ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
      calc 6 * r * 6 ^ (2 * b - 1) = 6 * r * 6 ^ (2 * b - 1) * 1 := by ring
        _ ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by gcongr; omega; omega
    have hadd : r * 6 ^ (2 * b - 1) + 5 * r * 6 ^ (2 * b - 1) = 6 * r * 6 ^ (2 * b - 1) := by ring
    linarith only [h1, h2, h3, hadd]
  linarith only [hwd_le, hmain_bound, hadd_d, hslack]

private lemma leaf_sym_arith_uncond {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    2 + p * (8 * q + 2) ≤ 40 * p * q ∧ 1 + p * (8 * q + 1) ≤ 40 * p * q := by
  have hpq : 2 ≤ p * q := by nlinarith only [hp, hq]
  exact ⟨by nlinarith only [hp, hq, hpq], by nlinarith only [hp, hq, hpq]⟩

private lemma leaf_meas_le_uncond {d n g dg : ℕ} (hd : 1 ≤ d)
    (hg : g ≤ 40 * 4 ^ d * d * (n + 2)) (hdg : dg ≤ 40 * 4 ^ d * d * (n + 2)) :
    g + 3 ≤ 100 * d * 6 ^ d * (n + 2) ∧ dg ≤ 100 * d * 6 ^ d * (n + 2) := by
  have h6 : 1 ≤ 6 ^ d := Nat.one_le_pow d 6 (by omega)
  have h46 : 4 ^ d ≤ 6 ^ d := Nat.pow_le_pow_left (by omega) d
  have h40g : 40 * 4 ^ d * d * (n + 2) ≤ 40 * d * 6 ^ d * (n + 2) := by
    calc 40 * 4 ^ d * d * (n + 2) = 40 * d * 4 ^ d * (n + 2) := by ring
      _ ≤ 40 * d * 6 ^ d * (n + 2) := by gcongr
  have h3_le : 3 ≤ 60 * d * 6 ^ d * (n + 2) := by
    calc 3 ≤ 60 * 1 * 1 * 2 := by norm_num
      _ ≤ 60 * d * 6 ^ d * (n + 2) := by gcongr; omega
  have h40_100 : 40 * d * 6 ^ d * (n + 2) ≤ 100 * d * 6 ^ d * (n + 2) := by gcongr; omega
  have h100 : 40 * d * 6 ^ d * (n + 2) + 60 * d * 6 ^ d * (n + 2) = 100 * d * 6 ^ d * (n + 2) := by ring
  exact ⟨by linarith only [hg, h40g, h3_le, h100], hdg.trans (h40g.trans h40_100)⟩

lemma constructInvPrimLeafP_wf_uncond (O : GOracle) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {M : ℕ} {B : List (List (Fin f.natDegree))}
    (hd1 : 1 ≤ B.length) (hdn : B.length ≤ f.natDegree) (hBall : ∀ b ∈ B, b.length ≤ f.natDegree)
    (gGens : List (Perm (Fin f.natDegree))) (gBGens uBGens : List (Perm (Fin B.length))) :
    let z := (constructInvPrimLeafP f a M B gGens gBGens uBGens).run O
    z.WellFormed ∧
    z.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M + 2) + 20) ∧
    z.gates.length + 3 ≤ 100 * B.length * 6 ^ B.length * (f.natDegree + 2) ∧
    z.deg ≤ 100 * B.length * 6 ^ B.length * (f.natDegree + 2) := by
  intro z
  let c₀ := (sepBlockProdsP f a (B.length * B.length * M + B.length) B).run O
  have hc0_bnds := findSepIntP_run_bounds O 0 (f.natDegree ^ 3)
    (fun c => sepDistinctSLPsP f a (B.length * B.length * M + B.length) (B.map (blockProdAtSLP f.natDegree c)))
  have hc0_lo : 0 ≤ c₀ := by simpa [c₀, sepBlockProdsP] using hc0_bnds.1
  have hc0_hi : c₀ ≤ ((f.natDegree ^ 3 : ℕ) : ℤ) := by simpa [c₀, sepBlockProdsP] using hc0_bnds.2
  have hc0_bit : bitLen c₀ ≤ 4 * f.natDegree + 2 := by
    have hnat : c₀.natAbs ≤ f.natDegree ^ 3 := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg hc0_lo]; exact hc0_hi
    have hlt : c₀.natAbs < 2 ^ (3 * f.natDegree + 1) := by
      calc c₀.natAbs ≤ f.natDegree ^ 3 := hnat
        _ < (2 ^ f.natDegree) ^ 3 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
        _ = 2 ^ (3 * f.natDegree) := by rw [← pow_mul]; ring_nf
        _ < 2 ^ (3 * f.natDegree + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    unfold bitLen; have := Nat.size_le.2 hlt; omega
  let ys := B.map (blockProdAtSLP f.natDegree c₀)
  have hys_wf : ∀ y ∈ ys, y.WellFormed := fun y hy => by
    rcases List.mem_map.1 hy with ⟨b, _, rfl⟩; exact (blockProdAtSLP_spec.{0} f.natDegree c₀ b).1
  have hys_cb : ∀ y ∈ ys, y.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M + 2) + 20) := fun y hy => by
    rcases List.mem_map.1 hy with ⟨b, _, rfl⟩
    exact blockProdAtSLP_constBitsLe (hc0_bit.trans (by omega)) (by omega) b
  have hng_wf : let w := (constructInvNonGiantLeafP f a M B gGens gBGens uBGens c₀).run O
      w.WellFormed ∧ w.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M + 2) + 20) ∧
      w.gates.length + 3 ≤ 100 * B.length * 6 ^ B.length * (f.natDegree + 2) ∧
      w.deg ≤ 100 * B.length * 6 ^ B.length * (f.natDegree + 2) := by
    intro w
    simp only [w, constructInvNonGiantLeafP, Prog.run_bind]
    let cap := 4 ^ B.length
    let liftGens := gGens.map fun g => pairPerm g (blockPermOf B g)
    let orb := ((actionOrbitBFSP (fun p σ => normPerm (sndPerm f.natDegree B.length p * σ))
      liftGens (1 : Perm (Fin B.length)) cap).run O).take cap
    let uElts := ((allGroupEltsP B.length uBGens cap).run O).take cap
    let tsGB := ((cosetSubgroupBFSP B.length gBGens (memGenP B.length uBGens) cap).run O).2.take cap
    let ts_UK := uElts.map (liftLookup f.natDegree B.length orb)
    let ts_GU := tsGB.map (liftLookup f.natDegree B.length orb)
    let gNonId := (orb.filter fun p => p.1 != 1).map (fun p => fstPerm f.natDegree B.length p.2)
    let sepTest : ℤ → GProg Bool := fun c =>
      sepFromOneP f a (cap * M + 1) (composeSLPs ys (hornerPtsSLP B.length (List.finRange B.length) c)) gNonId
    let c₁ := (findSepIntP 0 (B.length * gNonId.length) sepTest).run O
    let G := hornerPtsSLP B.length (List.finRange B.length) c₁
    let z₀ := composeSLPs ys G
    have hcap1 : 1 ≤ cap := Nat.one_le_pow B.length 4 (by decide)
    have hlen_UK : ts_UK.length ≤ cap := by
      dsimp only [ts_UK, uElts]; rw [List.length_map]; exact List.length_take_le _ _
    have hlen_GU : ts_GU.length ≤ cap := by
      dsimp only [ts_GU, tsGB]; rw [List.length_map]; exact List.length_take_le _ _
    have hlen_gNon : gNonId.length ≤ cap := by
      dsimp only [gNonId]; rw [List.length_map]
      exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
    have hc1_bnds := findSepIntP_run_bounds O 0 (B.length * gNonId.length) sepTest
    have hc1_lo : 0 ≤ c₁ := hc1_bnds.1
    have hc1_hi : c₁ ≤ ((B.length * gNonId.length : ℕ) : ℤ) := by simpa [c₁] using hc1_bnds.2
    have hc1_bit : bitLen c₁ ≤ 10 * f.natDegree + 4 * Nat.size (M + 2) + 20 := by
      have h42n : cap ≤ 2 ^ (2 * f.natDegree) := by
        dsimp only [cap]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : c₁.natAbs < 2 ^ (3 * f.natDegree + 1) := by
        have hnat : c₁.natAbs ≤ B.length * gNonId.length := by
          rw [← Int.ofNat_le, Int.natAbs_of_nonneg hc1_lo]; exact hc1_hi
        have hn2n : f.natDegree < 2 ^ f.natDegree := Nat.lt_two_pow_self
        calc c₁.natAbs ≤ B.length * gNonId.length := hnat
          _ ≤ f.natDegree * cap := Nat.mul_le_mul hdn hlen_gNon
          _ < 2 ^ f.natDegree * cap := Nat.mul_lt_mul_of_pos_right hn2n hcap1
          _ ≤ 2 ^ f.natDegree * 2 ^ (2 * f.natDegree) := Nat.mul_le_mul_left _ h42n
          _ = 2 ^ (3 * f.natDegree) := by rw [← pow_add]; ring_nf
          _ < 2 ^ (3 * f.natDegree + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      unfold bitLen; have := Nat.size_le.2 hlt; omega
    have hG := hornerPtsSLP_spec.{0} (List.finRange B.length) c₁
    have hz0_wf : z₀.WellFormed := composeSLPs_wellFormed hys_wf hG.1
    have hz0_cb : z₀.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M + 2) + 20) :=
      composeSLPs_constBitsLe (by omega) hys_cb (hG.2.2.2.2.2.1 (by omega) hc1_bit)
    have hmeas_z0 := composeSLPs_measure_le ys G
    have hys_each : ∀ s ∈ List.range B.length, (ys.getD s ⟨[]⟩).gates.length ≤ 3 * f.natDegree + 2 ∧
        (ys.getD s ⟨[]⟩).deg ≤ 2 * f.natDegree + 1 := fun s hs => by
      have hsB : s < B.length := List.mem_range.1 hs
      rw [List.getD_eq_getElem _ _ (by simpa [ys] using hsB), List.getElem_map]
      have hsp := blockProdAtSLP_spec.{0} f.natDegree c₀ (B[s]'hsB)
      have hb := hBall _ (List.getElem_mem hsB)
      omega
    have hsumG : ((List.range B.length).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum ≤
        B.length * (3 * f.natDegree + 2) := by
      have h1 := List.sum_le_length_nsmul ((List.range B.length).map fun s => (ys.getD s ⟨[]⟩).gates.length)
        (3 * f.natDegree + 2) fun k hk => by rcases List.mem_map.1 hk with ⟨s, hs, rfl⟩; exact (hys_each s hs).1
      simpa [List.length_map, List.length_range, smul_eq_mul] using h1
    have hmaxD : ((List.range B.length).map fun s => (ys.getD s ⟨[]⟩).deg).foldr max 1 ≤
        2 * f.natDegree + 1 := by
      have hfold : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 2 * f.natDegree + 1) →
          l.foldr max 1 ≤ 2 * f.natDegree + 1 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ih => intro hx; exact max_le (hx x List.mem_cons_self) (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))
      refine hfold _ fun k hk => ?_
      rcases List.mem_map.1 hk with ⟨s, hs, rfl⟩; exact (hys_each s hs).2
    have hz0_g : z₀.gates.length ≤ 8 * B.length * (f.natDegree + 2) := by
      have hG_len : G.gates.length ≤ 3 * B.length + 2 := by simpa [G] using hG.2.2.1.le
      have h1 : z₀.gates.length ≤ 1 + B.length * (3 * f.natDegree + 2) + (3 * B.length + 2) + 1 := by
        linarith only [hmeas_z0.1, hsumG, hG_len]
      exact h1.trans (by nlinarith only [hd1])
    have hz0_d : z₀.deg ≤ 8 * B.length * (f.natDegree + 2) := by
      have hG_deg : G.deg ≤ 2 * B.length + 1 := by simpa [G] using hG.2.2.2.1
      have hdm : max (2 * f.natDegree + 1) ((2 * B.length + 1) * (2 * f.natDegree + 2)) ≤
          8 * B.length * (f.natDegree + 2) :=
        max_le (by nlinarith only [hd1]) (by nlinarith only [hd1])
      exact hmeas_z0.2.2.2.trans ((max_le_max hmaxD (Nat.mul_le_mul hG_deg (by omega))).trans hdm)
    have hsym := symmetrizeSLPP_meas_uncond O (f := f) (a := a) (M := M) hz0_wf ts_UK ts_GU
    have hbit_prod : bitLen ((ts_UK.length * ts_GU.tail.length : ℕ) : ℤ) ≤
        10 * f.natDegree + 4 * Nat.size (M + 2) + 20 := by
      have htail : ts_GU.tail.length ≤ cap :=
        (by simp only [List.length_tail]; exact Nat.sub_le _ 1 : ts_GU.tail.length ≤ ts_GU.length).trans hlen_GU
      have h42n : cap ≤ 2 ^ (2 * f.natDegree) := by
        dsimp only [cap]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h44 : ts_UK.length * ts_GU.tail.length < 2 ^ (4 * f.natDegree + 1) := by
        calc ts_UK.length * ts_GU.tail.length ≤ cap * cap := Nat.mul_le_mul hlen_UK htail
          _ ≤ 2 ^ (2 * f.natDegree) * 2 ^ (2 * f.natDegree) := Nat.mul_le_mul h42n h42n
          _ = 2 ^ (4 * f.natDegree) := by rw [← pow_add]; ring_nf
          _ < 2 ^ (4 * f.natDegree + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      exact (bitLen_natCast_lt_pow h44).trans (by omega)
    have h40 := leaf_sym_arith_uncond hcap1 (by nlinarith only [hd1] : 2 ≤ B.length * (f.natDegree + 2))
    have hwg40 : ((symmetrizeSLPP f a M z₀ ts_UK ts_GU).run O).gates.length ≤
        40 * cap * B.length * (f.natDegree + 2) := by
      calc _ = 2 + ts_UK.length * (z₀.gates.length + 2) := hsym.2.1
        _ ≤ 2 + cap * (8 * B.length * (f.natDegree + 2) + 2) :=
            Nat.add_le_add_left (Nat.mul_le_mul hlen_UK (Nat.add_le_add_right hz0_g 2)) 2
        _ ≤ 40 * cap * B.length * (f.natDegree + 2) := by simpa only [mul_assoc] using h40.1
    have hwd40 : ((symmetrizeSLPP f a M z₀ ts_UK ts_GU).run O).deg ≤
        40 * cap * B.length * (f.natDegree + 2) := by
      have h1 : 1 ≤ 8 * B.length * (f.natDegree + 2) := by nlinarith only [hd1]
      calc _ ≤ 1 + ts_UK.length * (max z₀.deg 1 + 1) := hsym.2.2.1
        _ ≤ 1 + cap * (8 * B.length * (f.natDegree + 2) + 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul hlen_UK (Nat.add_le_add_right (max_le hz0_d h1) 1)) 1
        _ ≤ 40 * cap * B.length * (f.natDegree + 2) := by simpa only [mul_assoc] using h40.2
    have hfin := leaf_meas_le_uncond hd1 hwg40 hwd40
    exact ⟨hsym.1, hsym.2.2.2 (by omega) hbit_prod hz0_cb, hfin.1, hfin.2⟩
  dsimp only [z, constructInvPrimLeafP]
  simp only [Prog.run_bind]
  change let w := (if _hgiant : 5 ≤ B.length ∧ B.length.factorial ≤ 2 * (groupOrderP B.length gBGens).run O then
    match (List.finRange B.length).find? fun x => uBGens.all fun u => u x == x with
    | some x₀ => pure (ys[x₀.1]'(by simp [ys]))
    | none => constructInvNonGiantLeafP f a M B gGens gBGens uBGens c₀
    else constructInvNonGiantLeafP f a M B gGens gBGens uBGens c₀).run O
    w.WellFormed ∧ w.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M + 2) + 20) ∧
    w.gates.length + 3 ≤ 100 * B.length * 6 ^ B.length * (f.natDegree + 2) ∧
    w.deg ≤ 100 * B.length * 6 ^ B.length * (f.natDegree + 2)
  split_ifs
  · cases hfind : (List.finRange B.length).find? fun x => uBGens.all fun u => u x == x with
    | none => exact hng_wf
    | some x₀ =>
      simp only [Prog.run_pure']
      let b0 := B[x₀.1]'x₀.isLt
      have hy_eq : ys[x₀.1]'(by simp [ys]) = blockProdAtSLP f.natDegree c₀ b0 := by
        simp [ys, b0]
      rw [hy_eq]
      have hb0_len : b0.length ≤ f.natDegree := hBall b0 (List.getElem_mem x₀.isLt)
      have hsp := blockProdAtSLP_spec.{0} f.natDegree c₀ b0
      have hcb : (blockProdAtSLP f.natDegree c₀ b0).ConstBitsLe
          (10 * f.natDegree + 4 * Nat.size (M + 2) + 20) :=
        blockProdAtSLP_constBitsLe (hc0_bit.trans (by omega)) (by omega) b0
      have h1_4 : 1 ≤ 4 ^ B.length := Nat.one_le_pow B.length 4 (by decide)
      have hg40 : (blockProdAtSLP f.natDegree c₀ b0).gates.length ≤
          40 * 4 ^ B.length * B.length * (f.natDegree + 2) := by
        have h1 : (blockProdAtSLP f.natDegree c₀ b0).gates.length ≤ 3 * f.natDegree + 2 := by omega
        have h2 : 3 * f.natDegree + 2 ≤ 40 * 1 * B.length * (f.natDegree + 2) := by nlinarith only [hd1]
        exact h1.trans (h2.trans (by gcongr))
      have hd40 : (blockProdAtSLP f.natDegree c₀ b0).deg ≤
          40 * 4 ^ B.length * B.length * (f.natDegree + 2) := by
        have h1 : (blockProdAtSLP f.natDegree c₀ b0).deg ≤ 2 * f.natDegree + 1 := by omega
        have h2 : 2 * f.natDegree + 1 ≤ 40 * 1 * B.length * (f.natDegree + 2) := by nlinarith only [hd1]
        exact h1.trans (h2.trans (by gcongr))
      have hfin := leaf_meas_le_uncond hd1 hg40 hd40
      exact ⟨hsp.1, hcb, hfin.1, hfin.2⟩
  · exact hng_wf

end UnconditionalHelpers

/-! ## 3. Unconditional Step-2 Bound and Recursion Helpers -/

section UnconditionalStep2

private lemma flatMap_length_le_uncond {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := hf x List.mem_cons_self
    have hxs := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
    omega

private lemma step2_wg_arith_aux {d D w1'g w1g sbg kts wpg b r n : ℕ}
    (hd : d ≤ D) (hw1'g : w1'g = w1g + sbg + 3) (hsbg : sbg ≤ 3 * b + 2)
    (hw1g : w1g = 2 + kts * (wpg + 2))
    (hrec : 2 + D * (2 + kts * (wpg + 2) + (3 * b + 2) + 3 + 2) + 3 ≤ 100 * r * 6 ^ r * (n + 2)) :
    (2 + d * (w1'g + 2)) + 3 ≤ 100 * r * 6 ^ r * (n + 2) := by
  have h1 : 2 + d * (w1'g + 2) + 3 ≤ 2 + D * (w1g + (3 * b + 2) + 3 + 2) + 3 := by
    have hmul : d * (w1'g + 2) ≤ D * (w1g + (3 * b + 2) + 3 + 2) := Nat.mul_le_mul hd (by omega)
    omega
  rw [← hw1g] at hrec
  exact h1.trans hrec

private lemma step2_wd_arith_aux {d D w1'd w1d sbd kts wpd b r n : ℕ}
    (hd : d ≤ D) (hw1'd : w1'd ≤ max w1d sbd + 2) (hsbd : sbd ≤ 1 + 2 * b)
    (hw1d : w1d ≤ 1 + kts * (max wpd 1 + 1))
    (hrec : 1 + D * (max (max (1 + kts * (max wpd 1 + 1)) (2 * b + 1) + 2) 1 + 1) ≤ 100 * r * 6 ^ r * (n + 2)) :
    1 + d * (max w1'd 1 + 1) ≤ 100 * r * 6 ^ r * (n + 2) := by
  have h1 : w1'd ≤ max (1 + kts * (max wpd 1 + 1)) (2 * b + 1) + 2 := by omega
  have hmul : d * (max w1'd 1 + 1) ≤
      D * (max (max (1 + kts * (max wpd 1 + 1)) (2 * b + 1) + 2) 1 + 1) :=
    Nat.mul_le_mul hd (by omega)
  exact (Nat.add_le_add_left hmul 1).trans hrec

private lemma step2_wp_w1_arith_aux {b r n X₀ kts wpg wpd wps w1g w1d w1s B_cb : ℕ}
    (hb_X : b ≤ X₀) (hn2X : n + 2 ≤ X₀) (hX1 : 1 ≤ X₀) (hB_cb : B_cb + 1 ≤ 20 * X₀)
    (h2b_r : 2 * b ≤ r) (hkts : kts ≤ 2 ^ (3 * b))
    (hwpg : wpg + 3 ≤ 100 * b * 6 ^ b * (n + 2)) (hwpd : wpd ≤ 100 * b * 6 ^ b * (n + 2))
    (hwps : wps ≤ wpg * (B_cb + 1))
    (hw1g : w1g = 2 + kts * (wpg + 2)) (hw1d : w1d ≤ 1 + kts * (max wpd 1 + 1))
    (hw1s : w1s ≤ w1g * (B_cb + 1)) :
    wpg ≤ 100 * 2 ^ (3 * b) * X₀ ^ 2 ∧ wpd ≤ 100 * 2 ^ (3 * b) * X₀ ^ 2 ∧
    wps ≤ 2000 * 2 ^ (3 * b) * X₀ ^ 3 ∧
    w1g ≤ 200 * 2 ^ (6 * b) * X₀ ^ 2 ∧ w1d ≤ 200 * 2 ^ (6 * b) * X₀ ^ 2 ∧
    w1s ≤ 4000 * 2 ^ (3 * r) * X₀ ^ 3 ∧ w1d ≤ 200 * 2 ^ (3 * r) * X₀ ^ 2 := by
  have h6b_23b : 6 ^ b ≤ 2 ^ (3 * b) :=
    (Nat.pow_le_pow_left (by decide) b).trans_eq (pow_mul 2 3 b).symm
  have hb_6b : b * 6 ^ b ≤ 2 ^ (3 * b) * X₀ :=
    (Nat.mul_le_mul hb_X h6b_23b).trans_eq (Nat.mul_comm _ _)
  have hg_wp : wpg ≤ 100 * 2 ^ (3 * b) * X₀ ^ 2 := by
    calc wpg ≤ 100 * (b * 6 ^ b) * (n + 2) := by
          have : wpg ≤ 100 * b * 6 ^ b * (n + 2) := by omega
          simpa [mul_assoc] using this
      _ ≤ 100 * (2 ^ (3 * b) * X₀) * X₀ := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hb_6b) hn2X
      _ = 100 * 2 ^ (3 * b) * X₀ ^ 2 := by ring
  have hd_wp : wpd ≤ 100 * 2 ^ (3 * b) * X₀ ^ 2 := by
    calc wpd ≤ 100 * (b * 6 ^ b) * (n + 2) := by simpa [mul_assoc] using hwpd
      _ ≤ 100 * (2 ^ (3 * b) * X₀) * X₀ := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hb_6b) hn2X
      _ = 100 * 2 ^ (3 * b) * X₀ ^ 2 := by ring
  have hs_wp : wps ≤ 2000 * 2 ^ (3 * b) * X₀ ^ 3 :=
    hwps.trans ((Nat.mul_le_mul hg_wp hB_cb).trans_eq (by ring))
  have hpow2 : 2 ^ (3 * b) * 2 ^ (3 * b) = 2 ^ (6 * b) := by rw [← pow_add]; congr 1; omega
  have h2X : 2 * 2 ^ (3 * b) + 2 ≤ 100 * 2 ^ (6 * b) * X₀ ^ 2 := by
    have h21 : 2 ^ (3 * b) ≤ 2 ^ (6 * b) := Nat.pow_le_pow_right (by decide) (by omega)
    have h12b : 1 ≤ 2 ^ (6 * b) := Nat.one_le_pow _ 2 (by decide)
    have h1X2 : 1 ≤ X₀ ^ 2 := Nat.one_le_pow 2 X₀ hX1
    calc 2 * 2 ^ (3 * b) + 2 ≤ 2 * 2 ^ (6 * b) + 2 * 2 ^ (6 * b) := by omega
      _ = 4 * 2 ^ (6 * b) * 1 := by ring
      _ ≤ 100 * 2 ^ (6 * b) * X₀ ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) h1X2
  have hg_w1 : w1g ≤ 200 * 2 ^ (6 * b) * X₀ ^ 2 := by
    calc w1g = 2 + kts * (wpg + 2) := hw1g
      _ ≤ 2 + 2 ^ (3 * b) * (100 * 2 ^ (3 * b) * X₀ ^ 2 + 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul hkts (Nat.add_le_add_right hg_wp 2)) 2
      _ = 100 * (2 ^ (3 * b) * 2 ^ (3 * b)) * X₀ ^ 2 + (2 * 2 ^ (3 * b) + 2) := by ring
      _ = 100 * 2 ^ (6 * b) * X₀ ^ 2 + (2 * 2 ^ (3 * b) + 2) := by rw [hpow2]
      _ ≤ 100 * 2 ^ (6 * b) * X₀ ^ 2 + 100 * 2 ^ (6 * b) * X₀ ^ 2 := Nat.add_le_add_left h2X _
      _ = 200 * 2 ^ (6 * b) * X₀ ^ 2 := by ring
  have hd_w1 : w1d ≤ 200 * 2 ^ (6 * b) * X₀ ^ 2 := by
    have h1wp : 1 ≤ 100 * 2 ^ (3 * b) * X₀ ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ 2 (by decide))) (Nat.pow_pos hX1)
    calc w1d ≤ 1 + kts * (max wpd 1 + 1) := hw1d
      _ ≤ 1 + 2 ^ (3 * b) * (100 * 2 ^ (3 * b) * X₀ ^ 2 + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul hkts (Nat.add_le_add_right (max_le hd_wp h1wp) 1)) 1
      _ ≤ 100 * (2 ^ (3 * b) * 2 ^ (3 * b)) * X₀ ^ 2 + (2 * 2 ^ (3 * b) + 2) := by
          have : 1 + 2 ^ (3 * b) * (100 * 2 ^ (3 * b) * X₀ ^ 2 + 1) =
              100 * (2 ^ (3 * b) * 2 ^ (3 * b)) * X₀ ^ 2 + (2 ^ (3 * b) + 1) := by ring
          omega
      _ = 100 * 2 ^ (6 * b) * X₀ ^ 2 + (2 * 2 ^ (3 * b) + 2) := by rw [hpow2]
      _ ≤ 100 * 2 ^ (6 * b) * X₀ ^ 2 + 100 * 2 ^ (6 * b) * X₀ ^ 2 := Nat.add_le_add_left h2X _
      _ = 200 * 2 ^ (6 * b) * X₀ ^ 2 := by ring
  have h2_6b_r : 2 ^ (6 * b) ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs_w1 : w1s ≤ 4000 * 2 ^ (3 * r) * X₀ ^ 3 := by
    calc w1s ≤ w1g * (B_cb + 1) := hw1s
      _ ≤ (200 * 2 ^ (6 * b) * X₀ ^ 2) * (20 * X₀) := Nat.mul_le_mul hg_w1 hB_cb
      _ = 4000 * 2 ^ (6 * b) * X₀ ^ 3 := by ring
      _ ≤ 4000 * 2 ^ (3 * r) * X₀ ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2_6b_r)
  have hd_w1_r : w1d ≤ 200 * 2 ^ (3 * r) * X₀ ^ 2 :=
    hd_w1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2_6b_r))
  exact ⟨hg_wp, hd_wp, hs_wp, hg_w1, hd_w1, hs_w1, hd_w1_r⟩

set_option maxHeartbeats 400000 in
lemma step2_body_wf_cost_uncond {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {Kst Ks1 Ksym Ksep Kbfs Ksp : ℕ}
    (hKst : ∀ (m : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin m) → α → α)
      (gens : List (Perm (Fin m))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ Kst * (cap + m + gens.length + 2) ^ Kst)
    (hKs1 : ∀ (m : ℕ) (pts : List (Fin m)) (hGens k1Gens : List (Perm (Fin m))),
      (constructInvStep1ReduceP m pts hGens k1Gens).cost O ≤
        Ks1 * 2 ^ (Ks1 * pts.length) * (m + hGens.length + k1Gens.length + 2) ^ Ks1)
    (hKsym : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (z : SLP f.natDegree),
      z.WellFormed → ∀ (ts_KW ts_AK : List (Perm (Fin f.natDegree))),
        (symmetrizeSLPP f a M z ts_KW ts_AK).cost O ≤
          Ksym * (M + z.size + z.deg + ts_KW.length + ts_AK.length + inSize f a + 2) ^ Ksym)
    (hKsep : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_orb : ℕ) (B : List (List (Fin f.natDegree))),
      (∀ b ∈ B, b.length ≤ f.natDegree) →
      (sepBlockProdsP f a M_orb B).cost O ≤ Ksep * (M_orb + B.length + inSize f a + 2) ^ Ksep)
    (hKbfs : ∀ (n M : ℕ) (gGens uGens : List (Perm (Fin n))),
      (bfsSubP n M gGens uGens).cost O ≤ Kbfs * (M + n + gGens.length + uGens.length + 2) ^ Kbfs)
    (hKsp : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (E : SLP f.natDegree)
      (pairs : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree))),
      (sepPairsRelabelP f a M E pairs).cost O ≤
        Ksp * (M + slpMeasure E + pairs.length + inSize f a + 2) ^ Ksp)
    {C_s2 E_s2 F_s2 : ℕ}
    (hC : 2 * (Kst * 4 ^ Kst) + Ks1 * 4 ^ Ks1 + Ksym * 3000 ^ Ksym + Ksep * 4 ^ Ksep +
      2 * (Kbfs * 4 ^ Kbfs) + Ksp * 6000 ^ Ksp + Ksym * 6000 ^ Ksym ≤ C_s2)
    (hE : max Ks1 (max (2 * Ksym) (max (3 * Ksp) (3 * Ksym))) ≤ E_s2)
    (hF : max (2 * Kst) (max (2 * Ks1) (max (3 * Ksym)
      (max (3 * Ksep) (max (2 * Kbfs) (3 * Ksp + 4))))) ≤ F_s2)
    {C_rec E F : ℕ} (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_amb : ℕ)
    (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
      List (Fin f.natDegree) → GProg (SLP f.natDegree))
    (b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
    (gGens m1Gens : List (Perm (Fin f.natDegree)))
    (r : ℕ) (hrn : r ≤ f.natDegree) (h2B : 2 ≤ (b0 :: rest).length)
    (h2b : 2 ≤ b0.length) (hbr : b0.length * (b0 :: rest).length = r)
    (hBall : ∀ b ∈ b0 :: rest, b.length ≤ f.natDegree)
    (hglen : gGens.length ≤ f.natDegree * f.natDegree)
    (hmlen : m1Gens.length ≤ f.natDegree * f.natDegree)
    (hrec : ∀ g' m1' : List (Perm (Fin f.natDegree)),
      g'.length ≤ f.natDegree * f.natDegree → m1'.length ≤ f.natDegree * f.natDegree →
      let w := (rec g' m1' b0).run O
      w.WellFormed ∧
      w.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) ∧
      w.gates.length + 3 ≤ 100 * b0.length * 6 ^ b0.length * (f.natDegree + 2) ∧
      w.deg ≤ 100 * b0.length * 6 ^ b0.length * (f.natDegree + 2) ∧
      (rec g' m1' b0).cost O ≤ C_rec * 2 ^ (E * b0.length) * (M_amb + inSize f a + 2) ^ F) :
    let prog := constructInvStep2BodyP f a M_amb rec b0 rest gGens m1Gens
    let z := prog.run O
    z.WellFormed ∧
    z.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) ∧
    z.gates.length + 3 ≤ 100 * r * 6 ^ r * (f.natDegree + 2) ∧
    z.deg ≤ 100 * r * 6 ^ r * (f.natDegree + 2) ∧
    prog.cost O ≤ C_s2 * 2 ^ (E_s2 * r) * (M_amb + inSize f a + 2) ^ F_s2 +
      C_rec * 2 ^ (E * (r - 1)) * (M_amb + inSize f a + 2) ^ F := by
  intro prog z
  let X₀ := M_amb + inSize f a + 2
  have hb1 : 1 ≤ b0.length := by omega
  have hd1 : 1 ≤ (b0 :: rest).length := by omega
  have h2b_r : 2 * b0.length ≤ r := by nlinarith only [h2B, hbr]
  have hb_lt_r : b0.length < r := by omega
  have hdr : (b0 :: rest).length ≤ r := by nlinarith only [h2b, hbr]
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hn_X : f.natDegree ≤ X₀ := (natDegree_le_inSize f a).trans (by omega)
  have hM_X : M_amb + 2 ≤ X₀ := by omega
  have hn2X : f.natDegree + 2 ≤ X₀ := by
    have := natDegree_le_inSize f a
    dsimp only [X₀]
    omega
  have hMfn : M_amb + f.natDegree + 2 ≤ X₀ := by
    have := natDegree_le_inSize f a
    dsimp only [X₀]
    omega
  have hin2X : inSize f a + 2 ≤ X₀ := by dsimp only [X₀]; omega
  have hXsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
  have h4X : 4 ≤ X₀ ^ 2 := (Nat.mul_le_mul hX2 hX2).trans_eq (sq X₀).symm
  have hnsq : f.natDegree * f.natDegree ≤ X₀ ^ 2 := (Nat.mul_le_mul hn_X hn_X).trans_eq (sq X₀).symm
  have hr_X : r ≤ X₀ := hrn.trans hn_X
  have hd_X : (b0 :: rest).length ≤ X₀ := hdr.trans hr_X
  have hb_X : b0.length ≤ X₀ := hb_lt_r.le.trans hr_X
  have hB_cb_X : 10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20 + 1 ≤ 20 * X₀ := by
    have hsz : Nat.size (M_amb + 2) ≤ M_amb + 2 := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  let idx0 : Fin (b0 :: rest).length := ⟨0, Nat.zero_lt_succ _⟩
  let stG := (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) gGens idx0 (b0 :: rest).length).run O
  let stM₁ := (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) m1Gens idx0 (b0 :: rest).length).run O
  have hstG_lens := actionStabP_lens_le O (fun g i => blockPermOf (b0 :: rest) g i) gGens idx0 (b0 :: rest).length
  have hstM1_lens := actionStabP_lens_le O (fun g i => blockPermOf (b0 :: rest) g i) m1Gens idx0 (b0 :: rest).length
  have hstG1_len : stG.1.length ≤ f.natDegree * f.natDegree := hstG_lens.1
  have hstM1_len : stM₁.1.length ≤ f.natDegree * f.natDegree := hstM1_lens.1
  have hstM1_2len : stM₁.2.length ≤ (b0 :: rest).length := hstM1_lens.2.trans (le_of_eq (max_eq_left hd1))
  let red := (constructInvStep1ReduceP f.natDegree b0 stG.1 stM₁.1).run O
  have hred_lens := constructInvStep1ReduceP_lens_le O b0 stG.1 stM₁.1
  have hred_kts : red.ts_K1M1.length ≤ 6 ^ (b0.length - 1) :=
    hred_lens.2.2.1.trans (le_of_eq (max_eq_left (Nat.one_le_pow _ _ (by decide))))
  have hred_khk : red.ts_HK1.length ≤ b0.length := hred_lens.2.2.2.trans (le_of_eq (max_eq_left hb1))
  have hrec_call := hrec red.gGens red.m1Gens hred_lens.1 hred_lens.2.1
  let w_p := (rec red.gGens red.m1Gens b0).run O
  have hwp_wf : w_p.WellFormed := hrec_call.1
  have hwp_cb : w_p.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) := hrec_call.2.1
  have hwp_g : w_p.gates.length + 3 ≤ 100 * b0.length * 6 ^ b0.length * (f.natDegree + 2) := hrec_call.2.2.1
  have hwp_d : w_p.deg ≤ 100 * b0.length * 6 ^ b0.length * (f.natDegree + 2) := hrec_call.2.2.2.1
  let w₁ := (symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1).run O
  have hw1_sp := symmetrizeSLPP_meas_uncond O (f := f) (a := a) (M := M_amb) hwp_wf red.ts_K1M1 red.ts_HK1
  have hw1_wf : w₁.WellFormed := hw1_sp.1
  have htail_HK1 : red.ts_HK1.tail.length ≤ b0.length :=
    (by simp only [List.length_tail]; exact Nat.sub_le _ 1 : red.ts_HK1.tail.length ≤ red.ts_HK1.length).trans hred_khk
  have hw1_bit : bitLen ((red.ts_K1M1.length * red.ts_HK1.tail.length : ℕ) : ℤ) ≤
      10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20 :=
    bits_Mamb_le_of_step1 (hb_lt_r.le.trans hrn) hred_kts htail_HK1
  have hw1_cb : w₁.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) :=
    hw1_sp.2.2.2 (by omega) hw1_bit hwp_cb
  let c₀ := (sepBlockProdsP f a ((b0 :: rest).length * (b0 :: rest).length * M_amb + (b0 :: rest).length) (b0 :: rest)).run O
  have hc0_bnds := findSepIntP_run_bounds O 0 (f.natDegree ^ 3)
    (fun c => sepDistinctSLPsP f a ((b0 :: rest).length * (b0 :: rest).length * M_amb + (b0 :: rest).length)
      ((b0 :: rest).map (blockProdAtSLP f.natDegree c)))
  have hc0_lo : 0 ≤ c₀ := by simpa [c₀, sepBlockProdsP] using hc0_bnds.1
  have hc0_hi : c₀ ≤ ((f.natDegree ^ 3 : ℕ) : ℤ) := by simpa [c₀, sepBlockProdsP] using hc0_bnds.2
  have hc0_bit_n : bitLen c₀ ≤ 4 * f.natDegree + 2 := by
    have hnat : c₀.natAbs ≤ f.natDegree ^ 3 := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg hc0_lo]; exact hc0_hi
    have hlt : c₀.natAbs < 2 ^ (3 * f.natDegree + 1) := by
      calc c₀.natAbs ≤ f.natDegree ^ 3 := hnat
        _ < (2 ^ f.natDegree) ^ 3 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
        _ = 2 ^ (3 * f.natDegree) := by rw [← pow_mul]; ring_nf
        _ < 2 ^ (3 * f.natDegree + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    unfold bitLen; have := Nat.size_le.2 hlt; omega
  have hc0_bit : bitLen c₀ ≤ 4 * X₀ := bitLen_le_4N hX2 <| by
    have hnat : c₀.natAbs ≤ f.natDegree ^ 3 := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg hc0_lo]; exact hc0_hi
    exact hnat.trans ((Nat.pow_le_pow_left hn_X 3).trans (Nat.le_add_left _ 1))
  let sb0 := blockProdAtSLP f.natDegree c₀ b0
  have hsb0_sp := blockProdAtSLP_spec.{0} f.natDegree c₀ b0
  have hsb0_cb : sb0.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) :=
    blockProdAtSLP_constBitsLe (hc0_bit_n.trans (by omega)) (by omega) b0
  let bfsB0 := (bfsSubP f.natDegree M_amb stG.1 stM₁.1).run O
  have hbfsB0_len : bfsB0.2.length ≤ max M_amb 1 := by
    simp only [bfsB0, bfsSubP, Prog.run_bind]
    exact (cosetSubgroupBFSP_lens_le O stG.1 (fun g => memChainP ((stabChainP f.natDegree stM₁.1).run O) g) M_amb).2
  let tsB0 := bfsB0.2
  let uMoved := (stM₁.2.filter fun p => p.1 != idx0).map Prod.snd
  let pairList := tsB0.flatMap fun t => uMoved.flatMap fun u => tsB0.map fun t' => (t, u * t')
  have huMoved_len : uMoved.length ≤ (b0 :: rest).length := by
    dsimp only [uMoved]; rw [List.length_map]; exact (List.length_filter_le _ _).trans hstM1_2len
  have hpair_len : pairList.length ≤ X₀ ^ 3 := by
    have htsB0_X : tsB0.length ≤ X₀ := hbfsB0_len.trans (by omega)
    have hinner : ∀ t : Perm (Fin f.natDegree),
        (uMoved.flatMap fun u => tsB0.map fun t' => (t, u * t')).length ≤ X₀ * X₀ := fun t =>
      (flatMap_length_le_uncond uMoved _ X₀ fun u _ => by
        rw [List.length_map]; exact htsB0_X).trans (Nat.mul_le_mul_right X₀ (huMoved_len.trans hd_X))
    exact (flatMap_length_le_uncond tsB0 _ (X₀ * X₀) fun t _ => hinner t).trans
      ((Nat.mul_le_mul_right _ htsB0_X).trans_eq (by ring))
  let μ := (findSepIntP 1 pairList.length fun m =>
    sepPairsRelabelP f a ((b0 :: rest).length * M_amb) (slpAddConstMul w₁ sb0 m) pairList).run O
  have hμ_bnds := findSepIntP_run_bounds O 1 pairList.length
    (fun m => sepPairsRelabelP f a ((b0 :: rest).length * M_amb) (slpAddConstMul w₁ sb0 m) pairList)
  have hμ_lo : 1 ≤ μ := hμ_bnds.1
  have hμ_hi : μ ≤ ((1 + pairList.length : ℕ) : ℤ) := by simpa [μ] using hμ_bnds.2
  have hμ_nat : μ.natAbs ≤ 1 + X₀ ^ 3 := by
    have h1 : μ ≤ ((1 + X₀ ^ 3 : ℕ) : ℤ) := hμ_hi.trans (by exact_mod_cast Nat.add_le_add_left hpair_len 1)
    rw [← Int.ofNat_le, Int.natAbs_of_nonneg (by omega : 0 ≤ μ)]; exact h1
  have hμ_bit : bitLen μ ≤ 4 * X₀ := bitLen_le_4N hX2 hμ_nat
  have hμ_Mamb : μ.natAbs ≤ 1 + f.natDegree * (M_amb + 1) * (M_amb + 1) := by
    have hnat : μ.natAbs ≤ 1 + pairList.length := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg (by omega : 0 ≤ μ)]; exact hμ_hi
    have htsB0_M : tsB0.length ≤ M_amb + 1 := hbfsB0_len.trans (by omega)
    have hinner_M : ∀ t : Perm (Fin f.natDegree),
        (uMoved.flatMap fun u => tsB0.map fun t' => (t, u * t')).length ≤
          (b0 :: rest).length * (M_amb + 1) := fun t =>
      (flatMap_length_le_uncond uMoved _ (M_amb + 1) fun u _ => by
        rw [List.length_map]; exact htsB0_M).trans (Nat.mul_le_mul_right _ huMoved_len)
    have hpair_M : pairList.length ≤ (M_amb + 1) * ((b0 :: rest).length * (M_amb + 1)) :=
      (flatMap_length_le_uncond tsB0 _ ((b0 :: rest).length * (M_amb + 1)) fun t _ => hinner_M t).trans
        (Nat.mul_le_mul_right _ htsB0_M)
    have hmul_M : (M_amb + 1) * ((b0 :: rest).length * (M_amb + 1)) ≤
        f.natDegree * (M_amb + 1) * (M_amb + 1) := by
      have hdn' : (b0 :: rest).length ≤ f.natDegree := hdr.trans hrn
      calc (M_amb + 1) * ((b0 :: rest).length * (M_amb + 1))
          = (b0 :: rest).length * (M_amb + 1) * (M_amb + 1) := by ring
        _ ≤ f.natDegree * (M_amb + 1) * (M_amb + 1) := by gcongr
    exact hnat.trans (Nat.add_le_add_left (hpair_M.trans hmul_M) 1)
  have hμ_cb : bitLen μ ≤ 10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20 :=
    bitLen_le_Mamb_sep_plus1 hμ_Mamb
  let w'₁ := slpAddConstMul w₁ sb0 μ
  have hw1'_sp := slpAddConstMul_spec.{0} hw1_wf hsb0_sp.1 μ
  have hw1'_cb : w'₁.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) :=
    slpAddConstMul_constBitsLe hw1_cb hsb0_cb hμ_cb
  let bfsM₁ := (bfsSubP f.natDegree M_amb gGens m1Gens).run O
  let tsGM₁ := bfsM₁.2
  have htsGM₁_len : tsGM₁.length ≤ max M_amb 1 := by
    simp only [tsGM₁, bfsM₁, bfsSubP, Prog.run_bind]
    exact (cosetSubgroupBFSP_lens_le O gGens (fun g => memChainP ((stabChainP f.natDegree m1Gens).run O) g) M_amb).2
  have hz_eq : z = (symmetrizeSLPP f a M_amb w'₁ (stM₁.2.map Prod.snd) tsGM₁).run O := by
    dsimp only [z, prog, constructInvStep2BodyP]
    simp only [Prog.run_bind]
    rfl
  have hz_sp := symmetrizeSLPP_meas_uncond O (f := f) (a := a) (M := M_amb) hw1'_sp.1
    (stM₁.2.map Prod.snd) tsGM₁
  have hbit_z : bitLen (((stM₁.2.map Prod.snd).length * tsGM₁.tail.length : ℕ) : ℤ) ≤
      10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20 := by
    have h1 : (stM₁.2.map Prod.snd).length ≤ f.natDegree := by
      rw [List.length_map]; exact hstM1_2len.trans (hdr.trans hrn)
    have h2 : tsGM₁.tail.length ≤ M_amb + 1 :=
      ((by simp only [List.length_tail]; exact Nat.sub_le _ 1 : tsGM₁.tail.length ≤ tsGM₁.length).trans
        htsGM₁_len).trans (by omega)
    have hmul_ab : ∀ u v : ℕ, u ≤ f.natDegree → v ≤ M_amb + 1 →
        u * v ≤ 1 + f.natDegree * (M_amb + 1) * (M_amb + 1) := fun u v hu hv => by
      have h1M : 1 ≤ M_amb + 1 := by omega
      calc u * v ≤ f.natDegree * (M_amb + 1) := Nat.mul_le_mul hu hv
        _ = f.natDegree * (M_amb + 1) * 1 := (mul_one _).symm
        _ ≤ f.natDegree * (M_amb + 1) * (M_amb + 1) := by gcongr
        _ ≤ 1 + f.natDegree * (M_amb + 1) * (M_amb + 1) := Nat.le_add_left _ _
    exact bitLen_le_Mamb_sep_plus1 (hmul_ab _ _ h1 h2)
  have hrec_meas := constructInv_rec_meas_le_b2 (r := r) h2B h2b ((Nat.mul_comm _ _).trans hbr)
    hred_kts hwp_g hwp_d
  have hwg_le : z.gates.length + 3 ≤ 100 * r * 6 ^ r * (f.natDegree + 2) := by
    rw [hz_eq, hz_sp.2.1, List.length_map]
    exact step2_wg_arith_aux hstM1_2len hw1'_sp.2.2.1
      (by rw [hsb0_sp.2.2.1]; exact (Nat.add_comm _ _).le) hw1_sp.2.1 hrec_meas.1
  have hwd_le : z.deg ≤ 100 * r * 6 ^ r * (f.natDegree + 2) := by
    rw [hz_eq]; refine hz_sp.2.2.1.trans ?_
    rw [List.length_map]
    exact step2_wd_arith_aux hstM1_2len hw1'_sp.2.2.2.1 hsb0_sp.2.2.2.1 hw1_sp.2.2.1 hrec_meas.2
  refine ⟨hz_eq ▸ hz_sp.1, hz_eq ▸ hz_sp.2.2.2 (by omega) hbit_z hw1'_cb, hwg_le, hwd_le, ?_⟩
  have h6b_23b : 6 ^ b0.length ≤ 2 ^ (3 * b0.length) :=
    (Nat.pow_le_pow_left (by decide) b0.length).trans_eq (pow_mul 2 3 b0.length).symm
  have h6b1_23b : 6 ^ (b0.length - 1) ≤ 2 ^ (3 * b0.length) :=
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le b0.length 1)).trans h6b_23b
  have h2_6b_r : 2 ^ (6 * b0.length) ≤ 2 ^ (3 * r) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2_3b_r : 2 ^ (3 * b0.length) ≤ 2 ^ (3 * r) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2r_1 : 1 ≤ 2 ^ (3 * r) := Nat.one_le_pow _ 2 (by decide)
  have harith := step2_wp_w1_arith_aux hb_X hn2X hX1 hB_cb_X h2b_r
    (hred_kts.trans h6b1_23b) hwp_g hwp_d (SLP.size_le_of_constBitsLe hwp_cb)
    hw1_sp.2.1 hw1_sp.2.2.1 (SLP.size_le_of_constBitsLe hw1_cb)
  have hwp_meas : w_p.gates.length ≤ 100 * 2 ^ (3 * b0.length) * X₀ ^ 2 ∧
      w_p.deg ≤ 100 * 2 ^ (3 * b0.length) * X₀ ^ 2 ∧
      w_p.size ≤ 2000 * 2 ^ (3 * b0.length) * X₀ ^ 3 :=
    ⟨harith.1, harith.2.1, harith.2.2.1⟩
  have hw1_sz_r : w₁.size ≤ 4000 * 2 ^ (3 * r) * X₀ ^ 3 := harith.2.2.2.2.2.1
  have hw1_dg_r : w₁.deg ≤ 200 * 2 ^ (3 * r) * X₀ ^ 2 := harith.2.2.2.2.2.2
  have hsb0_sz : sb0.size ≤ 10 * X₀ := by
    rw [hsb0_sp.2.2.2.2]
    have hb1_len : bitLen 1 = 2 := by unfold bitLen; simp
    omega
  have hw1'_meas := step2_E_meas_aux hX1 hX2 hb_X h2r_1 hw1_wf hsb0_sp.1 hw1_sz_r hw1_dg_r
    hsb0_sz hsb0_sp.2.2.2.1 μ hμ_bit
  have h1 : (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) gGens idx0 (b0 :: rest).length).cost O ≤
      Kst * 4 ^ Kst * X₀ ^ (2 * Kst) := by
    have harg : (b0 :: rest).length + f.natDegree + gGens.length + 2 ≤ 4 * X₀ ^ 2 :=
      add4_le_4M (hd_X.trans hXsq) (hn_X.trans hXsq) (hglen.trans hnsq) ((by decide : 2 ≤ 4).trans h4X)
    exact (hKst f.natDegree _ gGens idx0 (b0 :: rest).length).trans
      ((Nat.mul_le_mul_left Kst (Nat.pow_le_pow_left harg Kst)).trans_eq
        (by rw [mul_pow, ← pow_mul]; ring))
  have h2 : (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) m1Gens idx0 (b0 :: rest).length).cost O ≤
      Kst * 4 ^ Kst * X₀ ^ (2 * Kst) := by
    have harg : (b0 :: rest).length + f.natDegree + m1Gens.length + 2 ≤ 4 * X₀ ^ 2 :=
      add4_le_4M (hd_X.trans hXsq) (hn_X.trans hXsq) (hmlen.trans hnsq) ((by decide : 2 ≤ 4).trans h4X)
    exact (hKst f.natDegree _ m1Gens idx0 (b0 :: rest).length).trans
      ((Nat.mul_le_mul_left Kst (Nat.pow_le_pow_left harg Kst)).trans_eq
        (by rw [mul_pow, ← pow_mul]; ring))
  have h3 : (constructInvStep1ReduceP f.natDegree b0 stG.1 stM₁.1).cost O ≤
      Ks1 * 4 ^ Ks1 * 2 ^ (Ks1 * r) * X₀ ^ (2 * Ks1) := by
    have harg : f.natDegree + stG.1.length + stM₁.1.length + 2 ≤ 4 * X₀ ^ 2 :=
      add4_le_4M (hn_X.trans hXsq) (hstG1_len.trans hnsq) (hstM1_len.trans hnsq) ((by decide : 2 ≤ 4).trans h4X)
    have hc := (hKs1 f.natDegree b0 stG.1 stM₁.1).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Ks1))
    rw [mul_pow, ← pow_mul] at hc
    have h2b_r' : 2 ^ (Ks1 * b0.length) ≤ 2 ^ (Ks1 * r) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left Ks1 hb_lt_r.le)
    calc _ ≤ Ks1 * 2 ^ (Ks1 * b0.length) * (4 ^ Ks1 * X₀ ^ (2 * Ks1)) := hc
      _ = Ks1 * 4 ^ Ks1 * 2 ^ (Ks1 * b0.length) * X₀ ^ (2 * Ks1) := by ring
      _ ≤ Ks1 * 4 ^ Ks1 * 2 ^ (Ks1 * r) * X₀ ^ (2 * Ks1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2b_r')
  have hrec_c : (rec red.gGens red.m1Gens b0).cost O ≤ C_rec * 2 ^ (E * (r - 1)) * X₀ ^ F :=
    hrec_call.2.2.2.2.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left E (Nat.le_pred_of_lt hb_lt_r)))))
  have h4 : (symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1).cost O ≤
      Ksym * 3000 ^ Ksym * 2 ^ (2 * Ksym * r) * X₀ ^ (3 * Ksym) := by
    let P := 2 ^ (3 * b0.length) * X₀ ^ 3
    have h1P : 1 ≤ P := Nat.mul_pos (Nat.one_le_pow _ 2 (by decide)) (Nat.pow_pos hX1)
    have hX_P : X₀ ≤ P := by
      have h21 : 1 ≤ 2 ^ (3 * b0.length) := Nat.one_le_pow _ 2 (by decide)
      calc X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by decide)
        _ = 1 * X₀ ^ 3 := by ring
        _ ≤ P := Nat.mul_le_mul_right _ h21
    have hM_P : M_amb + inSize f a + 2 ≤ P := hX_P
    have hwp_szP : w_p.size ≤ 2000 * P := hwp_meas.2.2.trans_eq (by dsimp only [P]; ring)
    have hwp_dgP : w_p.deg ≤ 100 * P :=
      hwp_meas.2.1.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by decide : 2 ≤ 3))).trans_eq
        (by dsimp only [P]; ring))
    have hktsP : red.ts_K1M1.length ≤ P :=
      (hred_kts.trans h6b1_23b).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hX1))
    have hkhkP : red.ts_HK1.length ≤ P := hred_khk.trans (hb_X.trans hX_P)
    have harg : M_amb + w_p.size + w_p.deg + red.ts_K1M1.length + red.ts_HK1.length +
        inSize f a + 2 ≤ 3000 * P :=
      add7_le_3000P hM_P hwp_szP hwp_dgP hktsP hkhkP
    have hcb := (hKsym f a M_amb w_p hwp_wf red.ts_K1M1 red.ts_HK1).trans
      (Nat.mul_le_mul_left Ksym (Nat.pow_le_pow_left harg Ksym))
    rw [mul_pow] at hcb
    have hPK : P ^ Ksym ≤ 2 ^ (2 * Ksym * r) * X₀ ^ (3 * Ksym) := by
      dsimp only [P]; rw [mul_pow, ← pow_mul, ← pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by nlinarith only [h2b_r])) le_rfl
    calc _ ≤ Ksym * (3000 ^ Ksym * P ^ Ksym) := hcb
      _ = Ksym * 3000 ^ Ksym * P ^ Ksym := by ring
      _ ≤ Ksym * 3000 ^ Ksym * (2 ^ (2 * Ksym * r) * X₀ ^ (3 * Ksym)) := Nat.mul_le_mul_left _ hPK
      _ = Ksym * 3000 ^ Ksym * 2 ^ (2 * Ksym * r) * X₀ ^ (3 * Ksym) := by ring
  have h5 : (sepBlockProdsP f a ((b0 :: rest).length * (b0 :: rest).length * M_amb +
      (b0 :: rest).length) (b0 :: rest)).cost O ≤ Ksep * 4 ^ Ksep * X₀ ^ (3 * Ksep) := by
    have hdM : (b0 :: rest).length * (b0 :: rest).length * M_amb ≤ X₀ ^ 3 := by
      have : M_amb ≤ X₀ := by omega
      calc (b0 :: rest).length * (b0 :: rest).length * M_amb
          ≤ X₀ * X₀ * X₀ := Nat.mul_le_mul (Nat.mul_le_mul hd_X hd_X) this
        _ = X₀ ^ 3 := by ring
    have harg : (b0 :: rest).length * (b0 :: rest).length * M_amb + (b0 :: rest).length +
        (b0 :: rest).length + inSize f a + 2 ≤ 4 * X₀ ^ 3 := by
      have : X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by decide)
      omega
    exact (hKsep f a ((b0 :: rest).length * (b0 :: rest).length * M_amb +
        (b0 :: rest).length) (b0 :: rest) hBall).trans
      ((Nat.mul_le_mul_left Ksep (Nat.pow_le_pow_left harg Ksep)).trans_eq
        (by rw [mul_pow, ← pow_mul]; ring))
  have h6 : (bfsSubP f.natDegree M_amb stG.1 stM₁.1).cost O ≤ Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs) := by
    have harg : M_amb + f.natDegree + stG.1.length + stM₁.1.length + 2 ≤ 4 * X₀ ^ 2 :=
      add5_mid_le_4M (hMfn.trans hXsq) (hstG1_len.trans hnsq) (hstM1_len.trans hnsq)
    exact (hKbfs f.natDegree M_amb stG.1 stM₁.1).trans
      ((Nat.mul_le_mul_left Kbfs (Nat.pow_le_pow_left harg Kbfs)).trans_eq
        (by rw [mul_pow, ← pow_mul]; ring))
  have h7 : (findSepIntP 1 pairList.length fun m =>
      sepPairsRelabelP f a ((b0 :: rest).length * M_amb) (slpAddConstMul w₁ sb0 m) pairList).cost O ≤
      Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp + 4) := by
    let P := 2 ^ (3 * r) * X₀ ^ 3
    have hX_P : X₀ ≤ P := by
      have : X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by decide)
      calc X₀ ≤ X₀ ^ 3 := this
        _ = 1 * X₀ ^ 3 := by ring
        _ ≤ 2 ^ (3 * r) * X₀ ^ 3 := Nat.mul_le_mul_right _ h2r_1
    have hper : ∀ k : ℕ, k ≤ pairList.length →
        (sepPairsRelabelP f a ((b0 :: rest).length * M_amb) (slpAddConstMul w₁ sb0 (1 + (k : ℤ))) pairList).cost O ≤
          Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp) := by
      intro k hk
      let m : ℤ := 1 + (k : ℤ)
      have hm_nat : m.natAbs ≤ 1 + X₀ ^ 3 := by
        have hk_le : k ≤ X₀ ^ 3 := hk.trans hpair_len
        have hnat_eq : m.natAbs = 1 + k := by
          have : m = ((1 + k : ℕ) : ℤ) := by dsimp only [m]; push_cast; rfl
          rw [this, Int.natAbs_natCast]
        omega
      have hm_bit : bitLen m ≤ 4 * X₀ := bitLen_le_4N hX2 hm_nat
      have hw'_m := step2_E_meas_aux hX1 hX2 hb_X h2r_1 hw1_wf hsb0_sp.1 hw1_sz_r hw1_dg_r
        hsb0_sz hsb0_sp.2.2.2.1 m hm_bit
      have hdM_P : (b0 :: rest).length * M_amb ≤ P := by
        have hM1 : M_amb ≤ X₀ := by dsimp only [X₀]; omega
        calc (b0 :: rest).length * M_amb ≤ X₀ * X₀ := Nat.mul_le_mul hd_X hM1
          _ = X₀ ^ 2 := by ring
          _ ≤ X₀ ^ 3 := Nat.pow_le_pow_right hX1 (by decide : 2 ≤ 3)
          _ ≤ P := Nat.le_mul_of_pos_left _ h2r_1
      have harg : (b0 :: rest).length * M_amb + slpMeasure (slpAddConstMul w₁ sb0 m) +
          pairList.length + inSize f a + 2 ≤ 6000 * P := by
        have h3 : pairList.length ≤ P := hpair_len.trans (Nat.le_mul_of_pos_left _ h2r_1)
        have h5' : (slpAddConstMul w₁ sb0 m).deg ≤ 250 * P :=
          hw'_m.2.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by decide : 2 ≤ 3))).trans_eq
            (by dsimp only [P]; ring))
        have h4 : inSize f a + 2 ≤ P := hin2X.trans hX_P
        exact (Nat.add_assoc _ (inSize f a) 2).le.trans
          (add6_nest_le_6000P hdM_P (hw'_m.1.trans_eq (by dsimp only [P]; ring)) h5' h3 h4)
      have hsp' := (hKsp f a ((b0 :: rest).length * M_amb) (slpAddConstMul w₁ sb0 m) pairList).trans
        (Nat.mul_le_mul_left Ksp (Nat.pow_le_pow_left harg Ksp))
      rw [mul_pow] at hsp'
      have hPK : P ^ Ksp = 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp) := by
        dsimp only [P]; rw [mul_pow, ← pow_mul, ← pow_mul, show 3 * r * Ksp = 3 * Ksp * r from by ring]
      calc (sepPairsRelabelP f a ((b0 :: rest).length * M_amb) (slpAddConstMul w₁ sb0 m) pairList).cost O
          ≤ Ksp * (6000 ^ Ksp * P ^ Ksp) := hsp'
        _ = Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp) := by rw [hPK]; ring
    have hfind := cost_findSepIntP_le O 1 pairList.length
      (Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp))
      (fun m => sepPairsRelabelP f a ((b0 :: rest).length * M_amb) (slpAddConstMul w₁ sb0 m) pairList)
      hper
    have hlen1 : pairList.length + 1 ≤ X₀ ^ 4 := by
      have h1 : 1 ≤ X₀ ^ 3 := Nat.one_le_pow 3 X₀ hX1
      calc pairList.length + 1 ≤ X₀ ^ 3 + X₀ ^ 3 := by omega
        _ = 2 * X₀ ^ 3 := by ring
        _ ≤ X₀ * X₀ ^ 3 := Nat.mul_le_mul_right _ hX2
        _ = X₀ ^ 4 := by ring
    calc (findSepIntP 1 pairList.length fun m =>
          sepPairsRelabelP f a ((b0 :: rest).length * M_amb) (slpAddConstMul w₁ sb0 m) pairList).cost O
        ≤ (pairList.length + 1) * (Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp)) := hfind
      _ ≤ X₀ ^ 4 * (Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp)) :=
          Nat.mul_le_mul_right _ hlen1
      _ = Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * (X₀ ^ (3 * Ksp) * X₀ ^ 4) := by
          generalize (Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r)) = C0
          ring
      _ = Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp + 4) := by rw [← pow_add]
  have h8 : (bfsSubP f.natDegree M_amb gGens m1Gens).cost O ≤ Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs) := by
    have harg : M_amb + f.natDegree + gGens.length + m1Gens.length + 2 ≤ 4 * X₀ ^ 2 :=
      add5_mid_le_4M (hMfn.trans hXsq) (hglen.trans hnsq) (hmlen.trans hnsq)
    exact (hKbfs f.natDegree M_amb gGens m1Gens).trans
      ((Nat.mul_le_mul_left Kbfs (Nat.pow_le_pow_left harg Kbfs)).trans_eq
        (by rw [mul_pow, ← pow_mul]; ring))
  have h9 : (symmetrizeSLPP f a M_amb w'₁ (stM₁.2.map Prod.snd) tsGM₁).cost O ≤
      Ksym * 6000 ^ Ksym * 2 ^ (3 * Ksym * r) * X₀ ^ (3 * Ksym) := by
    let P := 2 ^ (3 * r) * X₀ ^ 3
    have hX_P : X₀ ≤ P := by
      calc X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by decide : 3 ≠ 0)
        _ = 1 * X₀ ^ 3 := by ring
        _ ≤ P := Nat.mul_le_mul_right _ h2r_1
    have hM_P : M_amb + inSize f a + 2 ≤ P := hX_P
    have hw1'_szP : w'₁.size ≤ 4100 * P := hw1'_meas.1.trans_eq (by dsimp only [P]; ring)
    have hw1'_dgP : w'₁.deg ≤ 250 * P :=
      hw1'_meas.2.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by decide : 2 ≤ 3))).trans_eq
        (by dsimp only [P]; ring))
    have hstM_P : (stM₁.2.map Prod.snd).length ≤ P := by
      rw [List.length_map]; exact (hstM1_2len.trans hd_X).trans hX_P
    have htsG_P : tsGM₁.length ≤ P := (htsGM₁_len.trans (by omega : max M_amb 1 ≤ X₀)).trans hX_P
    have harg : M_amb + w'₁.size + w'₁.deg + (stM₁.2.map Prod.snd).length + tsGM₁.length +
        inSize f a + 2 ≤ 6000 * P :=
      add7_le_6000P hM_P hw1'_szP hw1'_dgP hstM_P htsG_P
    have hcb := (hKsym f a M_amb w'₁ hw1'_sp.1 (stM₁.2.map Prod.snd) tsGM₁).trans
      (Nat.mul_le_mul_left Ksym (Nat.pow_le_pow_left harg Ksym))
    rw [mul_pow] at hcb
    have hPK : P ^ Ksym = 2 ^ (3 * Ksym * r) * X₀ ^ (3 * Ksym) := by
      dsimp only [P]; rw [mul_pow, ← pow_mul, ← pow_mul, show 3 * r * Ksym = 3 * Ksym * r from by ring]
    calc _ ≤ Ksym * (6000 ^ Ksym * P ^ Ksym) := hcb
      _ = Ksym * 6000 ^ Ksym * 2 ^ (3 * Ksym * r) * X₀ ^ (3 * Ksym) := by rw [hPK]; ring
  have hcost_eq : prog.cost O =
      (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) gGens idx0 (b0 :: rest).length).cost O +
      ((actionStabP (fun g i => blockPermOf (b0 :: rest) g i) m1Gens idx0 (b0 :: rest).length).cost O +
      ((constructInvStep1ReduceP f.natDegree b0 stG.1 stM₁.1).cost O +
      ((rec red.gGens red.m1Gens b0).cost O +
      ((symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1).cost O +
      ((sepBlockProdsP f a ((b0 :: rest).length * (b0 :: rest).length * M_amb +
        (b0 :: rest).length) (b0 :: rest)).cost O +
      ((bfsSubP f.natDegree M_amb stG.1 stM₁.1).cost O +
      ((findSepIntP 1 pairList.length fun m =>
          sepPairsRelabelP f a ((b0 :: rest).length * M_amb) (slpAddConstMul w₁ sb0 m) pairList).cost O +
      ((bfsSubP f.natDegree M_amb gGens m1Gens).cost O +
      (symmetrizeSLPP f a M_amb w'₁ (stM₁.2.map Prod.snd) tsGM₁).cost O)))))))) := by
    dsimp only [prog, constructInvStep2BodyP]
    simp only [Prog.cost_bind]
    rfl
  rw [hcost_eq, sum10_reassoc]
  exact Nat.add_le_add
    (step2_local_cost_sum_le (E_s2 := E_s2) hX1 (Nat.one_le_pow (E_s2 * r) 2 (by decide))
      hC hE hF h1 h2 h3 h4 h5 h6 h7 h8 _ h9) hrec_c

lemma rec_cost_combine_le {C_loc C_rec E F r X₀ c_loc c_rec : ℕ}
    (hr1 : 1 ≤ r) (hE1 : 1 ≤ E) (hC : C_rec = 2 * C_loc)
    (h1 : c_loc ≤ C_loc * 2 ^ (E * r) * X₀ ^ F)
    (h2 : c_rec ≤ C_rec * 2 ^ (E * (r - 1)) * X₀ ^ F) :
    c_loc + c_rec ≤ C_rec * 2 ^ (E * r) * X₀ ^ F := by
  have h2mul : 2 * 2 ^ (E * (r - 1)) ≤ 2 ^ (E * r) := by
    calc 2 * 2 ^ (E * (r - 1)) ≤ 2 ^ E * 2 ^ (E * (r - 1)) :=
          Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hE1)
      _ = 2 ^ (E + E * (r - 1)) := (pow_add _ _ _).symm
      _ = 2 ^ (E * r) := by
          congr 1
          have : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
          conv_rhs => rw [this]
          ring
  have h2' : c_rec ≤ C_loc * 2 ^ (E * r) * X₀ ^ F := by
    calc c_rec ≤ C_rec * 2 ^ (E * (r - 1)) * X₀ ^ F := h2
      _ = C_loc * (2 * 2 ^ (E * (r - 1))) * X₀ ^ F := by rw [hC]; ring
      _ ≤ C_loc * 2 ^ (E * r) * X₀ ^ F := by gcongr
  calc c_loc + c_rec ≤ C_loc * 2 ^ (E * r) * X₀ ^ F + C_loc * 2 ^ (E * r) * X₀ ^ F :=
        Nat.add_le_add h1 h2'
    _ = C_rec * 2 ^ (E * r) * X₀ ^ F := by rw [hC]; ring

lemma aux_loc_term_le {C_loc E F r X₀ a ea fa : ℕ}
    (_h12 : 1 ≤ 2 ^ (E * r)) (hX1 : 1 ≤ X₀) (ha : a ≤ C_loc) (hea : ea ≤ E) (hfa : fa ≤ F)
    {c : ℕ} (hc : c ≤ a * 2 ^ (ea * r) * X₀ ^ fa) :
    c ≤ C_loc * 2 ^ (E * r) * X₀ ^ F := by
  have h2 : 2 ^ (ea * r) ≤ 2 ^ (E * r) := Nat.pow_le_pow_right (by decide) (by gcongr)
  exact hc.trans (by gcongr)

end UnconditionalStep2

end GaloisGroups.E2E.Primitive

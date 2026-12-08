import GaloisGroups.E2E.Primitive.WreathLift.SingleExpBase

/-!
# Single-Exponential Solver Cost and PA Case-2 Wrapper (`SingleExp`)

Completes the Theorem 0.1 (`Full_B_Algorithm.md` §4) runtime bound and the `PAWreathLiftOps`
computable lifting components building on `SingleExpBase`:

1. `singleExpImpBodyP_cost`, `singleExpGalP_cost`, `singleExpGalP_cost_pa`: proves
   `(singleExpGalP stage nf f a rBound).cost O ≤ K * (2 ^ rBound + inSize f a + 2) ^ K`
   uniformly in `(f, a, rBound)` for `rBound ≤ f.natDegree` (and indeed `C * 2 ^ (C * rBound) * (inSize f a + 2) ^ K` unconditionally).
2. `c2TopGalP_cost_pa`: corresponding runtime bound for `c2TopGalP`.
3. `case2WreathLiftP` (`#assert_computable`) and unconditional polynomial-in-`2^l` cost bound
   `case2WreathLiftP_cost`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Computable `case2WreathLiftP` wrapper -/

section Case2Wrapper

/-- Computable Case-2 wreath-lift driver matching `PAWreathLiftOps.case2WreathLiftP`, delegating
top-quotient Case-2 lifting over `K_base` to `case2LiftP` and embedding along the trivial fiber
section `⟨fun _ => 1, g⟩`. -/
def case2WreathLiftP (_stage : RootStageProg) (_nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) {l m : ℕ}
    (_topSLP : Fin l → SLP f.natDegree) (_coordSLP : Fin l → Fin m → SLP f.natDegree)
    (baseNF : Fin l → NFData) (topGens : List (Perm (Fin l)))
    (_baseGens : List (Perm (Fin m))) (_baseCap : ℕ) :
    GProg (Option (List (Wr m l))) := do
  let K_base : NFData := if h0 : 0 < l then baseNF ⟨0, h0⟩ else towerRatNF
  let P_red ← simsReduceP topGens
  let lifted ← case2LiftP f a K_base l P_red [] [P_red]
  match lifted.head? with
  | none => pure none
  | some Q => pure (some (Q.map fun g => ⟨fun _ => 1, g⟩))

/-- info: GaloisGroups.E2E.Primitive.case2WreathLiftP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.case2WreathLiftP

end Case2Wrapper

/-! ## 2. Cost analysis for `singleExpImpBodyP`, `singleExpGalP`, `c2TopGalP`, and `case2WreathLiftP` -/

noncomputable section CostProofs

private lemma approxList_len_le_size (l : List (ℚ × ℚ)) : l.length ≤ approxListSize l := by
  induction l with
  | nil => simp [approxListSize]
  | cons x xs ih =>
    have hx1 : 1 ≤ approxSize x := by
      simp only [approxSize, ratSize, bitLen]
      omega
    simp only [approxListSize, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma towerRatNF_size_le_nine : towerRatNF.size ≤ 9 := by
  rw [towerRatNF_eq]
  simp [NFData.size, NFData.rat, polySize, approxSize, ratSize, bitLen,
    Finset.sum_range_succ, Polynomial.coeff_X]

private lemma singleExp_rel_branch_cost (O : GOracle) (Kr Kc2 Kcase2 C : ℕ)
    (hKr : ∀ n l, (simsReduceP l : GProg (List (Perm (Fin n)))).cost O ≤ Kr * (n + l.length + 2) ^ Kr)
    (hKcase2 : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData) (n : ℕ)
      (H_gens : List (Perm (Fin n)))
      (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)))
      (baseCands : List (List (Perm (Fin n)))),
      (∀ B ∈ baseCands, B.length ≤ (n + 1) ^ 3 + H_gens.length) →
      (case2LiftP f a K_base n H_gens conjPairs baseCands).cost O ≤
        Kcase2 * (4 ^ n * (baseCands.length + 1)) *
          (f.natDegree + inSize f a + K_base.size + conjMeasure conjPairs + n +
            H_gens.length + baseCands.length + 2) ^ Kcase2)
    (hKc2 : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : NFData) (m r : ℕ) (H_gens : List (Perm (Fin r)))
      (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))),
      (c2WreathExtractP f a K m r H_gens conjPairs).cost O ≤
        Kc2 * 2 ^ r * (f.natDegree + inSize f a + K.size + conjMeasure conjPairs + m + r +
          H_gens.length + 2) ^ Kc2)
    (hC_Kr : Kr ≤ C) (hC_Kcase2 : Kcase2 ≤ C) (hC_Kc2 : Kc2 ≤ C)
    (hC_step : O.cost (.prim .step) ≤ C) (hC2 : 2 ≤ C)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData)
    {m r rBound : ℕ} (hmr_eq : m * r = f.natDegree) (hm_deg : m ≤ f.natDegree)
    (hr_deg : r ≤ f.natDegree) (hr_bnd : r ≤ rBound)
    (Pgens : List (Perm (Fin r))) (hPgens_len : Pgens.length ≤ r * r)
    (hK_le : K_base.size ≤ C * 16 ^ C * (inSize f a + 2) ^ C)
    (rel? : Option (List (Perm (Fin a.length))))
    (hrel_len : ∀ els, rel? = some els → els.length ≤ 4 ^ min m rBound) :
    (match rel? with
      | some els => do
        let _relReds ← simsReduceP els
        let lifted ← case2LiftP f a K_base r Pgens [] [Pgens]
        match lifted.head? with
        | none => pure none
        | some Q => do
          let emb ← wreathBaseEmbedP m r Q
          let reds ← simsReduceP (emb.map (Equiv.permCongr (finCongr hmr_eq)))
          pure (some reds)
      | none => do
        let cands ← c2WreathExtractP f a K_base m r Pgens []
        match cands.head? with
        | none => pure none
        | some cand => do
          let reds ← simsReduceP (cand.gens.map (Equiv.permCongr (finCongr hmr_eq)))
          pure (some reds)).cost O ≤
      4 * C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2) * 2 ^ ((4 * C ^ 2 + 4 * C) * rBound) *
        (inSize f a + 2) ^ (16 * C ^ 3 + 6 * C ^ 2 + 6 * C) := by
  set X := inSize f a
  have hC1 : 1 ≤ C := le_trans (by decide) hC2
  have hX1 : 1 ≤ X + 2 := by omega
  have hdegX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have haX : approxListSize a ≤ X := by simp [X, inSize]
  have h16p : 1 ≤ 16 ^ C := Nat.one_le_pow C 16 (by decide)
  have hC2p : 1 ≤ C ^ 2 := Nat.one_le_pow 2 C hC1
  have h24_pos : 1 ≤ 24 * C ^ 2 * 16 ^ C := Nat.mul_pos (Nat.mul_pos (by decide) hC2p) h16p
  have hC_sq : C ≤ C ^ 2 := Nat.le_self_pow (by decide) C
  have hC_6C2 : C ≤ 6 * C ^ 2 := hC_sq.trans (Nat.le_mul_of_pos_left _ (by decide))
  have h2r_1 : 1 ≤ 2 ^ (2 * rBound) := Nat.one_le_pow _ 2 (by decide)
  have h4r : 4 ^ r ≤ 2 ^ (2 * rBound) := by
    calc 4 ^ r ≤ 4 ^ rBound := Nat.pow_le_pow_right (by decide) hr_bnd
      _ = (2 ^ 2) ^ rBound := by norm_num
      _ = 2 ^ (2 * rBound) := by rw [← pow_mul]
  have h4mr : 4 ^ min m rBound ≤ 2 ^ (2 * rBound) := by
    calc 4 ^ min m rBound ≤ 4 ^ rBound := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
      _ = (2 ^ 2) ^ rBound := by norm_num
      _ = 2 ^ (2 * rBound) := by rw [← pow_mul]
  have hconj0 : conjMeasure ([] : List (SLP f.natDegree × List (SLP f.natDegree))) = 0 := by
    simp [conjMeasure]
  have hP_le : Pgens.length ≤ (X + 2) ^ 2 := by
    have hrX : r ≤ X + 2 := by omega
    exact hPgens_len.trans ((Nat.mul_le_mul hrX hrX).trans_eq (sq (X + 2)).symm)
  let K := (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2)
  let R := 2 ^ ((4 * C ^ 2 + 4 * C) * rBound)
  let Xp := (X + 2) ^ (16 * C ^ 3 + 6 * C ^ 2 + 6 * C)
  have h1_R : 1 ≤ R := Nat.one_le_pow _ 2 (by decide)
  have h6C2_ne : 6 * C ^ 2 ≠ 0 := by omega
  have h2C_K : 2 ≤ K := by
    have h2_24 : 2 ≤ 24 * C ^ 2 * 16 ^ C :=
      (by decide : 2 ≤ 24).trans (Nat.le_mul_of_pos_right 24 (Nat.mul_pos hC2p h16p) |>.trans_eq
        (Nat.mul_assoc _ _ _).symm)
    exact h2_24.trans (Nat.le_self_pow h6C2_ne _)
  cases hrr : rel? with
  | some els =>
    simp only [Prog.cost_bind]
    have hels_len : els.length ≤ 4 ^ min m rBound := hrel_len els hrr
    have ha_len : a.length ≤ X := (approxList_len_le_size a).trans haX
    have hrel_sims : (simsReduceP els).cost O ≤
        C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ (2 * C) := by
      refine (hKr a.length els).trans ?_
      have harg : a.length + els.length + 2 ≤ 2 * 2 ^ (2 * rBound) * (X + 2) ^ 2 := by
        have h1 : els.length ≤ 2 ^ (2 * rBound) * (X + 2) ^ 2 :=
          (hels_len.trans h4mr).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 (X + 2) hX1))
        have h2 : a.length + 2 ≤ 2 ^ (2 * rBound) * (X + 2) ^ 2 :=
          ((by omega : a.length + 2 ≤ X + 2).trans (Nat.le_self_pow (by decide) (X + 2))).trans
            (Nat.le_mul_of_pos_left _ h2r_1)
        calc a.length + els.length + 2
            = (a.length + 2) + els.length := Nat.add_right_comm _ _ _
          _ ≤ 2 ^ (2 * rBound) * (X + 2) ^ 2 + 2 ^ (2 * rBound) * (X + 2) ^ 2 :=
              Nat.add_le_add h2 h1
          _ = 2 * 2 ^ (2 * rBound) * (X + 2) ^ 2 := by ring
      have hp := (Nat.pow_le_pow_left harg C).trans (exp_poly_pow_le (A := 2) (B := 2) le_rfl (by decide) hX1)
      have hpos : 1 ≤ a.length + els.length + 2 := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
      have hp1 := (Nat.pow_le_pow_right hpos hC_Kr).trans hp
      calc Kr * _ ^ Kr ≤ C * (2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ (2 * C)) :=
          Nat.mul_le_mul hC_Kr hp1
        _ = _ := by rw [Nat.mul_assoc C, Nat.mul_assoc C]
    have hbase_len : ∀ B ∈ ([Pgens] : List (List (Perm (Fin r)))), B.length ≤ (r + 1) ^ 3 + Pgens.length := by
      intro B hB; simp only [List.mem_singleton] at hB; subst hB; omega
    have hc_lifted : (case2LiftP f a K_base r Pgens [] [Pgens]).cost O ≤
        2 * C * (4 * C * 16 ^ C) ^ C * 2 ^ (2 * rBound) * (X + 2) ^ (C ^ 2 + 2 * C) := by
      refine (hKcase2 f a K_base r Pgens [] [Pgens] hbase_len).trans ?_
      have h1 : ([Pgens] : List (List (Perm (Fin r)))).length + 1 = 2 := rfl
      have harg : f.natDegree + inSize f a + K_base.size +
          conjMeasure ([] : List (SLP f.natDegree × List (SLP f.natDegree))) +
          r + Pgens.length + ([Pgens] : List (List (Perm (Fin r)))).length + 2 ≤
          (4 * C * 16 ^ C) * (X + 2) ^ (C + 2) := by
        rw [hconj0]
        have hC16 : 1 ≤ C * 16 ^ C := Nat.mul_pos hC1 h16p
        have hx2 : (X + 2) ^ 2 ≤ (X + 2) ^ (C + 2) := Nat.pow_le_pow_right hX1 (by omega)
        have hxc : (X + 2) ^ C ≤ (X + 2) ^ (C + 2) := Nat.pow_le_pow_right hX1 (by omega)
        have ha1 : f.natDegree + inSize f a + r + ([Pgens] : List (List (Perm (Fin r)))).length + 2 ≤
            2 * C * 16 ^ C * (X + 2) ^ (C + 2) := by
          have hs : f.natDegree + inSize f a + r + ([Pgens] : List (List (Perm (Fin r)))).length + 2 ≤
              3 * (X + 2) := by simp; omega
          have h32 : 3 * (X + 2) ≤ 2 * (X + 2) ^ 2 := by
            rw [sq, ← Nat.mul_assoc 2]; exact Nat.mul_le_mul_right (X + 2) (by omega)
          exact ((hs.trans h32).trans (Nat.mul_le_mul_left 2 hx2)).trans
            (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hC16) |>.trans_eq
              (by rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2]))
        have ha2 : K_base.size ≤ C * 16 ^ C * (X + 2) ^ (C + 2) :=
          hK_le.trans (Nat.mul_le_mul_left (C * 16 ^ C) hxc)
        have ha3 : Pgens.length ≤ C * 16 ^ C * (X + 2) ^ (C + 2) :=
          (hP_le.trans hx2).trans (Nat.le_mul_of_pos_left _ hC16)
        let U := C * 16 ^ C * (X + 2) ^ (C + 2)
        have hU2 : 2 * C * 16 ^ C * (X + 2) ^ (C + 2) = 2 * U := by simp only [U, Nat.mul_assoc]
        have hU4 : (4 * C * 16 ^ C) * (X + 2) ^ (C + 2) = 4 * U := by simp only [U, Nat.mul_assoc]
        rw [hU2] at ha1
        change K_base.size ≤ U at ha2
        change Pgens.length ≤ U at ha3
        rw [hU4]
        omega
      have hp : (f.natDegree + inSize f a + K_base.size +
            conjMeasure ([] : List (SLP f.natDegree × List (SLP f.natDegree))) +
            r + Pgens.length + ([Pgens] : List (List (Perm (Fin r)))).length + 2) ^ C ≤
          (4 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2 + 2 * C) := by
        calc _ ≤ ((4 * C * 16 ^ C) * (X + 2) ^ (C + 2)) ^ C := Nat.pow_le_pow_left harg C
          _ = (4 * C * 16 ^ C) ^ C * (X + 2) ^ ((C + 2) * C) := by rw [mul_pow, ← pow_mul]
          _ = (4 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2 + 2 * C) :=
              congrArg ((4 * C * 16 ^ C) ^ C * (X + 2) ^ ·) (by ring)
      have hpos : 1 ≤ f.natDegree + inSize f a + K_base.size +
            conjMeasure ([] : List (SLP f.natDegree × List (SLP f.natDegree))) +
            r + Pgens.length + ([Pgens] : List (List (Perm (Fin r)))).length + 2 :=
        le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
      have hp1 := (Nat.pow_le_pow_right hpos hC_Kcase2).trans hp
      rw [h1]
      calc Kcase2 * (4 ^ r * 2) * _ ^ Kcase2
          ≤ C * (2 ^ (2 * rBound) * 2) * ((4 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2 + 2 * C)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hC_Kcase2 (Nat.mul_le_mul_right 2 h4r)) hp1
        _ = 2 * C * (4 * C * 16 ^ C) ^ C * 2 ^ (2 * rBound) * (X + 2) ^ (C ^ 2 + 2 * C) := by ring
    set lifted := (case2LiftP f a K_base r Pgens [] [Pgens]).run O
    have hc_tail2 : (match lifted.head? with
        | none => pure none
        | some Q => do
            let emb ← wreathBaseEmbedP m r Q
            let reds ← simsReduceP (emb.map (Equiv.permCongr (finCongr hmr_eq)))
            pure (some reds) : GProg (Option (List (Perm (Fin f.natDegree))))).cost O ≤
        2 * C * (X + 2) ^ (2 * C) := by
      cases hhd : lifted.head? with
      | none => simp [Prog.cost_pure']
      | some Q =>
        have hQ_mem : Q ∈ lifted := List.mem_of_head? hhd
        have hQ_len : Q.length ≤ r * r :=
          (case2LiftP_spec O f a K_base r Pgens [] [Pgens]
            (fun B hB => by simp at hB; subst hB; exact le_rfl) Q hQ_mem).1
        simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
        have hemb_len : ((wreathBaseEmbedP m r Q).run O).length = Q.length := by
          simp [wreathBaseEmbedP]
        have hQ2 : Q.length + 2 ≤ (X + 2) ^ 2 := by
          have hrX : r ≤ X := by omega
          have hxx : X * X + 2 ≤ (X + 2) * (X + 2) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          exact (Nat.add_le_add_right (hQ_len.trans (Nat.mul_le_mul hrX hrX)) 2).trans
            (hxx.trans_eq (sq (X + 2)).symm)
        have hmr2 : m * r + 2 ≤ (X + 2) ^ 2 :=
          (by omega : m * r + 2 ≤ X + 2).trans (Nat.le_self_pow (by decide) (X + 2))
        have h1_4 : (Q.length + 1) * (m * r + 1) + 1 ≤ (X + 2) ^ 4 := by
          calc (Q.length + 1) * (m * r + 1) + 1
              ≤ (Q.length + 1) * (m * r + 1) + (Q.length + 1) + (m * r + 1) + 1 := by omega
            _ = (Q.length + 2) * (m * r + 2) := by ring
            _ ≤ (X + 2) ^ 2 * (X + 2) ^ 2 := Nat.mul_le_mul hQ2 hmr2
            _ = (X + 2) ^ 4 := by ring
        have hc_emb : (wreathBaseEmbedP m r Q).cost O ≤ C * (X + 2) ^ 4 := by
          simp only [wreathBaseEmbedP, Prog.cost_bind, Prog.cost_pure', add_zero]
          refine (cost_stepsLinP_le O _).trans ?_
          exact (Nat.mul_le_mul h1_4 hC_step).trans_eq (Nat.mul_comm _ _)
        have hc_red : (simsReduceP (((wreathBaseEmbedP m r Q).run O).map
            (Equiv.permCongr (finCongr hmr_eq)))).cost O ≤ C * (X + 2) ^ (2 * C) := by
          refine (hKr f.natDegree _).trans ?_
          rw [List.length_map, hemb_len]
          have harg_r : f.natDegree + Q.length + 2 ≤ (X + 2) ^ 2 := by
            have hQ_X2 : Q.length ≤ X ^ 2 := by
              have hrX : r ≤ X := by omega
              exact hQ_len.trans (Nat.mul_le_mul hrX hrX |>.trans_eq (sq X).symm)
            have h1 : X + X ^ 2 + 2 ≤ (X + 2) ^ 2 := by ring_nf; omega
            omega
          have hp_r : (f.natDegree + Q.length + 2) ^ Kr ≤ (X + 2) ^ (2 * C) := by
            have h1 : (_ : ℕ) ^ Kr ≤ ((X + 2) ^ 2) ^ Kr := Nat.pow_le_pow_left harg_r Kr
            have h2 : ((X + 2) ^ 2) ^ Kr = (X + 2) ^ (2 * Kr) := (pow_mul _ _ _).symm
            exact h1.trans (h2 ▸ Nat.pow_le_pow_right hX1 (Nat.mul_le_mul_left 2 hC_Kr))
          exact Nat.mul_le_mul hC_Kr hp_r
        have hc_emb2 : C * (X + 2) ^ 4 ≤ C * (X + 2) ^ (2 * C) :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_right hX1 (by omega))
        exact (Nat.add_le_add (hc_emb.trans hc_emb2) hc_red).trans_eq (by ring)
    have h_k1 : 2 ^ C ≤ K := by
      have h2_16 : 2 ^ C ≤ 16 ^ C := Nat.pow_le_pow_left (by decide) C
      have h1 : 2 ^ C ≤ (24 * C ^ 2 * 16 ^ C) ^ 1 := by
        rw [pow_one]; exact h2_16.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hC2p))
      have h1_6C2 : 1 ≤ 6 * C ^ 2 := by omega
      exact h1.trans (Nat.pow_le_pow_right h24_pos h1_6C2)
    have h_k2 : (4 * C * 16 ^ C) ^ C ≤ K := by
      have h4_24 : 4 * C ≤ 24 * C ^ 2 :=
        (Nat.mul_le_mul_right C (by decide : 4 ≤ 24)).trans (Nat.mul_le_mul_left 24 hC_sq)
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right (16 ^ C) h4_24) C).trans
        (Nat.pow_le_pow_right h24_pos hC_6C2)
    have h_r1 : 2 ^ (2 * C * rBound) ≤ R := by
      have : 2 * C ≤ 4 * C ^ 2 + 4 * C :=
        (Nat.mul_le_mul_right C (by decide : 2 ≤ 4)).trans (Nat.le_add_left _ _)
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right rBound this)
    have h_r2 : 2 ^ (2 * rBound) ≤ R := by
      have : 2 ≤ 4 * C ^ 2 + 4 * C := (by omega : 2 ≤ 4 * C).trans (Nat.le_add_left _ _)
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right rBound this)
    have h_x1 : (X + 2) ^ (2 * C) ≤ Xp :=
      Nat.pow_le_pow_right hX1 ((Nat.mul_le_mul_right C (by decide : 2 ≤ 6)).trans (Nat.le_add_left _ _))
    have h_x2 : (X + 2) ^ (C ^ 2 + 2 * C) ≤ Xp :=
      Nat.pow_le_pow_right hX1 (Nat.add_le_add ((Nat.le_mul_of_pos_left _ (by decide : 1 ≤ 6)).trans (Nat.le_add_left _ _))
        (Nat.mul_le_mul_right C (by decide : 2 ≤ 6)))
    have hterm1 : (simsReduceP els).cost O ≤ C * K * R * Xp :=
      hrel_sims.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C h_k1) h_r1) h_x1)
    have hterm2 : (case2LiftP f a K_base r Pgens [] [Pgens]).cost O ≤ 2 * C * K * R * Xp :=
      hc_lifted.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2 * C) h_k2) h_r2) h_x2)
    have hterm3 : 2 * C * (X + 2) ^ (2 * C) ≤ C * K * R * Xp := by
      calc 2 * C * (X + 2) ^ (2 * C)
          = (C * 2 * 1) * (X + 2) ^ (2 * C) := by ring
        _ ≤ (C * K * R) * Xp :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C h2C_K) h1_R) h_x1
    let Ms := C * K * R * Xp
    have hsum4 := Nat.add_le_add hterm1 (Nat.add_le_add hterm2 (hc_tail2.trans hterm3))
    calc (simsReduceP els).cost O + _
        ≤ Ms + (2 * C * K * R * Xp + Ms) := hsum4
      _ = 4 * Ms := by ring
      _ = _ := by dsimp [Ms, K, R, Xp]; ring
  | none =>
    simp only [Prog.cost_bind]
    have hc_c2 : (c2WreathExtractP f a K_base m r Pgens []).cost O ≤
        C * (6 * C * 16 ^ C) ^ C * 2 ^ rBound * (X + 2) ^ (C ^ 2 + 2 * C) := by
      refine (hKc2 f a K_base m r Pgens []).trans ?_
      have harg : f.natDegree + inSize f a + K_base.size +
          conjMeasure ([] : List (SLP f.natDegree × List (SLP f.natDegree))) +
          m + r + Pgens.length + 2 ≤ (6 * C * 16 ^ C) * (X + 2) ^ (C + 2) := by
        rw [hconj0]
        have hC16 : 1 ≤ C * 16 ^ C := Nat.mul_pos hC1 h16p
        have hx2 : (X + 2) ^ 2 ≤ (X + 2) ^ (C + 2) := Nat.pow_le_pow_right hX1 (by omega)
        have hxc : (X + 2) ^ C ≤ (X + 2) ^ (C + 2) := Nat.pow_le_pow_right hX1 (by omega)
        have ha1 : f.natDegree + inSize f a + m + r + 2 ≤ 4 * C * 16 ^ C * (X + 2) ^ (C + 2) := by
          have hs : f.natDegree + inSize f a + m + r + 2 ≤ 4 * (X + 2) := by omega
          have h2x2 : 2 ≤ X + 2 := by omega
          have h42 : 4 * (X + 2) ≤ 2 * (X + 2) ^ 2 := by
            calc 4 * (X + 2) = 2 * (2 * (X + 2)) := by rw [← Nat.mul_assoc]
              _ ≤ 2 * ((X + 2) * (X + 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (X + 2) h2x2)
              _ = 2 * (X + 2) ^ 2 := by rw [Nat.pow_two]
          have h2_4C : 2 ≤ 4 * (C * 16 ^ C) := by omega
          calc f.natDegree + inSize f a + m + r + 2 ≤ 4 * (X + 2) := hs
            _ ≤ 2 * (X + 2) ^ 2 := h42
            _ ≤ 2 * (X + 2) ^ (C + 2) := Nat.mul_le_mul_left 2 hx2
            _ ≤ 4 * (C * 16 ^ C) * (X + 2) ^ (C + 2) := Nat.mul_le_mul_right _ h2_4C
            _ = 4 * C * 16 ^ C * (X + 2) ^ (C + 2) := by rw [← Nat.mul_assoc 4 C (16 ^ C)]
        have ha2 : K_base.size ≤ C * 16 ^ C * (X + 2) ^ (C + 2) :=
          hK_le.trans (Nat.mul_le_mul_left (C * 16 ^ C) hxc)
        have ha3 : Pgens.length ≤ C * 16 ^ C * (X + 2) ^ (C + 2) :=
          (hP_le.trans hx2).trans (Nat.le_mul_of_pos_left _ hC16)
        let A := C * 16 ^ C * (X + 2) ^ (C + 2)
        have hA4 : 4 * C * 16 ^ C * (X + 2) ^ (C + 2) = 4 * A := by simp only [A, Nat.mul_assoc]
        have hA6 : (6 * C * 16 ^ C) * (X + 2) ^ (C + 2) = 6 * A := by simp only [A, Nat.mul_assoc]
        rw [hA4] at ha1
        change K_base.size ≤ A at ha2
        change Pgens.length ≤ A at ha3
        rw [hA6]
        omega
      have hp : (f.natDegree + inSize f a + K_base.size +
            conjMeasure ([] : List (SLP f.natDegree × List (SLP f.natDegree))) +
            m + r + Pgens.length + 2) ^ C ≤
          (6 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2 + 2 * C) := by
        calc _ ≤ ((6 * C * 16 ^ C) * (X + 2) ^ (C + 2)) ^ C := Nat.pow_le_pow_left harg C
          _ = (6 * C * 16 ^ C) ^ C * (X + 2) ^ ((C + 2) * C) := by rw [mul_pow, ← pow_mul]
          _ = (6 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2 + 2 * C) :=
              congrArg ((6 * C * 16 ^ C) ^ C * (X + 2) ^ ·) (by ring)
      have hpos : 1 ≤ f.natDegree + inSize f a + K_base.size +
          conjMeasure ([] : List (SLP f.natDegree × List (SLP f.natDegree))) +
          m + r + Pgens.length + 2 := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
      have hp1 := (Nat.pow_le_pow_right hpos hC_Kc2).trans hp
      have h2rr : 2 ^ r ≤ 2 ^ rBound := Nat.pow_le_pow_right (by decide) hr_bnd
      calc Kc2 * 2 ^ r * _ ^ Kc2
          ≤ C * 2 ^ rBound * ((6 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2 + 2 * C)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hC_Kc2 h2rr) hp1
        _ = C * (6 * C * 16 ^ C) ^ C * 2 ^ rBound * (X + 2) ^ (C ^ 2 + 2 * C) := by ring
    set cands := (c2WreathExtractP f a K_base m r Pgens []).run O
    have hc_tail2 : (match cands.head? with
        | none => pure none
        | some cand => do
            let reds ← simsReduceP (cand.gens.map (Equiv.permCongr (finCongr hmr_eq)))
            pure (some reds) : GProg (Option (List (Perm (Fin f.natDegree))))).cost O ≤
        C * 2 ^ C * (X + 2) ^ (4 * C) := by
      cases hhd : cands.head? with
      | none => simp [Prog.cost_pure']
      | some cand =>
        have hcmem : cand ∈ cands := List.mem_of_head? hhd
        have hclen := c2WreathExtractP_gens_length_le O f a K_base m r Pgens [] hcmem
        have hr1 : r ≤ X + 1 := by omega
        have hm1 : m ≤ X + 1 := by omega
        have hX1_pos : 1 ≤ X + 1 := by omega
        have hc_X1 : cand.gens.length ≤ 2 * (X + 1) ^ 4 := by
          have hrr : r * r ≤ (X + 1) ^ 4 :=
            (Nat.mul_le_mul hr1 hr1).trans_eq (Nat.pow_two (X + 1)).symm |>.trans
              (Nat.pow_le_pow_right hX1_pos (by decide))
          have hrm3 : r * m ^ 3 ≤ (X + 1) ^ 4 :=
            (Nat.mul_le_mul hr1 (Nat.pow_le_pow_left hm1 3)).trans_eq (by ring)
          omega
        simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
        refine (hKr f.natDegree _).trans ?_
        rw [List.length_map]
        have harg_r : f.natDegree + cand.gens.length + 2 ≤ 2 * (X + 2) ^ 4 := by
          have hx4 : 2 * (X + 1) ^ 4 + X + 2 ≤ 2 * (X + 2) ^ 4 := by ring_nf; omega
          omega
        have hp_r : (f.natDegree + cand.gens.length + 2) ^ Kr ≤ 2 ^ C * (X + 2) ^ (4 * C) := by
          have hpos_r : 1 ≤ f.natDegree + cand.gens.length + 2 := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
          have h1 := ((Nat.pow_le_pow_right hpos_r hC_Kr).trans (Nat.pow_le_pow_left harg_r C)).trans
            (by rw [mul_pow, ← pow_mul])
          simpa [Nat.mul_comm 4 C] using h1
        calc Kr * _ ^ Kr ≤ C * (2 ^ C * (X + 2) ^ (4 * C)) := Nat.mul_le_mul hC_Kr hp_r
          _ = C * 2 ^ C * (X + 2) ^ (4 * C) := by ring
    have h_k : (6 * C * 16 ^ C) ^ C ≤ K := by
      have h6C : 6 * C ≤ 24 * C ^ 2 :=
        (Nat.mul_le_mul_right C (by decide : 6 ≤ 24)).trans (Nat.mul_le_mul_left 24 hC_sq)
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right (16 ^ C) h6C) C).trans
        (Nat.pow_le_pow_right h24_pos hC_6C2)
    have h_r : 2 ^ rBound ≤ R :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left rBound (by omega))
    have h_x1 : (X + 2) ^ (C ^ 2 + 2 * C) ≤ Xp := by
      have hC2_C3 : C ^ 2 ≤ C ^ 3 := Nat.pow_le_pow_right hC1 (by decide)
      exact Nat.pow_le_pow_right hX1 (by omega)
    have h_2c : 2 ^ C ≤ K := by
      have h2_16 : 2 ^ C ≤ 16 ^ C := Nat.pow_le_pow_left (by decide) C
      have h1 : 2 ^ C ≤ (24 * C ^ 2 * 16 ^ C) ^ 1 := by
        rw [pow_one]; exact h2_16.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hC2p))
      exact h1.trans (Nat.pow_le_pow_right h24_pos (by omega))
    have h_x2 : (X + 2) ^ (4 * C) ≤ Xp := Nat.pow_le_pow_right hX1 (by omega)
    have hterm1 : (c2WreathExtractP f a K_base m r Pgens []).cost O ≤ C * K * R * Xp :=
      hc_c2.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C h_k) h_r) h_x1)
    have hterm2 : C * 2 ^ C * (X + 2) ^ (4 * C) ≤ C * K * R * Xp := by
      calc C * 2 ^ C * (X + 2) ^ (4 * C)
          = C * 2 ^ C * 1 * (X + 2) ^ (4 * C) := by ring
        _ ≤ C * K * R * Xp :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C h_2c) h1_R) h_x2
    let M := C * K * R * Xp
    have hsum2 : (c2WreathExtractP f a K_base m r Pgens []).cost O + _ ≤ 2 * M :=
      Nat.add_le_add hterm1 (hc_tail2.trans hterm2) |>.trans_eq (by ring)
    calc (c2WreathExtractP f a K_base m r Pgens []).cost O + _
        ≤ 2 * M := hsum2
      _ ≤ 4 * M := Nat.mul_le_mul_right M (by decide)
      _ = _ := by dsimp [M, K, R, Xp, X]; ring

/-- Bound the imprimitive subfield-chain driver `singleExpImpBodyP` in terms of `rBound` and
`inSize f a`. -/
theorem singleExpImpBodyP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ C K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (rBound : ℕ),
      (singleExpImpBodyP nf f a rBound).cost O ≤ C * 2 ^ (C * rBound) * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Cnf, hPrimElt, hMinPoly, _⟩ := (hnf O hO).2.2.2 hA
  obtain ⟨Krel, hKrel⟩ := landauLabRel_cost hO hA
  obtain ⟨Kcase2, hKcase2⟩ := case2LiftP_cost_remark33 hO hA
  obtain ⟨Kc2, hKc2⟩ := cost_c2WreathExtractP hO hA
  obtain ⟨C, hC_Kr, hC_Cnf, hC_Krel, hC_Kc2, hC_Kcase2, hC_K₀, hC_step, hC2⟩ :
      ∃ C : ℕ, Kr ≤ C ∧ Cnf ≤ C ∧ Krel ≤ C ∧ Kc2 ≤ C ∧ Kcase2 ≤ C ∧
        K₀ ≤ C ∧ O.cost (.prim .step) ≤ C ∧ 2 ≤ C :=
    ⟨max (max Kr Cnf) (max (max Krel Kc2) (max Kcase2 (max K₀ (K₀ * ((Query.prim .step).size + 2) ^ K₀)))) + 2,
      (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _)),
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))),
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))),
      ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))),
      hstep.trans (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _)))),
      Nat.le_add_left 2 _⟩
  have hC1 : 1 ≤ C := le_trans (by decide) hC2
  have h16p : 1 ≤ 16 ^ C := Nat.one_le_pow C 16 (by decide)
  have hC2p : 1 ≤ C ^ 2 := Nat.one_le_pow 2 C hC1
  have h24_pos : 1 ≤ 24 * C ^ 2 * 16 ^ C := Nat.mul_pos (Nat.mul_pos (by decide) hC2p) h16p
  refine ⟨max (12 * C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2)) (4 * C ^ 2 + 4 * C),
    16 * C ^ 3 + 6 * C ^ 2 + 6 * C, fun f a rBound => ?_⟩
  set X := inSize f a
  have hX1 : 1 ≤ X + 2 := by omega
  have hdegX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hpsX : polySize f ≤ X := by simp [X, inSize]
  have haX : approxListSize a ≤ X := by simp [X, inSize]
  have hchain_cost : (askSubfieldChainP f).cost O ≤ C * (X + 2) ^ C := by
    change O.cost (.subfieldChain f) ≤ _
    refine (hK₀ (.subfieldChain f)).trans ?_
    have hq : (Query.subfieldChain f).size + 2 ≤ X + 2 := by simp only [Query.size]; omega
    exact Nat.mul_le_mul hC_K₀ ((Nat.pow_le_pow_left hq K₀).trans (Nat.pow_le_pow_right hX1 hC_K₀))
  simp only [singleExpImpBodyP, Prog.cost_bind]
  set chain := (askSubfieldChainP f).run O
  set r := min (max 1 chain.length) f.natDegree
  have htail : (if _hr : 1 ≤ r ∧ r ≤ rBound then
        let m := f.natDegree / r
        if hmr : m * r = f.natDegree ∧ r ≤ a.length then
          (do
            let primOut ← nf.primElt towerRatNF (intPolyToNF f) (a.headD (0, 0))
            let K_base := primOut.1
            let h_fiber ← nf.minPoly towerRatNF K_base primOut.2.1 primOut.2.2
            let aSub := a.take r
            have haSub : aSub.length = r := by simp [aSub, List.length_take, hmr.2]
            let base? ← landauLabRelP towerRatNF (intPolyToNF f) aSub (4 ^ r)
            let Pgens : List (Perm (Fin r)) ← match base? with
              | some els => simsReduceP (els.map (Equiv.permCongr (finCongr haSub)))
              | none => simsReduceP (giantGens r true)
            let rel? ← landauLabRelP K_base h_fiber a (4 ^ min m rBound)
            match rel? with
            | some els =>
              let _relReds ← simsReduceP els
              let lifted ← case2LiftP f a K_base r Pgens [] [Pgens]
              match lifted.head? with
              | none => pure none
              | some Q =>
                let emb ← wreathBaseEmbedP m r Q
                let reds ← simsReduceP (emb.map (Equiv.permCongr (finCongr hmr.1)))
                pure (some reds)
            | none =>
              let cands ← c2WreathExtractP f a K_base m r Pgens []
              match cands.head? with
              | none => pure none
              | some cand =>
                let reds ← simsReduceP (cand.gens.map (Equiv.permCongr (finCongr hmr.1)))
                pure (some reds))
        else pure none
      else pure none : GProg (Option (List (Perm (Fin f.natDegree))))).cost O ≤
      11 * C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2) * 2 ^ ((4 * C ^ 2 + 4 * C) * rBound) *
        (X + 2) ^ (16 * C ^ 3 + 6 * C ^ 2 + 6 * C) := by
    by_cases hr : 1 ≤ r ∧ r ≤ rBound
    · rw [dite_eq_left hr]; dsimp only
      set m := f.natDegree / r
      by_cases hmr : m * r = f.natDegree ∧ r ≤ a.length
      · rw [dite_eq_left hmr]
        have hr_bnd : r ≤ rBound := hr.2
        let hmr_eq : m * r = f.natDegree := hmr.1
        have hm_deg : m ≤ f.natDegree := by
          have : 1 ≤ r := hr.1
          calc m = m * 1 := (Nat.mul_one m).symm
            _ ≤ m * r := Nat.mul_le_mul_left m this
            _ = f.natDegree := hmr_eq
        have hr_deg : r ≤ f.natDegree := min_le_right _ _
        have hint_sz : (intPolyToNF f).size ≤ 6 * (X + 2) := by
          have h1 := intPolyToNF_size_le f
          omega
        have hrat_sz : towerRatNF.size ≤ 9 := towerRatNF_size_le_nine
        have ha_hd : approxSize (a.headD (0, 0)) ≤ X + 6 :=
          (approxSize_headD_zero_le a).trans (by omega)
        have hprim_arg : towerRatNF.size + (intPolyToNF f).size + approxSize (a.headD (0, 0)) + 2 ≤
            16 * (X + 2) := by
          omega
        set primOut := (nf.primElt towerRatNF (intPolyToNF f) (a.headD (0, 0))).run O
        have hpe := hPrimElt towerRatNF (intPolyToNF f) (a.headD (0, 0))
        have hpos_prim : 1 ≤ towerRatNF.size + (intPolyToNF f).size + approxSize (a.headD (0, 0)) + 2 :=
          le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
        have hc_prim : (nf.primElt towerRatNF (intPolyToNF f) (a.headD (0, 0))).cost O ≤
            C * 16 ^ C * (X + 2) ^ C := by
          have hp := (Nat.pow_le_pow_left hprim_arg C).trans (by rw [mul_pow])
          have hp1 := (Nat.pow_le_pow_right hpos_prim hC_Cnf).trans hp
          calc (nf.primElt towerRatNF (intPolyToNF f) (a.headD (0, 0))).cost O
              ≤ Cnf * _ ^ Cnf := hpe.1
            _ ≤ C * (16 ^ C * (X + 2) ^ C) := Nat.mul_le_mul hC_Cnf hp1
            _ = C * 16 ^ C * (X + 2) ^ C := by ring
        have hprim_sz : primOut.1.size + listSize primOut.2.1 + listSize primOut.2.2 ≤
            C * 16 ^ C * (X + 2) ^ C := by
          have hp := (Nat.pow_le_pow_left hprim_arg C).trans (by rw [mul_pow])
          have hp1 := (Nat.pow_le_pow_right hpos_prim hC_Cnf).trans hp
          calc primOut.1.size + listSize primOut.2.1 + listSize primOut.2.2
              ≤ Cnf * _ ^ Cnf := hpe.2
            _ ≤ C * (16 ^ C * (X + 2) ^ C) := Nat.mul_le_mul hC_Cnf hp1
            _ = C * 16 ^ C * (X + 2) ^ C := by ring
        set K_base := primOut.1
        set h_fiber := (nf.minPoly towerRatNF K_base primOut.2.1 primOut.2.2).run O
        have hmp := hMinPoly towerRatNF K_base primOut.2.1 primOut.2.2
        have hmp_arg : towerRatNF.size + K_base.size + listSize primOut.2.1 + listSize primOut.2.2 + 2 ≤
            2 * C * 16 ^ C * (X + 2) ^ C := by
          have hx1 : 16 ≤ 16 ^ C := by
            calc 16 = 16 ^ 1 := by ring
              _ ≤ 16 ^ C := Nat.pow_le_pow_right (by decide) hC1
          have hx_c : 16 ≤ C * 16 ^ C * (X + 2) ^ C :=
            (hx1.trans (Nat.le_mul_of_pos_left _ hC1)).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hX1))
          have hrest : towerRatNF.size + 2 ≤ C * 16 ^ C * (X + 2) ^ C := by omega
          calc towerRatNF.size + K_base.size + listSize primOut.2.1 + listSize primOut.2.2 + 2
              = (towerRatNF.size + 2) + (primOut.1.size + listSize primOut.2.1 + listSize primOut.2.2) := by ring
            _ ≤ C * 16 ^ C * (X + 2) ^ C + C * 16 ^ C * (X + 2) ^ C := Nat.add_le_add hrest hprim_sz
            _ = 2 * C * 16 ^ C * (X + 2) ^ C := by ring
        have hmp_pow : (towerRatNF.size + K_base.size + listSize primOut.2.1 +
              listSize primOut.2.2 + 2) ^ C ≤
            (2 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2) := by
          have hp := Nat.pow_le_pow_left hmp_arg C
          rw [mul_pow, ← pow_mul, ← sq C] at hp
          simpa [mul_assoc] using hp
        have hpos_mp : 1 ≤ towerRatNF.size + K_base.size + listSize primOut.2.1 + listSize primOut.2.2 + 2 :=
          le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
        have hc_mp : (nf.minPoly towerRatNF K_base primOut.2.1 primOut.2.2).cost O ≤
            C * (2 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2) := by
          calc (nf.minPoly towerRatNF K_base primOut.2.1 primOut.2.2).cost O
              ≤ Cnf * _ ^ Cnf := hmp.1
            _ ≤ C * ((2 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2)) :=
                Nat.mul_le_mul hC_Cnf ((Nat.pow_le_pow_right hpos_mp hC_Cnf).trans hmp_pow)
            _ = _ := by ring
        have hfib_sz : h_fiber.size ≤ C * (2 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2) := by
          calc h_fiber.size
              ≤ Cnf * _ ^ Cnf := hmp.2
            _ ≤ C * ((2 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2)) :=
                Nat.mul_le_mul hC_Cnf ((Nat.pow_le_pow_right hpos_mp hC_Cnf).trans hmp_pow)
            _ = _ := by ring
        set aSub := a.take r
        have haSub_sz : approxListSize aSub ≤ X := (approxListSize_take_le a r).trans haX
        have h4r : 4 ^ r ≤ 2 ^ (2 * rBound) := by
          calc 4 ^ r ≤ 4 ^ rBound := Nat.pow_le_pow_right (by decide) hr_bnd
            _ = (2 ^ 2) ^ rBound := by norm_num
            _ = 2 ^ (2 * rBound) := by rw [← pow_mul]
        have h4mr : 4 ^ min m rBound ≤ 2 ^ (2 * rBound) := by
          calc 4 ^ min m rBound ≤ 4 ^ rBound := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
            _ = (2 ^ 2) ^ rBound := by norm_num
            _ = 2 ^ (2 * rBound) := by rw [← pow_mul]
        have h2r_1 : 1 ≤ 2 ^ (2 * rBound) := Nat.one_le_pow _ 2 (by decide)
        have hc_base : (landauLabRelP towerRatNF (intPolyToNF f) aSub (4 ^ r)).cost O ≤
            C * 16 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C := by
          refine (hKrel towerRatNF (intPolyToNF f) aSub (4 ^ r)).trans ?_
          have harg : 4 ^ r + towerRatNF.size + (intPolyToNF f).size + approxListSize aSub + 2 ≤
              16 * 2 ^ (2 * rBound) * (X + 2) := by
            have h1 : 4 ^ r ≤ 2 ^ (2 * rBound) * (X + 2) := h4r.trans (Nat.le_mul_of_pos_right _ hX1)
            have h2 : towerRatNF.size + (intPolyToNF f).size + approxListSize aSub + 2 ≤ 15 * (X + 2) := by omega
            have h3 : 15 * (X + 2) ≤ 15 * (2 ^ (2 * rBound) * (X + 2)) :=
              Nat.mul_le_mul_left 15 (Nat.le_mul_of_pos_left _ h2r_1)
            calc 4 ^ r + towerRatNF.size + (intPolyToNF f).size + approxListSize aSub + 2
                = 4 ^ r + (towerRatNF.size + (intPolyToNF f).size + approxListSize aSub + 2) := by ring
              _ ≤ 2 ^ (2 * rBound) * (X + 2) + 15 * (2 ^ (2 * rBound) * (X + 2)) := Nat.add_le_add h1 (h2.trans h3)
              _ = 16 * 2 ^ (2 * rBound) * (X + 2) := by ring
          have hpos_b : 1 ≤ 4 ^ r + towerRatNF.size + (intPolyToNF f).size + approxListSize aSub + 2 :=
            le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
          have hp := (Nat.pow_le_pow_right hpos_b hC_Krel).trans (Nat.pow_le_pow_left harg C)
          rw [mul_pow, mul_pow, ← pow_mul] at hp
          calc Krel * _ ^ Krel ≤ C * (16 ^ C * 2 ^ (2 * rBound * C) * (X + 2) ^ C) := Nat.mul_le_mul hC_Krel hp
            _ = C * 16 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C := by
                rw [show 2 * rBound * C = 2 * C * rBound by ring]; ring
        have h2rc_1 : 1 ≤ 2 ^ (2 * C * rBound) := Nat.one_le_pow _ 2 (by decide)
        set base? := (landauLabRelP towerRatNF (intPolyToNF f) aSub (4 ^ r)).run O
        have hc_Pgens : (match base? with
            | some els => simsReduceP (els.map (Equiv.permCongr (finCongr (by simp [aSub, List.length_take, hmr.2] : aSub.length = r))))
            | none => simsReduceP (giantGens r true)).cost O ≤
            C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ (2 * C) := by
          cases hbr : base? with
          | none =>
            refine (hKr r (giantGens r true)).trans ?_
            have hglen : (giantGens r true).length ≤ r * r := by
              simpa [giantGens] using length_swapGens_le r
            have harg : r + (giantGens r true).length + 2 ≤ (X + 2) ^ 2 := by
              have hr2 : r + 1 ≤ X + 2 := by omega
              have hr2' : r + 2 ≤ X + 2 := by omega
              have hrr : r * r + r + 2 ≤ (r + 1) * (r + 2) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
              have hmul : (r + 1) * (r + 2) ≤ (X + 2) * (X + 2) := Nat.mul_le_mul hr2 hr2'
              exact (by omega : r + (giantGens r true).length + 2 ≤ r * r + r + 2).trans
                ((hrr.trans hmul).trans_eq (sq (X + 2)).symm)
            have h2xp : (r + (giantGens r true).length + 2) ^ Kr ≤ (X + 2) ^ (2 * C) := by
              have h1 := (Nat.pow_le_pow_left harg Kr).trans
                (Nat.pow_le_pow_right (Nat.one_le_pow 2 (X + 2) hX1) hC_Kr)
              rw [← pow_mul] at h1
              exact h1
            have h2Cpos : 1 ≤ 2 ^ C * 2 ^ (2 * C * rBound) := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) h2rc_1
            have h1 := Nat.mul_le_mul hC_Kr h2xp
            have h2 := Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left ((X + 2) ^ (2 * C)) h2Cpos)
            exact (h1.trans h2).trans_eq (by rw [Nat.mul_assoc C, Nat.mul_assoc C])
          | some els =>
            have hels_len : els.length ≤ 4 ^ r := se_landauLabRelP_length_le O _ _ _ _ hbr
            refine (hKr r _).trans ?_
            rw [List.length_map]
            have harg : r + els.length + 2 ≤ 2 * 2 ^ (2 * rBound) * (X + 2) ^ 2 := by
              have h1 : els.length ≤ 2 ^ (2 * rBound) * (X + 2) ^ 2 :=
                (hels_len.trans h4r).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 (X + 2) hX1))
              have h2 : r + 2 ≤ (X + 2) ^ 2 :=
                (by omega : r + 2 ≤ X + 2).trans (Nat.le_self_pow (by decide) (X + 2))
              have h3 : r + 2 ≤ 2 ^ (2 * rBound) * (X + 2) ^ 2 := h2.trans (Nat.le_mul_of_pos_left _ h2r_1)
              calc r + els.length + 2 = (r + 2) + els.length := Nat.add_right_comm _ _ _
                _ ≤ 2 ^ (2 * rBound) * (X + 2) ^ 2 + 2 ^ (2 * rBound) * (X + 2) ^ 2 := Nat.add_le_add h3 h1
                _ = 2 * 2 ^ (2 * rBound) * (X + 2) ^ 2 := by ring
            have hp := (Nat.pow_le_pow_left harg C).trans (exp_poly_pow_le (A := 2) (B := 2) le_rfl (by decide) hX1)
            have hpos_r : 1 ≤ r + els.length + 2 := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
            have hp1 := (Nat.pow_le_pow_right hpos_r hC_Kr).trans hp
            exact (Nat.mul_le_mul hC_Kr hp1).trans_eq (by rw [Nat.mul_assoc C, Nat.mul_assoc C])
        set Pgens : List (Perm (Fin r)) := (match base? with
          | some els => simsReduceP (els.map (Equiv.permCongr (finCongr (by simp [aSub, List.length_take, hmr.2] : aSub.length = r))))
          | none => simsReduceP (giantGens r true)).run O
        have hPgens_len : Pgens.length ≤ r * r := by
          cases hbr : base? <;> simp only [Pgens, hbr] <;> exact (simsReduceP_spec O _).2
        have hc_rel : (landauLabRelP K_base h_fiber a (4 ^ min m rBound)).cost O ≤
            C * (4 * C * (2 * C * 16 ^ C) ^ C) ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ (C ^ 3) := by
          refine (hKrel K_base h_fiber a (4 ^ min m rBound)).trans ?_
          have h1xc2 : 1 ≤ (X + 2) ^ (C ^ 2) := Nat.one_le_pow _ (X + 2) hX1
          have h2c16_pos : 1 ≤ 2 * C * 16 ^ C := Nat.mul_pos (by omega) h16p
          have hc8pos : 1 ≤ C * (2 * C * 16 ^ C) ^ C := Nat.mul_pos hC1 (Nat.one_le_pow C _ h2c16_pos)
          have hKb_le : K_base.size ≤ C * (2 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2) := by
            have h1 : 16 ^ C ≤ (2 * C * 16 ^ C) ^ C := by
              calc 16 ^ C = 1 * 16 ^ C := (Nat.one_mul _).symm
                _ ≤ (2 * C) * 16 ^ C := Nat.mul_le_mul_right _ (by omega)
                _ = (2 * C * 16 ^ C) ^ 1 := by ring
                _ ≤ (2 * C * 16 ^ C) ^ C := Nat.pow_le_pow_right h2c16_pos hC1
            have h2 : (X + 2) ^ C ≤ (X + 2) ^ (C ^ 2) := Nat.pow_le_pow_right hX1 (Nat.le_self_pow (by decide) C)
            have hKb0 : K_base.size ≤ C * 16 ^ C * (X + 2) ^ C := by omega
            exact hKb0.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C h1) h2)
          have h4_le : 4 ^ min m rBound ≤ C * (2 * C * 16 ^ C) ^ C * 2 ^ (2 * rBound) * (X + 2) ^ (C ^ 2) :=
            h4mr.trans ((Nat.le_mul_of_pos_left _ hc8pos).trans (Nat.le_mul_of_pos_right _ h1xc2))
          have hX_le : X + 2 ≤ C * (2 * C * 16 ^ C) ^ C * 2 ^ (2 * rBound) * (X + 2) ^ (C ^ 2) :=
            (Nat.le_self_pow (Nat.ne_of_gt hC2p) (X + 2)).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hc8pos h2r_1))
          have harg : 4 ^ min m rBound + K_base.size + h_fiber.size + approxListSize a + 2 ≤
              (4 * C * (2 * C * 16 ^ C) ^ C) * 2 ^ (2 * rBound) * (X + 2) ^ (C ^ 2) := by
            have hk1 := hKb_le.trans (Nat.mul_le_mul_right ((X + 2) ^ (C ^ 2)) (Nat.le_mul_of_pos_right _ h2r_1))
            have hk2 := hfib_sz.trans (Nat.mul_le_mul_right ((X + 2) ^ (C ^ 2)) (Nat.le_mul_of_pos_right _ h2r_1))
            let T := C * (2 * C * 16 ^ C) ^ C * 2 ^ (2 * rBound) * (X + 2) ^ (C ^ 2)
            have hsum4 : 4 ^ min m rBound + K_base.size + h_fiber.size + X + 2 ≤ 4 * T := by
              have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h4_le hk1) hk2) hX_le
              omega
            have hT4 : 4 * T = (4 * C * (2 * C * 16 ^ C) ^ C) * 2 ^ (2 * rBound) * (X + 2) ^ (C ^ 2) := by
              dsimp [T]; rw [← Nat.mul_assoc 4, ← Nat.mul_assoc 4, ← Nat.mul_assoc 4]
            omega
          have hpos_rel : 1 ≤ 4 ^ min m rBound + K_base.size + h_fiber.size + approxListSize a + 2 :=
            le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
          have hp := (Nat.pow_le_pow_right hpos_rel hC_Krel).trans (Nat.pow_le_pow_left harg C)
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp
          have hpow3 : (X + 2) ^ (C ^ 2 * C) = (X + 2) ^ (C ^ 3) := congrArg ((X + 2) ^ ·) (by ring)
          rw [hpow3] at hp
          have h1 := Nat.mul_le_mul hC_Krel hp
          rw [show 2 * rBound * C = 2 * C * rBound by ring] at h1
          exact h1.trans_eq (by rw [Nat.mul_assoc C, Nat.mul_assoc C])
        set rel? := (landauLabRelP K_base h_fiber a (4 ^ min m rBound)).run O
        have hc_branch := singleExp_rel_branch_cost O Kr Kc2 Kcase2 C hKr hKcase2 hKc2
          hC_Kr hC_Kcase2 hC_Kc2 hC_step hC2 f a K_base hmr_eq hm_deg hr_deg hr_bnd
          Pgens hPgens_len (by dsimp only [K_base, X] at hprim_sz ⊢; omega) rel?
          (fun els hels => se_landauLabRelP_length_le O _ _ _ _ hels)
        let K := (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2)
        let R := 2 ^ ((4 * C ^ 2 + 4 * C) * rBound)
        let Xp := (X + 2) ^ (16 * C ^ 3 + 6 * C ^ 2 + 6 * C)
        have hC_sq : C ≤ C ^ 2 := Nat.le_self_pow (by decide) C
        have hC2_C3 : C ^ 2 ≤ C ^ 3 := Nat.pow_le_pow_right hC1 (by decide)
        have h6C2_ne : 6 * C ^ 2 ≠ 0 := by omega
        have h16_K : 16 ^ C ≤ K := by
          have h1 : 16 ^ C ≤ 24 * C ^ 2 * 16 ^ C := by
            simpa [Nat.one_mul] using Nat.mul_le_mul_right (16 ^ C) (by omega : 1 ≤ 24 * C ^ 2)
          exact h1.trans (Nat.le_self_pow h6C2_ne _)
        have hR1 : 1 ≤ R := Nat.one_le_pow _ 2 (by decide)
        have h2r_R : 2 ^ (2 * C * rBound) ≤ R :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right rBound (by omega))
        have hC_6C2 : C ≤ 6 * C ^ 2 := by omega
        have h2C16 : 2 * C * 16 ^ C ≤ 24 * C ^ 2 * 16 ^ C := by
          have h2_24 : 2 * C ≤ 24 * C ^ 2 :=
            (Nat.mul_le_mul_right C (by decide : 2 ≤ 24)).trans (Nat.mul_le_mul_left 24 hC_sq)
          exact Nat.mul_le_mul_right (16 ^ C) h2_24
        have hb1 : C * 16 ^ C * (X + 2) ^ C ≤ C * K * R * Xp :=
          Nat.mul_le_mul ((Nat.mul_le_mul_left C h16_K).trans (Nat.le_mul_of_pos_right _ hR1))
            (Nat.pow_le_pow_right hX1 (by omega))
        have hb2 : C * (2 * C * 16 ^ C) ^ C * (X + 2) ^ (C ^ 2) ≤ C * K * R * Xp := by
          have h1 : (2 * C * 16 ^ C) ^ C ≤ K :=
            (Nat.pow_le_pow_left h2C16 C).trans (Nat.pow_le_pow_right h24_pos hC_6C2)
          exact Nat.mul_le_mul ((Nat.mul_le_mul_left C h1).trans (Nat.le_mul_of_pos_right _ hR1))
            (Nat.pow_le_pow_right hX1 (by omega))
        have hb3 : C * 16 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C ≤ C * K * R * Xp :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C h16_K) h2r_R)
            (Nat.pow_le_pow_right hX1 (by omega))
        have hb4 : C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ (2 * C) ≤ C * K * R * Xp := by
          have h2_K : 2 ^ C ≤ K := (Nat.pow_le_pow_left (by decide : 2 ≤ 16) C).trans h16_K
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C h2_K) h2r_R)
            (Nat.pow_le_pow_right hX1 (by omega))
        have hb5 : C * (4 * C * (2 * C * 16 ^ C) ^ C) ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ (C ^ 3) ≤
            C * K * R * Xp := by
          have hsub : 4 * C * (2 * C * 16 ^ C) ^ C ≤ (24 * C ^ 2 * 16 ^ C) ^ (2 * C) := by
            have h4c : 4 * C ≤ 24 * C ^ 2 * 16 ^ C := by
              have h4_24 : 4 * C ≤ 24 * C ^ 2 :=
                (Nat.mul_le_mul_right C (by decide : 4 ≤ 24)).trans (Nat.mul_le_mul_left 24 hC_sq)
              exact h4_24.trans (Nat.le_mul_of_pos_right _ h16p)
            calc 4 * C * (2 * C * 16 ^ C) ^ C
                ≤ (24 * C ^ 2 * 16 ^ C) ^ 1 * (24 * C ^ 2 * 16 ^ C) ^ C := by
                  simp only [pow_one]; exact Nat.mul_le_mul h4c (Nat.pow_le_pow_left h2C16 C)
              _ = (24 * C ^ 2 * 16 ^ C) ^ (1 + C) := (pow_add _ 1 C).symm
              _ ≤ (24 * C ^ 2 * 16 ^ C) ^ (2 * C) := Nat.pow_le_pow_right h24_pos (by omega)
          have h1 : (4 * C * (2 * C * 16 ^ C) ^ C) ^ C ≤ K := by
            have h2CC : 2 * C * C ≤ 6 * C ^ 2 := by rw [Nat.mul_assoc, ← Nat.pow_two]; omega
            calc _ ≤ ((24 * C ^ 2 * 16 ^ C) ^ (2 * C)) ^ C := Nat.pow_le_pow_left hsub C
              _ = (24 * C ^ 2 * 16 ^ C) ^ (2 * C * C) := (pow_mul _ _ _).symm
              _ ≤ K := Nat.pow_le_pow_right h24_pos h2CC
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C h1) h2r_R)
            (Nat.pow_le_pow_right hX1 (by omega))
        let M := C * K * R * Xp
        have h4M : 4 * C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2) * 2 ^ ((4 * C ^ 2 + 4 * C) * rBound) *
            (X + 2) ^ (16 * C ^ 3 + 6 * C ^ 2 + 6 * C) = 4 * M := by
          dsimp [M, K, R, Xp]; rw [Nat.mul_assoc 4 C, Nat.mul_assoc 4, Nat.mul_assoc 4]
        have hdo_eq : (do
            let primOut ← nf.primElt towerRatNF (intPolyToNF f) (a.headD (0, 0))
            let K_base := primOut.1
            let h_fiber ← nf.minPoly towerRatNF K_base primOut.2.1 primOut.2.2
            let aSub := a.take r
            have haSub : aSub.length = r := by simp [aSub, List.length_take, hmr.2]
            let base? ← landauLabRelP towerRatNF (intPolyToNF f) aSub (4 ^ r)
            let Pgens : List (Perm (Fin r)) ← match base? with
              | some els => simsReduceP (els.map (Equiv.permCongr (finCongr haSub)))
              | none => simsReduceP (giantGens r true)
            let rel? ← landauLabRelP K_base h_fiber a (4 ^ min m rBound)
            match rel? with
            | some els =>
              let _relReds ← simsReduceP els
              let lifted ← case2LiftP f a K_base r Pgens [] [Pgens]
              match lifted.head? with
              | none => pure none
              | some Q =>
                let emb ← wreathBaseEmbedP m r Q
                let reds ← simsReduceP (emb.map (Equiv.permCongr (finCongr hmr_eq)))
                pure (some reds)
            | none =>
              let cands ← c2WreathExtractP f a K_base m r Pgens []
              match cands.head? with
              | none => pure none
              | some cand =>
                let reds ← simsReduceP (cand.gens.map (Equiv.permCongr (finCongr hmr_eq)))
                pure (some reds)).cost O =
            (nf.primElt towerRatNF (intPolyToNF f) (a.headD (0, 0))).cost O +
              ((nf.minPoly towerRatNF K_base primOut.2.1 primOut.2.2).cost O +
                ((landauLabRelP towerRatNF (intPolyToNF f) aSub (4 ^ r)).cost O +
                  ((match base? with
                    | some els => simsReduceP (els.map (Equiv.permCongr (finCongr (by simp [aSub, List.length_take, hmr.2] : aSub.length = r))))
                    | none => simsReduceP (giantGens r true)).cost O +
                    ((landauLabRelP K_base h_fiber a (4 ^ min m rBound)).cost O +
                      (match rel? with
                      | some els =>
                        do
                          let _relReds ← simsReduceP els
                          let lifted ← case2LiftP f a K_base r Pgens [] [Pgens]
                          match lifted.head? with
                          | none => pure none
                          | some Q =>
                            let emb ← wreathBaseEmbedP m r Q
                            let reds ← simsReduceP (emb.map (Equiv.permCongr (finCongr hmr_eq)))
                            pure (some reds)
                      | none =>
                        do
                          let cands ← c2WreathExtractP f a K_base m r Pgens []
                          match cands.head? with
                          | none => pure none
                          | some cand =>
                            let reds ← simsReduceP (cand.gens.map (Equiv.permCongr (finCongr hmr_eq)))
                            pure (some reds)).cost O)))) := by
          simp only [Prog.cost_bind]
          apply congrArg (Nat.add _)
          apply congrArg (Nat.add _)
          apply congrArg (Nat.add _)
          cases hbr : base? with
          | none =>
            have hbr' : (landauLabRelP towerRatNF (intPolyToNF f) (List.take r a) (4 ^ r)).run O = none := hbr
            rw [hbr']
            dsimp only
            simp only [Prog.cost_bind, Pgens, hbr]
            rfl
          | some els =>
            have hbr' : (landauLabRelP towerRatNF (intPolyToNF f) (List.take r a) (4 ^ r)).run O = some els := hbr
            rw [hbr']
            dsimp only
            simp only [Prog.cost_bind, Pgens, hbr]
            rfl
        have hsum9_0 := Nat.add_le_add (hc_prim.trans hb1)
          (Nat.add_le_add (hc_mp.trans hb2)
            (Nat.add_le_add (hc_base.trans hb3)
              (Nat.add_le_add (hc_Pgens.trans hb4)
                (Nat.add_le_add (hc_rel.trans hb5) (hc_branch.trans_eq h4M)))))
        have hsum11 : _ ≤ 11 * M :=
          (hsum9_0.trans_eq (show M + (M + (M + (M + (M + 4 * M)))) = 9 * M by omega)).trans
            (Nat.mul_le_mul_right M (by decide))
        have h11M : 11 * M = 11 * C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2) *
            2 ^ ((4 * C ^ 2 + 4 * C) * rBound) * (X + 2) ^ (16 * C ^ 3 + 6 * C ^ 2 + 6 * C) := by
          dsimp [M, K, R, Xp]; rw [← Nat.mul_assoc 11, ← Nat.mul_assoc 11, ← Nat.mul_assoc 11]
        rw [hdo_eq]
        convert hsum11.trans_eq h11M
        first | rfl | (rename_i lst; cases lst.head? <;> rfl)
      · rw [dite_eq_right hmr]; simp only [Prog.cost_pure', Nat.zero_le]
    · rw [dite_eq_right hr]; simp only [Prog.cost_pure', Nat.zero_le]
  have hch : C * (X + 2) ^ C ≤ C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2) *
      2 ^ ((4 * C ^ 2 + 4 * C) * rBound) * (X + 2) ^ (16 * C ^ 3 + 6 * C ^ 2 + 6 * C) := by
    have h1a : 1 ≤ (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2) := Nat.one_le_pow _ _ h24_pos
    have h1b : 1 ≤ 2 ^ ((4 * C ^ 2 + 4 * C) * rBound) := Nat.one_le_pow _ _ (by decide)
    have hC_exp : C ≤ 16 * C ^ 3 + 6 * C ^ 2 + 6 * C :=
      (Nat.le_mul_of_pos_left C (by decide : 1 ≤ 6)).trans (Nat.le_add_left _ _)
    exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right C h1a).trans (Nat.le_mul_of_pos_right _ h1b))
      (Nat.pow_le_pow_right hX1 hC_exp)
  let Mtop := C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2) * 2 ^ ((4 * C ^ 2 + 4 * C) * rBound) *
    (X + 2) ^ (16 * C ^ 3 + 6 * C ^ 2 + 6 * C)
  have h11M : 11 * C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2) * 2 ^ ((4 * C ^ 2 + 4 * C) * rBound) *
      (X + 2) ^ (16 * C ^ 3 + 6 * C ^ 2 + 6 * C) = 11 * Mtop := by
    dsimp [Mtop]; rw [Nat.mul_assoc 11 C, Nat.mul_assoc 11, Nat.mul_assoc 11]
  have hsum12 : (askSubfieldChainP f).cost O + _ ≤ 12 * Mtop :=
    (Nat.add_le_add (hchain_cost.trans hch) (htail.trans_eq h11M)).trans_eq (by omega)
  have h12M : 12 * Mtop = 12 * C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2) *
      2 ^ ((4 * C ^ 2 + 4 * C) * rBound) * (X + 2) ^ (16 * C ^ 3 + 6 * C ^ 2 + 6 * C) := by
    dsimp [Mtop]; rw [← Nat.mul_assoc 12, ← Nat.mul_assoc 12, ← Nat.mul_assoc 12]
  refine (hsum12.trans_eq h12M).trans ?_
  have h1 : 12 * C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2) ≤
      max (12 * C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2)) (4 * C ^ 2 + 4 * C) := le_max_left _ _
  have h2 : 4 * C ^ 2 + 4 * C ≤
      max (12 * C * (24 * C ^ 2 * 16 ^ C) ^ (6 * C ^ 2)) (4 * C ^ 2 + 4 * C) := le_max_right _ _
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right rBound h2)))

/-- **Theorem 0.1 (`singleExpGalP` runtime bound)**: for all inputs `(f, a, rBound)`,
the oracle cost of `singleExpGalP` is at most `C * 2 ^ (C * rBound) * (inSize f a + 2) ^ K`,
bounded solely in terms of `rBound` and `inSize f a`. -/
theorem singleExpGalP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (stage : RootStageProg) {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ C K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (rBound : ℕ),
      (singleExpGalP stage nf f a rBound).cost O ≤
        C * 2 ^ (C * rBound) * (inSize f a + 2) ^ K := by
  obtain ⟨Kp, hKp⟩ := (Core.primTest_isPrimitivityTestAlg O hO).2 hA
  obtain ⟨Kl, hKl⟩ := Core.landauLab_cost hO hA
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Kpar, hKpar⟩ := Core.parity_cost hO hA
  obtain ⟨Cimp, Kimp, himp⟩ := singleExpImpBodyP_cost hO hA hnf
  let C := max (max Kp Kl) (max Kr (max Kpar Cimp)) + 2
  have hC_Kp : Kp ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
  have hC_Kl : Kl ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
  have hC_Kr : Kr ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
  have hC_Kpar : Kpar ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _)))
  have hC_Cimp : Cimp ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _)))
  have hC2 : 2 ≤ C := Nat.le_add_left 2 _
  let Ctop := 4 * C * (2 * C * 2 ^ C) ^ C + 2 * C ^ 2 + 1
  let Ktop := max (2 * C ^ 2) Kimp
  refine ⟨Ctop, Ktop, fun f a rBound => ?_⟩
  set X := inSize f a
  have hX1 : 1 ≤ X + 2 := by omega
  have hpsX : polySize f ≤ X := by simp [X, inSize]
  have hprim_cost : (Core.primTest f).cost O ≤ C * (X + 2) ^ C := by
    refine (hKp f).trans ?_
    exact Nat.mul_le_mul hC_Kp ((Nat.pow_le_pow_left (Nat.add_le_add_right hpsX 2) Kp).trans
      (Nat.pow_le_pow_right hX1 hC_Kp))
  simp only [singleExpGalP, Prog.cost_bind]
  have h1_2C2C : 1 ≤ (2 * C * 2 ^ C) ^ C :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide)))
  have hC_Ctop : C ≤ Ctop := by dsimp only [Ctop]; nlinarith
  have h2C2_Ctop : 2 * C ^ 2 ≤ Ctop := by dsimp only [Ctop]; omega
  have h2C2_Ktop : 2 * C ^ 2 ≤ Ktop := le_max_left _ _
  have hKimp_Ktop : Kimp ≤ Ktop := le_max_right _ _
  have hC_Ktop : C ≤ Ktop := (by nlinarith : C ≤ 2 * C ^ 2).trans h2C2_Ktop
  have hp_prim : (Core.primTest f).cost O ≤
      C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2) := by
    calc (Core.primTest f).cost O ≤ C * (X + 2) ^ C := hprim_cost
      _ ≤ C * (X + 2) ^ (2 * C ^ 2) := Nat.mul_le_mul_left C (Nat.pow_le_pow_right hX1 (by nlinarith))
      _ ≤ C * (((2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound)) * (X + 2) ^ (2 * C ^ 2)) :=
          Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.mul_pos h1_2C2C (Nat.one_le_pow _ _ (by decide))))
      _ = _ := by ring
  have himp_b' : (singleExpImpBodyP nf f a rBound).cost O ≤ Cimp * 2 ^ (Cimp * rBound) * (X + 2) ^ Ktop :=
    (himp f a rBound).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKimp_Ktop))
  have himp_big : (singleExpImpBodyP nf f a rBound).cost O ≤
      C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ Ktop := by
    have h1_c : Cimp ≤ C * (2 * C * 2 ^ C) ^ C :=
      hC_Cimp.trans (Nat.le_mul_of_pos_right C h1_2C2C)
    have h2_r : 2 ^ (Cimp * rBound) ≤ 2 ^ (2 * C ^ 2 * rBound) := by
      have : Cimp ≤ 2 * C ^ 2 := hC_Cimp.trans (by nlinarith)
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right rBound this)
    exact himp_b'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1_c h2_r))
  have hp_big : (Core.primTest f).cost O ≤
      C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ Ktop :=
    hp_prim.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 h2C2_Ktop))
  split_ifs with hnr hdeg
  · have hlan := singleExpLandauP_cost O Kl Kr Kpar C hKl hKr hKpar hC_Kl hC_Kr hC_Kpar hC2 f a rBound hnr.2
    have hsum : (Core.primTest f).cost O + (singleExpLandauP f a).cost O ≤
        4 * C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2) := by
      have h1 := Nat.add_le_add hp_prim (by simpa only [show inSize f a = X from rfl] using hlan)
      exact h1.trans_eq (by ring)
    refine hsum.trans ?_
    have hk1 : 4 * C * (2 * C * 2 ^ C) ^ C ≤ Ctop := by dsimp only [Ctop]; omega
    have hk2 : 2 ^ (2 * C ^ 2 * rBound) ≤ 2 ^ (Ctop * rBound) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right rBound h2C2_Ctop)
    have hk3 : (X + 2) ^ (2 * C ^ 2) ≤ (X + 2) ^ Ktop := Nat.pow_le_pow_right hX1 h2C2_Ktop
    gcongr
  · have hsome := singleExpLandauSome_cost O Kl Kr C hKl hKr hC_Kl hC_Kr hC2 f a rBound hdeg
    have hsome_big : (Core.landauLabP f a (4 ^ f.natDegree)).cost O +
          (match (Core.landauLabP f a (4 ^ f.natDegree)).run O with
            | some els => (simsReduceP els).cost O | none => 0) ≤
        2 * C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ Ktop :=
      hsome.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 h2C2_Ktop))
    have hbranch : (do
        let lan? ← Core.landauLabP f a (4 ^ f.natDegree)
        match lan? with
        | some els => do let reds ← simsReduceP els; pure (some reds)
        | none => singleExpImpBodyP nf f a rBound).cost O ≤
        (Core.landauLabP f a (4 ^ f.natDegree)).cost O +
          (match (Core.landauLabP f a (4 ^ f.natDegree)).run O with
            | some els => (simsReduceP els).cost O | none => 0) +
          (singleExpImpBodyP nf f a rBound).cost O := by
      simp only [Prog.cost_bind]
      cases (Core.landauLabP f a (4 ^ f.natDegree)).run O with
      | some els => simp only [Prog.cost_bind, Prog.cost_pure', add_zero]; omega
      | none => dsimp only; omega
    have hsum : (Core.primTest f).cost O + (do
          let lan? ← Core.landauLabP f a (4 ^ f.natDegree)
          match lan? with
          | some els => do let reds ← simsReduceP els; pure (some reds)
          | none => singleExpImpBodyP nf f a rBound).cost O ≤
        4 * C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ Ktop := by
      have h1 := Nat.add_le_add hp_big (hbranch.trans (Nat.add_le_add hsome_big himp_big))
      exact h1.trans_eq (by ring)
    refine hsum.trans ?_
    have hk1 : 4 * C * (2 * C * 2 ^ C) ^ C ≤ Ctop := by dsimp only [Ctop]; omega
    have hk2 : 2 ^ (2 * C ^ 2 * rBound) ≤ 2 ^ (Ctop * rBound) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right rBound h2C2_Ctop)
    gcongr
  · have hsum : (Core.primTest f).cost O + (singleExpImpBodyP nf f a rBound).cost O ≤
        2 * C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ Ktop :=
      (Nat.add_le_add hp_big himp_big).trans_eq (by ring)
    refine hsum.trans ?_
    have hk1 : 2 * C * (2 * C * 2 ^ C) ^ C ≤ Ctop := by
      have h24 : 2 * C ≤ 4 * C := by omega
      calc 2 * C * (2 * C * 2 ^ C) ^ C
          ≤ 4 * C * (2 * C * 2 ^ C) ^ C := Nat.mul_le_mul_right _ h24
        _ ≤ Ctop := by dsimp only [Ctop]; omega
    have hk2 : 2 ^ (2 * C ^ 2 * rBound) ≤ 2 ^ (Ctop * rBound) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right rBound h2C2_Ctop)
    gcongr

/-- PA-interface form of `singleExpGalP_cost`: `K * (2 ^ r + inSize g a + 2) ^ K`. -/
theorem singleExpGalP_cost_pa {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (stage : RootStageProg) {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ (g : ℤ[X]) (a_g : List (ℚ × ℚ)) (r : ℕ), r ≤ g.natDegree →
      (singleExpGalP stage nf g a_g r).cost O ≤ K * (2 ^ r + inSize g a_g + 2) ^ K := by
  obtain ⟨C, K, hcost⟩ := singleExpGalP_cost hO hA stage hnf
  refine ⟨C + K, fun g a_g r _ => ?_⟩
  let B := 2 ^ r + inSize g a_g + 2
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ 2 (by decide)
  have h2r : 2 ^ r ≤ B := by dsimp only [B]; omega
  have hX : inSize g a_g + 2 ≤ B := by dsimp only [B]; omega
  calc (singleExpGalP stage nf g a_g r).cost O
      ≤ C * 2 ^ (C * r) * (inSize g a_g + 2) ^ K := hcost g a_g r
    _ = C * (2 ^ r) ^ C * (inSize g a_g + 2) ^ K := by rw [Nat.mul_comm C r, pow_mul]
    _ ≤ (C + K) * B ^ C * B ^ K :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right C K) (Nat.pow_le_pow_left h2r C))
          (Nat.pow_le_pow_left hX K)
    _ = (C + K) * (B ^ C * B ^ K) := Nat.mul_assoc _ _ _
    _ = (C + K) * B ^ (C + K) := by rw [pow_add]

/-- PA-interface runtime bound for `c2TopGalP`. -/
theorem c2TopGalP_cost_pa {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (stage : RootStageProg) {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ (U : ℤ[X]) (a_U : List (ℚ × ℚ)) (r : ℕ), r ≤ U.natDegree →
      (c2TopGalP stage nf U a_U r).cost O ≤ K * (2 ^ r + inSize U a_U + 2) ^ K :=
  singleExpGalP_cost_pa hO hA stage hnf

/-- Unconditional polynomial-in-`2^l` oracle cost bound for `case2WreathLiftP` matching
`PAWreathLiftSpec.case2_cost`. -/
theorem case2WreathLiftP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (stage : RootStageProg) (nf : NFSubProg) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (l m : ℕ)
      (topSLP : Fin l → SLP f.natDegree) (coordSLP : Fin l → Fin m → SLP f.natDegree)
      (baseNF : Fin l → NFData) (topGens : List (Perm (Fin l)))
      (baseGens : List (Perm (Fin m))) (baseCap : ℕ),
      (case2WreathLiftP stage nf f a topSLP coordSLP baseNF topGens baseGens baseCap).cost O ≤
        K * (2 ^ l + baseCap + topGens.length + baseGens.length +
          (∑ c, (topSLP c).size) + (∑ c, ∑ j, (coordSLP c j).size) +
          (∑ c, (baseNF c).size) + inSize f a + 2) ^ K := by
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Kcase2, hKcase2⟩ := case2LiftP_cost_remark33 hO hA
  refine ⟨Kr + 2 * Kcase2 * 10 ^ Kcase2 + 2 * Kcase2 + 2, fun f a l m topSLP coordSLP baseNF topGens baseGens baseCap => ?_⟩
  let B := 2 ^ l + baseCap + topGens.length + baseGens.length +
    (∑ c, (topSLP c).size) + (∑ c, ∑ j, (coordSLP c j).size) +
    (∑ c, (baseNF c).size) + inSize f a + 2
  have h2l_pos : 1 ≤ 2 ^ l := Nat.one_le_pow _ 2 (by decide)
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  have hB1 : 1 ≤ B := by omega
  have h2l_B : 2 ^ l ≤ B := by dsimp only [B]; omega
  have htg_B : topGens.length ≤ B := by dsimp only [B]; omega
  have hnf_B : (∑ c, (baseNF c).size) ≤ B := by dsimp only [B]; omega
  have hin_B : inSize f a ≤ B := by dsimp only [B]; omega
  let K_base : NFData := if h0 : 0 < l then baseNF ⟨0, h0⟩ else towerRatNF
  have hK_le : K_base.size ≤ 5 * B := by
    by_cases h0 : 0 < l
    · simp only [K_base, h0, ↓reduceDIte]
      have hmem : (baseNF ⟨0, h0⟩).size ≤ ∑ c : Fin l, (baseNF c).size :=
        Finset.single_le_sum (fun (c : Fin l) _ => Nat.zero_le ((baseNF c).size))
          (Finset.mem_univ (⟨0, h0⟩ : Fin l))
      omega
    · simp only [K_base, h0, ↓reduceDIte]
      have h9 := towerRatNF_size_le_nine
      omega
  have hl_2l : l ≤ 2 ^ l := Nat.lt_two_pow_self.le
  have hlB : l ≤ B := hl_2l.trans h2l_B
  have h_sims : (simsReduceP topGens).cost O ≤ Kr * B ^ Kr := by
    refine (hKr l topGens).trans ?_
    have harg : l + topGens.length + 2 ≤ B := by dsimp only [B]; omega
    exact Nat.mul_le_mul_left Kr (Nat.pow_le_pow_left harg Kr)
  set P_red := (simsReduceP topGens).run O
  have hP_len : P_red.length ≤ l * l := (simsReduceP_spec O topGens).2
  have hP_B2 : P_red.length ≤ B ^ 2 :=
    hP_len.trans ((Nat.mul_le_mul hlB hlB).trans_eq (sq B).symm)
  have hdegB : f.natDegree ≤ B := (natDegree_le_polySize f).trans (by simp [B, inSize]; omega)
  have h_c2 : (case2LiftP f a K_base l P_red [] [P_red]).cost O ≤
      2 * Kcase2 * 10 ^ Kcase2 * B ^ (2 * Kcase2 + 2) := by
    have hbase : ∀ cand ∈ ([P_red] : List (List (Perm (Fin l)))),
        cand.length ≤ (l + 1) ^ 3 + P_red.length := by
      intro cand hcand; simp only [List.mem_singleton] at hcand; subst hcand; omega
    refine (hKcase2 f a K_base l P_red [] [P_red] hbase).trans ?_
    have h4l : 4 ^ l ≤ B ^ 2 := by
      have h4 : 4 ^ l = (2 ^ l) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h4]
      exact Nat.pow_le_pow_left h2l_B 2
    have h1 : ([P_red] : List (List (Perm (Fin l)))).length + 1 = 2 := rfl
    have hconj0 : conjMeasure ([] : List (SLP f.natDegree × List (SLP f.natDegree))) = 0 := by
      simp [conjMeasure]
    have hB_B2 : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
    have h3_B2 : 3 ≤ B ^ 2 := by nlinarith
    have harg : f.natDegree + inSize f a + K_base.size +
        conjMeasure ([] : List (SLP f.natDegree × List (SLP f.natDegree))) +
        l + P_red.length + ([P_red] : List (List (Perm (Fin l)))).length + 2 ≤ 10 * B ^ 2 := by
      rw [hconj0]
      simp only [List.length_singleton]
      omega
    have hp : (f.natDegree + inSize f a + K_base.size +
          conjMeasure ([] : List (SLP f.natDegree × List (SLP f.natDegree))) +
          l + P_red.length + ([P_red] : List (List (Perm (Fin l)))).length + 2) ^ Kcase2 ≤
        10 ^ Kcase2 * B ^ (2 * Kcase2) := by
      calc _ ≤ (10 * B ^ 2) ^ Kcase2 := Nat.pow_le_pow_left harg Kcase2
        _ = 10 ^ Kcase2 * (B ^ 2) ^ Kcase2 := by rw [mul_pow]
        _ = 10 ^ Kcase2 * B ^ (2 * Kcase2) := by rw [← pow_mul]
    rw [h1]
    calc Kcase2 * (4 ^ l * 2) * _ ^ Kcase2
        ≤ Kcase2 * (B ^ 2 * 2) * (10 ^ Kcase2 * B ^ (2 * Kcase2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left Kcase2 (Nat.mul_le_mul_right 2 h4l)) hp
      _ = 2 * Kcase2 * 10 ^ Kcase2 * (B ^ (2 * Kcase2) * B ^ 2) := by ring
      _ = 2 * Kcase2 * 10 ^ Kcase2 * B ^ (2 * Kcase2 + 2) := by rw [← pow_add]
  have htail : ((match ((case2LiftP f a K_base l P_red [] [P_red]).run O).head? with
      | none => pure none
      | some Q => pure (some (Q.map fun g => (⟨fun _ => 1, g⟩ : Wr m l)))) :
      GProg (Option (List (Wr m l)))).cost O = 0 := by
    cases ((case2LiftP f a K_base l P_red [] [P_red]).run O).head? <;> simp [Prog.cost_pure']
  simp only [case2WreathLiftP, Prog.cost_bind]
  rw [htail, add_zero]
  let Ktop := Kr + 2 * Kcase2 * 10 ^ Kcase2 + 2 * Kcase2 + 2
  have hk_exp1 : Kr ≤ Ktop := by omega
  have hk_exp2 : 2 * Kcase2 + 2 ≤ Ktop := by omega
  have hsum : (simsReduceP topGens).cost O + (case2LiftP f a K_base l P_red [] [P_red]).cost O ≤
      Kr * B ^ Ktop + 2 * Kcase2 * 10 ^ Kcase2 * B ^ Ktop :=
    Nat.add_le_add (h_sims.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 hk_exp1)))
      (h_c2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 hk_exp2)))
  calc (simsReduceP topGens).cost O + (case2LiftP f a K_base l P_red [] [P_red]).cost O
      ≤ (Kr + 2 * Kcase2 * 10 ^ Kcase2) * B ^ Ktop := hsum.trans_eq (by ring)
    _ ≤ Ktop * B ^ Ktop := Nat.mul_le_mul_right _ (by omega)

end CostProofs

end GaloisGroups.E2E.Primitive

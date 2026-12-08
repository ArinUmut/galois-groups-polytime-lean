import GaloisGroups.E2E.Primitive.WreathLift.Case2LiftBase

/-!
# Case 2 Normal-Chain Lifting Complexity (`Case2Lift`)

Proves the remaining Remark 3.3 complexity theorems (`Full_B_Algorithm.md` §3) building on
`Case2LiftBase`:

1. `cost_nonabelianPeelFactorsP`: polynomial cost of Subcase 2b normal-closure peeling;
2. `cost_simpleFactorLiftP` & `cost_liftSingleLayerP`: `O*(2^n · |cands| · poly)` single-layer cost;
3. `findMinimalNormalChainP_length_le`: polynomial normal-chain length bound `≤ 3 (n + 2)^5`;
4. `case2LiftP_cost_remark33`: full Remark 3.3 bound `K_c · 4^n · (|baseCands| + 1) · poly^K_c`
   incorporating general prime detection via `layerPrimeP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section Costs

theorem cost_nonabelianPeelFactorsP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (topGens botGens : List (Perm (Fin n))),
      (nonabelianPeelFactorsP n topGens botGens).cost O ≤
        K * (n + topGens.length + botGens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Km, hKm⟩ := cost_memGenP hO
  obtain ⟨Kn, hKn⟩ := cost_normalClosureP hO
  obtain ⟨Ke, hKe⟩ := cost_eqGenP hO
  obtain ⟨C, hKsC, hKmC, hKnC, hKeC, hstepC, hC2⟩ :
      ∃ C : ℕ, Ks ≤ C ∧ Km ≤ C ∧ Kn ≤ C ∧ Ke ≤ C ∧ O.cost (.prim .step) ≤ C ∧ 2 ≤ C := by
    refine ⟨max (max Ks Km) (max Kn (max Ke (K₀ * 3 ^ K₀))) + 2, ?_, ?_, ?_, ?_, ?_, by omega⟩
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_add_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
    · exact hstep.trans (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (Nat.le_add_right _ _)))
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = 4 * C * 3 ^ C + 4 * C + 8 := ⟨_, rfl⟩
  refine ⟨K, fun n topGens botGens => ?_⟩
  set N := n + topGens.length + botGens.length + 2
  have hN1 : 1 ≤ N := by omega
  set reds := tableGens (sims [] topGens)
  have hreds_len : reds.length ≤ n * n := by
    simpa [reds, run_simsReduceP] using (simsReduceP_spec O topGens).2
  have hn_le : n ≤ N := by omega
  have hnn_le : n * n ≤ N ^ 2 := by
    calc n * n ≤ N * N := Nat.mul_le_mul hn_le hn_le
      _ = N ^ 2 := by ring
  have h1 : (simsReduceP topGens).cost O ≤ C * N ^ C :=
    (hKs n topGens).trans (Nat.mul_le_mul hKsC
      ((Nat.pow_le_pow_left (by omega) Ks).trans (Nat.pow_le_pow_right hN1 hKsC)))
  have hprogAny : ∀ (p : List (Perm (Fin n)) → GProg Bool) (l : List (List (Perm (Fin n)))) (c : ℕ),
      (∀ x ∈ l, (p x).cost O ≤ c) → (progAnyM p l).cost O ≤ l.length * c := by
    intro p l c hc
    induction l with
    | nil => simp [progAnyM]
    | cons x l ih =>
      simp only [progAnyM, Prog.cost_bind, List.length_cons, Nat.succ_mul]
      have h1' := hc x List.mem_cons_self
      have h2' := ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
      split_ifs <;> simp <;> omega
  have hfold_gen : ∀ (l : List (Perm (Fin n))) (acc : List (List (Perm (Fin n)))),
      acc.length + l.length ≤ n * n →
      (∀ f ∈ acc, f.length ≤ n * n) →
      (l.foldlM (fun (acc : List (List (Perm (Fin n)))) g => do
        let inBot ← memGenP n botGens g
        if inBot then pure acc
        else do
          let nc ← normalClosureP n reds (botGens ++ [g])
          let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
          if seen then pure acc
          else pure (acc ++ [nc])) acc).cost O ≤
        l.length * ((3 * N ^ 2) * C * (3 * N ^ 2) ^ C) := by
    intro l
    induction l with
    | nil => intro acc _ _; simp [Prog.cost_pure']
    | cons g l ih =>
      intro acc hlen hacc
      simp only [List.length_cons] at hlen
      simp only [List.foldlM_cons, Prog.cost_bind, List.length_cons]
      rw [Nat.succ_mul]
      have hm_cost : (memGenP n botGens g).cost O ≤ C * (3 * N ^ 2) ^ C := by
        refine (hKm n botGens g).trans ?_
        have harg : n + botGens.length + 2 ≤ 3 * N ^ 2 := by
          have : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
          omega
        exact Nat.mul_le_mul hKmC
          ((Nat.pow_le_pow_left harg Km).trans (Nat.pow_le_pow_right (by omega) hKmC))
      have hnc_spec := normalClosureP_spec O n reds (botGens ++ [g])
      set nc := (normalClosureP n reds (botGens ++ [g])).run O
      have hnc_eq : (normalClosureP n reds (botGens ++ [g])).run O = nc := rfl
      have hnc_len : nc.length ≤ n * n := hnc_spec.2
      have hnc_cost : (normalClosureP n reds (botGens ++ [g])).cost O ≤ C * (3 * N ^ 2) ^ C := by
        refine (hKn n reds (botGens ++ [g])).trans ?_
        have harg : n + reds.length + (botGens ++ [g]).length + 2 ≤ 3 * N ^ 2 := by
          simp only [List.length_append, List.length_singleton]
          have : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
          omega
        exact Nat.mul_le_mul hKnC
          ((Nat.pow_le_pow_left harg Kn).trans (Nat.pow_le_pow_right (by omega) hKnC))
      have hany_cost : (progAnyM (fun prev => eqGenP n prev nc) acc).cost O ≤
          acc.length * (C * (3 * N ^ 2) ^ C) := by
        refine hprogAny _ acc _ fun prev hprev => ?_
        refine (hKe n prev nc).trans ?_
        have hp_len := hacc prev hprev
        have harg : n + prev.length + nc.length + 2 ≤ 3 * N ^ 2 := by
          have : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
          omega
        exact Nat.mul_le_mul hKeC
          ((Nat.pow_le_pow_left harg Ke).trans (Nat.pow_le_pow_right (by omega) hKeC))
      have hstep_body :
          (if (memGenP n botGens g).run O then (pure acc : GProg (List (List (Perm (Fin n)))))
           else do
             let nc ← normalClosureP n reds (botGens ++ [g])
             let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
             if seen then pure acc
             else pure (acc ++ [nc])).cost O ≤
          C * (3 * N ^ 2) ^ C + acc.length * (C * (3 * N ^ 2) ^ C) := by
        split_ifs
        · simp [Prog.cost_pure']
        · simp only [Prog.cost_bind, hnc_eq]
          have hif0 : (if (progAnyM (fun prev => eqGenP n prev nc) acc).run O
              then (pure acc : GProg (List (List (Perm (Fin n)))))
              else pure (acc ++ [nc])).cost O = 0 := by split_ifs <;> simp
          rw [hif0, add_zero]
          exact Nat.add_le_add hnc_cost hany_cost
      have hrec_fold :
          (l.foldlM (fun (acc : List (List (Perm (Fin n)))) g => do
            let inBot ← memGenP n botGens g
            if inBot then pure acc
            else do
              let nc ← normalClosureP n reds (botGens ++ [g])
              let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
              if seen then pure acc
              else pure (acc ++ [nc]))
            ((do
              let inBot ← memGenP n botGens g
              if inBot then pure acc
              else do
                let nc ← normalClosureP n reds (botGens ++ [g])
                let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
                if seen then pure acc
                else pure (acc ++ [nc])).run O)).cost O ≤
          l.length * ((3 * N ^ 2) * C * (3 * N ^ 2) ^ C) := by
        simp only [Prog.run_bind]
        split_ifs
        · simp only [Prog.run_pure']
          exact ih acc (by omega) hacc
        · simp only [Prog.run_bind]
          split_ifs
          · simp only [Prog.run_pure']
            exact ih acc (by omega) hacc
          · simp only [Prog.run_pure']
            exact ih (acc ++ [nc]) (by simp; omega) (fun f hf => by
              simp only [List.mem_append, List.mem_singleton] at hf
              rcases hf with hf | rfl
              · exact hacc f hf
              · exact hnc_len)
      have hacc_le : 2 + acc.length ≤ 3 * N ^ 2 := by
        have : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
        omega
      calc (memGenP n botGens g).cost O +
            (if (memGenP n botGens g).run O then (pure acc : GProg _)
             else do
               let nc ← normalClosureP n reds (botGens ++ [g])
               let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
               if seen then pure acc
               else pure (acc ++ [nc])).cost O +
            (l.foldlM (fun (acc : List (List (Perm (Fin n)))) g => do
              let inBot ← memGenP n botGens g
              if inBot then pure acc
              else do
                let nc ← normalClosureP n reds (botGens ++ [g])
                let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
                if seen then pure acc
                else pure (acc ++ [nc]))
              ((do
                let inBot ← memGenP n botGens g
                if inBot then pure acc
                else do
                  let nc ← normalClosureP n reds (botGens ++ [g])
                  let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
                  if seen then pure acc
                  else pure (acc ++ [nc])).run O)).cost O
          ≤ C * (3 * N ^ 2) ^ C +
              (C * (3 * N ^ 2) ^ C + acc.length * (C * (3 * N ^ 2) ^ C)) +
               l.length * ((3 * N ^ 2) * C * (3 * N ^ 2) ^ C) :=
            Nat.add_le_add (Nat.add_le_add hm_cost hstep_body) hrec_fold
        _ = (2 + acc.length) * (C * (3 * N ^ 2) ^ C) +
              l.length * ((3 * N ^ 2) * C * (3 * N ^ 2) ^ C) := by
            generalize (3 * N ^ 2) = M3; generalize (M3 ^ C) = MC; ring
        _ ≤ (3 * N ^ 2) * (C * (3 * N ^ 2) ^ C) +
              l.length * ((3 * N ^ 2) * C * (3 * N ^ 2) ^ C) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hacc_le) _
        _ = l.length * ((3 * N ^ 2) * C * (3 * N ^ 2) ^ C) +
              (3 * N ^ 2) * C * (3 * N ^ 2) ^ C := by
            generalize (3 * N ^ 2) = M3; generalize (M3 ^ C) = MC; ring
  have h2 : (reds.foldlM (fun (acc : List (List (Perm (Fin n)))) g => do
        let inBot ← memGenP n botGens g
        if inBot then pure acc
        else do
          let nc ← normalClosureP n reds (botGens ++ [g])
          let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
          if seen then pure acc
          else pure (acc ++ [nc])) []).cost O ≤
      3 * C * 3 ^ C * N ^ (2 * C + 4) := by
    refine (hfold_gen reds [] (by simpa using hreds_len) (fun _ h => by cases h)).trans ?_
    rw [mul_pow, ← pow_mul]
    calc reds.length * ((3 * N ^ 2) * C * (3 ^ C * N ^ (2 * C)))
        ≤ N ^ 2 * (3 * N ^ 2 * C * (3 ^ C * N ^ (2 * C))) :=
          Nat.mul_le_mul_right _ (hreds_len.trans hnn_le)
      _ = 3 * C * 3 ^ C * (N ^ 2 * (N ^ 2 * N ^ (2 * C))) := by
          generalize (N ^ 2) = N2; generalize (3 ^ C) = P3; generalize (N ^ (2 * C)) = N2C; ring
      _ = 3 * C * 3 ^ C * N ^ (2 * C + 4) := by
          rw [← pow_add, ← pow_add, show 2 + (2 + 2 * C) = 2 * C + 4 by omega]
  set res := (reds.foldlM (fun (acc : List (List (Perm (Fin n)))) g => do
        let inBot ← memGenP n botGens g
        if inBot then pure acc
        else do
          let nc ← normalClosureP n reds (botGens ++ [g])
          let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
          if seen then pure acc
          else pure (acc ++ [nc])) []).run O
  have hres_len : res.length ≤ n * n := by
    simpa [res, nonabelianPeelFactorsP, Prog.run_bind, Prog.run_pure', run_simsReduceP] using
      nonabelianPeelFactorsP_length_le O n topGens botGens
  have h3 : (stepsLinP (res.length + reds.length + 1)).cost O ≤ 3 * C * N ^ 2 := by
    refine (cost_stepsLinP_le O _).trans ?_
    have h1n : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    have hle : res.length + reds.length + 1 ≤ 3 * N ^ 2 := by omega
    calc (res.length + reds.length + 1) * O.cost (.prim .step)
        ≤ (3 * N ^ 2) * C := Nat.mul_le_mul hle hstepC
      _ = 3 * C * N ^ 2 := by ring
  have h3p : 1 ≤ 3 ^ C := Nat.one_le_pow C 3 (by omega)
  have hK1 : C ≤ K := by
    have : 1 ≤ 4 * C * 3 ^ C := Nat.mul_pos (by omega) h3p
    rw [hK_eq]; omega
  have hK2 : 2 * C + 4 ≤ K := by
    have : 1 ≤ 4 * C * 3 ^ C := Nat.mul_pos (by omega) h3p
    rw [hK_eq]; omega
  have hK3 : 2 ≤ K := by rw [hK_eq]; omega
  have hp1 := Nat.pow_le_pow_right hN1 hK1
  have hp2 := Nat.pow_le_pow_right hN1 hK2
  have hp3 := Nat.pow_le_pow_right hN1 hK3
  have hcoeff : 3 * C * 3 ^ C + 4 * C ≤ K := by
    have h34 : 3 * (C * 3 ^ C) ≤ 4 * (C * 3 ^ C) := Nat.mul_le_mul_right _ (by decide)
    have h34' : 3 * C * 3 ^ C ≤ 4 * C * 3 ^ C := by
      calc 3 * C * 3 ^ C = 3 * (C * 3 ^ C) := by ring
        _ ≤ 4 * (C * 3 ^ C) := h34
        _ = 4 * C * 3 ^ C := by ring
    rw [hK_eq]
    generalize (4 * C * 3 ^ C) = P4 at h34' ⊢
    omega
  calc (nonabelianPeelFactorsP n topGens botGens).cost O
      ≤ C * N ^ C + (3 * C * 3 ^ C * N ^ (2 * C + 4) + 3 * C * N ^ 2) := by
          dsimp only [nonabelianPeelFactorsP]
          rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
          simp only [run_simsReduceP]
          exact Nat.add_le_add h1 (Nat.add_le_add h2 h3)
    _ ≤ C * N ^ K + 3 * C * 3 ^ C * N ^ K + 3 * C * N ^ K := by
          have e1 := Nat.mul_le_mul_left C hp1
          have e2 := Nat.mul_le_mul_left (3 * C * 3 ^ C) hp2
          have e3 := Nat.mul_le_mul_left (3 * C) hp3
          omega
    _ = (3 * C * 3 ^ C + 4 * C) * N ^ K := by
        generalize (3 ^ C) = P3; generalize (N ^ K) = NK; ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ hcoeff

private theorem normalSubgroupInvP_cost (O : GOracle) {Ks Ki Kq C N : ℕ}
    (hKs : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : NFData)
      (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))),
      ((symPolyNFP f a K conjPairs).run O).size ≤
        Ks * (f.natDegree + inSize f a + K.size + conjMeasure conjPairs + 2) ^ Ks ∧
      (symPolyNFP f a K conjPairs).cost O ≤
        Ks * (f.natDegree + inSize f a + K.size + conjMeasure conjPairs + 2) ^ Ks)
    (hKi : ∀ (K : NFData) (g : NFPoly),
      (isIrredNFP K g).cost O ≤ Ki * (K.size + g.size + 2) ^ Ki)
    (hKq : ∀ (K : NFData) (g : List ℚ),
      (nfSquareTestP K g).cost O ≤ Kq * (K.size + listSize g + 2) ^ Kq)
    (hKsC : Ks ≤ C) (hKiC : Ki ≤ C) (hKqC : Kq ≤ C) (hC2 : 2 ≤ C)
    (hN1 : 1 ≤ N) (hN2 : 2 ≤ N)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData)
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)))
    (hsym_arg : f.natDegree + inSize f a + K_base.size + conjMeasure conjPairs + 2 ≤ N)
    (hK_N : K_base.size + 2 ≤ N) :
    (normalSubgroupInvP f a K_base conjPairs).cost O ≤
      3 * C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C) := by
  dsimp only [normalSubgroupInvP]
  rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
  set invPoly := (symPolyNFP f a K_base conjPairs).run O
  have hsym := hKs f a K_base conjPairs
  have hinv_sz : invPoly.size ≤ C * N ^ C :=
    hsym.1.trans (Nat.mul_le_mul hKsC ((Nat.pow_le_pow_left hsym_arg Ks).trans (Nat.pow_le_pow_right hN1 hKsC)))
  have ha : (symPolyNFP f a K_base conjPairs).cost O ≤ C * N ^ C :=
    hsym.2.trans (Nat.mul_le_mul hKsC ((Nat.pow_le_pow_left hsym_arg Ks).trans (Nat.pow_le_pow_right hN1 hKsC)))
  have hlead_sz : listSize (invPoly.headD [1]) ≤ invPoly.size + 4 := by
    cases invPoly with
    | nil =>
      have hls : listSize ([1] : List ℚ) = 5 := by simp [listSize, ratSize, bitLen]
      have hsz : (NFPoly.size ([] : NFPoly)) = 1 := by simp [NFPoly.size]
      simp [hls, hsz]
    | cons x xs =>
      simp only [List.headD_cons, NFPoly.size, List.map_cons, List.sum_cons]
      omega
  have h1_NC : 1 ≤ N ^ C := Nat.one_le_pow C N hN1
  have h2_NC : 2 ≤ N ^ C := hN2.trans (Nat.le_self_pow (by omega) N)
  have hK_NC : K_base.size + 2 ≤ N ^ C := hK_N.trans (Nat.le_self_pow (by omega) N)
  have harg_b : K_base.size + invPoly.size + 2 ≤ 2 * C * N ^ C := by
    have h1x : K_base.size + 2 ≤ C * N ^ C := hK_NC.trans (Nat.le_mul_of_pos_left _ (by omega))
    calc K_base.size + invPoly.size + 2
        = (K_base.size + 2) + invPoly.size := by omega
      _ ≤ C * N ^ C + C * N ^ C := Nat.add_le_add h1x hinv_sz
      _ = 2 * C * N ^ C := by ring
  have hb : (isIrredNFP K_base invPoly).cost O ≤ C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) := by
    refine (hKi K_base invPoly).trans ?_
    have hpow := (Nat.pow_le_pow_left harg_b Ki).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) h1_NC) hKiC)
    rw [mul_pow, ← pow_mul] at hpow
    have h2C : (2 * C) ^ C ≤ (4 * (C + 2)) ^ C := Nat.pow_le_pow_left (by omega) C
    calc Ki * (K_base.size + invPoly.size + 2) ^ Ki
        ≤ C * ((2 * C) ^ C * N ^ (C * C)) := Nat.mul_le_mul hKiC hpow
      _ ≤ C * ((4 * (C + 2)) ^ C * N ^ (C ^ 2)) := by
          rw [sq C]; exact Nat.mul_le_mul_left C (Nat.mul_le_mul_right _ h2C)
      _ = C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) := by ring
  have harg_c : K_base.size + listSize (invPoly.headD [1]) + 2 ≤ (4 * (C + 2)) * N ^ C := by
    have h1x : K_base.size + 2 ≤ C * N ^ C := hK_NC.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h4x : 4 ≤ 4 * N ^ C := Nat.le_mul_of_pos_right 4 h1_NC
    calc K_base.size + listSize (invPoly.headD [1]) + 2
        ≤ (K_base.size + 2) + (invPoly.size + 4) := by omega
      _ ≤ C * N ^ C + (C * N ^ C + 4 * N ^ C) := by omega
      _ = (2 * C + 4) * N ^ C := by ring
      _ ≤ (4 * (C + 2)) * N ^ C := Nat.mul_le_mul_right _ (by omega)
  have hc : (nfSquareTestP K_base (invPoly.headD [1])).cost O ≤
      C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) := by
    refine (hKq K_base (invPoly.headD [1])).trans ?_
    have hpow := (Nat.pow_le_pow_left harg_c Kq).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) h1_NC) hKqC)
    rw [mul_pow, ← pow_mul] at hpow
    calc Kq * (K_base.size + listSize (invPoly.headD [1]) + 2) ^ Kq
        ≤ C * ((4 * (C + 2)) ^ C * N ^ (C * C)) := Nat.mul_le_mul hKqC hpow
      _ = C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) := by rw [← sq C]; ring
  have h4pos : 1 ≤ (4 * (C + 2)) ^ C := Nat.one_le_pow C (4 * (C + 2)) (by omega)
  have hpC : N ^ C ≤ N ^ (2 * C ^ 2 + C) := Nat.pow_le_pow_right hN1 (by omega)
  have hpC2 : N ^ (C ^ 2) ≤ N ^ (2 * C ^ 2 + C) := Nat.pow_le_pow_right hN1 (by omega)
  have ha1 : C * N ^ C ≤ C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C) := by
    calc C * N ^ C ≤ C * N ^ (2 * C ^ 2 + C) := Nat.mul_le_mul_left C hpC
      _ ≤ C * ((4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C)) := Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ h4pos)
      _ = C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C) := by ring
  have hb1 : C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) ≤ C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C) :=
    Nat.mul_le_mul_left _ hpC2
  calc (symPolyNFP f a K_base conjPairs).cost O +
        ((isIrredNFP K_base invPoly).cost O + (nfSquareTestP K_base (invPoly.headD [1])).cost O)
      ≤ C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C) +
          (C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C) +
           C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C)) :=
          Nat.add_le_add (ha.trans ha1) (Nat.add_le_add (hb.trans hb1) (hc.trans hb1))
    _ = 3 * C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C) := by ring

theorem cost_simpleFactorLiftP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ {n : ℕ} (inp : LiftLayerInput n) (cands : List (List (Perm (Fin n)))),
      (∀ G ∈ cands, G.length ≤ n * n) →
      (simpleFactorLiftP inp cands).cost O ≤
        K * 2 ^ n * (cands.length + 1) * (liftLayerSize inp) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨Kp, hKp⟩ := cost_nonabelianPeelFactorsP hO
  obtain ⟨Ks, hKs⟩ := symPolyNF_cost hO hA
  obtain ⟨Ki, hKi⟩ := isIrredNFP_cost hO
  obtain ⟨Kq, hKq⟩ := nfSquareTestP_cost hO
  obtain ⟨Kc, hKc⟩ := cost_centralizerInListP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Kg, hKg⟩ := cost_isSubgroupGenP hO
  obtain ⟨C, hKpC, hKsC, hKiC, hKqC, hKcC, hKrC, hKgC, hstepC, hC2⟩ :
      ∃ C : ℕ, Kp ≤ C ∧ Ks ≤ C ∧ Ki ≤ C ∧ Kq ≤ C ∧ Kc ≤ C ∧ Kr ≤ C ∧ Kg ≤ C ∧
        O.cost (.prim .step) ≤ C ∧ 2 ≤ C := by
    refine ⟨max (max (max Kp Ks) (max Ki Kq)) (max (max Kc Kr) (max Kg (K₀ * 3 ^ K₀))) + 2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
    · exact hstep.trans (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (Nat.le_add_right _ _)))
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = 10 * C * (4 * (C + 2)) ^ C + 6 * C ^ 2 + 10 := ⟨_, rfl⟩
  refine ⟨K, fun {n} inp cands hcands => ?_⟩
  set N := liftLayerSize inp
  have hN1 : 1 ≤ N := by dsimp only [N, liftLayerSize]; omega
  have hN2 : 2 ≤ N := by dsimp only [N, liftLayerSize]; omega
  have hn_le : n ≤ N := by dsimp only [N, liftLayerSize]; omega
  have htop_le : inp.topGens.length ≤ N := by dsimp only [N, liftLayerSize]; omega
  have hbot_le : inp.botGens.length ≤ N := by dsimp only [N, liftLayerSize]; omega
  have hfull_le : inp.fullGens.length ≤ N := by dsimp only [N, liftLayerSize]; omega
  have hnn_le : n * n ≤ N ^ 2 := by
    calc n * n ≤ N * N := Nat.mul_le_mul hn_le hn_le
      _ = N ^ 2 := by ring
  have hN_N2 : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
  have h1_N2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  set factors := (nonabelianPeelFactorsP n inp.topGens inp.botGens).run O
  have hfac_len : factors.length ≤ n * n :=
    nonabelianPeelFactorsP_length_le O n inp.topGens inp.botGens
  have hfac_mem : ∀ fac ∈ factors, fac.length ≤ n * n :=
    fun fac hf => (nonabelianPeelFactorsP_spec O n inp.topGens inp.botGens fac hf).1
  have h1 : (nonabelianPeelFactorsP n inp.topGens inp.botGens).cost O ≤ C * N ^ C := by
    have harg : n + inp.topGens.length + inp.botGens.length + 2 ≤ N := by
      dsimp only [N, liftLayerSize]; omega
    exact (hKp n inp.topGens inp.botGens).trans
      (Nat.mul_le_mul hKpC ((Nat.pow_le_pow_left harg Kp).trans (Nat.pow_le_pow_right hN1 hKpC)))
  have hinv : (normalSubgroupInvP inp.f inp.a inp.K_base inp.conjPairs).cost O ≤
      3 * C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C) :=
    normalSubgroupInvP_cost O hKs hKi hKq hKsC hKiC hKqC hC2 hN1 hN2
      inp.f inp.a inp.K_base inp.conjPairs
      (by dsimp only [N, liftLayerSize]; omega)
      (by dsimp only [N, liftLayerSize]; omega)
  have hmap : (cands.mapM fun Gbot => do
      let cent ← centralizerInListP n inp.botGens Gbot
      let centPass := !cent.isEmpty || inp.botGens.isEmpty ||
        (inp.conjPairs.isEmpty || ((normalSubgroupInvP inp.f inp.a inp.K_base inp.conjPairs).run O).1 ||
          ((normalSubgroupInvP inp.f inp.a inp.K_base inp.conjPairs).run O).2.1)
      if !centPass then pure []
      else
        let exts ← (factors ++ [inp.topGens]).mapM fun fac => do
          let Gext ← simsReduceP (Gbot ++ fac)
          let ok ← isSubgroupGenP n Gext inp.fullGens
          pure (if ok then some Gext else none)
        pure (exts.filterMap id)).cost O ≤
      cands.length * (5 * C * 3 ^ C * N ^ (2 * C + 2)) := by
    refine cost_mapM_le O _ cands fun Gbot hGbot => ?_
    have hG_len : Gbot.length ≤ n * n := hcands Gbot hGbot
    have hsum_N2 : n + inp.topGens.length + inp.botGens.length + inp.fullGens.length + 2 ≤ N ^ 2 := by
      have : n + inp.topGens.length + inp.botGens.length + inp.fullGens.length + 2 ≤ N := by
        dsimp only [N, liftLayerSize]; omega
      exact this.trans hN_N2
    simp only [Prog.cost_bind]
    have hcent : (centralizerInListP n inp.botGens Gbot).cost O ≤ C * (2 * N ^ 2) ^ C := by
      refine (hKc n inp.botGens Gbot).trans ?_
      have harg : n + inp.botGens.length + Gbot.length + 2 ≤ 2 * N ^ 2 := by omega
      exact Nat.mul_le_mul hKcC ((Nat.pow_le_pow_left harg Kc).trans (Nat.pow_le_pow_right (by omega) hKcC))
    have hfl_len : (factors ++ [inp.topGens]).length ≤ 2 * N ^ 2 := by
      simp only [List.length_append, List.length_singleton]; omega
    have hin : (if !(!((centralizerInListP n inp.botGens Gbot).run O).isEmpty || inp.botGens.isEmpty ||
          (inp.conjPairs.isEmpty || ((normalSubgroupInvP inp.f inp.a inp.K_base inp.conjPairs).run O).1 ||
            ((normalSubgroupInvP inp.f inp.a inp.K_base inp.conjPairs).run O).2.1)) then
          (pure [] : GProg (List (List (Perm (Fin n)))))
        else do
          let exts ← (factors ++ [inp.topGens]).mapM fun fac => do
            let Gext ← simsReduceP (Gbot ++ fac)
            let ok ← isSubgroupGenP n Gext inp.fullGens
            pure (if ok then some Gext else none)
          pure (exts.filterMap id)).cost O ≤
        (2 * N ^ 2) * (2 * C * 3 ^ C * N ^ (2 * C)) := by
      split_ifs
      · simp
      · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
        refine (cost_mapM_le O _ _ ?_).trans
          (Nat.mul_le_mul_right _ hfl_len)
        intro fac hfac
        have hfac_l : fac.length ≤ N ^ 2 := by
          simp only [List.mem_append, List.mem_singleton] at hfac
          rcases hfac with hfac | rfl
          · exact (hfac_mem fac hfac).trans hnn_le
          · exact htop_le.trans hN_N2
        simp only [Prog.cost_bind, run_simsReduceP]
        set Gext := tableGens (sims [] (Gbot ++ fac))
        have hGext_len : Gext.length ≤ n * n := by
          simpa [Gext, run_simsReduceP] using (simsReduceP_spec O (Gbot ++ fac)).2
        have ha : (simsReduceP (Gbot ++ fac)).cost O ≤ C * 3 ^ C * N ^ (2 * C) := by
          refine (hKr n (Gbot ++ fac)).trans ?_
          have harg : n + (Gbot ++ fac).length + 2 ≤ 3 * N ^ 2 := by
            simp only [List.length_append]; omega
          have hpow := (Nat.pow_le_pow_left harg Kr).trans (Nat.pow_le_pow_right (by omega) hKrC)
          rw [mul_pow, ← pow_mul] at hpow
          calc Kr * (n + (Gbot ++ fac).length + 2) ^ Kr ≤ C * (3 ^ C * N ^ (2 * C)) := Nat.mul_le_mul hKrC hpow
            _ = C * 3 ^ C * N ^ (2 * C) := by ring
        have hb : (isSubgroupGenP n Gext inp.fullGens).cost O ≤ C * 3 ^ C * N ^ (2 * C) := by
          refine (hKg n Gext inp.fullGens).trans ?_
          have harg : n + Gext.length + inp.fullGens.length + 2 ≤ 3 * N ^ 2 := by omega
          have hpow := (Nat.pow_le_pow_left harg Kg).trans (Nat.pow_le_pow_right (by omega) hKgC)
          rw [mul_pow, ← pow_mul] at hpow
          calc Kg * (n + Gext.length + inp.fullGens.length + 2) ^ Kg ≤ C * (3 ^ C * N ^ (2 * C)) := Nat.mul_le_mul hKgC hpow
            _ = C * 3 ^ C * N ^ (2 * C) := by ring
        have hc : (pure (if (isSubgroupGenP n Gext inp.fullGens).run O = true
            then some Gext else (none : Option (List (Perm (Fin n))))) :
            GProg (Option (List (Perm (Fin n))))).cost O = 0 := by
          simp [Prog.cost_pure']
        rw [hc, add_zero]
        calc (simsReduceP (Gbot ++ fac)).cost O + (isSubgroupGenP n Gext inp.fullGens).cost O
            ≤ C * 3 ^ C * N ^ (2 * C) + C * 3 ^ C * N ^ (2 * C) := Nat.add_le_add ha hb
          _ = 2 * C * 3 ^ C * N ^ (2 * C) := by ring
    have h2C_le : (2 * N ^ 2) ^ C ≤ 3 ^ C * N ^ (2 * C) := by
      rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) C)
    have h1' : C * (3 ^ C * N ^ (2 * C)) ≤ C * 3 ^ C * N ^ (2 * C + 2) := by
      have : N ^ (2 * C) ≤ N ^ (2 * C + 2) := Nat.pow_le_pow_right hN1 (by omega)
      calc C * (3 ^ C * N ^ (2 * C)) = C * 3 ^ C * N ^ (2 * C) := by ring
        _ ≤ C * 3 ^ C * N ^ (2 * C + 2) := Nat.mul_le_mul_left _ this
    have h2' : (2 * N ^ 2) * (2 * C * 3 ^ C * N ^ (2 * C)) = 4 * C * 3 ^ C * N ^ (2 * C + 2) := by
      rw [show N ^ (2 * C + 2) = N ^ 2 * N ^ (2 * C) from by rw [← pow_add, Nat.add_comm]]
      ring
    calc (centralizerInListP n inp.botGens Gbot).cost O +
          (if !(!((centralizerInListP n inp.botGens Gbot).run O).isEmpty || inp.botGens.isEmpty ||
            (inp.conjPairs.isEmpty || ((normalSubgroupInvP inp.f inp.a inp.K_base inp.conjPairs).run O).1 ||
              ((normalSubgroupInvP inp.f inp.a inp.K_base inp.conjPairs).run O).2.1)) then
            (pure [] : GProg (List (List (Perm (Fin n)))))
          else do
            let exts ← (factors ++ [inp.topGens]).mapM fun fac => do
              let Gext ← simsReduceP (Gbot ++ fac)
              let ok ← isSubgroupGenP n Gext inp.fullGens
              pure (if ok then some Gext else none)
            pure (exts.filterMap id)).cost O
        ≤ C * (3 ^ C * N ^ (2 * C)) + (2 * N ^ 2) * (2 * C * 3 ^ C * N ^ (2 * C)) :=
            Nat.add_le_add (hcent.trans (Nat.mul_le_mul_left C h2C_le)) hin
      _ ≤ C * 3 ^ C * N ^ (2 * C + 2) + 4 * C * 3 ^ C * N ^ (2 * C + 2) := by omega
      _ = 5 * C * 3 ^ C * N ^ (2 * C + 2) := by ring
  set nested := (cands.mapM fun Gbot => do
      let cent ← centralizerInListP n inp.botGens Gbot
      let centPass := !cent.isEmpty || inp.botGens.isEmpty ||
        (inp.conjPairs.isEmpty || ((normalSubgroupInvP inp.f inp.a inp.K_base inp.conjPairs).run O).1 ||
          ((normalSubgroupInvP inp.f inp.a inp.K_base inp.conjPairs).run O).2.1)
      if !centPass then pure []
      else
        let exts ← (factors ++ [inp.topGens]).mapM fun fac => do
          let Gext ← simsReduceP (Gbot ++ fac)
          let ok ← isSubgroupGenP n Gext inp.fullGens
          pure (if ok then some Gext else none)
        pure (exts.filterMap id)).run O
  have hnest_len : nested.length = cands.length := by
    dsimp only [nested]; rw [Prog.run_mapM, List.length_map]
  have hstep_fin : (stepsLinP (nested.length + cands.length + factors.length + 1)).cost O ≤
      3 * C * (cands.length + 1) * N ^ 2 := by
    refine (cost_stepsLinP_le O _).trans ?_
    rw [hnest_len]
    have hle : cands.length + cands.length + factors.length + 1 ≤ 3 * (cands.length + 1) * N ^ 2 := by
      have ha1 : cands.length + cands.length + 1 ≤ 2 * (cands.length + 1) := by omega
      have ha2 : 2 * (cands.length + 1) ≤ 2 * (cands.length + 1) * N ^ 2 :=
        Nat.le_mul_of_pos_right _ h1_N2
      have hb1 : factors.length ≤ (cands.length + 1) * N ^ 2 :=
        (hfac_len.trans hnn_le).trans (Nat.le_mul_of_pos_left _ (by omega))
      calc cands.length + cands.length + factors.length + 1
          ≤ 2 * (cands.length + 1) * N ^ 2 + (cands.length + 1) * N ^ 2 := by omega
        _ = 3 * (cands.length + 1) * N ^ 2 := by ring
    calc (cands.length + cands.length + factors.length + 1) * O.cost (.prim .step)
        ≤ (3 * (cands.length + 1) * N ^ 2) * C := Nat.mul_le_mul hle hstepC
      _ = 3 * C * (cands.length + 1) * N ^ 2 := by ring
  have h4pos : 1 ≤ (4 * (C + 2)) ^ C := Nat.one_le_pow C (4 * (C + 2)) (by omega)
  have h3_le_4 : 3 ^ C ≤ (4 * (C + 2)) ^ C := Nat.pow_le_pow_left (by omega) C
  have hC_C2 : C ≤ C ^ 2 := by
    have : C ≤ C * C := Nat.le_mul_of_pos_right C (by omega)
    exact this.trans_eq (sq C).symm
  have hK_base : 2 * C ^ 2 + C ≤ K := by
    have hP : 1 ≤ 10 * C * (4 * (C + 2)) ^ C := Nat.mul_pos (by omega) h4pos
    rw [hK_eq]; omega
  have hK_exp1 : C ≤ K := (by omega : C ≤ 2 * C ^ 2 + C).trans hK_base
  have hK_exp2 : 2 * C ^ 2 + C ≤ K := hK_base
  have hK_exp3 : 2 * C + 2 ≤ K := (by omega : 2 * C + 2 ≤ 2 * C ^ 2 + C).trans hK_base
  have hK_exp4 : 2 ≤ K := (by omega : 2 ≤ 2 * C ^ 2 + C).trans hK_base
  have hp1 : N ^ C ≤ N ^ K := Nat.pow_le_pow_right hN1 hK_exp1
  have hp2 : N ^ (2 * C ^ 2 + C) ≤ N ^ K := Nat.pow_le_pow_right hN1 hK_exp2
  have hp3 : N ^ (2 * C + 2) ≤ N ^ K := Nat.pow_le_pow_right hN1 hK_exp3
  have hp4 : N ^ 2 ≤ N ^ K := Nat.pow_le_pow_right hN1 hK_exp4
  have h2n_c : 1 ≤ 2 ^ n * (cands.length + 1) := Nat.mul_pos h2n (by omega)
  have hcost_le : (simpleFactorLiftP inp cands).cost O ≤
      C * N ^ C + (3 * C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C) +
        (cands.length * (5 * C * 3 ^ C * N ^ (2 * C + 2)) + 3 * C * (cands.length + 1) * N ^ 2)) := by
    dsimp only [simpleFactorLiftP]
    rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
    exact Nat.add_le_add h1 (Nat.add_le_add hinv (Nat.add_le_add hmap hstep_fin))
  have ha : C * N ^ C ≤ C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by
    calc C * N ^ C ≤ C * N ^ K := by gcongr
      _ ≤ C * (((4 * (C + 2)) ^ C * (2 ^ n * (cands.length + 1))) * N ^ K) :=
          Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.mul_pos h4pos h2n_c))
      _ = C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by
          generalize (4 * (C + 2)) ^ C = P4; generalize (2 ^ n) = R2; generalize (N ^ K) = NK; ring
  have hb : 3 * C * (4 * (C + 2)) ^ C * N ^ (2 * C ^ 2 + C) ≤
      3 * C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by
    calc _ ≤ 3 * C * (4 * (C + 2)) ^ C * N ^ K := by gcongr
      _ ≤ 3 * C * (4 * (C + 2)) ^ C * ((2 ^ n * (cands.length + 1)) * N ^ K) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h2n_c)
      _ = 3 * C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by
          generalize (4 * (C + 2)) ^ C = P4; generalize (2 ^ n) = R2; generalize (N ^ K) = NK; ring
  have hc : cands.length * (5 * C * 3 ^ C * N ^ (2 * C + 2)) ≤
      5 * C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by
    have h5n : N ^ (2 * C + 2) ≤ 2 ^ n * N ^ K := hp3.trans (Nat.le_mul_of_pos_left _ h2n)
    calc cands.length * (5 * C * 3 ^ C * N ^ (2 * C + 2))
        ≤ (cands.length + 1) * (5 * C * (4 * (C + 2)) ^ C * (2 ^ n * N ^ K)) :=
          Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (Nat.mul_le_mul_left (5 * C) h3_le_4) h5n)
      _ = 5 * C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by
          generalize (4 * (C + 2)) ^ C = P4; generalize (2 ^ n) = R2; generalize (N ^ K) = NK; ring
  have hd : 3 * C * (cands.length + 1) * N ^ 2 ≤ 3 * C * 2 ^ n * (cands.length + 1) * N ^ K := by
    have h2nK : N ^ 2 ≤ 2 ^ n * N ^ K := hp4.trans (Nat.le_mul_of_pos_left _ h2n)
    calc 3 * C * (cands.length + 1) * N ^ 2
        ≤ 3 * C * (cands.length + 1) * (2 ^ n * N ^ K) := Nat.mul_le_mul_left _ h2nK
      _ = 3 * C * 2 ^ n * (cands.length + 1) * N ^ K := by
          generalize (2 ^ n) = R2; generalize (N ^ K) = NK; ring
  have hsum_eq : C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K +
        (3 * C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K +
        (5 * C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K +
         3 * C * 2 ^ n * (cands.length + 1) * N ^ K)) =
      (9 * C * (4 * (C + 2)) ^ C + 3 * C) * 2 ^ n * (cands.length + 1) * N ^ K := by
    generalize ((4 * (C + 2)) ^ C) = P4; generalize (2 ^ n) = R; generalize (cands.length + 1) = L; generalize (N ^ K) = NK
    ring
  have hcoeff : 9 * C * (4 * (C + 2)) ^ C + 3 * C ≤ K := by
    have h9 : 9 * C * (4 * (C + 2)) ^ C ≤ 10 * C * (4 * (C + 2)) ^ C := by
      have : 9 * (C * (4 * (C + 2)) ^ C) ≤ 10 * (C * (4 * (C + 2)) ^ C) :=
        Nat.mul_le_mul_right _ (by decide)
      calc 9 * C * (4 * (C + 2)) ^ C = 9 * (C * (4 * (C + 2)) ^ C) := by ring
        _ ≤ 10 * (C * (4 * (C + 2)) ^ C) := this
        _ = 10 * C * (4 * (C + 2)) ^ C := by ring
    rw [hK_eq]
    generalize (10 * C * (4 * (C + 2)) ^ C) = P10 at h9 ⊢
    omega
  exact hcost_le.trans ((Nat.add_le_add ha (Nat.add_le_add hb (Nat.add_le_add hc hd))).trans
    (hsum_eq.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)))))

theorem cost_liftSingleLayerP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ {n : ℕ} (inp : LiftLayerInput n) (cands : List (List (Perm (Fin n)))),
      (∀ G ∈ cands, G.length ≤ n * n) →
      (liftSingleLayerP inp cands).cost O ≤
        K * 2 ^ n * (cands.length + 1) * (liftLayerSize inp) ^ K := by
  obtain ⟨Ke, hKe⟩ := cost_elemAbelianLiftP hO hA
  obtain ⟨Ks, hKs⟩ := cost_simpleFactorLiftP hO hA
  refine ⟨max Ke Ks + 1, fun {n} inp cands hc => ?_⟩
  unfold liftSingleLayerP
  have hN1 : 1 ≤ liftLayerSize inp := by unfold liftLayerSize; omega
  split_ifs
  · exact (hKe inp cands hc).trans (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ ((le_max_left Ke Ks).trans (Nat.le_succ _))))
      (Nat.pow_le_pow_right hN1 ((le_max_left Ke Ks).trans (Nat.le_succ _))))
  · exact (hKs inp cands hc).trans (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ ((le_max_right Ke Ks).trans (Nat.le_succ _))))
      (Nat.pow_le_pow_right hN1 ((le_max_right Ke Ks).trans (Nat.le_succ _))))

theorem findMinimalNormalChainP_length_le (O : GOracle) (n : ℕ)
    (gens : List (Perm (Fin n))) :
    ((findMinimalNormalChainP n gens).run O).length ≤ 3 * (n + 2) ^ 5 := by
  simp only [findMinimalNormalChainP, Prog.run_bind, run_simsReduceP]
  set reds := tableGens (sims [] gens)
  set dChain := (derivedChainAuxP n (n * n + 1) reds).run O
  have hd_len : dChain.length ≤ n * n + 2 := by
    have haux : ∀ f cur, ((derivedChainAuxP n f cur).run O).length ≤ f + 1 := by
      intro f; induction f with
      | zero => intro cur; simp [derivedChainAuxP]
      | succ k ih =>
        intro cur
        simp only [derivedChainAuxP, Prog.run_bind]
        split_ifs
        · simp [Prog.run_pure']
        · simp only [Prog.run_bind, Prog.run_pure', List.length_cons]
          exact Nat.succ_le_succ (ih _)
    exact haux (n * n + 1) reds
  have hpeel_len : ∀ (p f : ℕ) (top bot : List (Perm (Fin n))),
      ((peelAbelianPrimeP n p f top bot).run O).length ≤ f + 2 := by
    intro p f; induction f with
    | zero => intro top bot; simp [peelAbelianPrimeP]
    | succ k ih =>
      intro top bot
      simp only [peelAbelianPrimeP, Prog.run_bind]
      split_ifs
      · simp [Prog.run_pure']
      · simp only [Prog.run_bind]
        split_ifs
        · simp [Prog.run_pure']
        · simp only [Prog.run_bind, Prog.run_pure', List.length_cons]
          exact Nat.succ_le_succ (ih _ _)
  have href_len : ∀ top bot : List (Perm (Fin n)),
      ((refineAbelianStepP n top bot).run O).length ≤ 1 + (n + 1) * (n * n + 3) := by
    intro top bot
    simp only [refineAbelianStepP, Prog.run_bind]
    set primes := (List.range (n + 1)).filter fun p => decide (2 ≤ p ∧ p.Prime)
    have hprimes : primes.length ≤ n + 1 := (List.length_filter_le _ _).trans (by simp)
    have hfold : ∀ (ps : List ℕ) (acc : List (List (Perm (Fin n)))),
        ((ps.foldlM (fun (acc : List (List (Perm (Fin n)))) (p : ℕ) => do
          let cur := acc.getLastD top
          let eqB ← eqGenP n cur bot
          if eqB then pure acc
          else do
            let seg ← peelAbelianPrimeP n p (n * n + 1) cur bot
            pure (acc.dropLast ++ seg)) acc).run O).length ≤
          acc.length + ps.length * (n * n + 3) := by
      intro ps; induction ps with
      | nil => intro acc; simp [Prog.run_pure']
      | cons p ps ih =>
        intro acc
        simp only [List.foldlM_cons, Prog.run_bind, List.length_cons, Nat.succ_mul]
        split_ifs
        · exact (ih acc).trans (by omega)
        · refine (ih _).trans ?_
          simp only [Prog.run_bind, Prog.run_pure', List.length_append, List.length_dropLast]
          have hpl := hpeel_len p (n * n + 1) (acc.getLastD top) bot
          omega
    refine (hfold primes [top]).trans ?_
    simp only [List.length_singleton]
    nlinarith
  have hchain_fold : ∀ (prs : List (List (Perm (Fin n)) × List (Perm (Fin n))))
      (acc : List (Bool × List (Perm (Fin n)))),
      ((prs.foldlM (fun (acc : List (Bool × List (Perm (Fin n))))
          (pr : List (Perm (Fin n)) × List (Perm (Fin n))) => do
        let seg ← refineAbelianStepP n pr.1 pr.2
        pure (acc ++ (seg.dropLast.map fun s => (true, s)))) acc).run O).length ≤
        acc.length + prs.length * (1 + (n + 1) * (n * n + 3)) := by
    intro prs; induction prs with
    | nil => intro acc; simp [Prog.run_pure']
    | cons pr prs ih =>
      intro acc
      simp only [List.foldlM_cons, Prog.run_bind, List.length_cons, Nat.succ_mul]
      refine (ih _).trans ?_
      simp only [Prog.run_pure', List.length_append, List.length_map, List.length_dropLast]
      have hl := href_len pr.1 pr.2
      have hsub : ((refineAbelianStepP n pr.1 pr.2).run O).length - 1 ≤ (n + 1) * (n * n + 3) := by
        omega
      have hsucc : (n + 1) * (n * n + 3) = n * (n * n + 3) + (n * n + 3) := by ring
      have hfg : prs.length * (1 + (n + 1) * (n * n + 3)) =
          prs.length * (1 + (n * (n * n + 3) + (n * n + 3))) := by rw [hsucc]
      omega
  have hzip : (dChain.zip dChain.tail).length ≤ n * n + 2 :=
    (by rw [List.length_zip]; exact Nat.min_le_left _ _ : (dChain.zip dChain.tail).length ≤ dChain.length).trans hd_len
  have hmain : (((dChain.zip dChain.tail).foldlM
      (fun (acc : List (Bool × List (Perm (Fin n))))
          (pr : List (Perm (Fin n)) × List (Perm (Fin n))) => do
        let seg ← refineAbelianStepP n pr.1 pr.2
        pure (acc ++ (seg.dropLast.map fun s => (true, s)))) []).run O).length ≤
      (n * n + 2) * (1 + (n + 1) * (n * n + 3)) := by
    refine (hchain_fold _ []).trans ?_
    simp only [List.length_nil, zero_add]
    exact Nat.mul_le_mul_right _ hzip
  have hb1 : n * n + 2 ≤ (n + 2) ^ 2 := by nlinarith
  have hb2 : 1 + (n + 1) * (n * n + 3) ≤ 2 * (n + 2) ^ 3 := by
    have hnn3 : n * n + 3 ≤ (n + 2) ^ 2 := by nlinarith
    have h1 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
    calc 1 + (n + 1) * (n * n + 3)
        ≤ (n + 2) ^ 3 + (n + 2) * (n + 2) ^ 2 := by gcongr; omega
      _ = 2 * (n + 2) ^ 3 := by ring
  have hb3 : (n * n + 2) * (1 + (n + 1) * (n * n + 3)) + 2 ≤ 3 * (n + 2) ^ 5 := by
    have h1 : 2 ≤ (n + 2) ^ 5 := by
      have : 2 ≤ n + 2 := by omega
      exact this.trans (Nat.le_self_pow (by omega) (n + 2))
    calc (n * n + 2) * (1 + (n + 1) * (n * n + 3)) + 2
        ≤ (n + 2) ^ 2 * (2 * (n + 2) ^ 3) + (n + 2) ^ 5 := by gcongr
      _ = 3 * (n + 2) ^ 5 := by ring
  split_ifs <;> simp only [Prog.run_pure', List.length_append, List.length_cons, List.length_nil]
  · exact le_trans (by omega) hb3
  · exact le_trans (by omega) hb3

private theorem case2LiftP_fold_cost (O : GOracle) {Kl C N n : ℕ}
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData)
    (H_gens : List (Perm (Fin n)))
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)))
    (baseCands : List (List (Perm (Fin n))))
    (hKl : ∀ {m : ℕ} (inp : LiftLayerInput m) (cands : List (List (Perm (Fin m)))),
      (∀ G ∈ cands, G.length ≤ m * m) →
      (liftSingleLayerP inp cands).cost O ≤
        Kl * 2 ^ m * (cands.length + 1) * (liftLayerSize inp) ^ Kl)
    (hKp : ∀ {m : ℕ} (b : Bool) (top bot : List (Perm (Fin m))),
      (condLayerPrimeP b m top bot).cost O ≤ C * (m + top.length + bot.length + 2) ^ C)
    (hKlC : Kl ≤ C) (_hC2 : 2 ≤ C) (hN1 : 1 ≤ N)
    (hdeg : f.natDegree + inSize f a + K_base.size + conjMeasure conjPairs +
      n + H_gens.length + baseCands.length + 2 ≤ N)
    (h4eq : 2 ^ n * 2 ^ n = 4 ^ n)
    (asc : List (Bool × List (Perm (Fin n))))
    (init : List (List (Perm (Fin n))))
    (hchain_ok : ∀ e ∈ asc, e.2.length ≤ max H_gens.length (n * n))
    (hasc_len : asc.length ≤ 3 * N ^ 5)
    (hinit_len : init.length ≤ 2 ^ n + baseCands.length + 1)
    (hinit_mem : ∀ B ∈ init, B.length ≤ n * n) :
    ((asc.zip asc.tail).foldlM (fun (cur : List (List (Perm (Fin n))))
        (pr : (Bool × List (Perm (Fin n))) × (Bool × List (Perm (Fin n)))) => do
      let prime ← condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2
      let inp : LiftLayerInput n :=
        { f := f, a := a, K_base := K_base, fullGens := H_gens,
          topGens := pr.2.2, botGens := pr.1.2, isElemAb := pr.2.1,
          primeP := prime, conjPairs := conjPairs }
      let nxt ← liftSingleLayerP inp cur
      pure (nxt.take (2 ^ n + baseCands.length + 1))) init).cost O ≤
      3 * N ^ 5 * (4 * C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C)) := by
  set cap := 2 ^ n + baseCands.length + 1
  have hzip_len : (asc.zip asc.tail).length ≤ 3 * N ^ 5 :=
    (by rw [List.length_zip]; exact Nat.min_le_left _ _ : (asc.zip asc.tail).length ≤ asc.length).trans
      hasc_len
  refine (cost_foldlM_le_inv O
    (c := 4 * C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C))
    (fun cur : List (List (Perm (Fin n))) => cur.length ≤ cap ∧ ∀ B ∈ cur, B.length ≤ n * n)
    (fun (cur : List (List (Perm (Fin n))))
        (pr : (Bool × List (Perm (Fin n))) × (Bool × List (Perm (Fin n)))) => do
      let prime ← condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2
      let inp : LiftLayerInput n :=
        { f := f, a := a, K_base := K_base, fullGens := H_gens,
          topGens := pr.2.2, botGens := pr.1.2, isElemAb := pr.2.1,
          primeP := prime, conjPairs := conjPairs }
      let nxt ← liftSingleLayerP inp cur
      pure (nxt.take cap))
    (asc.zip asc.tail) init ⟨hinit_len, hinit_mem⟩
    (fun cur hcur pr _ => by
      simp only [Prog.run_bind, Prog.run_pure']
      refine ⟨by rw [List.length_take]; exact Nat.min_le_left _ _, fun B hB => ?_⟩
      have hB' := List.mem_of_mem_take hB
      dsimp only [liftSingleLayerP] at hB'
      split_ifs at hB'
      · exact (elemAbelianLiftP_spec O
          { f := f, a := a, K_base := K_base, fullGens := H_gens,
            topGens := pr.2.2, botGens := pr.1.2, isElemAb := pr.2.1,
            primeP := (condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2).run O,
            conjPairs := conjPairs } cur B hB').1
      · exact (simpleFactorLiftP_spec O
          { f := f, a := a, K_base := K_base, fullGens := H_gens,
            topGens := pr.2.2, botGens := pr.1.2, isElemAb := pr.2.1,
            primeP := (condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2).run O,
            conjPairs := conjPairs } cur B hB').1)
    (fun cur hcur pr hpr => by
      have hm1 := hchain_ok pr.1 (List.of_mem_zip hpr).1
      have hm2 := hchain_ok pr.2 (List.mem_of_mem_tail (List.of_mem_zip hpr).2)
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      set prime := (condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2).run O
      set inp : LiftLayerInput n :=
        { f := f, a := a, K_base := K_base, fullGens := H_gens,
          topGens := pr.2.2, botGens := pr.1.2, isElemAb := pr.2.1,
          primeP := prime, conjPairs := conjPairs }
      have h1_N2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
      have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
      have hn2 : n * n ≤ N ^ 2 := by
        have : n ≤ N := by omega
        calc n * n ≤ N * N := Nat.mul_le_mul this this
          _ = N ^ 2 := by ring
      have hH2 : H_gens.length ≤ N ^ 2 :=
        (by omega : H_gens.length ≤ N).trans (Nat.le_self_pow (by omega) N)
      have hmx1 : pr.2.2.length ≤ N ^ 2 := hm2.trans (max_le hH2 hn2)
      have hmx2 : pr.1.2.length ≤ N ^ 2 := hm1.trans (max_le hH2 hn2)
      have hprime_le : prime ≤ max 2 n :=
        (condLayerPrimeP_bounds O pr.2.1 n pr.2.2 pr.1.2).2
      have hp_sz : Nat.size prime ≤ N ^ 2 := by
        have h1 := nat_size_le_self prime
        have h2 : max 2 n ≤ n + 2 := max_le (by omega) (by omega)
        have h3 : n + 2 ≤ N := by omega
        exact (h1.trans (hprime_le.trans (h2.trans h3))).trans hN2
      have hsz : liftLayerSize inp ≤ 5 * N ^ 2 := by
        unfold liftLayerSize
        dsimp [inp]
        omega
      have hp_cost : (condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2).cost O ≤
          C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C) := by
        have h4b : 1 ≤ 4 ^ n * (baseCands.length + 1) :=
          Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega)
        have h35 : 3 ^ C ≤ 5 ^ C := Nat.pow_le_pow_left (by decide) C
        have hbase_c : (condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2).cost O ≤ C * 3 ^ C * N ^ (2 * C) := by
          have harg : n + pr.2.2.length + pr.1.2.length + 2 ≤ 3 * N ^ 2 := by omega
          have hpow := Nat.pow_le_pow_left harg C
          rw [mul_pow, ← pow_mul] at hpow
          exact ((hKp pr.2.1 pr.2.2 pr.1.2).trans (Nat.mul_le_mul_left C hpow)).trans_eq
            (Nat.mul_assoc C _ _).symm
        calc (condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2).cost O ≤ C * 3 ^ C * N ^ (2 * C) := hbase_c
          _ ≤ C * 5 ^ C * N ^ (2 * C) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C h35)
          _ ≤ (4 ^ n * (baseCands.length + 1)) * (C * 5 ^ C * N ^ (2 * C)) :=
              Nat.le_mul_of_pos_left _ h4b
          _ = C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C) := by
              generalize (4 ^ n) = R4; generalize (5 ^ C) = P5; generalize (N ^ (2 * C)) = N2C; ring
      have hcur_le : 2 ^ n * (cur.length + 1) ≤ 3 * 4 ^ n * (baseCands.length + 1) := by
        have hcur1 : cur.length + 1 ≤ 2 ^ n + (baseCands.length + 2) := by omega
        calc 2 ^ n * (cur.length + 1)
            ≤ 2 ^ n * (2 ^ n + (baseCands.length + 2)) := Nat.mul_le_mul_left _ hcur1
          _ = 2 ^ n * 2 ^ n + 2 ^ n * (baseCands.length + 2) := Nat.left_distrib _ _ _
          _ ≤ 4 ^ n + 4 ^ n * (2 * (baseCands.length + 1)) := by
              rw [h4eq]
              apply Nat.add_le_add_left
              have h24 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by omega) n
              exact Nat.mul_le_mul h24 (by omega)
          _ ≤ 4 ^ n * (baseCands.length + 1) + 2 * 4 ^ n * (baseCands.length + 1) := by
              have := Nat.le_mul_of_pos_right (4 ^ n) (by omega : 0 < baseCands.length + 1)
              nlinarith
          _ = 3 * 4 ^ n * (baseCands.length + 1) := by ring
      have hpow := (Nat.pow_le_pow_left hsz Kl).trans (Nat.pow_le_pow_right (by omega) hKlC)
      rw [mul_pow, ← pow_mul] at hpow
      have hlift_cost : (liftSingleLayerP inp cur).cost O ≤
          3 * C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C) := by
        refine (hKl inp cur hcur.2).trans ?_
        calc Kl * 2 ^ n * (cur.length + 1) * (liftLayerSize inp) ^ Kl
            = Kl * (2 ^ n * (cur.length + 1)) * (liftLayerSize inp) ^ Kl := by ring
          _ ≤ C * (3 * 4 ^ n * (baseCands.length + 1)) * (5 ^ C * N ^ (2 * C)) := by gcongr
          _ = 3 * C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C) := by
              generalize (4 ^ n) = R4; generalize (5 ^ C) = P5; generalize (N ^ (2 * C)) = N2C; ring
      calc (condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2).cost O + (liftSingleLayerP inp cur).cost O
          ≤ C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C) +
              3 * C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C) :=
              Nat.add_le_add hp_cost hlift_cost
        _ = 4 * C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C) := by
            generalize (4 ^ n) = R4; generalize (5 ^ C) = P5; generalize (N ^ (2 * C)) = N2C; ring
    )).trans
    (Nat.mul_le_mul_right _ hzip_len)

theorem case2LiftP_cost_remark33 {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K_c : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData)
      (n : ℕ) (H_gens : List (Perm (Fin n)))
      (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)))
      (baseCands : List (List (Perm (Fin n))))
      (_hbase_len : ∀ B ∈ baseCands, B.length ≤ (n + 1) ^ 3 + H_gens.length),
      (case2LiftP f a K_base n H_gens conjPairs baseCands).cost O ≤
        K_c * (4 ^ n * (baseCands.length + 1)) *
          (f.natDegree + inSize f a + K_base.size + conjMeasure conjPairs +
            n + H_gens.length + baseCands.length + 2) ^ K_c := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨Kf, hKf⟩ := cost_findMinimalNormalChainP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Kl, hKl⟩ := cost_liftSingleLayerP hO hA
  obtain ⟨Kp, hKp⟩ := cost_condLayerPrimeP hO
  obtain ⟨C, hKfC, hKrC, hKlC, hKpC, hstepC, hC2⟩ :
      ∃ C : ℕ, Kf ≤ C ∧ Kr ≤ C ∧ Kl ≤ C ∧ Kp ≤ C ∧ O.cost (.prim .step) ≤ C ∧ 2 ≤ C := by
    refine ⟨max Kf (max Kr (max Kl (max Kp (K₀ * 3 ^ K₀)))) + 2, ?_, ?_, ?_, ?_, ?_, by omega⟩
    · exact (le_max_left _ _).trans (Nat.le_add_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_add_right _ _)
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (Nat.le_add_right _ _)
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans (Nat.le_add_right _ _)
    · exact hstep.trans (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans (Nat.le_add_right _ _))
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = 14 * C * 5 ^ C + 6 * C + 12 := ⟨_, rfl⟩
  refine ⟨K, fun f a K_base n H_gens conjPairs baseCands hbase_len => ?_⟩
  set N := f.natDegree + inSize f a + K_base.size + conjMeasure conjPairs +
    n + H_gens.length + baseCands.length + 2
  have hN1 : 1 ≤ N := by omega
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have h4n : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
  have h4eq : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← Nat.mul_pow]
  set chain := (findMinimalNormalChainP n H_gens).run O
  have hchain_spec := findMinimalNormalChainP_spec O n H_gens
  have hchain_len : chain.length ≤ 3 * (n + 2) ^ 5 := findMinimalNormalChainP_length_le O n H_gens
  have hc1 : (findMinimalNormalChainP n H_gens).cost O ≤ C * N ^ C := by
    refine (hKf n H_gens).trans ?_
    exact Nat.mul_le_mul hKfC ((Nat.pow_le_pow_left (by omega) Kf).trans (Nat.pow_le_pow_right hN1 hKfC))
  set asc := chain.reverse
  have hasc_len : asc.length = chain.length := List.length_reverse
  have hN5 : 3 * (n + 2) ^ 5 ≤ 3 * N ^ 5 :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega : n + 2 ≤ N) 5)
  have hc2 : (stepsLinP (asc.length + baseCands.length + 1)).cost O ≤ 4 * C * N ^ 5 := by
    refine (cost_stepsLinP_le O _).trans ?_
    have hN15 : 1 ≤ N ^ 5 := Nat.one_le_pow 5 N hN1
    have hlen : asc.length + baseCands.length + 1 ≤ 4 * N ^ 5 := by
      have hb : baseCands.length + 1 ≤ N := by omega
      have hN_5 : N ≤ N ^ 5 := Nat.le_self_pow (by omega) N
      omega
    calc (asc.length + baseCands.length + 1) * O.cost (.prim .step)
        ≤ (4 * N ^ 5) * C := Nat.mul_le_mul hlen hstepC
      _ = 4 * C * N ^ 5 := by rw [Nat.mul_comm (4 * N ^ 5) C, ← Nat.mul_assoc, Nat.mul_comm C 4]
  have hc3 : (baseCands.mapM simsReduceP).cost O ≤ baseCands.length * (C * 2 ^ C * N ^ (3 * C)) := by
    refine cost_mapM_le O simsReduceP baseCands fun B hB => ?_
    refine (hKr n B).trans ?_
    have hBl := hbase_len B hB
    have harg : n + B.length + 2 ≤ 2 * N ^ 3 := by
      have hn1 : n + 1 ≤ N := by omega
      have hn13 : (n + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hn1 3
      have hN_3 : N ≤ N ^ 3 := Nat.le_self_pow (by omega) N
      omega
    have hpow := (Nat.pow_le_pow_left harg Kr).trans (Nat.pow_le_pow_right (by omega) hKrC)
    rw [mul_pow, ← pow_mul] at hpow
    calc Kr * (n + B.length + 2) ^ Kr ≤ C * (2 ^ C * N ^ (3 * C)) := Nat.mul_le_mul hKrC hpow
      _ = C * 2 ^ C * N ^ (3 * C) := by rw [Nat.mul_assoc]
  set init := (baseCands.mapM simsReduceP).run O
  have hinit_len : init.length ≤ 2 ^ n + baseCands.length + 1 := by
    have : init.length = baseCands.length := by
      dsimp only [init]; rw [Prog.run_mapM, List.length_map]
    omega
  have hinit_mem : ∀ B ∈ init, B.length ≤ n * n := by
    intro B hB
    dsimp only [init] at hB
    rw [Prog.run_mapM, List.mem_map] at hB
    obtain ⟨B₀, _, rfl⟩ := hB
    simpa [run_simsReduceP] using (simsReduceP_spec O B₀).2
  have hasc_len3 : asc.length ≤ 3 * N ^ 5 := by
    rw [hasc_len]; exact hchain_len.trans hN5
  have hKp' : ∀ {m : ℕ} (b : Bool) (top bot : List (Perm (Fin m))),
      (condLayerPrimeP b m top bot).cost O ≤ C * (m + top.length + bot.length + 2) ^ C := by
    intro m b top bot
    have hm1 : 1 ≤ m + top.length + bot.length + 2 := by omega
    exact (hKp b m top bot).trans (Nat.mul_le_mul hKpC (Nat.pow_le_pow_right hm1 hKpC))
  have hfold := case2LiftP_fold_cost O f a K_base H_gens conjPairs baseCands
    hKl hKp' hKlC hC2 hN1 (by omega) h4eq asc init
    (fun e he => (hchain_spec.2.1 e (List.mem_reverse.1 he)).1) hasc_len3 hinit_len hinit_mem
  have h5pos : 1 ≤ 5 ^ C := Nat.one_le_pow C 5 (by omega)
  have h25 : 2 ^ C ≤ 5 ^ C := Nat.pow_le_pow_left (by omega) C
  have h4b : 1 ≤ 4 ^ n * (baseCands.length + 1) := Nat.mul_pos h4n (by omega)
  have heK_2C5 : 2 * C + 5 ≤ K := by
    have hP : 1 ≤ 14 * C * 5 ^ C := Nat.mul_pos (by omega) h5pos
    rw [hK_eq]; omega
  have heK_3C : 3 * C ≤ K := by
    have hP : 1 ≤ 14 * C * 5 ^ C := Nat.mul_pos (by omega) h5pos
    rw [hK_eq]; omega
  have hpC : N ^ C ≤ N ^ K := Nat.pow_le_pow_right hN1 (by omega)
  have hp5 : N ^ 5 ≤ N ^ K := Nat.pow_le_pow_right hN1 (by omega)
  have hp3C : N ^ (3 * C) ≤ N ^ K := Nat.pow_le_pow_right hN1 heK_3C
  have hp2C5 : N ^ (2 * C + 5) ≤ N ^ K := Nat.pow_le_pow_right hN1 heK_2C5
  have hcost_le : (case2LiftP f a K_base n H_gens conjPairs baseCands).cost O ≤
      C * N ^ C + (4 * C * N ^ 5 + (baseCands.length * (C * 2 ^ C * N ^ (3 * C)) +
        3 * N ^ 5 * (4 * C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C)))) := by
    dsimp only [case2LiftP]
    rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind]
    exact Nat.add_le_add hc1 (Nat.add_le_add hc2 (Nat.add_le_add hc3 hfold))
  have ha : C * N ^ C ≤ C * (4 ^ n * (baseCands.length + 1)) * N ^ K := by
    calc C * N ^ C ≤ C * N ^ K := Nat.mul_le_mul_left C hpC
      _ ≤ C * ((4 ^ n * (baseCands.length + 1)) * N ^ K) :=
          Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ h4b)
      _ = C * (4 ^ n * (baseCands.length + 1)) * N ^ K := by rw [← Nat.mul_assoc]
  have hb : 4 * C * N ^ 5 ≤ 4 * C * (4 ^ n * (baseCands.length + 1)) * N ^ K := by
    calc 4 * C * N ^ 5 ≤ 4 * C * N ^ K := Nat.mul_le_mul_left _ hp5
      _ ≤ 4 * C * ((4 ^ n * (baseCands.length + 1)) * N ^ K) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h4b)
      _ = 4 * C * (4 ^ n * (baseCands.length + 1)) * N ^ K := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hc : baseCands.length * (C * 2 ^ C * N ^ (3 * C)) ≤
      C * 5 ^ C * (4 ^ n * (baseCands.length + 1)) * N ^ K := by
    calc baseCands.length * (C * 2 ^ C * N ^ (3 * C))
        ≤ (baseCands.length + 1) * (C * 5 ^ C * (4 ^ n * N ^ K)) :=
          Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (Nat.mul_le_mul_left C h25) (hp3C.trans (Nat.le_mul_of_pos_left _ h4n)))
      _ = C * 5 ^ C * (4 ^ n * (baseCands.length + 1)) * N ^ K := by
          generalize (5 ^ C) = P5; generalize (4 ^ n) = R4; generalize (N ^ K) = NK; ring
  have hd : 3 * N ^ 5 * (4 * C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C)) ≤
      12 * C * 5 ^ C * (4 ^ n * (baseCands.length + 1)) * N ^ K := by
    calc 3 * N ^ 5 * (4 * C * 4 ^ n * (baseCands.length + 1) * 5 ^ C * N ^ (2 * C))
        = 12 * C * 5 ^ C * (4 ^ n * (baseCands.length + 1)) * (N ^ 5 * N ^ (2 * C)) := by
            generalize (N ^ 5) = N5; generalize (N ^ (2 * C)) = N2C
            generalize (4 ^ n) = R4; generalize (5 ^ C) = P5; ring
      _ = 12 * C * 5 ^ C * (4 ^ n * (baseCands.length + 1)) * N ^ (2 * C + 5) := by
            rw [← pow_add, Nat.add_comm 5 (2 * C)]
      _ ≤ 12 * C * 5 ^ C * (4 ^ n * (baseCands.length + 1)) * N ^ K :=
            Nat.mul_le_mul_left _ hp2C5
  have hsum_eq : C * (4 ^ n * (baseCands.length + 1)) * N ^ K +
        (4 * C * (4 ^ n * (baseCands.length + 1)) * N ^ K +
        (C * 5 ^ C * (4 ^ n * (baseCands.length + 1)) * N ^ K +
         12 * C * 5 ^ C * (4 ^ n * (baseCands.length + 1)) * N ^ K)) =
      (13 * C * 5 ^ C + 5 * C) * (4 ^ n * (baseCands.length + 1)) * N ^ K := by
    generalize (4 ^ n * (baseCands.length + 1)) = M4; generalize (5 ^ C) = P5; generalize (N ^ K) = NK
    ring
  have hcoeff : 13 * C * 5 ^ C + 5 * C ≤ K := by
    have h13 : 13 * C * 5 ^ C ≤ 14 * C * 5 ^ C := by
      calc 13 * C * 5 ^ C = 13 * (C * 5 ^ C) := by ring
        _ ≤ 14 * (C * 5 ^ C) := Nat.mul_le_mul_right _ (by decide)
        _ = 14 * C * 5 ^ C := by ring
    rw [hK_eq]
    generalize (14 * C * 5 ^ C) = P14 at h13 ⊢
    omega
  exact hcost_le.trans ((Nat.add_le_add ha (Nat.add_le_add hb (Nat.add_le_add hc hd))).trans
    (hsum_eq.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff))))

end Costs

end GaloisGroups.E2E.Primitive

import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Construct

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Entry-Size & Dimension Bounds
(`OuterShared.Orth2fKSN.EntryBounds`)

Polynomially bounded bit-length and dimension estimates for the blocks `(ψ, B₁, W_θ, V_S, z₀)`
constructed by `orth2fKSNGeomBuildP`, enabling a uniform `PolyB` cost theorem for
`orth2fKSNDicksonFromGeomP` without caller-supplied matrix or witness size hypotheses.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

theorem bitLen_le_natAbs_add_one (z : ℤ) : bitLen z ≤ z.natAbs + 1 := by
  unfold bitLen
  exact Nat.add_le_add_right (Nat.size_le.2 (Nat.lt_two_pow_self)) 1

theorem orth_q_pow_le_SCard {m₀ q : ℕ} {ε : ℤ} (hm : 2 ≤ m₀) (hq : 2 ≤ q)
    (hε : ε = 1 ∨ ε = -1) : (q : ℤ) ^ (m₀ - 1) ≤ orthSCard m₀ q ε := by
  have hmul := orthSCard_mul_sub_one m₀ q ε hε (by omega) hq
  have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have hpow1 : (1 : ℤ) ≤ (q : ℤ) ^ (m₀ - 1) := one_le_pow₀ (by omega)
  have hpowm : (q : ℤ) ^ m₀ = (q : ℤ) * (q : ℤ) ^ (m₀ - 1) := by
    rw [← pow_succ', show m₀ - 1 + 1 = m₀ by omega]
  have hf1 : (q : ℤ) ^ (m₀ - 1) ≤ (q : ℤ) ^ m₀ - ε := by
    rw [hpowm]
    rcases hε with rfl | rfl <;> nlinarith
  have hf2 : (q : ℤ) - 1 ≤ (q : ℤ) ^ (m₀ - 1) + ε := by
    have hq_le : (q : ℤ) ≤ (q : ℤ) ^ (m₀ - 1) := by
      calc (q : ℤ) = (q : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℤ) ^ (m₀ - 1) := pow_le_pow_right₀ (by omega) (by omega)
    rcases hε with rfl | rfl <;> omega
  have hprod : (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) - 1) ≤ ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) + ε) :=
    mul_le_mul hf1 hf2 (by omega) (by omega)
  nlinarith

theorem orthSCard_ge_q_add_one {m₀ q : ℕ} {ε : ℤ}
    (hm : 3 ≤ m₀ ∨ (m₀ = 2 ∧ ε = 1)) (hq : 2 ≤ q) (hε : ε = 1 ∨ ε = -1) :
    (q : ℤ) + 1 ≤ orthSCard m₀ q ε := by
  have hmul := orthSCard_mul_sub_one m₀ q ε hε (by omega) hq
  have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by omega
  rcases hm with hm3 | ⟨rfl, rfl⟩
  · have hq2 : (q : ℤ) + 2 ≤ (q : ℤ) ^ (m₀ - 1) := by
      have h1 : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ (m₀ - 1) := pow_le_pow_right₀ (by omega) (by omega)
      nlinarith
    have h1 : (q : ℤ) ^ 3 ≤ (q : ℤ) ^ m₀ := pow_le_pow_right₀ (by omega) hm3
    have hq3_pow : (q : ℤ) + 2 ≤ (q : ℤ) ^ m₀ := by
      have hq3_ge : (q : ℤ) + 2 ≤ (q : ℤ) ^ 3 := by
        have h4 : 4 * (q : ℤ) ≤ (q : ℤ) * (q : ℤ) * (q : ℤ) := by nlinarith
        have hring : (q : ℤ) ^ 3 = (q : ℤ) * (q : ℤ) * (q : ℤ) := by ring
        omega
      omega
    have hq3 : (q : ℤ) + 1 ≤ (q : ℤ) ^ m₀ - ε := by
      rcases hε with rfl | rfl <;> omega
    have hprod : ((q : ℤ) + 1) * ((q : ℤ) - 1) ≤ ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) + ε) :=
      mul_le_mul hq3 (by rcases hε with rfl | rfl <;> omega) (by omega) (by omega)
    nlinarith
  · have hq2_sq : ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ (2 - 1) + 1) =
        ((q : ℤ) + 1) ^ 2 * ((q : ℤ) - 1) := by ring
    rw [hq2_sq] at hmul
    have hmul' : orthSCard 2 q 1 = ((q : ℤ) + 1) ^ 2 := by nlinarith
    rw [hmul']
    nlinarith

theorem orth_dims_le_S {m₀ q : ℕ} {ε : ℤ}
    (hm : 3 ≤ m₀ ∨ (m₀ = 2 ∧ ε = 1)) (hq : 2 ≤ q) (hε : ε = 1 ∨ ε = -1) :
    0 ≤ orthD0 m₀ q ε ∧ 0 ≤ orthDS m₀ q ε ∧
      (orthD0 m₀ q ε).toNat ≤ (orthSCard m₀ q ε).toNat ∧
      (orthDS m₀ q ε).toNat ≤ (orthSCard m₀ q ε).toNat := by
  have hm2 : 2 ≤ m₀ := by omega
  obtain ⟨_, h2⟩ := orth_dim_identities m₀ q ε hε hm2 hq
  have hD0_mul := orthD0_mul_add_one m₀ q ε hε (by omega)
  have hDS_mul := orthDS_mul_sq_sub_one m₀ q ε hε hm2
  have hD0_nn : 0 ≤ orthD0 m₀ q ε := by
    have hp1 : (1 : ℤ) ≤ (q : ℤ) ^ m₀ := one_le_pow₀ (by omega)
    have hp2 : (1 : ℤ) ≤ (q : ℤ) ^ (m₀ - 1) := one_le_pow₀ (by omega)
    have hrhs : 0 ≤ ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) - ε) :=
      mul_nonneg (by rcases hε with rfl | rfl <;> omega) (by rcases hε with rfl | rfl <;> omega)
    nlinarith
  have hDS_nn : 0 ≤ orthDS m₀ q ε := by
    have h1 : (1 : ℤ) ≤ (q : ℤ) ^ m₀ := one_le_pow₀ (by omega)
    have h2' : (1 : ℤ) ≤ (q : ℤ) ^ (m₀ - 2) := one_le_pow₀ (by omega)
    have hprod : 0 ≤ (q : ℤ) * ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 2) + ε) := by
      rcases hm with hm3 | ⟨rfl, rfl⟩
      · have h3 : (1 : ℤ) ≤ (q : ℤ) ^ (m₀ - 2) := one_le_pow₀ (by omega)
        exact mul_nonneg (mul_nonneg (by omega) (by rcases hε with rfl | rfl <;> omega))
          (by rcases hε with rfl | rfl <;> omega)
      · simp only [Nat.reduceSub, pow_zero]
        nlinarith
    have hq2_gt : (0 : ℤ) < (q : ℤ) ^ 2 - 1 := by nlinarith
    nlinarith
  refine ⟨hD0_nn, hDS_nn, ?_, ?_⟩ <;> omega

theorem foldr_max_le_of_forall {α : Type*} (f : α → ℕ) (base B : ℕ)
    (l : List α) (hbase : base ≤ B) (hmem : ∀ x ∈ l, f x ≤ B) :
    (l.map f).foldr max base ≤ B := by
  induction l with
  | nil => exact hbase
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (hmem hd List.mem_cons_self)
      (ih fun x hx => hmem x (List.mem_cons_of_mem _ hx))

theorem list_sum_le_mul {α : Type*} (f : α → ℕ) (l : List α) (B : ℕ)
    (hmem : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := hmem hd List.mem_cons_self
    have h2 := ih fun x hx => hmem x (List.mem_cons_of_mem _ hx)
    omega

theorem cycPsi_bitLen_le (p₀ : ℕ) :
    (((cycPsi p₀).map bitLen).foldr max 2) ≤ 2 := by
  refine foldr_max_le_of_forall bitLen 2 2 (cycPsi p₀) (le_refl 2) fun z hz => ?_
  rw [cycPsi, List.mem_replicate] at hz
  rw [hz.2]
  decide

theorem ringEntryConstBits_mProjKSNRingEntries_le
    {r S N₁ M_B M_W M_V : ℕ} (transvAct : Fin N₁ → Fin S → Fin S)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB_mem : ∀ row ∈ B₁, ∀ z ∈ row, z.natAbs ≤ M_B)
    (hW_mem : ∀ row ∈ Wθ, ∀ e ∈ row, ∀ z ∈ e, z.natAbs ≤ M_W)
    (hV_mem : ∀ row ∈ VS, ∀ z ∈ row, z.natAbs ≤ M_V) :
    ringEntryConstBits (mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS) ≤
      B₁.length * ((Wθ.length + VS.length) * (r * ((S + 1) * (1 + N₁ * M_B * M_W + M_B * M_V + 1)))) := by
  unfold ringEntryConstBits mProjKSNRingEntries
  have hgetD_B : ∀ row ∈ B₁, ∀ k, (row.getD k 0).natAbs ≤ M_B := fun row hrow k => by
    by_cases hk : k < row.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hB_mem row hrow _ (List.getElem_mem _)
    · simp [List.getD, List.getElem?_eq_none (not_lt.1 hk)]
  have hgetD_V : ∀ row ∈ VS, ∀ k, (row.getD k 0).natAbs ≤ M_V := fun row hrow k => by
    by_cases hk : k < row.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hV_mem row hrow _ (List.getElem_mem _)
    · simp [List.getD, List.getElem?_eq_none (not_lt.1 hk)]
  have hgetD_W : ∀ row ∈ Wθ, ∀ w m, ((row.getD w []).getD m 0).natAbs ≤ M_W := fun row hrow w m => by
    by_cases hw : w < row.length
    · rw [List.getD_eq_getElem _ _ hw]
      have he : row[w] ∈ row := List.getElem_mem _
      by_cases hm : m < row[w].length
      · rw [List.getD_eq_getElem _ _ hm]; exact hW_mem row hrow _ he _ (List.getElem_mem _)
      · simp [List.getD, List.getElem?_eq_none (not_lt.1 hm)]
    · simp [List.getD, List.getElem?_eq_none (not_lt.1 hw)]
  have hksn_abs : ∀ rowB ∈ B₁, ∀ rowW ∈ Wθ, ∀ s' m,
      (ksnCoeff transvAct rowB rowW s' m).natAbs ≤ N₁ * M_B * M_W := fun rowB hB rowW hW s' m => by
    unfold ksnCoeff
    have hfold : ∀ (l : List (Fin N₁)) (acc : ℤ),
        (l.foldl (fun a w => a + rowB.getD (transvAct w s').1 0 * (rowW.getD w.1 []).getD m 0) acc).natAbs ≤
          acc.natAbs + l.length * (M_B * M_W) := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
        refine (ih _).trans ?_
        have hadd : (acc + rowB.getD (transvAct hd s').1 0 * (rowW.getD hd.1 []).getD m 0).natAbs ≤
            acc.natAbs + M_B * M_W := by
          refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hgetD_B rowB hB _) (hgetD_W rowW hW _ _)
        omega
    simpa [Nat.mul_assoc] using hfold (List.finRange N₁) 0
  let C := 1 + N₁ * M_B * M_W + M_B * M_V + 1
  have hC1 : 1 ≤ C := by dsimp [C]; omega
  refine (list_sum_le_mul _ _ ((Wθ.length + VS.length) * (r * ((S + 1) * C))) fun rowB hB => ?_).trans ?_
  · rw [List.mem_map] at hB
    rcases hB with ⟨rowB0, hB0, rfl⟩
    simp only [List.map_append, List.sum_append]
    have hWpart : (List.map (fun e => (List.map (fun lin => bitLen lin.1 + (List.map (fun p => bitLen p.1) lin.2).sum) e).sum)
        (Wθ.map fun rowW0 => (List.range r).map fun m =>
          (0, (List.finRange S).map fun s' => (ksnCoeff transvAct rowB0 rowW0 s' m, s')))).sum ≤
        Wθ.length * (r * ((S + 1) * C)) := by
      rw [List.map_map]
      refine list_sum_le_mul _ Wθ (r * ((S + 1) * C)) fun rowW0 hW0 => ?_
      dsimp only [Function.comp_def]
      rw [List.map_map]
      refine le_trans (list_sum_le_mul _ (List.range r) ((S + 1) * C) fun m0 _ => ?_) (by simp)
      dsimp only [Function.comp_def]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
        List.map_map, Function.comp_def]
      have hb0 : bitLen 0 = 1 := rfl
      have hlin : ((List.finRange S).map fun s' => bitLen (ksnCoeff transvAct rowB0 rowW0 s' m0)).sum ≤
          S * (N₁ * M_B * M_W + 1) := by
        have h := list_sum_le_mul (fun s' => bitLen (ksnCoeff transvAct rowB0 rowW0 s' m0))
          (List.finRange S) (N₁ * M_B * M_W + 1) fun s' _ =>
            (bitLen_le_natAbs_add_one _).trans (Nat.add_le_add_right (hksn_abs rowB0 hB0 rowW0 hW0 s' m0) 1)
        simpa using h
      have hCM : N₁ * M_B * M_W + 1 ≤ C := by dsimp [C]; omega
      have hmul : S * (N₁ * M_B * M_W + 1) ≤ S * C := Nat.mul_le_mul_left S hCM
      nlinarith [hb0, hlin, hC1, hmul]
    have hVpart : (List.map (fun e => (List.map (fun lin => bitLen lin.1 + (List.map (fun p => bitLen p.1) lin.2).sum) e).sum)
        (VS.map fun rowVS0 => (List.range r).map fun m =>
          (0, (List.finRange S).map fun s =>
            (rowB0.getD s.1 0 * (if m == 0 then rowVS0.getD s.1 0 else 0), s)))).sum ≤
        VS.length * (r * ((S + 1) * C)) := by
      rw [List.map_map]
      refine list_sum_le_mul _ VS (r * ((S + 1) * C)) fun rowVS0 hV0 => ?_
      dsimp only [Function.comp_def]
      rw [List.map_map]
      refine le_trans (list_sum_le_mul _ (List.range r) ((S + 1) * C) fun m0 _ => ?_) (by simp)
      dsimp only [Function.comp_def]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
        List.map_map, Function.comp_def]
      have hb0 : bitLen 0 = 1 := rfl
      have hlin : ((List.finRange S).map fun s =>
          bitLen (rowB0.getD s.1 0 * (if m0 == 0 then rowVS0.getD s.1 0 else 0))).sum ≤
          S * (M_B * M_V + 1) := by
        have h := list_sum_le_mul (fun s : Fin S =>
            bitLen (rowB0.getD s.1 0 * (if m0 == 0 then rowVS0.getD s.1 0 else 0)))
          (List.finRange S) (M_B * M_V + 1) fun s _ => by
            refine (bitLen_le_natAbs_add_one _).trans (Nat.add_le_add_right ?_ 1)
            rw [Int.natAbs_mul]
            refine Nat.mul_le_mul (hgetD_B rowB0 hB0 s.1) ?_
            split_ifs
            · exact hgetD_V rowVS0 hV0 s.1
            · simp
        simpa using h
      have hCM : M_B * M_V + 1 ≤ C := by dsimp [C]; omega
      have hmul : S * (M_B * M_V + 1) ≤ S * C := Nat.mul_le_mul_left S hCM
      nlinarith [hb0, hlin, hC1, hmul]
    calc _ ≤ Wθ.length * (r * ((S + 1) * C)) + VS.length * (r * ((S + 1) * C)) :=
          Nat.add_le_add hWpart hVpart
      _ = (Wθ.length + VS.length) * (r * ((S + 1) * C)) := by ring
  · simp [C, Nat.mul_assoc]

theorem selectIndepRowDataInt_mem_le {n B : ℕ} {rows : List (List ℤ)}
    (hrows : ∀ row ∈ rows, ∀ z ∈ row, z.natAbs ≤ B) :
    ∀ row ∈ selectIndepRowDataInt n rows, ∀ z ∈ row, z.natAbs ≤ B := by
  intro row hrow z hz
  unfold selectIndepRowDataInt at hrow
  rw [List.mem_map] at hrow
  rcases hrow with ⟨i, _, rfl⟩
  by_cases hi : i < rows.length
  · rw [List.getD_eq_getElem _ _ hi] at hz
    exact hrows rows[i] (List.getElem_mem _) z hz
  · simp [List.getD, List.getElem?_eq_none (not_lt.1 hi)] at hz

theorem selectIndepRowDataCyc_mem_le {n B : ℕ} {ψ : List ℤ} {rows : List (List (List ℤ))}
    (hrows : ∀ row ∈ rows, ∀ e ∈ row, ∀ z ∈ e, z.natAbs ≤ B) :
    ∀ row ∈ selectIndepRowDataCyc ψ n rows, ∀ e ∈ row, ∀ z ∈ e, z.natAbs ≤ B := by
  intro row hrow e he z hz
  unfold selectIndepRowDataCyc at hrow
  rw [List.mem_map] at hrow
  rcases hrow with ⟨i, _, rfl⟩
  by_cases hi : i < rows.length
  · rw [List.getD_eq_getElem _ _ hi] at he
    exact hrows rows[i] (List.getElem_mem _) e he z hz
  · simp [List.getD, List.getElem?_eq_none (not_lt.1 hi)] at he

theorem buildAdjSInt_mem_le (inp : Orth2fGeomInput) :
    ∀ row ∈ buildAdjSInt inp, ∀ z ∈ row, z.natAbs ≤ 1 := by
  intro row hrow z hz
  unfold buildAdjSInt at hrow
  rw [List.mem_map] at hrow
  rcases hrow with ⟨r0, _, rfl⟩
  rw [List.mem_map] at hz
  rcases hz with ⟨b, _, rfl⟩
  cases b <;> decide

theorem buildB1Block_mem_le (inp : Orth2fGeomInput)
    (_hm : 2 ≤ inp.m₀) (hε : inp.ε = 1 ∨ inp.ε = -1)
    (hqpow : inp.q ^ (inp.m₀ - 1) ≤ inp.sReps.length) :
    ∀ row ∈ buildB1Block inp, ∀ z ∈ row, z.natAbs ≤ inp.sReps.length + 2 := by
  refine selectIndepRowDataInt_mem_le fun row hrow z hz => ?_
  unfold buildB1RawMat at hrow
  rw [List.mem_map] at hrow
  rcases hrow with ⟨i, _, rfl⟩
  rw [List.mem_map] at hz
  rcases hz with ⟨j, _, rfl⟩
  have hA : (((buildAdjSInt inp).getD i []).getD j 0).natAbs ≤ 1 := by
    by_cases hi : i < (buildAdjSInt inp).length
    · rw [List.getD_eq_getElem _ _ hi]
      have hrowA := List.getElem_mem hi
      by_cases hj : j < (buildAdjSInt inp)[i].length
      · rw [List.getD_eq_getElem _ _ hj]
        exact buildAdjSInt_mem_le inp _ hrowA _ (List.getElem_mem hj)
      · simp [List.getD, List.getElem?_eq_none (not_lt.1 hj)]
    · simp [List.getD, List.getElem?_eq_none (not_lt.1 hi)]
  have hrS : (inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1).natAbs ≤ inp.sReps.length + 1 := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hε1 : inp.ε.natAbs = 1 := by rcases hε with h1 | h1 <;> simp [h1]
    rw [hε1, one_mul]
    exact Nat.add_le_add_right hqpow 1
  have hsub := Int.natAbs_sub_le (((buildAdjSInt inp).getD i []).getD j 0)
    (if i = j then inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 else 0)
  split_ifs at hsub
  · omega
  · simp at hsub; omega

theorem buildVSBlock_mem_le (inp : Orth2fGeomInput)
    (hm : 2 ≤ inp.m₀) (hq : 2 ≤ inp.q) (hε : inp.ε = 1 ∨ inp.ε = -1)
    (hqpow : inp.q ^ (inp.m₀ - 1) ≤ inp.sReps.length) :
    ∀ row ∈ buildVSBlock inp, ∀ z ∈ row, z.natAbs ≤ (inp.sReps.length + 2) ^ 2 := by
  refine selectIndepRowDataInt_mem_le fun row hrow z hz => ?_
  unfold buildVSRawMat at hrow
  rw [List.mem_map] at hrow
  rcases hrow with ⟨i, _, rfl⟩
  rw [List.mem_map] at hz
  rcases hz with ⟨j, _, rfl⟩
  have hA_mem : ∀ k, (((buildAdjSInt inp).getD i []).getD k 0).natAbs ≤ 1 := fun k => by
    by_cases hi : i < (buildAdjSInt inp).length
    · rw [List.getD_eq_getElem _ _ hi]
      have hrowA := List.getElem_mem hi
      by_cases hk : k < (buildAdjSInt inp)[i].length
      · rw [List.getD_eq_getElem _ _ hk]
        exact buildAdjSInt_mem_le inp _ hrowA _ (List.getElem_mem hk)
      · simp [List.getD, List.getElem?_eq_none (not_lt.1 hk)]
    · simp [List.getD, List.getElem?_eq_none (not_lt.1 hi)]
  have hrowSum : ((List.range inp.sReps.length).foldl
      (fun acc k => acc + ((buildAdjSInt inp).getD i []).getD k 0) 0).natAbs ≤ inp.sReps.length := by
    have hgen : ∀ (l : List ℕ) (acc : ℤ),
        (l.foldl (fun a k => a + ((buildAdjSInt inp).getD i []).getD k 0) acc).natAbs ≤
          acc.natAbs + l.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        refine (ih _).trans ?_
        have := (Int.natAbs_add_le acc (((buildAdjSInt inp).getD i []).getD hd 0)).trans
          (Nat.add_le_add_left (hA_mem hd) _)
        omega
    simpa using hgen (List.range inp.sReps.length) 0
  have hs2 : (-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1).natAbs ≤ inp.sReps.length + 1 := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]
    have hε1 : inp.ε.natAbs = 1 := by rcases hε with h1 | h1 <;> simp [h1]
    have hpow : inp.q ^ (inp.m₀ - 2) ≤ inp.q ^ (inp.m₀ - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [hε1, one_mul]
    exact Nat.add_le_add_right (hpow.trans hqpow) 1
  have h1 : (((buildAdjSInt inp).getD i []).getD j 0 -
      if i = j then -inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 else 0).natAbs ≤
      inp.sReps.length + 2 := by
    have := Int.natAbs_sub_le (((buildAdjSInt inp).getD i []).getD j 0)
      (if i = j then -inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 else 0)
    have hAj := hA_mem j
    split_ifs at this
    · omega
    · simp at this; omega
  have h2 : ((List.range inp.sReps.length).foldl
      (fun acc k => acc + ((buildAdjSInt inp).getD i []).getD k 0) 0 -
      (-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1)).natAbs ≤ 2 * inp.sReps.length + 1 := by
    have := Int.natAbs_sub_le ((List.range inp.sReps.length).foldl
      (fun acc k => acc + ((buildAdjSInt inp).getD i []).getD k 0) 0)
      (-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1)
    omega
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hmul : inp.sReps.length * (((buildAdjSInt inp).getD i []).getD j 0 -
      if i = j then -inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 else 0).natAbs ≤
      inp.sReps.length * (inp.sReps.length + 2) := Nat.mul_le_mul_left _ h1
  nlinarith

private theorem mem_zipWith_add_le {u v : List ℤ} {B₁ B₂ : ℕ}
    (hu : ∀ x ∈ u, x.natAbs ≤ B₁) (hv : ∀ y ∈ v, y.natAbs ≤ B₂) :
    ∀ z ∈ List.zipWith (· + ·) u v, z.natAbs ≤ B₁ + B₂ := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      intro z hz
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact (Int.natAbs_add_le a b).trans
          (Nat.add_le_add (hu a List.mem_cons_self) (hv b List.mem_cons_self))
      · exact ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
          (fun y hy => hv y (List.mem_cons_of_mem _ hy)) z hz

private theorem cycOne_mem_le (r : ℕ) : ∀ z ∈ cycOne r, z.natAbs ≤ 1 := by
  intro z hz
  unfold cycOne at hz
  split_ifs at hz with hr
  · simp at hz
  · simp only [List.mem_cons, List.mem_replicate] at hz
    rcases hz with rfl | ⟨_, rfl⟩ <;> decide

private theorem cycPowVec_mem_le (p₀ n : ℕ) : ∀ z ∈ cycPowVec p₀ n, z.natAbs ≤ 1 := by
  intro z hz
  unfold cycPowVec at hz
  split_ifs at hz with hp
  · simp at hz
  · rw [List.mem_map] at hz
    rcases hz with ⟨k, _, rfl⟩
    split_ifs <;> decide

theorem buildWThetaBlock_mem_le {inp : Orth2fGeomInput} {Wθ : List (List (List ℤ))}
    (hW : buildWThetaBlock inp = some Wθ)
    (hε : inp.ε = 1 ∨ inp.ε = -1)
    (hqpow : inp.q ^ (inp.m₀ - 1) ≤ inp.sReps.length) :
    ∀ row ∈ Wθ, ∀ e ∈ row, ∀ z ∈ e, z.natAbs ≤ inp.sReps.length + 2 := by
  unfold buildWThetaBlock at hW
  cases hE : buildEThetaInt inp with
  | none => rw [hE] at hW; simp at hW
  | some E =>
    rw [hE] at hW
    simp only [Option.some.injEq] at hW
    subst hW
    intro row hrow e he z hz
    rw [List.mem_map] at hrow
    rcases hrow with ⟨row0, hrow0, rfl⟩
    rw [List.mem_map] at he
    rcases he with ⟨e0, he0, rfl⟩
    unfold padPoly at hz
    rw [List.mem_map] at hz
    rcases hz with ⟨k, _, rfl⟩
    have hE_mem : ∀ r' ∈ E, ∀ p ∈ r', ∀ x ∈ p, x.natAbs ≤ inp.sReps.length + 2 := by
      unfold buildEThetaInt at hE
      cases hc0 : findIrredC0 inp.ops with
      | none => rw [hc0] at hE; simp at hE
      | some c0 =>
        rw [hc0] at hE
        dsimp only at hE
        cases hg : findMuGenerator inp.ops c0 with
        | none => rw [hg] at hE; simp at hE
        | some g =>
          rw [hg] at hE
          simp only [Option.some.injEq] at hE
          subst hE
          intro r' hr' p hp x hx
          rw [List.mem_map] at hr'; rcases hr' with ⟨i, _, rfl⟩
          rw [List.mem_map] at hp; rcases hp with ⟨j, _, rfl⟩
          unfold buildEThetaEntry at hx
          dsimp only at hx
          have hε1 : inp.ε.natAbs = 1 := by rcases hε with h1 | h1 <;> simp [h1]
          have hdθ : ((inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε).natAbs ≤ inp.sReps.length + 1 := by
            refine (Int.natAbs_sub_le _ _).trans ?_
            rw [Int.natAbs_pow, Int.natAbs_natCast, hε1]
            exact Nat.add_le_add_right hqpow 1
          split_ifs at hx
          · unfold cycScale at hx
            rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
            rw [Int.natAbs_mul]
            exact (Nat.mul_le_mul hdθ (cycOne_mem_le _ y hy)).trans (by omega)
          · unfold cycScale at hx
            rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
            rw [Int.natAbs_mul, Int.natAbs_neg, hε1, one_mul]
            exact (cycOne_mem_le _ y hy).trans (by omega)
          · cases hfind : findThetaIdx? inp.ops
                (buildThetaTable inp.ops c0 g (inp.q + 1)) _ with
            | none =>
              rw [hfind] at hx
              simp [cycZero, List.mem_replicate] at hx
              rw [hx.2]; simp
            | some m =>
              rw [hfind] at hx
              dsimp only at hx
              unfold cycScale cycAdd at hx
              rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
              rw [Int.natAbs_mul, Int.natAbs_neg, hε1, one_mul]
              have hadd := mem_zipWith_add_le (cycPowVec_mem_le _ m)
                (cycPowVec_mem_le _ (inp.q + 1 - m)) y hy
              omega
    have he0_mem : ∀ x ∈ e0, x.natAbs ≤ inp.sReps.length + 2 :=
      selectIndepRowDataCyc_mem_le hE_mem row0 hrow0 e0 he0
    by_cases hk : k < e0.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact he0_mem _ (List.getElem_mem hk)
    · simp [List.getD, List.getElem?_eq_none (not_lt.1 hk)]

theorem addScaleZ_mem_le {c : ℤ} {u v : List ℤ} {B_u B_v : ℕ}
    (hu : ∀ x ∈ u, x.natAbs ≤ B_u) (hv : ∀ y ∈ v, y.natAbs ≤ B_v) :
    ∀ z ∈ addScaleZ c u v, z.natAbs ≤ c.natAbs * B_u + B_v := by
  intro z hz
  unfold addScaleZ at hz
  rw [List.mem_map] at hz
  rcases hz with ⟨k, _, rfl⟩
  have hu' : (u.getD k 0).natAbs ≤ B_u := by
    by_cases hk : k < u.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hu _ (List.getElem_mem hk)
    · simp [List.getD, List.getElem?_eq_none (not_lt.1 hk)]
  have hv' : (v.getD k 0).natAbs ≤ B_v := by
    by_cases hk : k < v.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hv _ (List.getElem_mem hk)
    · simp [List.getD, List.getElem?_eq_none (not_lt.1 hk)]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ hv')
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ hu'

theorem findHyperbolicPairsAux_length {n q : ℕ} (ops : F2qOps q)
    (qMat : Fin n → Fin n → Fin q) (sReps : List (Fin n → Fin q)) (fuel : ℕ) (used : List ℕ) :
    (findHyperbolicPairsAux ops qMat sReps fuel used).length ≤ fuel := by
  induction fuel generalizing used with
  | zero => simp [findHyperbolicPairsAux]
  | succ f ih =>
    unfold findHyperbolicPairsAux
    dsimp only
    cases h : List.findSome? _ _
    · simp
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem buildSOutVec_mem_le {n q : ℕ} (ops : F2qOps q)
    (qMat : Fin n → Fin n → Fin q) (sReps : List (Fin n → Fin q)) (i_e : ℕ) :
    ∀ z ∈ buildSOutVec ops qMat sReps i_e, z.natAbs ≤ 1 := by
  intro z hz
  unfold buildSOutVec at hz
  rw [List.mem_map] at hz
  rcases hz with ⟨s, _, rfl⟩
  split_ifs <;> decide

private theorem buildZ0ScanT_mem_le (testZ : List ℤ → Bool) (tBound : ℕ)
    (base sOut : List ℤ) (B_b B_s k : ℕ) (hk : k ≤ tBound) {res : List ℤ}
    (hb : ∀ x ∈ base, x.natAbs ≤ B_b) (hs : ∀ y ∈ sOut, y.natAbs ≤ B_s)
    (hres : buildZ0ScanT testZ tBound base sOut k = some res) :
    ∀ x ∈ res, x.natAbs ≤ tBound * B_s + B_b := by
  induction k generalizing res with
  | zero => simp [buildZ0ScanT] at hres
  | succ k ih =>
    unfold buildZ0ScanT at hres
    dsimp only at hres
    split_ifs at hres with htest
    · simp only [Option.some.injEq] at hres
      subst hres
      have hadd := addScaleZ_mem_le (c := ((tBound - k : ℕ) : ℤ)) hs hb
      intro x hx
      refine (hadd x hx).trans ?_
      rw [Int.natAbs_natCast]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right B_s (Nat.sub_le _ _)) B_b
    · exact ih (by omega) hres

private theorem list_findIdx?_some {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {idx : ℕ}, l.findIdx? p = some idx → ∃ a ∈ l, p a = true := by
  have hgo : ∀ (l' : List α) (k idx' : ℕ), List.findIdx?.go p l' k = some idx' →
      ∃ a ∈ l', p a = true := by
    intro l'
    induction l' with
    | nil => intro k idx' h'; simp [List.findIdx?.go] at h'
    | cons a t ihl =>
      intro k idx' h'
      simp only [List.findIdx?.go] at h'
      split_ifs at h' with hpa
      · exact ⟨a, List.mem_cons_self, hpa⟩
      · obtain ⟨b, hb, hpb⟩ := ihl (k + 1) idx' h'
        exact ⟨b, List.mem_cons_of_mem _ hb, hpb⟩
  intro l idx h
  exact hgo l 0 idx h

private theorem addScaleZ_disjoint_mem_le {c : ℤ} {u v : List ℤ} {B_u B_v : ℕ}
    (hdisj : ∀ k, u.getD k 0 = 0 ∨ v.getD k 0 = 0)
    (hu : ∀ x ∈ u, x.natAbs ≤ B_u) (hv : ∀ x ∈ v, x.natAbs ≤ B_v) :
    ∀ x ∈ addScaleZ c u v, x.natAbs ≤ max (c.natAbs * B_u) B_v := by
  intro x hx
  unfold addScaleZ at hx
  rw [List.mem_map] at hx
  rcases hx with ⟨k, _, rfl⟩
  have hu_k : (u.getD k 0).natAbs ≤ B_u := by
    by_cases hk : k < u.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hu _ (List.getElem_mem hk)
    · rw [List.getD, List.getElem?_eq_none (not_lt.1 hk)]; simp
  have hv_k : (v.getD k 0).natAbs ≤ B_v := by
    by_cases hk : k < v.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hv _ (List.getElem_mem hk)
    · rw [List.getD, List.getElem?_eq_none (not_lt.1 hk)]; simp
  rcases hdisj k with hu0 | hv0
  · rw [hu0, mul_zero, zero_add]
    exact hv_k.trans (le_max_right _ _)
  · rw [hv0, add_zero, Int.natAbs_mul]
    exact (Nat.mul_le_mul_left _ hu_k).trans (le_max_left _ _)

private theorem buildZ0ScanT_disjoint_mem_le (testZ : List ℤ → Bool) (tBound : ℕ)
    (base sOut : List ℤ) (B_b : ℕ)
    (hdisj : ∀ k, sOut.getD k 0 = 0 ∨ base.getD k 0 = 0)
    (k : ℕ) (hk : k ≤ tBound) {res : List ℤ}
    (hb : ∀ x ∈ base, x.natAbs ≤ B_b)
    (hs : ∀ y ∈ sOut, y.natAbs ≤ 1)
    (hres : buildZ0ScanT testZ tBound base sOut k = some res) :
    ∀ x ∈ res, x.natAbs ≤ max tBound B_b := by
  induction k generalizing base B_b with
  | zero => simp [buildZ0ScanT] at hres
  | succ k ih =>
    unfold buildZ0ScanT at hres
    dsimp only at hres
    split_ifs at hres with hc
    · simp only [Option.some.injEq] at hres
      subst hres
      have hadd := addScaleZ_disjoint_mem_le (c := ((tBound - k : ℕ) : ℤ)) hdisj hs hb
      have hcoef : (((tBound - k : ℕ) : ℤ)).natAbs * 1 ≤ tBound := by
        rw [Int.natAbs_natCast, mul_one]; omega
      intro x hx
      exact (hadd x hx).trans (max_le_max hcoef (le_refl _))
    · exact ih base B_b hdisj (by omega) hb hres

private theorem buildZ0O6Minus_mem_le (inp : Orth2fGeomInput) (testZ : List ℤ → Bool)
    (tBound : ℕ) {res : List ℤ}
    (hres : buildZ0O6Minus inp testZ tBound = some res) :
    ∀ x ∈ res, x.natAbs ≤ 6 * inp.sReps.length + 6 + tBound := by
  have hunit : ∀ idx x, x ∈ (List.range inp.sReps.length).map (fun k => if k == idx then (1 : ℤ) else 0) →
      x.natAbs ≤ 1 := fun idx x hx => by
    rw [List.mem_map] at hx; rcases hx with ⟨k, _, rfl⟩; split_ifs <;> decide
  have hrep0 : ∀ n x, x ∈ List.replicate n (0 : ℤ) → x.natAbs ≤ 0 := fun n x hx => by
    rw [List.mem_replicate] at hx; rw [hx.2]; simp
  have hfindSome : ∀ {α β : Type} {f : α → Option β} {l : List α} {b : β},
      l.findSome? f = some b → ∃ a ∈ l, f a = some b := by
    intro α β f l b h
    induction l with
    | nil => simp at h
    | cons hd tl ih =>
      simp only [List.findSome?_cons] at h
      cases hhd : f hd with
      | none => rw [hhd] at h; rcases ih h with ⟨a, ha, hfa⟩; exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
      | some y => rw [hhd] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨hd, List.mem_cons_self, hhd⟩
  unfold buildZ0O6Minus at hres
  dsimp only at hres
  cases hp : findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ with
  | nil => rw [hp] at hres; simp at hres
  | cons p0_pair rest_pairs =>
    rw [hp] at hres
    dsimp only at hres
    have hS1 : 1 ≤ inp.sReps.length := by
      by_contra h0
      have hlen0 : inp.sReps.length = 0 := by omega
      cases hm : inp.m₀ with
      | zero => simp [findHyperbolicPairs, findHyperbolicPairsAux, hm] at hp
      | succ k => simp [findHyperbolicPairs, findHyperbolicPairsAux, hm, hlen0] at hp
    have hsOut_mem : ∀ y ∈ buildSOutVec inp.ops inp.qMat inp.sReps p0_pair.1, y.natAbs ≤ 1 :=
      fun y hy => buildSOutVec_mem_le inp.ops inp.qMat inp.sReps p0_pair.1 y hy
    have htry : ∀ (tB q0 q1 q2 v1 v2 : ℕ) (s1 s2 u v : ℤ) (B_uv : ℕ) (res' : List ℤ),
        tB ≤ tBound → s1.natAbs ≤ 1 → s2.natAbs ≤ 1 → u.natAbs + v.natAbs ≤ B_uv →
        buildZ0ScanT testZ tB
          (addScaleZ 1 ((List.range inp.sReps.length).map fun k => if k == q0 then 1 else 0)
            (addScaleZ u ((List.range inp.sReps.length).map fun k => if k == q1 then 1 else 0)
              (addScaleZ v ((List.range inp.sReps.length).map fun k => if k == q2 then 1 else 0)
                (addScaleZ s1 ((List.range inp.sReps.length).map fun k => if k == v1 then 1 else 0)
                  (addScaleZ s2 ((List.range inp.sReps.length).map fun k => if k == v2 then 1 else 0)
                    (List.replicate inp.sReps.length 0))))))
          (buildSOutVec inp.ops inp.qMat inp.sReps p0_pair.1) tB = some res' →
        ∀ x ∈ res', x.natAbs ≤ B_uv + 3 + tBound := by
      intro tB q0 q1 q2 v1 v2 s1 s2 u v B_uv res' htB hs1 hs2 huv hscan
      have hv2 := addScaleZ_mem_le (c := s2) (hunit v2) (hrep0 inp.sReps.length)
      have hjf := addScaleZ_mem_le (c := s1) (hunit v1) hv2
      have hq2 := addScaleZ_mem_le (c := v) (hunit q2) hjf
      have hq1 := addScaleZ_mem_le (c := u) (hunit q1) hq2
      have hp0 := addScaleZ_mem_le (c := 1) (hunit q0) hq1
      have hbase_le : ∀ x ∈ addScaleZ 1 ((List.range inp.sReps.length).map fun k => if k == q0 then 1 else 0)
          (addScaleZ u ((List.range inp.sReps.length).map fun k => if k == q1 then 1 else 0)
            (addScaleZ v ((List.range inp.sReps.length).map fun k => if k == q2 then 1 else 0)
              (addScaleZ s1 ((List.range inp.sReps.length).map fun k => if k == v1 then 1 else 0)
                (addScaleZ s2 ((List.range inp.sReps.length).map fun k => if k == v2 then 1 else 0)
                  (List.replicate inp.sReps.length 0))))),
          x.natAbs ≤ B_uv + 3 := by
        intro x hx
        have h := hp0 x hx
        simp only [Int.natAbs_one, mul_one, add_zero] at h
        have hm1 : s1.natAbs * 1 ≤ 1 := by omega
        have hm2 : s2.natAbs * 1 ≤ 1 := by omega
        omega
      have hres := buildZ0ScanT_mem_le testZ tB _ _ (B_uv + 3) 1 tB
        (le_refl _) hbase_le hsOut_mem hscan
      intro x hx
      exact (hres x hx).trans (by omega)
    cases hfast1 : List.findSome? _ _ with
    | some z =>
      rw [hfast1] at hres; simp only [Option.some.injEq] at hres; subst hres
      obtain ⟨w, _, hw⟩ := hfindSome hfast1
      have h := htry (min 1 tBound) _ _ _ _ _ 1 1 2 3 5 z (min_le_right _ _) (by norm_num) (by norm_num) (by norm_num) hw
      intro x hx
      exact (h x hx).trans (by omega)
    | none =>
      rw [hfast1] at hres
      cases hfast : List.findSome? _ _ with
      | some z =>
        rw [hfast] at hres; simp only [Option.some.injEq] at hres; subst hres
        obtain ⟨w, _, hw⟩ := hfindSome hfast
        have h := htry tBound _ _ _ _ _ 1 1 2 3 5 z (le_refl _) (by norm_num) (by norm_num) (by norm_num) hw
        intro x hx
        exact (h x hx).trans (by omega)
      | none =>
        rw [hfast] at hres
        obtain ⟨v1, _, hv1⟩ := hfindSome hres
        obtain ⟨v2, _, hv2⟩ := hfindSome hv1
        obtain ⟨q0, _, hq0⟩ := hfindSome hv2
        obtain ⟨q1, _, hq1⟩ := hfindSome hq0
        obtain ⟨q2, _, hq2⟩ := hfindSome hq1
        obtain ⟨sp, hsp, hsp_w⟩ := hfindSome hq2
        obtain ⟨t2, ht2, ht2_w⟩ := hfindSome hsp_w
        have hs1_le : sp.1.natAbs ≤ 1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
          rcases hsp with rfl | rfl | rfl | rfl <;> decide
        have hs2_le : sp.2.natAbs ≤ 1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
          rcases hsp with rfl | rfl | rfl | rfl <;> decide
        have ht2_sq : t2 * t2 ≤ 4 * inp.sReps.length := by
          simp only [List.mem_filter, decide_eq_true_eq] at ht2
          exact ht2.2
        have ht2_le : t2 ≤ 2 * inp.sReps.length := by nlinarith
        have h := htry tBound q0 q1 q2 v1 v2 sp.1 sp.2 (Int.ofNat t2) (Int.ofNat (t2 * t2))
          (6 * inp.sReps.length) res (le_refl _) hs1_le hs2_le
          (by simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; omega) ht2_w
        intro x hx
        exact (h x hx).trans (by omega)

private theorem embedSPrime_sOut_disjoint (inp : Orth2fGeomInput) (ie jf : ℕ) (z' : List ℤ) (k : ℕ) :
    (buildSOutVec inp.ops inp.qMat inp.sReps ie).getD k 0 = 0 ∨
      (embedSPrime (sPrimeIndices inp ie jf) inp.sReps.length z').getD k 0 = 0 := by
  by_cases hk : k < inp.sReps.length
  · cases hidx : (sPrimeIndices inp ie jf).findIdx? (· == k) with
    | none =>
      right
      have hk_len : k < (embedSPrime (sPrimeIndices inp ie jf) inp.sReps.length z').length := by
        simp [embedSPrime, hk]
      rw [List.getD_eq_getElem _ _ hk_len]
      simp [embedSPrime, hidx]
    | some idx =>
      left
      obtain ⟨a, ha_mem, ha_eq⟩ := list_findIdx?_some hidx
      have ha_k : a = k := by simpa [beq_iff_eq] using ha_eq
      subst ha_k
      simp only [sPrimeIndices, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at ha_mem
      have hpol : evalPolarF2q inp.ops inp.qMat
          (inp.sReps.getD ie (fun _ => inp.ops.zero))
          (inp.sReps.getD a (fun _ => inp.ops.zero)) = inp.ops.zero := ha_mem.2.1
      have hlen : a < (buildSOutVec inp.ops inp.qMat inp.sReps ie).length := by
        simpa [buildSOutVec] using hk
      rw [List.getD_eq_getElem _ _ hlen]
      simp only [buildSOutVec, List.getElem_map]
      rw [List.getD_eq_getElem _ _ hk] at hpol
      rw [hpol]
      simp
  · right
    have hk_len : ¬ k < (embedSPrime (sPrimeIndices inp ie jf) inp.sReps.length z').length := by
      simpa [embedSPrime] using hk
    rw [List.getD, List.getElem?_eq_none (not_lt.1 hk_len)]
    rfl

private theorem buildZ0WitnessRec_mem_le :
    ∀ (fuel : ℕ) {S : ℕ} (inp : Orth2fGeomInput) (ψ : List ℤ)
      (entries : List (List (List (ℤ × List (ℤ × Fin S))))) (D : ℕ) {z₀ : List ℤ},
      buildZ0WitnessRec fuel inp ψ entries D = some z₀ →
      ∀ x ∈ z₀, x.natAbs ≤ 8 * inp.sReps.length + 7 := by
  intro fuel
  induction fuel with
  | zero => intro S inp ψ entries D z₀ h; simp [buildZ0WitnessRec] at h
  | succ fuel ih =>
    intro S inp ψ entries D z₀ hz
    unfold buildZ0WitnessRec at hz
    dsimp only at hz
    set nS := inp.sReps.length
    set tLim := min (D + 1) (2 * nS + 1)
    have htLim : tLim ≤ 2 * inp.sReps.length + 1 := min_le_right _ _
    have hunit : ∀ idx x, x ∈ (List.range nS).map (fun k => if k == idx then (1 : ℤ) else 0) →
        x.natAbs ≤ 1 := fun idx x hx => by
      rw [List.mem_map] at hx; rcases hx with ⟨k, _, rfl⟩; split_ifs <;> decide
    split_ifs at hz with h2 h3
    · cases hp : findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ with
      | nil => rw [hp] at hz; simp at hz
      | cons p0_pair _ =>
        rw [hp] at hz
        dsimp only at hz
        have hscan := buildZ0ScanT_mem_le _ tLim _ _ 1 1 tLim (le_refl _) (hunit _)
          (fun y hy => buildSOutVec_mem_le _ _ _ p0_pair.1 y hy) hz
        intro x hx; exact (hscan x hx).trans (by omega)
    · exact fun x hx => (buildZ0O6Minus_mem_le inp _ tLim hz x hx).trans (by omega)
    · cases hp : findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ with
      | nil => rw [hp] at hz; simp at hz
      | cons p0_pair _ =>
        rw [hp] at hz
        dsimp only at hz
        cases hW : buildWThetaBlock (inducedHyperbolicSubInput inp p0_pair.1 p0_pair.2) with
        | none => rw [hW] at hz; simp at hz
        | some Wθ' =>
          rw [hW] at hz
          dsimp only at hz
          cases hrec : buildZ0WitnessRec fuel (inducedHyperbolicSubInput inp p0_pair.1 p0_pair.2) ψ _ _ with
          | none => rw [hrec] at hz; simp at hz
          | some z' =>
            rw [hrec] at hz
            dsimp only at hz
            have hz' := ih (inducedHyperbolicSubInput inp p0_pair.1 p0_pair.2) ψ _ _ hrec
            have hS' : (inducedHyperbolicSubInput inp p0_pair.1 p0_pair.2).sReps.length ≤ inp.sReps.length := by
              unfold inducedHyperbolicSubInput
              simp only [List.length_map]
              exact List.length_filter_le _ _
            have hbase : ∀ x ∈ embedSPrime (sPrimeIndices inp p0_pair.1 p0_pair.2) nS z',
                x.natAbs ≤ 8 * inp.sReps.length + 7 := by
              intro x hx
              unfold embedSPrime at hx
              rw [List.mem_map] at hx
              rcases hx with ⟨i, _, rfl⟩
              cases hfi : (sPrimeIndices inp p0_pair.1 p0_pair.2).findIdx? (· == i) with
              | none => simp
              | some idx =>
                dsimp only
                by_cases hidx : idx < z'.length
                · rw [List.getD_eq_getElem _ _ hidx]
                  exact (hz' _ (List.getElem_mem hidx)).trans (by omega)
                · rw [List.getD, List.getElem?_eq_none (not_lt.1 hidx)]; simp
            have hscan := buildZ0ScanT_disjoint_mem_le _ tLim _ _ (8 * inp.sReps.length + 7)
              (embedSPrime_sOut_disjoint inp p0_pair.1 p0_pair.2 z') tLim (le_refl _) hbase
              (fun y hy => buildSOutVec_mem_le _ _ _ p0_pair.1 y hy) hz
            intro x hx
            exact (hscan x hx).trans (max_le (by omega) (le_refl _))

theorem buildZ0Witness_mem_le {S : ℕ} {inp : Orth2fGeomInput} {ψ : List ℤ}
    {entries : List (List (List (ℤ × List (ℤ × Fin S))))} {D : ℕ} {z₀ : List ℤ}
    (hz : buildZ0Witness inp ψ entries D = some z₀)
    (_hm : inp.m₀ ≤ inp.sReps.length) (_hD : D ≤ 2 * inp.sReps.length) :
    ∀ x ∈ z₀, x.natAbs ≤ 8 * inp.sReps.length + 7 :=
  buildZ0WitnessRec_mem_le inp.m₀ inp ψ entries D hz

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

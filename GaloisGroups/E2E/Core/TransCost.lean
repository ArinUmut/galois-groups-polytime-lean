import Mathlib
import GaloisGroups.E2E.Core.TransTest

/-!
# Cost of the transitivity test

For every fixed `t`, `transP f a t` costs at most `K (n^t + size f + size a + 2)^K`
(`transP_cost`), under `Level0Spec` and `AnsSizeBound`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

variable {O : GOracle}

theorem card_tuples_le (t n : ℕ) : Fintype.card (Fin t ↪ Fin n) ≤ n ^ t := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact Nat.descFactorial_le_pow n t

theorem bitLen_nat_le (c : ℕ) : bitLen (c : ℤ) ≤ c + 1 := by
  unfold bitLen
  simp only [Int.natAbs_natCast]
  have : Nat.size c ≤ c := Nat.size_le.2 (Nat.lt_two_pow_self)
  omega

theorem ratSize_quarter_pow (K : ℕ) : ratSize ((1 / 4 : ℚ) ^ K) ≤ 4 * K + 4 := by
  have h := ratSize_le_of_dyadic ((1 / 4 : ℚ) ^ K) (2 * K) 0 ⟨1, by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, one_div, inv_pow, ← pow_mul]; push_cast; ring⟩ (by
    rw [abs_of_nonneg (by positivity)]; simp only [pow_zero]
    exact pow_le_one₀ (by norm_num) (by norm_num))
  omega

theorem mvSize_tupleList_le (t c n : ℕ) :
    (((tupleList t n).map (tupleExpr c)).map mvSize).sum ≤
      Fintype.card (Fin t ↪ Fin n) * (t * (t * bitLen (c : ℤ) + 3) + 1) := by
  rw [List.map_map]
  have h := List.sum_le_card_nsmul ((tupleList t n).map (mvSize ∘ tupleExpr c))
    (t * (t * bitLen (c : ℤ) + 3) + 1) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact mvSize_tupleExpr_le c y)
  rw [List.length_map, length_tupleList, smul_eq_mul] at h
  exact h

theorem cost_powQP {K₀ : ℕ} (hO : Level0Spec O) (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (q : ℚ) (K : ℕ) :
    (powQP q K).cost O ≤ K * (K₀ * ((K + 1) * ratSize q + ratSize 1 + 2) ^ K₀) := by
  have := cost_le_of_allQ_size O hK₀ _ (allQ_powQP hO q K)
  rwa [queries_powQP] at this

/-- Bounds for the parameters of the test in terms of `Y ≥ N + size + c + t`. -/
theorem tK_le_of (f : ℤ[X]) (t N c Y : ℕ) (hN : N ≤ Y) (hps : polySize f ≤ Y) (hc : c ≤ Y)
    (ht : t ≤ Y) :
    tK f t N c ≤ (Y * (Y + 1) + Y + Y + 2) * (Y ^ 2 + 1) ^ 2 + 1 := by
  have hbc : bitLen (c : ℤ) ≤ Y + 1 := (bitLen_nat_le c).trans (by omega)
  have hV : tV f t c ≤ Y * (Y + 1) + Y + Y := by
    simp only [tV]
    have : t * bitLen (c : ℤ) ≤ Y * (Y + 1) := Nat.mul_le_mul ht hbc
    omega
  simp only [tK]
  have : (N ^ 2 + 1) ^ 2 ≤ (Y ^ 2 + 1) ^ 2 :=
    Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hN 2; omega) 2
  have := Nat.mul_le_mul (by omega : tV f t c + 2 ≤ Y * (Y + 1) + Y + Y + 2) this
  omega

theorem tSZ_le_of (t c Y : ℕ) (hc : c ≤ Y) (ht : t ≤ Y) :
    4 * t + 2 + t * (t * bitLen (c : ℤ) + 2) ≤ 4 * Y + 2 + Y * (Y * (Y + 1) + 2) := by
  have hbc : bitLen (c : ℤ) ≤ Y + 1 := (bitLen_nat_le c).trans (by omega)
  have e1 : t * bitLen (c : ℤ) ≤ Y * (Y + 1) := Nat.mul_le_mul ht hbc
  have e2 : t * (t * bitLen (c : ℤ) + 2) ≤ Y * (Y * (Y + 1) + 2) := Nat.mul_le_mul ht (by omega)
  omega

theorem tΔ_le_of (t c Y : ℕ) (hc : c ≤ Y) (ht : t ≤ Y) :
    tΔ t c ≤ (4 * Y + 2 + Y * (Y * (Y + 1) + 2) + 1) ^ 2 * (Y + 3) + 1 := by
  unfold tΔ
  have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right (tSZ_le_of t c Y hc ht) 1) 2
  have h2 := Nat.mul_le_mul h1 (by omega : t + 3 ≤ Y + 3)
  omega

/-- **Cost of the approximate tuple values.** -/
theorem valsS_tuple_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a t c P, (valsS f a P ((tupleList t f.natDegree).map (tupleSLP c))).cost O ≤
      K * (Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t + P + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let SZ : ℕ → ℕ := fun Y => 4 * Y + 2 + Y * (Y * (Y + 1) + 2)
  let G : ℕ → ℕ := fun Y => K₁ * (Y + 2) ^ K₁ + Y * SZ Y * (K₀ * 3 ^ K₀)
  have hSZ : PolyB SZ := polyB_add (polyB_add (polyB_mul (polyB_const 4) polyB_id) (polyB_const 2))
    (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1)))
      (polyB_const 2)))
  have hG : PolyB G := polyB_add (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add polyB_id
    (polyB_const 2)) K₁)) (polyB_mul (polyB_mul polyB_id hSZ) (polyB_const _))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a t c P => le_trans ?_ (hK _)⟩
  set Y := Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t + P
  have hsz : (((tupleList t f.natDegree).map (tupleSLP c)).map SLP.size).sum ≤ Y * SZ Y := by
    rw [List.map_map]
    have h := List.sum_le_length_nsmul ((tupleList t f.natDegree).map (SLP.size ∘ tupleSLP c))
      (SZ Y) fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        exact (size_tupleSLP_le c y).trans (tSZ_le_of t c Y (by omega) (by omega))
    rw [List.length_map, length_tupleList, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  simp only [valsS, Prog.cost_bind, Prog.cost_pure', add_zero]
  have hc1 := (hK₁ f a P).trans (Nat.mul_le_mul_left K₁ (Nat.pow_le_pow_left
    (show inSize f a + P + 2 ≤ Y + 2 by omega) K₁))
  have hc2 := (cost_stepsP hK₀ (((tupleList t f.natDegree).map (tupleSLP c)).map SLP.size).sum).trans
    (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) hsz)
  simp only [G]
  omega

/-- **Cost of one injectivity check.** -/
theorem injCheck_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a t c, (injCheckP f a t c).cost O ≤
      K * (Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t + 2) ^ K := by
  obtain ⟨Kv, hKv⟩ := valsS_tuple_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let KB : ℕ → ℕ := fun Y => (Y * (Y + 1) + Y + Y + 2) * (Y ^ 2 + 1) ^ 2 + 1
  let SZ : ℕ → ℕ := fun Y => 4 * Y + 2 + Y * (Y * (Y + 1) + 2)
  let ΔT : ℕ → ℕ := fun Y => (SZ Y + 1) ^ 2 * (Y + 3) + 1
  let PB : ℕ → ℕ := fun Y => KB Y + 2 + ΔT Y * (Y + 4)
  let E' : ℕ → ℕ := fun Y => (Y + PB Y) + matchExp (Y + PB Y) (Y + PB Y + 2) + 2
  let W : ℕ → ℕ := fun Y => KA * (Y + E' Y + 2) ^ KA + 12
  let AVB : ℕ → ℕ := fun Y => 2 * ((SZ Y + W Y + 2) * (Y + 2) + 2 * PB Y + 4) + 6
  let G : ℕ → ℕ := fun Y => KB Y * (K₀ * ((KB Y + 1) * 6 + 4 + 2) ^ K₀) +
    Kv * (Y + PB Y + 2) ^ Kv + (Y * Y * 6) * (K₀ * (16 * AVB Y + (4 * KB Y + 4) + 2) ^ K₀)
  have hKB : PolyB KB := polyB_add (polyB_mul (polyB_add (polyB_add (polyB_add
    (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) polyB_id) polyB_id) (polyB_const 2))
    (polyB_pow (polyB_add (polyB_pow polyB_id 2) (polyB_const 1)) 2)) (polyB_const 1)
  have hSZ : PolyB SZ := polyB_add (polyB_add (polyB_mul (polyB_const 4) polyB_id) (polyB_const 2))
    (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1)))
      (polyB_const 2)))
  have hΔT : PolyB ΔT := polyB_add (polyB_mul (polyB_pow (polyB_add hSZ (polyB_const 1)) 2)
    (polyB_add polyB_id (polyB_const 3))) (polyB_const 1)
  have hPB : PolyB PB := polyB_add (polyB_add hKB (polyB_const 2))
    (polyB_mul hΔT (polyB_add polyB_id (polyB_const 4)))
  have hXP : PolyB fun Y => Y + PB Y := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun Y => Y + PB Y) polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hAVB : PolyB AVB := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul (polyB_add (polyB_add hSZ hW) (polyB_const 2)) (polyB_add polyB_id (polyB_const 2)))
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))) (polyB_const 6)
  have hG : PolyB G := polyB_add (polyB_add (polyB_mul hKB (polyB_mul (polyB_const K₀)
    (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_add hKB (polyB_const 1))
      (polyB_const 6)) (polyB_const 4)) (polyB_const 2)) K₀)))
    (polyB_mul (polyB_const Kv) (polyB_pow (polyB_add hXP (polyB_const 2)) Kv)))
    (polyB_mul (polyB_mul (polyB_mul polyB_id polyB_id) (polyB_const 6)) (polyB_mul
      (polyB_const K₀) (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_const 16) hAVB)
        (polyB_add (polyB_mul (polyB_const 4) hKB) (polyB_const 4))) (polyB_const 2)) K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a t c => le_trans ?_ (hK _)⟩
  set Y := Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t
  have hps : polySize f ≤ Y := by simp only [Y, inSize]; omega
  have hKc : tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤ KB Y :=
    tK_le_of f t _ c Y (by omega) hps (by omega) (by omega)
  have hΔc : tΔ t c ≤ ΔT Y := tΔ_le_of t c Y (by omega) (by omega)
  have hPc : tP f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤ PB Y := by
    simp only [tP, PB]
    have := Nat.mul_le_mul hΔc (by omega : polySize f + 4 ≤ Y + 4)
    omega
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set P := tP f t N c
  -- the three stages
  have hc1 := cost_powQP hO hK₀ (1 / 4) (tK f t N c)
  have hr14 : ratSize (1 / 4 : ℚ) = 6 := by
    simp [ratSize, bitLen]; decide
  have hr1 : ratSize (1 : ℚ) = 4 := by simp [ratSize, bitLen]
  rw [hr14, hr1] at hc1
  have hc1' : (powQP (1 / 4) (tK f t N c)).cost O ≤ KB Y * (K₀ * ((KB Y + 1) * 6 + 4 + 2) ^ K₀) :=
    hc1.trans (Nat.mul_le_mul hKc (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by have := Nat.mul_le_mul_right 6 (by omega : tK f t N c + 1 ≤ KB Y + 1); omega) _)))
  have hc2 : (valsS f a P ((tupleList t f.natDegree).map (tupleSLP c))).cost O ≤
      Kv * (Y + PB Y + 2) ^ Kv :=
    (hKv f a t c P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  set vals := (valsS f a P ((tupleList t f.natDegree).map (tupleSLP c))).run O
  have hvals : ∀ k, approxSize (vals.getD k (0, 0)) ≤ AVB Y := by
    set P' := matchPrec f a P
    have hP' : P' ≤ E' Y := by
      have h1 := matchPrec_le f a P
      have h2 := matchExp_mono (n := inSize f a + P) (n' := Y + PB Y)
        (T := inSize f a + P + 2) (T' := Y + PB Y + 2) (by omega) (by omega)
      simp only [E']; omega
    have hcw : ∀ w ∈ (labApproxP f a P).run O, approxSize w ≤ KA * (Y + E' Y + 2) ^ KA + 6 := by
      intro w hw
      rcases labApprox_mem hO hw with hw | rfl
      · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
        have h2 := hKA (.approxRoots f P')
        change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
        have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (Y + E' Y + 2) ^ KA :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        omega
      · rw [approxSize_zero]; omega
    have hy : ∀ i : Fin f.natDegree, approxSize (labPts O f a P i) ≤ W Y := fun i =>
      (approxSize_getD_le hcw i).trans (by simp only [W]; omega)
    have hD0 : 0 < 2 ^ P := by positivity
    intro k
    refine (approxSize_getD_le (B := AVB Y - 6) (fun w hw => ?_) k).trans (by
      simp only [AVB]; omega)
    have hw' : w ∈ (valsS f a P ((tupleList t f.natDegree).map (tupleSLP c))).run O := hw
    rw [run_valsS, List.mem_map] at hw'
    obtain ⟨Q, hQ, rfl⟩ := hw'
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ
    have hs := cSmall_evalApprox (tupleSLP c x) P (labPts O f a P) hy
      ((size_tupleSLP_le c x).trans (tSZ_le_of t c Y (by omega) (by omega)))
      ((deg_tupleSLP_le c x).trans (by omega : t + 2 ≤ Y + 2))
    have h1 := ratSize_le_of_small hD0 (le_refl (2 ^ P)) hs.1
    have h2 := ratSize_le_of_small hD0 (le_refl (2 ^ P)) hs.2
    have hm : (SZ Y + W Y + 2) * (Y + 2) = (4 * Y + 2 + Y * (Y * (Y + 1) + 2) + W Y + 2) * (Y + 2) :=
      rfl
    unfold approxSize
    simp only [AVB]
    omega
  have hc3 : (pairCheckP ((1 / 4) ^ tK f t N c) vals).cost O ≤
      (Y * Y * 6) * (K₀ * (16 * AVB Y + (4 * KB Y + 4) + 2) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ _ (allQ_mono O (fun q hq => ?_) _
      (allQ_pairCheckP hO _ vals hvals))).trans (Nat.mul_le_mul ?_ le_rfl)
    · have := ratSize_quarter_pow (tK f t N c)
      omega
    · refine (queries_pairCheckP _ vals).trans ?_
      have hvl : vals.length = N := by
        have h := run_valsS (O := O) f a P ((tupleList t f.natDegree).map (tupleSLP c))
        change vals = _ at h
        rw [h, List.length_map, List.length_map, length_tupleList]
      rw [hvl]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
  simp only [injCheckP, Prog.cost_bind, run_powQP hO, length_tupleList]
  change (powQP (1 / 4) (tK f t N c)).cost O +
    ((valsS f a P ((tupleList t f.natDegree).map (tupleSLP c))).cost O +
      (pairCheckP ((1 / 4) ^ tK f t N c) vals).cost O) ≤ G Y
  simp only [G]
  omega

/-- **Cost of the resolvent stage.** -/
theorem resolventTest_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a t c, (resolventTestP f a t c).cost O ≤
      K * (Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := symPolySLP_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let SZ : ℕ → ℕ := fun Y => 4 * Y + 2 + Y * (Y * (Y + 1) + 2)
  let MS : ℕ → ℕ := fun Y => Y + Y + Y + Y * (SZ Y + (Y + 2))
  let G : ℕ → ℕ := fun Y => Ks * (MS Y + 2) ^ Ks + K₀ * (Ks * (MS Y + 2) ^ Ks + 2) ^ K₀
  have hSZ : PolyB SZ := polyB_add (polyB_add (polyB_mul (polyB_const 4) polyB_id) (polyB_const 2))
    (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1)))
      (polyB_const 2)))
  have hMS : PolyB MS := polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id)
    (polyB_mul polyB_id (polyB_add hSZ (polyB_add polyB_id (polyB_const 2))))
  have hA2 : PolyB fun Y => MS Y + 2 := polyB_add hMS (polyB_const 2)
  have hG : PolyB G := polyB_add (polyB_mul (polyB_const Ks) (polyB_pow hA2 Ks))
    (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_mul (polyB_const Ks)
      (polyB_pow hA2 Ks)) (polyB_const 2)) K₀))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a t c => le_trans ?_ (hK _)⟩
  set Y := Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t
  set E := (tupleList t f.natDegree).map (tupleSLP c)
  have hn : f.natDegree ≤ Y := by
    have := natDegree_le_polySize f; simp only [Y, inSize]; omega
  have hE : E.length ≤ Y := by
    simp only [E, List.length_map, length_tupleList, Y]; omega
  have hmeas : (E.map slpMeasure).sum ≤ Y * (SZ Y + (Y + 2)) := by
    rw [List.map_map]
    have h := List.sum_le_length_nsmul ((tupleList t f.natDegree).map (slpMeasure ∘ tupleSLP c))
      (SZ Y + (Y + 2)) fun d hd => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hd
        exact (slpMeasure_tupleSLP_le c y).trans (Nat.add_le_add
          (tSZ_le_of t c Y (by omega) (by omega)) (by omega))
    rw [List.length_map, length_tupleList, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  have harg : f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + 2 ≤ MS Y + 2 := by
    simp only [MS]; omega
  obtain ⟨hsz, hc⟩ := hKs f a E
  have hc1 : (symPolySLPP f a E).cost O ≤ Ks * (MS Y + 2) ^ Ks :=
    hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
  have hsz' : polySize ((symPolySLPP f a E).run O) ≤ Ks * (MS Y + 2) ^ Ks :=
    hsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
  have hc2 : (factorQP ((symPolySLPP f a E).run O)).cost O ≤
      K₀ * (Ks * (MS Y + 2) ^ Ks + 2) ^ K₀ := by
    change O.cost (.factorQ _) + 0 ≤ _
    rw [add_zero]
    refine (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    simp only [Query.size]; omega
  simp only [resolventTestP, Prog.cost_bind, Prog.cost_pure', add_zero]
  change (symPolySLPP f a E).cost O + (factorQP ((symPolySLPP f a E).run O)).cost O ≤ G Y
  simp only [G]
  omega
/-- **Cost of the transitivity test**, for each fixed `t`. -/
theorem transP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a, (transP f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := injCheck_cost hO hA
  obtain ⟨K₂, hK₂⟩ := resolventTest_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Cm : ℕ → ℕ := fun X => t * X ^ 2 + 1
  let G : ℕ → ℕ := fun X => (X * (t + 1)) * (K₀ * 3 ^ K₀) +
    Cm X * (K₁ * (X + X + Cm X + t + 2) ^ K₁) + Cm X * (K₀ * 3 ^ K₀) +
    K₂ * (X + X + Cm X + t + 2) ^ K₂
  have hCm : PolyB Cm := polyB_add (polyB_mul (polyB_const t) (polyB_pow polyB_id 2))
    (polyB_const 1)
  have hA2 : PolyB fun X => X + X + Cm X + t + 2 :=
    polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hCm) (polyB_const t))
      (polyB_const 2)
  have hG : PolyB G := polyB_add (polyB_add (polyB_add (polyB_mul (polyB_mul polyB_id
    (polyB_const (t + 1))) (polyB_const (K₀ * 3 ^ K₀))) (polyB_mul hCm (polyB_mul
      (polyB_const K₁) (polyB_pow hA2 K₁)))) (polyB_mul hCm (polyB_const (K₀ * 3 ^ K₀))))
    (polyB_mul (polyB_const K₂) (polyB_pow hA2 K₂))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a => le_trans ?_ (hK (f.natDegree ^ t + inSize f a))⟩
  set X := f.natDegree ^ t + inSize f a
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  have hN : N ≤ X := (card_tuples_le t f.natDegree).trans (by omega)
  have hCmX : t * N ^ 2 + 1 ≤ Cm X := by
    simp only [Cm]; have := Nat.pow_le_pow_left hN 2; have := Nat.mul_le_mul_left t this; omega
  have hinX : inSize f a ≤ X := by omega
  -- the stages
  have hs1 := cost_stepsP hK₀ (N * (t + 1))
  have hs2 := cost_stepsP hK₀ (t * N ^ 2 + 1)
  have hcands : (candsP f a t).cost O ≤ Cm X * (K₁ * (X + X + Cm X + t + 2) ^ K₁) := by
    rw [candsP]
    refine (Prog.cost_mapM_le O _ _ (c := K₁ * (X + X + Cm X + t + 2) ^ K₁) fun k hk => ?_).trans ?_
    · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      refine (hK₁ f a t (k + 1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      have : k < t * N ^ 2 + 1 := by
        have h := List.mem_range.1 hk
        rwa [length_tupleList] at h
      omega
    · rw [List.length_range, length_tupleList]; exact Nat.mul_le_mul_right _ hCmX
  set cands := (candsP f a t).run O
  have key : ∀ o : Option (ℕ × Bool), (o = none ∨ ∃ p, o = some p ∧ p.1 ≤ t * N ^ 2 + 1) →
      (match o with
        | none => pure false
        | some p => resolventTestP f a t p.1 : GProg Bool).cost O ≤
        K₂ * (X + X + Cm X + t + 2) ^ K₂ := by
    rintro o (rfl | ⟨p, rfl, hp⟩)
    · simp
    · refine (hK₂ f a t p.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      omega
  have hfind : cands.find? (fun p : ℕ × Bool => p.2) = none ∨
      ∃ p, cands.find? (fun p : ℕ × Bool => p.2) = some p ∧ p.1 ≤ t * N ^ 2 + 1 := by
    rcases h : cands.find? (fun p : ℕ × Bool => p.2) with _ | p
    · left; rfl
    · right
      refine ⟨p, rfl, ?_⟩
      have hpmem := List.mem_of_find?_eq_some h
      have hcands' : cands = (List.range (t * N ^ 2 + 1)).map
          fun k => (k + 1, (injCheckP f a t (k + 1)).run O) := by
        simp only [cands, candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure', length_tupleList]
        rfl
      rw [hcands', List.mem_map] at hpmem
      obtain ⟨k, hk, rfl⟩ := hpmem
      have : k < t * N ^ 2 + 1 := List.mem_range.1 hk
      simp only
      omega
  have hmatch := key _ hfind
  simp only [transP, Prog.cost_bind, length_tupleList]
  change (stepsP (N * (t + 1))).cost O + ((candsP f a t).cost O +
    ((stepsP (t * N ^ 2 + 1)).cost O + (match cands.find? (fun p : ℕ × Bool => p.2) with
      | none => pure false
      | some p => resolventTestP f a t p.1 : GProg Bool).cost O)) ≤ G X
  have e1 : N * (t + 1) * (K₀ * 3 ^ K₀) ≤ X * (t + 1) * (K₀ * 3 ^ K₀) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN)
  have e2 : (t * N ^ 2 + 1) * (K₀ * 3 ^ K₀) ≤ Cm X * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ hCmX
  simp only [G]
  omega

end

end GaloisGroups.E2E.Core

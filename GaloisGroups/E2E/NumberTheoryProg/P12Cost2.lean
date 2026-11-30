import GaloisGroups.E2E.NumberTheoryProg.P12Cost1
import GaloisGroups.E2E.NumberTheoryProg.P12Run1

/-!
# Proposition 1.2: cost of the steps after the norm polynomial

**`red12Core_cost`**: under `Level0Spec` and `AnsSizeBound`, for an algorithm `primAlg` with
polynomial cost there are `e, K` with
`cost (red12Core primAlg h a Al y N) ≤ 2^{e(k+1)} · K (size N + coordPrec + inSize h a + 2)^K`.

The charged parts: one `approxRoots` query, `|b|` calls of `matchLabelP` on points of size
`O(s k²)`, at most `cMax k ≤ 2^{7k+1}` calls of `labResP` on `5^k` expressions of measure
`phiB k (2k) (7k+3)`, and one call of `primAlg` on the output of `labResP`.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core

variable {O : GOracle}

theorem length_le_approxListSize (b : List (ℚ × ℚ)) : b.length ≤ approxListSize b := by
  unfold approxListSize
  have : b.length * 1 ≤ (b.map approxSize).sum := by
    have := List.card_nsmul_le_sum (b.map approxSize) 1 (fun x hx => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
      unfold approxSize ratSize bitLen; omega)
    rwa [List.length_map, smul_eq_mul] at this
  omega

theorem cost_findRes_le (N : ℤ[X]) (b : List (ℚ × ℚ)) (k : ℕ)
    (E : ℕ → Fin (5 ^ k) → SLP N.natDegree) {c : ℕ}
    (h : ∀ c', c' < cMax k → (labResP N b (5 ^ k) (E (c' + 1))).cost O ≤ c) :
    (findRes N b k E).cost O ≤ cMax k * c := by
  unfold findRes
  have := Prog.cost_foldlM_le O (findStep N b k E) (List.range (cMax k)) none (c := c)
    (fun s x hx => by
      cases s with
      | some r => simp [findStep]
      | none => exact h x (List.mem_range.1 hx))
  rwa [List.length_range] at this

theorem inSize_ge_polySize (h : ℤ[X]) (a : List (ℚ × ℚ)) : polySize h ≤ inSize h a := by
  unfold inSize; omega

theorem red12Fin_cost_le (primAlg : PrimProg) (h N : ℤ[X]) (b : List (ℚ × ℚ))
    (E : ℕ → Fin (5 ^ h.natDegree) → SLP N.natDegree) {c₁ c₂ : ℕ}
    (hf : (findRes N b h.natDegree E).cost O ≤ c₁)
    (hp : ∀ F bf, (findRes N b h.natDegree E).run O = some (F, bf) → (primAlg F bf).cost O ≤ c₂) :
    (red12Fin primAlg h N b E).cost O ≤ c₁ + c₂ := by
  unfold red12Fin
  rw [Prog.cost_bind]
  rcases hres : (findRes N b h.natDegree E).run O with _ | ⟨F, bf⟩
  · simp only [Prog.cost_pure']; omega
  · have := hp F bf hres
    simp only [Prog.cost_bind, Prog.cost_pure']
    omega

/-- **Cost of the steps after the norm polynomial.** -/
theorem red12Core_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {primAlg : PrimProg}
    (hprim : PrimitiveAlgorithmSized primAlg) :
    ∃ e K : ℕ, ∀ (h : ℤ[X]) (a : List (ℚ × ℚ)) (Al : List ℤ) (y : ℤ) (N : ℤ[X]),
      (red12Core primAlg h a Al y N).cost O ≤
        2 ^ (e * (h.natDegree + 1)) *
          (K * (polySize N + coordPrec N h Al + inSize h a + 2) ^ K) := by
  classical
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  obtain ⟨Km, hKm⟩ := matchLabel_cost hO ⟨KA, hKA⟩
  obtain ⟨Kr, hKr⟩ := labRes_cost hO ⟨KA, hKA⟩
  obtain ⟨Kp, hKp⟩ := (hprim O hO).2 ⟨KA, hKA⟩
  let Bb : ℕ → ℕ := fun R => KA * (R + 2) ^ KA
  let Ac : ℕ → ℕ := fun R => 2 * ((R + 2) + 2 * ((R + 1) * R ^ 2 + 3) + 4)
  let Mt : ℕ → ℕ := fun R => Km * (R + R + Ac R + 2) ^ Km
  let Y : ℕ → ℕ := fun R => 2 * R + Bb R + phiB R (2 * R) (7 * R + 3) + 4
  let G : ℕ → ℕ := fun R => K₀ * (R + 2) ^ K₀ + Bb R * Mt R + Kr * Y R ^ Kr +
    Kp * (Kr * Y R ^ Kr + 2) ^ Kp
  have hBb : PolyB Bb := polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add polyB_id (polyB_const 2)) KA)
  have hAc : PolyB Ac := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add polyB_id
    (polyB_const 2)) (polyB_mul (polyB_const 2) (polyB_add (polyB_mul (polyB_add polyB_id
      (polyB_const 1)) (polyB_pow polyB_id 2)) (polyB_const 3)))) (polyB_const 4))
  have hMt : PolyB Mt := polyB_mul (polyB_const Km) (polyB_pow (polyB_add (polyB_add
    (polyB_add polyB_id polyB_id) hAc) (polyB_const 2)) Km)
  have hphi : PolyB fun R => phiB R (2 * R) (7 * R + 3) := by
    unfold phiB
    exact polyB_add (polyB_mul polyB_id (polyB_add (polyB_mul (polyB_mul (polyB_const 2)
      polyB_id) (polyB_add (polyB_mul (polyB_mul (polyB_const 2) polyB_id) (polyB_add
        (polyB_add (polyB_mul (polyB_const 7) polyB_id) (polyB_const 3)) (polyB_const 8)))
          (polyB_const 11))) (polyB_const 6))) (polyB_const 4)
  have hY : PolyB Y := polyB_add (polyB_add (polyB_add (polyB_mul (polyB_const 2) polyB_id) hBb)
    hphi) (polyB_const 4)
  have hG : PolyB G := polyB_add (polyB_add (polyB_add (polyB_mul (polyB_const K₀)
    (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₀)) (polyB_mul hBb hMt))
    (polyB_mul (polyB_const Kr) (polyB_pow hY Kr))) (polyB_mul (polyB_const Kp)
      (polyB_pow (polyB_add (polyB_mul (polyB_const Kr) (polyB_pow hY Kr)) (polyB_const 2)) Kp))
  obtain ⟨K, hK⟩ := hG
  refine ⟨7 + 3 * Kr + 3 * Kr * Kp, K, fun h a Al y N => ?_⟩
  set R := polySize N + coordPrec N h Al + inSize h a with hRdef
  have hsR : polySize h ≤ R := (inSize_ge_polySize h a).trans (by omega)
  have hkR : h.natDegree ≤ R := (natDegree_lt_polySize h).le.trans hsR
  have hNR : N.natDegree ≤ R := (natDegree_lt_polySize N).le.trans (by omega)
  have hIR : inSize h a ≤ R := by omega
  have hsNR : polySize N ≤ R := by omega
  -- the root approximations
  have hbsz : approxListSize (ansRoots O N (coordPrec N h Al)) ≤ Bb R := by
    have h1 := hKA (.approxRoots N (coordPrec N h Al))
    change approxListSize (ansRoots O N (coordPrec N h Al)) ≤
      KA * (polySize N + coordPrec N h Al + 2) ^ KA at h1
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hblen := (length_le_approxListSize _).trans hbsz
  have hc1 : (ask (Query.approxRoots N (coordPrec N h Al))).cost O ≤ K₀ * (R + 2) ^ K₀ := by
    refine (Prog.cost_ask O _).le.trans ((hK₀ _).trans ?_)
    change K₀ * (polySize N + coordPrec N h Al + 2) ^ K₀ ≤ _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  -- label matching
  have hAcR : ∀ z, approxSize (coordPt h Al y z) ≤ Ac R := fun z => by
    refine (approxSize_coordPt_le h Al y z).trans ?_
    have e1 : (polySize h + 1) * h.natDegree ^ 2 ≤ (R + 1) * R ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hkR 2)
    simp only [Ac]; omega
  have hmatch : ∀ z, (matchLabelP h a (coordPt h Al y z)).cost O ≤ Mt R := fun z =>
    (hKm h a _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hAcR z; omega) _))
  have hc2 : ((ansRoots O N (coordPrec N h Al)).mapM fun z =>
      matchLabelP h a (coordPt h Al y z)).cost O ≤ Bb R * Mt R :=
    (Prog.cost_mapM_le O _ _ fun z _ => hmatch z).trans (Nat.mul_le_mul_right _ hblen)
  -- the search and `primAlg`
  have h5 : 1 ≤ 5 ^ h.natDegree := Nat.one_le_pow _ _ (by norm_num)
  have h58 : 5 ^ h.natDegree ≤ 2 ^ (3 * h.natDegree) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have hXr : ∀ (hM : 0 < N.natDegree) (grp : Fin h.natDegree → List ℕ) (c' : ℕ), c' ≤ cMax h.natDegree →
      N.natDegree + inSize N (ansRoots O N (coordPrec N h Al)) + 5 ^ h.natDegree +
        ∑ m, slpMeasure (phiSLP hM grp (2 * h.natDegree) c' m) + 2 ≤ 5 ^ h.natDegree * Y R := by
    intro hM grp c' hc'
    have hsum : ∑ m, slpMeasure (phiSLP hM grp (2 * h.natDegree) c' m) ≤
        5 ^ h.natDegree * phiB R (2 * R) (7 * R + 3) := by
      have := Finset.sum_le_card_nsmul Finset.univ
        (fun m => slpMeasure (phiSLP hM grp (2 * h.natDegree) c' m))
        (phiB R (2 * R) (7 * R + 3)) (fun m _ => (slpMeasure_phiSLP_le hM grp hc' m).trans
          (phiB_mono hkR (by omega) (by omega)))
      rwa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    have hin : inSize N (ansRoots O N (coordPrec N h Al)) ≤ R + Bb R := by
      unfold inSize; omega
    have e1 : 5 ^ h.natDegree * Y R = 5 ^ h.natDegree * (2 * R + Bb R + 2) + 5 ^ h.natDegree * 2 +
        5 ^ h.natDegree * phiB R (2 * R) (7 * R + 3) := by simp only [Y]; ring
    have e5 := Nat.mul_le_mul_right (2 * R + Bb R + 2) h5
    rw [one_mul] at e5
    omega
  have hlab : ∀ (hM : 0 < N.natDegree) (grp : Fin h.natDegree → List ℕ) (c' : ℕ),
      c' ≤ cMax h.natDegree →
      (labResP N (ansRoots O N (coordPrec N h Al)) (5 ^ h.natDegree)
          (phiSLP hM grp (2 * h.natDegree) c')).cost O ≤
        2 ^ (3 * h.natDegree * Kr) * (Kr * Y R ^ Kr) ∧
      ∀ F bf, (labResP N (ansRoots O N (coordPrec N h Al)) (5 ^ h.natDegree)
          (phiSLP hM grp (2 * h.natDegree) c')).run O = some (F, bf) →
        inSize F bf + 2 ≤ 2 ^ (3 * h.natDegree * Kr) * (Kr * Y R ^ Kr + 2) := by
    intro hM grp c' hc'
    obtain ⟨hs, hc⟩ := hKr N (ansRoots O N (coordPrec N h Al)) (5 ^ h.natDegree)
      (phiSLP hM grp (2 * h.natDegree) c')
    have hX := hXr hM grp c' hc'
    have hpow : Kr * (N.natDegree + inSize N (ansRoots O N (coordPrec N h Al)) + 5 ^ h.natDegree +
        ∑ m, slpMeasure (phiSLP hM grp (2 * h.natDegree) c' m) + 2) ^ Kr ≤
        2 ^ (3 * h.natDegree * Kr) * (Kr * Y R ^ Kr) := by
      calc _ ≤ Kr * (5 ^ h.natDegree * Y R) ^ Kr := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _)
        _ ≤ Kr * (2 ^ (3 * h.natDegree) * Y R) ^ Kr :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h58) _)
        _ = 2 ^ (3 * h.natDegree * Kr) * (Kr * Y R ^ Kr) := by rw [mul_pow, ← pow_mul]; ring
    refine ⟨hc.trans hpow, fun F bf hFb => ?_⟩
    have h1 := (hs F bf hFb).trans hpow
    have h2 : 2 ≤ 2 ^ (3 * h.natDegree * Kr) * 2 :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow)
    unfold inSize
    rw [Nat.mul_add]; omega
  -- assembly
  have h2e : ∀ x : ℕ, x ≤ 2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * x := fun x =>
    Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow)
  have hcm : cMax h.natDegree * (2 ^ (3 * h.natDegree * Kr) * (Kr * Y R ^ Kr)) ≤
      2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * (Kr * Y R ^ Kr) := by
    calc _ ≤ 2 ^ (7 * h.natDegree + 1) * (2 ^ (3 * h.natDegree * Kr) * (Kr * Y R ^ Kr)) :=
          Nat.mul_le_mul_right _ (cMax_le _)
      _ = 2 ^ (7 * h.natDegree + 1 + 3 * h.natDegree * Kr) * (Kr * Y R ^ Kr) := by
          rw [pow_add, pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by
          nlinarith [Nat.zero_le (Kr * Kp * h.natDegree), Nat.zero_le (Kr * Kp), Nat.zero_le Kr,
            Nat.zero_le (Kr * h.natDegree)]))
  have hpa : ∀ F bf, inSize F bf + 2 ≤ 2 ^ (3 * h.natDegree * Kr) * (Kr * Y R ^ Kr + 2) →
      (primAlg F bf).cost O ≤
        2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * (Kp * (Kr * Y R ^ Kr + 2) ^ Kp) := by
    intro F bf hF
    calc (primAlg F bf).cost O ≤ Kp * (inSize F bf + 2) ^ Kp := hKp F bf
      _ ≤ Kp * (2 ^ (3 * h.natDegree * Kr) * (Kr * Y R ^ Kr + 2)) ^ Kp :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF _)
      _ = 2 ^ (3 * h.natDegree * Kr * Kp) * (Kp * (Kr * Y R ^ Kr + 2) ^ Kp) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by
          nlinarith [Nat.zero_le (Kr * Kp * h.natDegree), Nat.zero_le (Kr * Kp), Nat.zero_le Kr,
            Nat.zero_le (Kr * h.natDegree)]))
  unfold red12Core
  rw [Prog.cost_bind, Prog.run_ask, Prog.cost_bind]
  rw [show (O.ans (Query.approxRoots N (coordPrec N h Al)) : List (ℚ × ℚ)) =
    ansRoots O N (coordPrec N h Al) from rfl]
  dsimp only
  have hfin : 2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * G R ≤
      2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * (K * (R + 2) ^ K) :=
    Nat.mul_le_mul_left _ (hK R)
  refine le_trans ?_ hfin
  have eG : 2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * G R =
      2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * (K₀ * (R + 2) ^ K₀) +
      2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * (Bb R * Mt R) +
      2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * (Kr * Y R ^ Kr) +
      2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * (Kp * (Kr * Y R ^ Kr + 2) ^ Kp) := by
    simp only [G]; ring
  rw [eG]
  have i1 := h2e (K₀ * (R + 2) ^ K₀)
  have i2 := h2e (Bb R * Mt R)
  split
  · next hok =>
    refine le_trans (Nat.add_le_add hc1 (Nat.add_le_add hc2 (red12Fin_cost_le primAlg h N _ _ (c₂ := 2 ^ ((7 + 3 * Kr + 3 * Kr * Kp) * (h.natDegree + 1)) * (Kp * (Kr * Y R ^ Kr + 2) ^ Kp))
      (cost_findRes_le N _ h.natDegree _ (fun c' hc' => (hlab hok.1 _ (c' + 1) (by omega)).1))
      (fun F bf hres => ?_)))) ?_
    · obtain ⟨c', hc', hFb⟩ := (findRes_spec (O := O) N _ h.natDegree _).1 _ hres
      exact hpa F bf ((hlab hok.1 _ (c' + 1) (by omega)).2 F bf hFb)
    · omega
  · rw [Prog.cost_pure']
    omega

end GaloisGroups.E2E.NumberTheoryProg
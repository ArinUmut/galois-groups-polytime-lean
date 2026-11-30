import Mathlib
import GaloisGroups.E2E.CameronGalois.StructSound
import GaloisGroups.E2E.CameronGalois.CostUtil

/-!
# The cost of `structProg` (Theorem 3.8, cost, for one structure)

* `cost_optBind_le`, `cost_bind_le`, `cost_tagSome`: cost of the sequencing combinators.
* `cost_structProg_le_of`: the cost of `structProg` is at most the sum of the bounds of its calls
  (the three searches, the two queries `factorQ`, the two orbit calls, the three Landau calls).
-/

namespace GaloisGroups

open Polynomial Equiv E2E

theorem cost_optBind_le {α β : Type} {O : GOracle} {p : GProg (Option α)}
    {k : α → GProg (Option β)} {c₁ c₂ : ℕ} (h₁ : p.cost O ≤ c₁)
    (h₂ : ∀ x, p.run O = some x → (k x).cost O ≤ c₂) : (optBind p k).cost O ≤ c₁ + c₂ := by
  unfold optBind
  rw [Prog.cost_bind]
  cases h : p.run O with
  | none => simp only [Prog.cost_pure']; omega
  | some x => have := h₂ x h; simp only; omega

theorem cost_bind_le {α β : Type} {O : GOracle} {p : GProg α} {k : α → GProg β} {c₁ c₂ : ℕ}
    (h₁ : p.cost O ≤ c₁) (h₂ : (k (p.run O)).cost O ≤ c₂) : (p >>= k).cost O ≤ c₁ + c₂ := by
  rw [Prog.cost_bind]
  omega

theorem cost_tagSome {α β : Type} (O : GOracle) (x : α) (p : GProg (Option β)) :
    (tagSome x p).cost O = p.cost O := by
  simp [tagSome]

variable {f : ℤ[X]} {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)
  (progT : TupProg) (progR : ResProg) (progL : LanProg) (a : List (ℚ × ℚ)) (O : GOracle)

/-- The search for `c₀`. -/
abbrev thetaLoop : GProg (Option (ℕ × ℤ[X] × List (ℚ × ℚ))) :=
  firstSomeM (fun c₀ => tagSome c₀ (progR f a (S.r * S.m) (thetaSLP S c₀)))
    (List.range (2 * f.natDegree * (S.r * S.m).choose 2 + 2))

/-- The search for `c₁`. -/
abbrev etaLoop (c₀ : ℕ) : GProg (Option (ℕ × ℤ[X] × List (ℚ × ℚ))) :=
  firstSomeM (fun c₁ => tagSome c₁ (progR f a S.r (etaSLP S c₀ c₁)))
    (List.range (2 * S.m * S.r.choose 2 + 2))

/-- The search for `λ`. -/
abbrev uLoop (c₀ c₁ : ℕ) : GProg (Option (ℤ[X] × List (ℚ × ℚ))) :=
  firstSomeM (fun l : ℕ => progR f a (S.r * 2) (uSLP S c₀ c₁ l))
    (List.range ((2 * S.r) ^ 2 + 1))

/-- **The cost of `structProg` is at most the sum of the costs of its calls.** -/
theorem cost_structProg_le_of (Cθ Cη Fθ Fη Tθ Lη Lθ CU LU : ℕ)
    (h1 : (thetaLoop S progR a).cost O ≤ Cθ)
    (hθ : ∀ c₀ H b, (thetaLoop S progR a).run O = some (c₀, H, b) →
      (etaLoop S progR a c₀).cost O ≤ Cη ∧ O.cost (.factorQ H) ≤ Fθ ∧
      (progT H b (tA S.m)).cost O ≤ Tθ ∧ (progT H b 5).cost O ≤ Tθ ∧
      (∀ x, (landauCap progL S.r.factorial H b x).cost O ≤ Lθ) ∧
      ∀ c₁ Hη bη, (etaLoop S progR a c₀).run O = some (c₁, Hη, bη) →
        O.cost (.factorQ Hη) ≤ Fη ∧ (progL Hη bη S.r.factorial).cost O ≤ Lη ∧
        (uLoop S progR a c₀ c₁).cost O ≤ CU ∧
        ∀ U bU, (uLoop S progR a c₀ c₁).run O = some (U, bU) →
          (progL U bU (2 ^ S.r * S.r.factorial)).cost O ≤ LU) :
    (structProg S progT progR progL a).cost O ≤
      Cθ + (Cη + (Fθ + (Fη + (Tθ + (Tθ + (Lη + (Lθ + (CU + (LU + 0))))))))) := by
  unfold structProg
  refine cost_optBind_le h1 fun x h0 => ?_
  obtain ⟨c₀, H, b⟩ := x
  obtain ⟨hη, hF, hT1, hT2, hcap, hrest⟩ := hθ c₀ H b h0
  try dsimp only
  refine cost_optBind_le hη fun y h1' => ?_
  obtain ⟨c₁, Hη, bη⟩ := y
  obtain ⟨hFη, hLη, hU, hLU⟩ := hrest c₁ Hη bη h1'
  try dsimp only
  refine cost_bind_le (by rw [cost_askFactorQ]; exact hF) ?_
  refine cost_bind_le (by rw [cost_askFactorQ]; exact hFη) ?_
  refine cost_bind_le hT1 ?_
  refine cost_bind_le hT2 ?_
  try dsimp only
  split_ifs
  · refine cost_optBind_le hLη fun gη _ => ?_
    refine cost_bind_le (hcap _) ?_
    try dsimp only
    split
    · refine cost_optBind_le hU fun z hz => ?_
      obtain ⟨U, bU⟩ := z
      try dsimp only
      refine cost_optBind_le (hLU U bU hz) fun _ _ => ?_
      simp
    · simp
  · simp


/-! ### The bound for one structure -/

/-- The bound `B = 4 T^5` on `n` and the parameters `c₀, c₁, λ`. -/
def Bp (T : ℕ) : ℕ := 4 * T ^ 5

/-- The argument of the labelled-resolvent bound for `θ̂`. -/
def Aθ (T : ℕ) : ℕ := T + T + T * T + T * T * (54 * Bp T ^ 4)

/-- The argument of the labelled-resolvent bound for `η̂`. -/
def Aη (T : ℕ) : ℕ := T + T + T + T * (260 * Bp T ^ 7)

/-- The argument of the labelled-resolvent bound for `û`. -/
def Au (T : ℕ) : ℕ := T + T + T * 2 + T * 2 * (400 * Bp T ^ 7)

/-- The bound on the cost of `structProg`, in `T = inSize f a + 2^r r! + 2`. -/
def PhiS (KR KL KT K0 T : ℕ) : ℕ :=
  (2 * T ^ 5 + 2) * cbd KR (Aθ T) + ((2 * T ^ 3 + 2) * cbd KR (Aη T) +
  (cbd K0 (cbd KR (Aθ T)) + (cbd K0 (cbd KR (Aη T)) +
  (cbd KT ((cbd KR (Aθ T) + 1) ^ 6 + cbd KR (Aθ T)) +
  (cbd KT ((cbd KR (Aθ T) + 1) ^ 6 + cbd KR (Aθ T)) +
  (cbd KL (T + cbd KR (Aη T)) + (cbd KL (T + cbd KR (Aθ T)) +
  ((4 * T ^ 2 + 1) * cbd KR (Au T) + (cbd KL (T + cbd KR (Au T)) + 0)))))))))

theorem pow_le_succ_pow_six {x y t : ℕ} (ht : t ≤ 6) (h : x ≤ y) : x ^ t ≤ (y + 1) ^ 6 :=
  calc x ^ t ≤ (x + 1) ^ t := Nat.pow_le_pow_left (by omega) t
    _ ≤ (x + 1) ^ 6 := Nat.pow_le_pow_right (by omega) ht
    _ ≤ (y + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6

theorem tA_le (m : ℕ) : tA m ≤ 6 := by
  unfold tA
  split_ifs <;> omega

/-- **The cost of `structProg`** on a structure with `1 ≤ k`, `2k < m`, `m ≥ 5`, `r ≥ 1`, from the
cost and output-size bounds of the subroutines and of the queries. -/
theorem cost_structProg_le {O : GOracle} {progT : TupProg} {progR : ResProg} {progL : LanProg}
    {KR KL KT K0 : ℕ}
    (hRK : ∀ (g : ℤ[X]) b N (E : Fin N → SLP g.natDegree) H c, (progR g b N E).run O = some (H, c) →
      polySize H + approxListSize c ≤
        KR * (g.natDegree + inSize g b + N + ∑ j, slpMeasure (E j) + 2) ^ KR)
    (hRc : ∀ (g : ℤ[X]) b N (E : Fin N → SLP g.natDegree), (progR g b N E).cost O ≤
      KR * (g.natDegree + inSize g b + N + ∑ j, slpMeasure (E j) + 2) ^ KR)
    (hLc : ∀ g b c, (progL g b c).cost O ≤ KL * (c + inSize g b + 2) ^ KL)
    (hTc : ∀ t ≤ 6, ∀ g b, (progT g b t).cost O ≤ KT * (g.natDegree ^ t + inSize g b + 2) ^ KT)
    (h0 : ∀ q, O.cost q ≤ K0 * (q.size + 2) ^ K0)
    {f : ℤ[X]} {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ) (a : List (ℚ × ℚ))
    (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) (hr : 0 < S.r) :
    (structProg S progT progR progL a).cost O ≤
      PhiS KR KL KT K0 (inSize f a + 2 ^ S.r * S.r.factorial + 2) := by
  set T := inSize f a + 2 ^ S.r * S.r.factorial + 2 with hT
  have hin := inSize_ge f a
  have hrn := r_le_card hk hm h5 hr
  have hmn := m_le_card hk hm h5 hr
  have h2r : 1 ≤ 2 ^ S.r := Nat.one_le_two_pow
  have hfacT : S.r.factorial ≤ T := by
    have := Nat.le_mul_of_pos_left S.r.factorial h2r
    omega
  have h2facT : 2 ^ S.r * S.r.factorial ≤ T := by omega
  have hT1 : 1 ≤ T := by omega
  have hnT : f.natDegree ≤ T := by omega
  have hrT : S.r ≤ T := by omega
  have hmT : S.m ≤ T := by omega
  have hT5 : T ≤ T ^ 5 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT35 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT25 : T ^ 2 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hB1 : 1 ≤ Bp T := by unfold Bp; omega
  have hBn : f.natDegree ≤ Bp T := by unfold Bp; omega
  have hBm : S.m ≤ Bp T := by unfold Bp; omega
  -- the lengths of the searches
  have hL0 : 2 * f.natDegree * (S.r * S.m).choose 2 + 2 ≤ 2 * T ^ 5 + 2 := by
    have h1 : (S.r * S.m).choose 2 ≤ (T * T) ^ 2 :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.mul_le_mul hrT hmT) 2)
    have h2 : 2 * f.natDegree * (S.r * S.m).choose 2 ≤ 2 * T * (T * T) ^ 2 :=
      Nat.mul_le_mul (by omega) h1
    have h3 : 2 * T * (T * T) ^ 2 = 2 * T ^ 5 := by ring
    omega
  have hL1 : 2 * S.m * S.r.choose 2 + 2 ≤ 2 * T ^ 3 + 2 := by
    have h1 : S.r.choose 2 ≤ T ^ 2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hrT 2)
    have h2 : 2 * S.m * S.r.choose 2 ≤ 2 * T * T ^ 2 := Nat.mul_le_mul (by omega) h1
    have h3 : 2 * T * T ^ 2 = 2 * T ^ 3 := by ring
    omega
  have hL2 : (2 * S.r) ^ 2 + 1 ≤ 4 * T ^ 2 + 1 := by
    have h1 : (2 * S.r) ^ 2 ≤ (2 * T) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * T) ^ 2 = 4 * T ^ 2 := by ring
    omega
  -- the arguments of the labelled-resolvent bounds
  have hθarg : ∀ c₀, c₀ ≤ Bp T → f.natDegree + inSize f a + S.r * S.m +
      ∑ j, slpMeasure (thetaSLP S c₀ j) ≤ Aθ T := by
    intro c₀ hc
    have h1 := sum_slpMeasure_thetaSLP_le S hB1 hBn hc
    have h2 : S.r * S.m ≤ T * T := Nat.mul_le_mul hrT hmT
    have h3 := Nat.mul_le_mul_right (54 * Bp T ^ 4) h2
    unfold Aθ
    omega
  have hηarg : ∀ c₀ c₁, c₀ ≤ Bp T → c₁ ≤ Bp T → f.natDegree + inSize f a + S.r +
      ∑ c, slpMeasure (etaSLP S c₀ c₁ c) ≤ Aη T := by
    intro c₀ c₁ hc hc'
    have h1 := sum_slpMeasure_etaSLP_le S hB1 hBn hc hc' hBm
    have h3 := Nat.mul_le_mul_right (260 * Bp T ^ 7) hrT
    unfold Aη
    omega
  have huarg : ∀ c₀ c₁ (l : ℕ), c₀ ≤ Bp T → c₁ ≤ Bp T → l ≤ Bp T →
      f.natDegree + inSize f a + S.r * 2 + ∑ j, slpMeasure (uSLP S c₀ c₁ l j) ≤ Au T := by
    intro c₀ c₁ l hc hc' hl
    have h1 := sum_slpMeasure_uSLP_le S hB1 hBn hc hc' (l := (l : ℤ))
      (by rw [Int.natAbs_natCast]; exact hl) hBm
    have h2 : S.r * 2 ≤ T * 2 := Nat.mul_le_mul_right 2 hrT
    have h3 := Nat.mul_le_mul_right (400 * Bp T ^ 7) h2
    unfold Au
    omega
  -- the answers of the searches
  have hθrun : ∀ c₀ H b, (thetaLoop S progR a).run O = some (c₀, H, b) →
      c₀ ≤ Bp T ∧ polySize H + approxListSize b ≤ cbd KR (Aθ T) := by
    intro c₀ H b h
    obtain ⟨c₀', hmem, h'⟩ := firstSomeM_eq_some h
    obtain ⟨rfl, hrun⟩ := tagSome_eq_some h'
    have hc : c₀ ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
    exact ⟨hc, (hRK _ _ _ _ _ _ hrun).trans (cbd_mono KR (hθarg c₀ hc))⟩
  have hηrun : ∀ c₀, c₀ ≤ Bp T → ∀ c₁ Hη bη, (etaLoop S progR a c₀).run O = some (c₁, Hη, bη) →
      c₁ ≤ Bp T ∧ polySize Hη + approxListSize bη ≤ cbd KR (Aη T) := by
    intro c₀ hc₀ c₁ Hη bη h
    obtain ⟨c₁', hmem, h'⟩ := firstSomeM_eq_some h
    obtain ⟨rfl, hrun⟩ := tagSome_eq_some h'
    have hc : c₁ ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
    exact ⟨hc, (hRK _ _ _ _ _ _ hrun).trans (cbd_mono KR (hηarg c₀ c₁ hc₀ hc))⟩
  have hUrun : ∀ c₀ c₁, c₀ ≤ Bp T → c₁ ≤ Bp T → ∀ U bU,
      (uLoop S progR a c₀ c₁).run O = some (U, bU) →
      polySize U + approxListSize bU ≤ cbd KR (Au T) := by
    intro c₀ c₁ hc₀ hc₁ U bU h
    obtain ⟨l, hmem, hrun⟩ := firstSomeM_eq_some h
    have hl : l ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
    exact (hRK _ _ _ _ _ _ hrun).trans (cbd_mono KR (huarg c₀ c₁ l hc₀ hc₁ hl))
  -- the costs of the searches
  have hcθ : (thetaLoop S progR a).cost O ≤ (2 * T ^ 5 + 2) * cbd KR (Aθ T) := by
    refine (cost_firstSomeM_le O _ _ (c := cbd KR (Aθ T)) fun c₀ hmem => ?_).trans ?_
    · rw [cost_tagSome]
      have hc : c₀ ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
      exact (hRc _ _ _ _).trans (cbd_mono KR (hθarg c₀ hc))
    · rw [List.length_range]
      exact Nat.mul_le_mul_right _ hL0
  have hcη : ∀ c₀, c₀ ≤ Bp T →
      (etaLoop S progR a c₀).cost O ≤ (2 * T ^ 3 + 2) * cbd KR (Aη T) := by
    intro c₀ hc₀
    refine (cost_firstSomeM_le O _ _ (c := cbd KR (Aη T)) fun c₁ hmem => ?_).trans ?_
    · rw [cost_tagSome]
      have hc : c₁ ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
      exact (hRc _ _ _ _).trans (cbd_mono KR (hηarg c₀ c₁ hc₀ hc))
    · rw [List.length_range]
      exact Nat.mul_le_mul_right _ hL1
  have hcU : ∀ c₀ c₁, c₀ ≤ Bp T → c₁ ≤ Bp T →
      (uLoop S progR a c₀ c₁).cost O ≤ (4 * T ^ 2 + 1) * cbd KR (Au T) := by
    intro c₀ c₁ hc₀ hc₁
    refine (cost_firstSomeM_le O _ _ (c := cbd KR (Au T)) fun l hmem => ?_).trans ?_
    · have hl : l ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
      exact (hRc _ _ _ _).trans (cbd_mono KR (huarg c₀ c₁ l hc₀ hc₁ hl))
    · rw [List.length_range]
      exact Nat.mul_le_mul_right _ hL2
  -- the assembly
  unfold PhiS
  refine cost_structProg_le_of S progT progR progL a O _ _ _ _ _ _ _ _ _ hcθ
    fun c₀ H b hθ => ?_
  obtain ⟨hc₀, hHsz⟩ := hθrun c₀ H b hθ
  have hpH := polySize_ge H
  refine ⟨hcη c₀ hc₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h0 _).trans (cbd_mono K0 (by show polySize H ≤ _; omega))
  · refine (hTc _ (tA_le S.m) H b).trans (cbd_mono KT ?_)
    have := pow_le_succ_pow_six (tA_le S.m) (show H.natDegree ≤ cbd KR (Aθ T) by omega)
    unfold inSize
    omega
  · refine (hTc 5 (by norm_num) H b).trans (cbd_mono KT ?_)
    have := pow_le_succ_pow_six (by norm_num : 5 ≤ 6)
      (show H.natDegree ≤ cbd KR (Aθ T) by omega)
    unfold inSize
    omega
  · intro x
    unfold landauCap
    refine (hLc H b _).trans (cbd_mono KL ?_)
    have := min_le_right x S.r.factorial
    unfold inSize
    omega
  · intro c₁ Hη bη hη
    obtain ⟨hc₁, hHηsz⟩ := hηrun c₀ hc₀ c₁ Hη bη hη
    refine ⟨(h0 _).trans (cbd_mono K0 (by show polySize Hη ≤ _; omega)), ?_, hcU c₀ c₁ hc₀ hc₁,
      fun U bU hU => ?_⟩
    · refine (hLc Hη bη _).trans (cbd_mono KL ?_)
      unfold inSize
      omega
    · have := hUrun c₀ c₁ hc₀ hc₁ U bU hU
      refine (hLc U bU _).trans (cbd_mono KL ?_)
      unfold inSize
      omega

/-- **The bound is polynomial** in `T`. -/
theorem isPolyB_PhiS (KR KL KT K0 : ℕ) : IsPolyB (PhiS KR KL KT K0) := by
  have hB : IsPolyB Bp := ((IsPolyB.const 4).mul (IsPolyB.id.pow 5)).of_le fun _ _ => le_rfl
  have hAθ : IsPolyB Aθ := ((((IsPolyB.id.add IsPolyB.id).add (IsPolyB.id.mul IsPolyB.id)).add
    ((IsPolyB.id.mul IsPolyB.id).mul ((IsPolyB.const 54).mul (hB.pow 4))))).of_le
      fun _ _ => le_rfl
  have hAη : IsPolyB Aη := (((IsPolyB.id.add IsPolyB.id).add IsPolyB.id).add
    (IsPolyB.id.mul ((IsPolyB.const 260).mul (hB.pow 7)))).of_le fun _ _ => le_rfl
  have hAu : IsPolyB Au := (((IsPolyB.id.add IsPolyB.id).add (IsPolyB.id.mul (IsPolyB.const 2))).add
    ((IsPolyB.id.mul (IsPolyB.const 2)).mul ((IsPolyB.const 400).mul (hB.pow 7)))).of_le
      fun _ _ => le_rfl
  have hRθ := hAθ.cbd KR
  have hRη := hAη.cbd KR
  have hRu := hAu.cbd KR
  have hP5 : IsPolyB fun T => 2 * T ^ 5 + 2 :=
    ((IsPolyB.const 2).mul (IsPolyB.id.pow 5)).add (IsPolyB.const 2)
  have hP3 : IsPolyB fun T => 2 * T ^ 3 + 2 :=
    ((IsPolyB.const 2).mul (IsPolyB.id.pow 3)).add (IsPolyB.const 2)
  have hP2 : IsPolyB fun T => 4 * T ^ 2 + 1 :=
    ((IsPolyB.const 4).mul (IsPolyB.id.pow 2)).add (IsPolyB.const 1)
  have hTθ : IsPolyB fun T => cbd KT ((cbd KR (Aθ T) + 1) ^ 6 + cbd KR (Aθ T)) :=
    (((hRθ.add (IsPolyB.const 1)).pow 6).add hRθ).cbd KT
  have hLη : IsPolyB fun T => cbd KL (T + cbd KR (Aη T)) := (IsPolyB.id.add hRη).cbd KL
  have hLθ : IsPolyB fun T => cbd KL (T + cbd KR (Aθ T)) := (IsPolyB.id.add hRθ).cbd KL
  have hLu : IsPolyB fun T => cbd KL (T + cbd KR (Au T)) := (IsPolyB.id.add hRu).cbd KL
  exact ((hP5.mul hRθ).add ((hP3.mul hRη).add ((hRθ.cbd K0).add ((hRη.cbd K0).add (hTθ.add
    (hTθ.add (hLη.add (hLθ.add ((hP2.mul hRu).add (hLu.add (IsPolyB.const 0))))))))))).of_le
      fun _ _ => le_rfl

end GaloisGroups
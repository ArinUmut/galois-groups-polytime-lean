import Mathlib
import GaloisGroups.E2E.Core.Match

/-!
# Approximations of the labelled roots to any precision

`labApproxP f a P` asks for approximations of the roots of `f` to `P' ≥ P` bits and assigns to
each input point `a_i` the nearest returned approximation. When `a` labels the roots by `ℓ`
(`GoodInput f a ℓ`), the `i`-th output is within `2^{-P}` of `ℓ i` (`labApprox_spec`): the
precision `P' = matchPrec f a P` exceeds the exponent of the matching margin (`dist_margin`).
The cost is polynomial in `size f + size a + P` (`labApprox_cost`) under `Level0Spec` and the
answer-size hypothesis `AnsSizeBound`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

/-- The precision used for matching. -/
def matchPrec (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ) : ℕ :=
  max P (matchExp f.natDegree (inSize f a + 2) + 2)

/-- Root approximations as a program.

Uncharged local steps: none (one query). -/
def approxP (f : ℤ[X]) (P : ℕ) : GProg (List (ℚ × ℚ)) := ask (.approxRoots f P)

/-- **Labelled approximations.**

Uncharged local steps:
* `matchPrec f a P`: arithmetic on the sizes of the inputs, charged by `stepsP (inSize f a)`;
* the nearest-point search is charged by the queries of `nearestP`. -/
def labApproxP (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ) : GProg (List (ℚ × ℚ)) := do
  stepsP (inSize f a)
  let b ← approxP f (matchPrec f a P)
  a.mapM fun z => nearestP z b

variable {O : GOracle}

theorem run_labApproxP (hO : Level0Spec O) (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ) :
    (labApproxP f a P).run O = a.map fun z => nearest z (ansRoots O f (matchPrec f a P)) := by
  simp only [labApproxP, Prog.run_bind]
  rw [Prog.run_mapM]
  congr 1
  funext z
  rw [run_nearestP hO]
  rfl

theorem approxSize_le_of_mem {a : List (ℚ × ℚ)} {z : ℚ × ℚ} (hz : z ∈ a) :
    approxSize z ≤ approxListSize a := by
  unfold approxListSize
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := approxSize) hz)
  omega

theorem one_le_approxSize (z : ℚ × ℚ) : 1 ≤ approxSize z := by
  unfold approxSize ratSize bitLen; omega

theorem length_le_approxListSize (a : List (ℚ × ℚ)) : a.length ≤ approxListSize a := by
  unfold approxListSize
  induction a with
  | nil => simp
  | cons z a ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := one_le_approxSize z
    omega

/-- The input conditions without irreducibility: `f` monic and separable over `ℚ`, with labels
`ℓ` given by the approximations `a`. -/
def SepInput (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) : Prop :=
  f.Monic ∧ (fQ f).Separable ∧ LabelledBy (fQ f) a ℓ

theorem GoodInput.sepInput {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) : SepInput f a ℓ :=
  ⟨hg.1, (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable, hg.2.2⟩

/-- **Correctness of the labelled approximations**, for monic separable `f`. -/
theorem labApprox_spec' (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hs : SepInput f a ℓ) (P : ℕ) :
    ((labApproxP f a P).run O).length = f.natDegree ∧
      ∀ i : Fin f.natDegree,
        ‖toC (((labApproxP f a P).run O).getD i (0, 0)) - ℓ i‖ < (2 : ℝ) ^ (-(P : ℤ)) := by
  obtain ⟨hm, hsep, hlen, hlab⟩ := hs
  rw [run_labApproxP hO]
  refine ⟨by rw [List.length_map, hlen], fun i => ?_⟩
  set P' := matchPrec f a P
  set b := ansRoots O f P' with hb
  have hpan := hO.pan f P' hm hsep
  rw [← hb] at hpan
  obtain ⟨ℓ', hℓ'⟩ := hpan
  set ε : ℝ := (2 : ℝ) ^ (-(P' : ℤ))
  have hi : (i : ℕ) < a.length := by rw [hlen]; exact i.2
  set z := a.getD i (0, 0) with hzdef
  have hzmem : z ∈ a := by
    rw [hzdef, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hget : (a.map fun z => nearest z b).getD i (0, 0) = nearest z b := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map, hzdef,
      List.getD_eq_getElem _ _ hi]
  rw [hget]
  -- the nearest approximation is one of the returned points
  have hbne : b ≠ [] := by
    intro h
    have : Fintype.card (Fin b.length) = Fintype.card ((fQ f).rootSet ℂ) := Fintype.card_congr ℓ'
    rw [h, Fintype.card_fin, List.length_nil] at this
    have hn : 0 < f.natDegree := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    have hpos := (ℓ ⟨0, hn⟩).2
    have : IsEmpty ((fQ f).rootSet ℂ) := Fintype.card_eq_zero_iff.1 this.symm
    exact this.false ⟨_, hpos⟩
  obtain ⟨w, ws, hbws⟩ := List.exists_cons_of_ne_nil hbne
  have hrmem : nearest z b ∈ b := by rw [hbws]; exact nearest_mem z w ws
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hrmem
  set k₀ := ℓ'.symm (ℓ i)
  have hmin := nearest_le z b (b.get k₀) (List.get_mem b k₀)
  rw [distSq_le_iff] at hmin
  have hεk := hℓ' k
  have hεk₀ := hℓ' k₀
  rw [Equiv.apply_symm_apply] at hεk₀
  have hP' : P ≤ P' := le_max_left _ _
  have hεP : ε ≤ (2 : ℝ) ^ (-(P : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  by_cases hki : ℓ' k = ℓ i
  · rw [← hk, ← hki]
    exact lt_of_lt_of_le hεk hεP
  · exfalso
    set j := ℓ.symm (ℓ' k)
    have hj : ℓ j = ℓ' k := ℓ.apply_symm_apply _
    have hji : i ≠ j := fun h => hki (by rw [← hj, ← h])
    have hlt := hlab i j hji
    rw [← hzdef] at hlt
    have hmarg := dist_margin hm hsep z (ℓ i).2 (ℓ j).2 hlt
      (T := inSize f a + 2) (by unfold inSize; have := approxSize_le_of_mem hzmem; omega)
    rw [hj] at hmarg
    -- `2ε` is below the margin
    have hE : (2 : ℝ) * ε < ((2 : ℝ) ^ matchExp f.natDegree (inSize f a + 2))⁻¹ := by
      have hP2 : matchExp f.natDegree (inSize f a + 2) + 2 ≤ P' := le_max_right _ _
      have : ε ≤ (2 : ℝ) ^ (-((matchExp f.natDegree (inSize f a + 2) + 2 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_neg, zpow_natCast, pow_add] at this
      have h4 : ((2 : ℝ) ^ matchExp f.natDegree (inSize f a + 2) * 2 ^ 2)⁻¹ =
          ((2 : ℝ) ^ matchExp f.natDegree (inSize f a + 2))⁻¹ / 4 := by
        rw [mul_inv]; norm_num; ring
      rw [h4] at this
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ matchExp f.natDegree (inSize f a + 2))⁻¹ := by positivity
      linarith
    have t1 : ‖toC z - ℓ' k‖ - ε ≤ ‖toC z - toC (b.get k)‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC z) (toC (b.get k)) (ℓ' k : ℂ)
      linarith
    have t2 : ‖toC z - toC (b.get k₀)‖ ≤ ‖toC z - ℓ i‖ + ε := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC z) (ℓ i : ℂ) (toC (b.get k₀))
      rw [norm_sub_rev (ℓ i : ℂ)] at this
      linarith
    rw [← hk] at hmin
    linarith

/-- **Correctness of the labelled approximations.** -/
theorem labApprox_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (P : ℕ) :
    ((labApproxP f a P).run O).length = f.natDegree ∧
      ∀ i : Fin f.natDegree,
        ‖toC (((labApproxP f a P).run O).getD i (0, 0)) - ℓ i‖ < (2 : ℝ) ^ (-(P : ℤ)) :=
  labApprox_spec' hO (GoodInput.sepInput hg) P

/-! ### Polynomial bounds -/

/-- `g` is bounded by a polynomial: `g X ≤ K (X + 2)^K`. -/
def PolyB (g : ℕ → ℕ) : Prop := ∃ K : ℕ, ∀ X, g X ≤ K * (X + 2) ^ K

theorem one_le_pow_add_two (X K : ℕ) : 1 ≤ (X + 2) ^ K := Nat.one_le_pow _ _ (by omega)

theorem pow_le_pow_add_two {X K K' : ℕ} (h : K ≤ K') : (X + 2) ^ K ≤ (X + 2) ^ K' :=
  Nat.pow_le_pow_right (by omega) h

theorem polyB_const (c : ℕ) : PolyB fun _ => c :=
  ⟨c, fun X => by have := one_le_pow_add_two X c; nlinarith⟩

theorem polyB_id : PolyB fun X => X := ⟨1, fun X => by simp⟩

theorem polyB_add {g h : ℕ → ℕ} (hg : PolyB g) (hh : PolyB h) : PolyB fun X => g X + h X := by
  obtain ⟨K₁, h₁⟩ := hg
  obtain ⟨K₂, h₂⟩ := hh
  refine ⟨K₁ + K₂, fun X => ?_⟩
  have e1 := pow_le_pow_add_two (X := X) (Nat.le_add_right K₁ K₂)
  have e2 := pow_le_pow_add_two (X := X) (Nat.le_add_left K₂ K₁)
  have := h₁ X
  have := h₂ X
  nlinarith

theorem polyB_mul {g h : ℕ → ℕ} (hg : PolyB g) (hh : PolyB h) : PolyB fun X => g X * h X := by
  obtain ⟨K₁, h₁⟩ := hg
  obtain ⟨K₂, h₂⟩ := hh
  refine ⟨K₁ * K₂ + K₁ + K₂, fun X => ?_⟩
  calc g X * h X ≤ (K₁ * (X + 2) ^ K₁) * (K₂ * (X + 2) ^ K₂) := Nat.mul_le_mul (h₁ X) (h₂ X)
    _ = (K₁ * K₂) * (X + 2) ^ (K₁ + K₂) := by ring
    _ ≤ (K₁ * K₂ + K₁ + K₂) * (X + 2) ^ (K₁ * K₂ + K₁ + K₂) :=
        Nat.mul_le_mul (by omega) (pow_le_pow_add_two (by omega))

theorem polyB_pow {g : ℕ → ℕ} (hg : PolyB g) (n : ℕ) : PolyB fun X => g X ^ n := by
  induction n with
  | zero => simpa using polyB_const 1
  | succ n ih => simpa [pow_succ] using polyB_mul ih hg

theorem polyB_comp {g h : ℕ → ℕ} (hh : PolyB h) (hg : PolyB g) : PolyB fun X => h (g X) := by
  obtain ⟨Kh, hh⟩ := hh
  obtain ⟨Kg, hg⟩ := hg
  refine ⟨Kh * (Kg + 2) ^ Kh + Kg * Kh, fun X => ?_⟩
  have e1 : g X + 2 ≤ (Kg + 2) * (X + 2) ^ Kg := by
    have := hg X
    have := one_le_pow_add_two X Kg
    nlinarith
  calc h (g X) ≤ Kh * (g X + 2) ^ Kh := hh _
    _ ≤ Kh * ((Kg + 2) * (X + 2) ^ Kg) ^ Kh := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e1 _)
    _ = (Kh * (Kg + 2) ^ Kh) * (X + 2) ^ (Kg * Kh) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (pow_le_pow_add_two (by omega))

theorem polyB_mono {g h : ℕ → ℕ} (hh : PolyB h) (hle : ∀ X, g X ≤ h X) : PolyB g := by
  obtain ⟨K, hK⟩ := hh
  exact ⟨K, fun X => (hle X).trans (hK X)⟩

theorem polyB_matchExp : PolyB fun X => matchExp X (X + 2) := by
  unfold matchExp
  have h1 : PolyB fun X => 4 * (X + 2) + 5 := polyB_add (polyB_mul (polyB_const 4)
    (polyB_add polyB_id (polyB_const 2))) (polyB_const 5)
  have h2 : PolyB fun X => (2 * X ^ 4 + 1) ^ 2 :=
    polyB_pow (polyB_add (polyB_mul (polyB_const 2) (polyB_pow polyB_id 4)) (polyB_const 1)) 2
  have h3 : PolyB fun X => 3 * (X + 2) + 3 := polyB_add (polyB_mul (polyB_const 3)
    (polyB_add polyB_id (polyB_const 2))) (polyB_const 3)
  have := polyB_add (polyB_mul h1 h2) h3
  refine polyB_mono this fun X => ?_
  omega

/-! ### Cost of the labelled approximations -/

theorem natDegree_le_polySize (f : ℤ[X]) : f.natDegree ≤ polySize f := by
  unfold polySize
  have : ∀ i ∈ Finset.range (f.natDegree + 1), 1 ≤ bitLen (f.coeff i) := fun i _ => by
    unfold bitLen; omega
  have := Finset.card_nsmul_le_sum _ _ 1 this
  simp at this
  omega

theorem matchExp_mono {n n' T T' : ℕ} (hn : n ≤ n') (hT : T ≤ T') :
    matchExp n T ≤ matchExp n' T' := by
  unfold matchExp
  have h1 : n ^ 4 ≤ n' ^ 4 := Nat.pow_le_pow_left hn 4
  have h2 : (2 * n ^ 4 + 1) ^ 2 ≤ (2 * n' ^ 4 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : (4 * T + 5) * (2 * n ^ 4 + 1) ^ 2 ≤ (4 * T' + 5) * (2 * n' ^ 4 + 1) ^ 2 :=
    Nat.mul_le_mul (by omega) h2
  omega

theorem matchPrec_le (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ) :
    matchPrec f a P ≤ (inSize f a + P) + matchExp (inSize f a + P) (inSize f a + P + 2) + 2 := by
  unfold matchPrec
  have hn : f.natDegree ≤ inSize f a + P := by
    have := natDegree_le_polySize f; unfold inSize; omega
  have := matchExp_mono (T := inSize f a + 2) (T' := inSize f a + P + 2) hn (by omega)
  omega

/-- **Cost of the labelled approximations.** -/
theorem labApprox_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a P, (labApproxP f a P).cost O ≤ K * (inSize f a + P + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  -- bounds as functions of `X = inSize f a + P`
  let E : ℕ → ℕ := fun X => X + matchExp X (X + 2) + 2
  let Bs : ℕ → ℕ := fun X => KA * (X + E X + 2) ^ KA
  let S : ℕ → ℕ := fun X => 1 + (X + E X) + 16 * (X + Bs X)
  let G : ℕ → ℕ := fun X => (X + 1 + X * (6 * Bs X)) * (K₀ * (S X + 2) ^ K₀)
  have hE : PolyB E := polyB_add (polyB_add polyB_id polyB_matchExp) (polyB_const 2)
  have hBs : PolyB Bs := polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE) (polyB_const 2)) KA)
  have hS : PolyB S := polyB_add (polyB_add (polyB_const 1) (polyB_add polyB_id hE))
    (polyB_mul (polyB_const 16) (polyB_add polyB_id hBs))
  have hG : PolyB G := polyB_mul (polyB_add (polyB_add polyB_id (polyB_const 1))
    (polyB_mul polyB_id (polyB_mul (polyB_const 6) hBs)))
    (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hS (polyB_const 2)) K₀))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a P => le_trans ?_ (hK (inSize f a + P))⟩
  set X := inSize f a + P with hX
  set P' := matchPrec f a P
  have hP' : P' ≤ E X := matchPrec_le f a P
  set b := ansRoots O f P' with hb
  have hbsize : approxListSize b ≤ Bs X := by
    have := hKA (.approxRoots f P')
    change approxListSize b ≤ KA * (polySize f + P' + 2) ^ KA at this
    refine this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have : polySize f ≤ X := by unfold inSize at hX; omega
    omega
  have hblen : b.length ≤ Bs X := (length_le_approxListSize b).trans hbsize
  have halen : a.length ≤ X := by
    have := length_le_approxListSize a; unfold inSize at hX; omega
  -- query count and query sizes
  have hq : (labApproxP f a P).queries O ≤ X + 1 + X * (6 * Bs X) := by
    simp only [labApproxP, Prog.queries_bind, queries_stepsP]
    change inSize f a + (1 + ((a.mapM fun z => nearestP z b).queries O + 0)) ≤ _
    have h1 := queries_mapM_le O (fun z => nearestP z b) a (c := 6 * Bs X)
      fun z _ => (queries_nearestP z b).trans (Nat.mul_le_mul_left _ hblen)
    have h2 : a.length * (6 * Bs X) ≤ X * (6 * Bs X) := Nat.mul_le_mul_right _ halen
    omega
  have hs : (labApproxP f a P).AllQ O fun q => q.size ≤ S X := by
    simp only [labApproxP, allQ_bind]
    refine ⟨allQ_mono O (fun q hq => by simp only [S]; omega) _ (allQ_stepsP O _), ?_, ?_⟩
    · change Query.size (.approxRoots f P') ≤ S X ∧ True
      refine ⟨?_, trivial⟩
      simp only [Query.size, S]
      have : polySize f ≤ X := by unfold inSize at hX; omega
      omega
    · change (a.mapM fun z => nearestP z b).AllQ O _
      rw [allQ_mapM]
      intro z hz
      refine allQ_mono O (fun q hq => ?_) _ (allQ_nearestP hO z b (W := Bs X)
        fun w hw => (approxSize_le_of_mem hw).trans hbsize)
      have := approxSize_le_of_mem hz
      have : approxListSize a ≤ X := by unfold inSize at hX; omega
      simp only [S]
      omega
  calc (labApproxP f a P).cost O ≤ (labApproxP f a P).queries O * (K₀ * (S X + 2) ^ K₀) :=
        cost_le_of_allQ_size O hK₀ _ hs
    _ ≤ G X := Nat.mul_le_mul_right _ hq

end

end GaloisGroups.E2E.Core

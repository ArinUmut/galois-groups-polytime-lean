import GaloisGroups.E2E.Primitive.WreathLift.Case2FiberAlignBase
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSLP

/-!
# Case 2 Wreath Fiber Alignment Helpers & Computable Definitions

Supporting module for `Case2FiberAlign.lean`:
1. `explicitClosure_of_card_le` and `sepBoundedSLPsP` (`_spec`, `_cost`).
2. `Case2AlignedData`, `alignCoordSLP`, `seqOptions`, `alignFibΔ`, `alignGlobPrec`,
   `alignLandauPrec`, `alignSLPMeasureSum`, `alignOneFiberP`, `case2FiberAlignP` (`#assert_computable`).
3. Separation, Horner evaluation, Landau root lifting, conjugation-alignment, and pigeonhole
   lemmas used by `case2FiberAlignP_spec`.
-/

set_option autoImplicit false
set_option maxErrors 500

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Bounded Explicit Closure & Conjugate-Closed Separation Test -/

section Helpers

lemma bitLen_natCast_le (k : ℕ) : bitLen (k : ℤ) ≤ k + 1 := by
  unfold bitLen
  have h : k.size ≤ k := Nat.size_le.2 Nat.lt_two_pow_self
  simpa using Nat.succ_le_succ h

lemma bitLen_mono_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) : bitLen a ≤ bitLen b := by
  unfold bitLen
  have hnat : a.natAbs ≤ b.natAbs := by omega
  have hs := Nat.size_le_size hnat
  omega

private lemma explicitClosureLoop_mem_finset_card_le {m : ℕ} {G : Subgroup (Perm (Fin m))}
    (L : List (Perm (Fin m))) (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ G) :
    L.length ≤ Nat.card G := by
  classical
  let imgs : Finset (Perm (Fin m)) := (Finset.univ : Finset G).map ⟨Subtype.val, Subtype.val_injective⟩
  have hin : L.toFinset ⊆ imgs := fun x hx => by
    rw [List.mem_toFinset] at hx
    exact Finset.mem_map.2 ⟨⟨x, hsub x hx⟩, Finset.mem_univ _, rfl⟩
  have hle := Finset.card_le_card hin
  rw [List.toFinset_card_of_nodup hnd, Finset.card_map, Finset.card_univ, Fintype.card_eq_nat_card] at hle
  exact hle

private lemma explicitClosureLoop_closed_of_card {m : ℕ} (fuel : ℕ)
    {G : Subgroup (Perm (Fin m))} (seeds visited : List (Perm (Fin m)))
    (hnd : visited.Nodup) (hs : ∀ s ∈ seeds, s ∈ G) (hv : ∀ v ∈ visited, v ∈ G)
    (hfuel : Nat.card G ≤ visited.length + fuel) :
    let res := explicitClosureLoop fuel seeds visited
    ∀ x ∈ res, ∀ s ∈ seeds, x * s ∈ res ∧ x * s⁻¹ ∈ res := by
  classical
  induction fuel generalizing visited with
  | zero =>
    intro res x hx s hs_mem
    have hlen_le : visited.length ≤ Nat.card G :=
      explicitClosureLoop_mem_finset_card_le visited hnd hv
    let imgs : Finset (Perm (Fin m)) := (Finset.univ : Finset G).map ⟨Subtype.val, Subtype.val_injective⟩
    have hin : visited.toFinset ⊆ imgs := fun z hz => by
      rw [List.mem_toFinset] at hz
      exact Finset.mem_map.2 ⟨⟨z, hv z hz⟩, Finset.mem_univ _, rfl⟩
    have hcard_eq : imgs.card ≤ visited.toFinset.card := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_eq_nat_card, List.toFinset_card_of_nodup hnd]
      omega
    have hfs_eq := Finset.eq_of_subset_of_card_le hin hcard_eq
    have hmem_of_G : ∀ z : Perm (Fin m), z ∈ G → z ∈ visited := fun z hz => by
      have hz_img : z ∈ imgs := Finset.mem_map.2 ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩
      rw [← hfs_eq, List.mem_toFinset] at hz_img
      exact hz_img
    simp only [res, explicitClosureLoop] at hx ⊢
    exact ⟨hmem_of_G _ (G.mul_mem (hv x hx) (hs s hs_mem)),
      hmem_of_G _ (G.mul_mem (hv x hx) (G.inv_mem (hs s hs_mem)))⟩
  | succ f ih =>
    intro res
    simp only [res, explicitClosureLoop]
    split_ifs with heq
    · have hlen : (addUniquePerm visited (visited.flatMap fun x =>
          seeds.flatMap fun s => [x * s, x * s⁻¹])).length = visited.length := by
        simpa using heq
      have hsub := addUniquePerm_subset_of_eq_length hnd _ hlen
      intro x hx s hs_mem
      refine ⟨hsub (x * s) ?_, hsub (x * s⁻¹) ?_⟩
      · exact List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨s, hs_mem, by simp⟩⟩
      · exact List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨s, hs_mem, by simp⟩⟩
    · have hnext_nd := addUniquePerm_nodup hnd
        (visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹])
      have hnext_sub : ∀ v ∈ addUniquePerm visited
          (visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹]), v ∈ G := by
        intro v hv'
        rw [addUniquePerm_mem] at hv'
        rcases hv' with hv' | hv'
        · exact hv v hv'
        · simp only [List.mem_flatMap, List.mem_cons] at hv'
          obtain ⟨u, hu, s, hs_mem, hvs⟩ := hv'
          rcases hvs with rfl | rfl | h0
          · exact G.mul_mem (hv u hu) (hs s hs_mem)
          · exact G.mul_mem (hv u hu) (G.inv_mem (hs s hs_mem))
          · cases h0
      have hge := addUniquePerm_length_ge visited
        (visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹])
      have hne : (addUniquePerm visited
          (visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹])).length ≠ visited.length :=
        fun h => heq (by simpa using h)
      have hlt : visited.length < (addUniquePerm visited
          (visited.flatMap fun x => seeds.flatMap fun s => [x * s, x * s⁻¹])).length := by omega
      exact ih _ hnext_nd hnext_sub (by omega)

/-- Exact specification of `explicitClosure cap seeds` given only `Nat.card (genGroup seeds) ≤ cap`. -/
theorem explicitClosure_of_card_le {m cap : ℕ} {G : Subgroup (Perm (Fin m))}
    {seeds : List (Perm (Fin m))} (hG : genGroup seeds = G) (hcard : Nat.card G ≤ cap) :
    let res := explicitClosure cap seeds
    ExplicitSubgroup res res ∧ res.length ≤ cap ∧ ∀ g, g ∈ res ↔ g ∈ G := by
  intro res
  have hs : ∀ s ∈ seeds, s ∈ G := fun s hs' => hG ▸ mem_genGroup_of_mem hs'
  have h1 : ∀ v ∈ ([1] : List (Perm (Fin m))), v ∈ G := fun v hv => by
    rw [List.mem_singleton.1 hv]; exact G.one_mem
  have hnd : res.Nodup := explicitClosureLoop_nodup cap seeds [1] (List.nodup_singleton 1)
  have hsub_G : ∀ x ∈ res, x ∈ G :=
    explicitClosureLoop_mem_genGroup cap seeds [1] hs h1
  have hlen_le : res.length ≤ cap :=
    (explicitClosureLoop_mem_finset_card_le res hnd hsub_G).trans hcard
  have hclosed : ∀ x ∈ res, ∀ s ∈ seeds, x * s ∈ res ∧ x * s⁻¹ ∈ res :=
    explicitClosureLoop_closed_of_card cap seeds [1] (List.nodup_singleton 1) hs h1 (by omega)
  have hone : (1 : Perm (Fin m)) ∈ res :=
    explicitClosureLoop_subset_visited cap seeds [1] 1 List.mem_cons_self
  have keyboth : ∀ w ∈ G, ∀ z ∈ res, z * w ∈ res ∧ z * w⁻¹ ∈ res := by
    intro w hw
    rw [← hG] at hw
    unfold genGroup at hw
    induction hw using Subgroup.closure_induction with
    | mem s hs' => intro z hz; exact hclosed z hz s hs'
    | one => intro z hz; simpa using hz
    | mul u v _ _ ihu ihv =>
      intro z hz
      constructor
      · rw [← mul_assoc]; exact (ihv _ (ihu z hz).1).1
      · rw [mul_inv_rev, ← mul_assoc]; exact (ihu _ (ihv z hz).2).2
    | inv u _ ihu =>
      intro z hz
      have h := ihu z hz
      exact ⟨h.2, by simpa only [inv_inv] using h.1⟩
  have hG_sub : ∀ g ∈ G, g ∈ res := fun g hg => by simpa using (keyboth g hg 1 hone).1
  refine ⟨⟨hnd, fun _ hx => hx, hone, fun x hx y hy => ?_⟩, hlen_le, fun g => ⟨hsub_G g, hG_sub g⟩⟩
  exact ⟨hG_sub _ (G.mul_mem (hsub_G x hx) (hsub_G y hy)), hG_sub _ (G.inv_mem (hsub_G x hx))⟩

/-- Certified separation test for a list `Es` using an explicit upper exponent `Δ_max` bounding
the conjugate-closed family containing `Es`. -/
def sepBoundedSLPsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M Δ_max : ℕ)
    (Es : List (SLP f.natDegree)) : GProg Bool := do
  let Δ := max Δ_max ((Es.map slpΔ).foldr max 1)
  let K := sepK f M Δ
  let P := sepPrecOf f M Δ
  let c ← labApproxP f a P
  let y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  stepsLinP ((Es.map SLP.size).sum + 1)
  let vals := Es.map fun E => E.evalApprox P y
  let θ ← powQP (1 / 4) (K + 1)
  pairCheckP θ vals

#assert_computable GaloisGroups.E2E.Primitive.sepBoundedSLPsP

theorem sepBoundedSLPsP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M Δ_max : ℕ} {Es : List (SLP f.natDegree)} {Eset : Finset ℂ}
    (hEL : ∀ e ∈ Eset, e ∈ rootField (fQ f) ℂ)
    (hEint : ∀ e ∈ Eset, IsIntegral ℤ e)
    (hEgal : ∀ σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      ∀ x : rootField (fQ f) ℂ, (x : ℂ) ∈ Eset → (σ x : ℂ) ∈ Eset)
    (hEcard : Eset.card ≤ M + 1)
    (hEB : ∀ e ∈ Eset, ‖e‖ ≤ (2 : ℝ) ^ (max Δ_max ((Es.map slpΔ).foldr max 1) * (polySize f + 2)))
    (hEmem : ∀ E ∈ Es, slpVal ℓ E ∈ Eset) :
    (sepBoundedSLPsP f a M Δ_max Es).run O = true ↔
      ∀ (i j : Fin Es.length), i ≠ j → slpVal ℓ Es[i] ≠ slpVal ℓ Es[j] := by
  simp only [sepBoundedSLPsP, Prog.run_bind, run_powQP hO, run_pairCheckP hO]
  set Δ := max Δ_max ((Es.map slpΔ).foldr max 1)
  set K := sepK f M Δ
  set P := sepPrecOf f M Δ
  set c := (labApproxP f a P).run O
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hΔle : ∀ E ∈ Es, slpΔ E ≤ Δ := fun E hE => by
    have h1 : slpΔ E ≤ (Es.map slpΔ).foldr max 0 :=
      le_foldr_max (List.mem_map.2 ⟨E, hE, rfl⟩)
    have hfold : ∀ l : List ℕ, l.foldr max 0 ≤ l.foldr max 1 := fun l => by
      induction l with
      | nil => simp
      | cons x tl ih => simp only [List.foldr_cons]; exact max_le_max_left x ih
    exact (h1.trans (hfold _)).trans (le_max_right _ _)
  have hroot : ∀ k : Fin f.natDegree, ‖(ℓ k : ℂ)‖ ≤ (2 : ℝ) ^ polySize f :=
    fun k => norm_root_le hg.1 (ℓ k).2
  obtain ⟨-, hc⟩ := labApprox_spec hO hg P
  have hxy : ∀ k : Fin f.natDegree, ‖toC (y k) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ P)⁻¹ := fun k => by
    have := (hc k).le; rwa [zpow_neg, zpow_natCast] at this
  have herr : ∀ E ∈ Es, ‖toC (E.evalApprox P y) - slpVal ℓ E‖ ≤ ((2 : ℝ) ^ (K + 3))⁻¹ := by
    intro E hE
    have hhp : slpΔ E * (polySize f + 4) ≤ P :=
      (Nat.mul_le_mul_right _ (hΔle E hE)).trans (by simp only [P, sepPrecOf]; omega)
    have h1 := slp_err E (fun k => (ℓ k : ℂ)) y hroot hxy hhp
    refine h1.trans ?_
    calc ((2 : ℝ) ^ P)⁻¹ * (2 : ℝ) ^ (slpΔ E * (polySize f + 4))
        ≤ ((2 : ℝ) ^ P)⁻¹ * (2 : ℝ) ^ (Δ * (polySize f + 4)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
            (Nat.mul_le_mul_right _ (hΔle E hE))) (by positivity)
      _ = ((2 : ℝ) ^ (K + 3))⁻¹ := by
          have hPdef : P = (K + 3) + Δ * (polySize f + 4) := rfl
          rw [hPdef, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  unfold pairOK
  constructor
  · intro h i j hij
    have h1 := h i.1 j.1 (by simp) (by simp) (Fin.val_ne_of_ne hij)
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp), List.getElem_map] at h1
    exact (distSq_gt_quarter_pow_iff hg.1 ℓ hEL hEint hEgal hEcard hEB
      (hEmem _ (List.getElem_mem _)) (hEmem _ (List.getElem_mem _))
      (herr _ (List.getElem_mem _)) (herr _ (List.getElem_mem _))).1 h1
  · intro h i j hi hj hij
    simp only [List.length_map] at hi hj
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
    exact (distSq_gt_quarter_pow_iff hg.1 ℓ hEL hEint hEgal hEcard hEB
      (hEmem _ (List.getElem_mem hi)) (hEmem _ (List.getElem_mem hj))
      (herr _ (List.getElem_mem hi)) (herr _ (List.getElem_mem hj))).2
      (h ⟨i, hi⟩ ⟨j, hj⟩ (fun hEq => hij (congrArg Fin.val hEq)))

lemma slpΔ_le_measure {n : ℕ} (E : SLP n) {X : ℕ} (h : slpMeasure E ≤ X) :
    slpΔ E ≤ (X + 1) ^ 2 * (X + 1) + 1 := by
  unfold slpΔ; unfold slpMeasure at h
  have h1 : E.size + 1 ≤ X + 1 := by omega
  have h2 : E.deg + 1 ≤ X + 1 := by omega
  have := Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) h2
  omega

theorem cost_sepBoundedSLPsP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M Δ_max : ℕ) (Es : List (SLP f.natDegree)),
      (sepBoundedSLPsP f a M Δ_max Es).cost O ≤
        K * (M + Δ_max + Es.length + (Es.map slpMeasure).sum + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let ΔB : ℕ → ℕ := fun X => max X ((X + 1) ^ 2 * (X + 1) + 1)
  let KB : ℕ → ℕ := fun X => (ΔB X * (X + 2) + 2) * (X + 1) ^ 2
  let PB : ℕ → ℕ := fun X => KB X + 3 + ΔB X * (X + 4)
  let E' : ℕ → ℕ := fun X => (X + PB X) + matchExp (X + PB X) (X + PB X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let V : ℕ → ℕ := fun X => 2 * ((X + W X + 2) * X + 2 * PB X + 4) + 6
  let QSz : ℕ → ℕ := fun X => 16 * V X + (4 * (KB X + 1) + 4)
  let G : ℕ → ℕ := fun X =>
    K₁ * (X + PB X + 2) ^ K₁ +
    (X + 1) * (K₀ * 3 ^ K₀) +
    (KB X + 1) * (K₀ * ((KB X + 2) * ratSize (1 / 4) + ratSize 1 + 2) ^ K₀) +
    (X * X * 6) * (K₀ * (QSz X + 2) ^ K₀)
  have hΔB : PolyB ΔB := polyB_mono (polyB_add polyB_id
    (polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)
      (polyB_add polyB_id (polyB_const 1))) (polyB_const 1))) fun X => by simp only [ΔB]; omega
  have hKB : PolyB KB := polyB_mul (polyB_add (polyB_mul hΔB (polyB_add polyB_id (polyB_const 2)))
    (polyB_const 2)) (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)
  have hPB : PolyB PB := polyB_add (polyB_add hKB (polyB_const 3))
    (polyB_mul hΔB (polyB_add polyB_id (polyB_const 4)))
  have hXP : PolyB fun X => X + PB X := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hV : PolyB V := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul (polyB_add (polyB_add polyB_id hW) (polyB_const 2)) polyB_id)
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))) (polyB_const 6)
  have hQSz : PolyB QSz := polyB_add (polyB_mul (polyB_const 16) hV)
    (polyB_add (polyB_mul (polyB_const 4) (polyB_add hKB (polyB_const 1))) (polyB_const 4))
  have hG : PolyB G := polyB_add (polyB_add (polyB_add
    (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add hXP (polyB_const 2)) K₁))
    (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))))
    (polyB_mul (polyB_add hKB (polyB_const 1)) (polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_add hKB (polyB_const 2))
        (polyB_const (ratSize (1 / 4)))) (polyB_const (ratSize 1))) (polyB_const 2)) K₀))))
    (polyB_mul (polyB_mul (polyB_mul polyB_id polyB_id) (polyB_const 6)) (polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add hQSz (polyB_const 2)) K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a M Δ_max Es => ?_⟩
  set X := M + Δ_max + Es.length + (Es.map slpMeasure).sum + inSize f a
  have hKX := hK X
  have hps : polySize f ≤ X := by dsimp only [X, inSize]; omega
  have hmemX : ∀ E ∈ Es, E.size ≤ X ∧ E.deg ≤ X := fun E hE => by
    have h1 : slpMeasure E ≤ (Es.map slpMeasure).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hE)
    dsimp only [X, slpMeasure] at h1 ⊢; omega
  have hΔle : max Δ_max ((Es.map slpΔ).foldr max 1) ≤ ΔB X := by
    have haux : ∀ l : List (SLP f.natDegree), (∀ E ∈ l, slpMeasure E ≤ X) →
        (l.map slpΔ).foldr max 1 ≤ (X + 1) ^ 2 * (X + 1) + 1 := fun l hl => by
      induction l with
      | nil => simp
      | cons E tl ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (slpΔ_le_measure E (hl E List.mem_cons_self))
          (ih fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ))
    have hf : (Es.map slpΔ).foldr max 1 ≤ (X + 1) ^ 2 * (X + 1) + 1 :=
      haux Es fun E hE => (List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hE)).trans (by omega)
    exact max_le (by dsimp only [ΔB]; omega) (hf.trans (le_max_right _ _))
  set Δ := max Δ_max ((Es.map slpΔ).foldr max 1)
  have hKle : sepK f M Δ ≤ KB X := by
    unfold sepK; simp only [KB]
    exact Nat.mul_le_mul (by have := Nat.mul_le_mul hΔle (by omega : polySize f + 2 ≤ X + 2); omega)
      (Nat.pow_le_pow_left (by omega) 2)
  have hPle : sepPrecOf f M Δ ≤ PB X := by
    unfold sepPrecOf; simp only [PB]
    have := Nat.mul_le_mul hΔle (by omega : polySize f + 4 ≤ X + 4); omega
  set P := sepPrecOf f M Δ
  set c := (labApproxP f a P).run O
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hP' : matchPrec f a P ≤ E' X := by
    have h1 := matchPrec_le f a P
    have h2 := matchExp_mono (n := inSize f a + P) (n' := X + PB X)
      (T := inSize f a + P + 2) (T' := X + PB X + 2) (by omega) (by omega)
    simp only [E']; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := fun w hw => by
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f (matchPrec f a P))
      change approxListSize (ansRoots O f (matchPrec f a P)) ≤ KA * (polySize f + matchPrec f a P + 2) ^ KA at h2
      have h3 : KA * (polySize f + matchPrec f a P + 2) ^ KA ≤ KA * (X + E' X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  have hy : ∀ i, approxSize (y i) ≤ W X := fun i =>
    (approxSize_getD_le hcw i).trans (by simp only [W]; omega)
  have hval_sz : ∀ k : ℕ, approxSize ((Es.map fun E => E.evalApprox P y).getD k (0, 0)) ≤ V X := fun k => by
    by_cases hk : k < Es.length
    · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map]
      have ⟨hEs, hEd⟩ := hmemX Es[k] (List.getElem_mem hk)
      have hcs := cSmall_evalApprox Es[k] P y hy hEs hEd
      have hD0 : 0 < 2 ^ P := by positivity
      have hDd : 2 ^ P ≤ 2 ^ PB X := Nat.pow_le_pow_right (by norm_num) hPle
      have h1 := ratSize_le_of_small hD0 hDd hcs.1
      have h2 := ratSize_le_of_small hD0 hDd hcs.2
      unfold approxSize; simp only [V]; omega
    · rw [List.getD_eq_default _ _ (by simp; omega), approxSize_zero]; simp only [V]; omega
  simp only [sepBoundedSLPsP, Prog.cost_bind, run_powQP hO]
  have hc1 : (labApproxP f a P).cost O ≤ K₁ * (X + PB X + 2) ^ K₁ :=
    (hK₁ f a P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hc2 : (stepsLinP ((Es.map SLP.size).sum + 1)).cost O ≤ (X + 1) * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have hsum : (Es.map SLP.size).sum ≤ (Es.map slpMeasure).sum :=
      List.sum_le_sum fun Q _ => by unfold slpMeasure; omega
    omega
  have hc3 : (powQP (1 / 4) (sepK f M Δ + 1)).cost O ≤
      (KB X + 1) * (K₀ * ((KB X + 2) * ratSize (1 / 4) + ratSize 1 + 2) ^ K₀) := by
    refine (cost_powQP hO hK₀ (1 / 4) _).trans ?_
    refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left ?_ K₀))
    have := Nat.mul_le_mul_right (ratSize (1 / 4)) (by omega : sepK f M Δ + 1 + 1 ≤ KB X + 2)
    omega
  have hc4 : (pairCheckP ((1 / 4) ^ (sepK f M Δ + 1)) (Es.map fun E => E.evalApprox P y)).cost O ≤
      (X * X * 6) * (K₀ * (QSz X + 2) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ (S := QSz X) _ ?_).trans ?_
    · refine allQ_mono O (fun q hq => ?_) _ (allQ_pairCheckP hO _ _ (W := V X) hval_sz)
      have hq4 := ratSize_quarter_pow (sepK f M Δ + 1)
      simp only [QSz]; omega
    · refine Nat.mul_le_mul ?_ le_rfl
      refine (queries_pairCheckP _ _).trans ?_
      rw [List.length_map]
      exact Nat.mul_le_mul_right 6 (Nat.mul_le_mul (by omega) (by omega))
  refine le_trans ?_ hKX
  change (labApproxP f a P).cost O + ((stepsLinP ((Es.map SLP.size).sum + 1)).cost O +
    ((powQP (1 / 4) (sepK f M Δ + 1)).cost O +
      (pairCheckP ((1 / 4) ^ (sepK f M Δ + 1)) (Es.map fun E => E.evalApprox P y)).cost O)) ≤ G X
  simp only [G]; omega

end Helpers

/-! ## 2. Computable Fiber Alignment Algorithm (`case2FiberAlignP`) -/

section Algorithm

/-- Output of `case2FiberAlignP`: per-block alignment `piAlign` (`piAlign c₀ = 1`),
`H₀` generators and explicit elements `H0_els`, descending chief series `chief`, and
separating parameter `sepT` for `hornerSanSLP sepT`. -/
structure Case2AlignedData (l m : ℕ) : Type where
  piAlign : Fin l → Perm (Fin m)
  H0_gens : List (Perm (Fin m))
  H0_els : List (Perm (Fin m))
  chief : List (ExplicitChiefStep m)
  sepT : ℤ

/-- Coordinate SLPs after aligning each fiber `c` by `piAlign c : Perm (Fin m)`. -/
def alignCoordSLP {n l m : ℕ} (coordSLP : Fin l → Fin m → SLP n)
    (piAlign : Fin l → Perm (Fin m)) (c : Fin l) (j : Fin m) : SLP n :=
  coordSLP c (piAlign c j)

/-- Sequence a list of `Option α` into `Option (List α)`. -/
def seqOptions {α : Type*} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (seqOptions xs).map (x :: ·)

lemma seqOptions_eq_some_iff {α : Type*} :
    ∀ (l : List (Option α)) (out : List α),
      seqOptions l = some out ↔ l = out.map some := by
  intro l
  induction l with
  | nil =>
    intro out; cases out <;> simp [seqOptions]
  | cons x xs ih =>
    intro out; cases x with
    | none => cases out <;> simp [seqOptions]
    | some v =>
      cases out with
      | nil => simp [seqOptions]
      | cons y ys =>
        simp only [seqOptions, Option.map_eq_some_iff, List.map_cons, List.cons.injEq]
        constructor
        · rintro ⟨zs, hzs, rfl, rfl⟩
          exact ⟨rfl, (ih zs).1 hzs⟩
        · rintro ⟨hv, h⟩
          cases hv
          exact ⟨ys, (ih ys).2 h, rfl, rfl⟩

/-- Maximal SLP exponents `(Δ_top, Δ_fib)` for `topSLP` and `coordSLP`. -/
def alignFibΔ {n l m : ℕ} (topSLP : Fin l → SLP n) (coordSLP : Fin l → Fin m → SLP n) : ℕ × ℕ :=
  let Δ_top := ((List.finRange l).map fun c => slpΔ (topSLP c)).foldr max 1
  let Δ_fib := ((List.finRange l).flatMap fun c => (List.finRange m).map fun j =>
    slpΔ (coordSLP c j)).foldr max 1
  (Δ_top, Δ_fib)

/-- Precision `P_glob` needed to evaluate `topSLP` and `coordSLP` accurately for Landau alignment. -/
def alignGlobPrec (f : ℤ[X]) (l m : ℕ) (K₀ : NFData) (Δ_top Δ_fib : ℕ) : ℕ :=
  let S_K := (polySize K₀.μ + 1) * K₀.μ.natDegree ^ 2
  let S_fib := (Δ_fib * (polySize f + 2) + 1) * (l * m) ^ 2
  max (S_K + 4 + Δ_top * (polySize f + 4)) (S_fib + 3 + Δ_fib * (polySize f + 4))

/-- Precision `P_align` for evaluating Landau's `embK` and `roots` polynomials via `hornerR`. -/
def alignLandauPrec (f : ℤ[X]) (l m : ℕ) (K₀ : NFData) (Δ_fib : ℕ) (out : LandauOut) : ℕ :=
  let S_K := (polySize K₀.μ + 1) * K₀.μ.natDegree ^ 2
  let S_fib := (Δ_fib * (polySize f + 2) + 1) * (l * m) ^ 2
  let L₀ := landauOutSize out
  let P_res := max (S_K + 4) (S_fib + 3)
  (L₀ * L₀ + 3 * L₀ + 1) + (P_res + 3)

/-- Sum of `slpMeasure` across all `topSLP c` and `coordSLP c j`. -/
def alignSLPMeasureSum {n l m : ℕ} (topSLP : Fin l → SLP n)
    (coordSLP : Fin l → Fin m → SLP n) : ℕ :=
  ((List.finRange l).map fun c => slpMeasure (topSLP c)).sum +
    ((List.finRange l).flatMap fun c => (List.finRange m).map fun j =>
      slpMeasure (coordSLP c j)).sum

/-- Align a single fiber `c : Fin l` using Landau output `out`, root approximations `rs`,
matching threshold `thresh`, and fiber root approximations `fibPts`. -/
def alignOneFiberP (P_align : ℕ) (out : LandauOut) (rs : List (ℚ × ℚ)) (thresh : ℚ)
    (topPt : ℚ × ℚ) (fibPts : List (ℚ × ℚ)) : GProg (Option (Perm (Fin fibPts.length))) := do
  let z ← selectRootP P_align out.embK topPt thresh rs
  stepsLinP (out.roots.length * landauOutSize out + fibPts.length * fibPts.length + 1)
  let wList := out.roots.map fun q => hornerR P_align q z
  let invLabs ← fibPts.mapM fun w => nearestIdxP w wList
  pure (permOfList fibPts.length invLabs)

#assert_computable GaloisGroups.E2E.Primitive.alignOneFiberP

/-- Full polynomial-time Case-2 fiber alignment, `H₀` extraction, chief series, and Horner
separator setup (`Full_B_Algorithm.md` §3.0). -/
def case2FiberAlignP (f : ℤ[X]) (a : List (ℚ × ℚ)) {l m : ℕ}
    (topSLP : Fin l → SLP f.natDegree) (coordSLP : Fin l → Fin m → SLP f.natDegree)
    (baseNF : Fin l → NFData) (baseCap : ℕ) : GProg (Option (Case2AlignedData l m)) := do
  if hl : l = 0 then pure none
  else if hm : m = 0 then pure none
  else do
    let c₀ : Fin l := ⟨0, Nat.pos_of_ne_zero hl⟩
    let K₀ := baseNF c₀
    let Δ_pair := alignFibΔ topSLP coordSLP
    let Δ_top := Δ_pair.1
    let Δ_fib := Δ_pair.2
    let S_K := (polySize K₀.μ + 1) * K₀.μ.natDegree ^ 2
    let P_glob := alignGlobPrec f l m K₀ Δ_top Δ_fib
    let pairs := alignConjPairs topSLP coordSLP c₀
    stepsLinP ((l + 1) * (m + 1) * (alignSLPMeasureSum topSLP coordSLP + 1) + K₀.size + polySize f + 1)
    let h₀ ← symPolyNFP f a K₀ pairs
    let r ← landauQ K₀ h₀ baseCap
    match r with
    | none => pure none
    | some out =>
      if hlen : out.roots.length = m then do
        let P_align := alignLandauPrec f l m K₀ Δ_fib out
        let cLab ← labApproxP f a P_glob
        let y_glob : Fin f.natDegree → ℚ × ℚ := fun i => cLab.getD i (0, 0)
        stepsLinP ((alignSLPMeasureSum topSLP coordSLP + 1) * (cLab.length + 1) + landauOutSize out + 1)
        let thresh ← powQP (1 / 4) (S_K + 3)
        let rs ← approxP out.μM P_align
        let sigmasOpt ← (List.finRange l).mapM fun c => do
          let s ← alignOneFiberP P_align out rs thresh ((topSLP c).evalApprox P_glob y_glob)
            ((List.finRange m).map fun j => (coordSLP c j).evalApprox P_glob y_glob)
          pure (s.map fun p => (finCongr (by simp)).permCongr p)
        match seqOptions sigmasOpt with
        | none => pure none
        | some sigmas => do
          let sigma : Fin l → Perm (Fin m) := fun c => sigmas.getD c.1 1
          let σ₀ := sigma c₀
          let piAlign : Fin l → Perm (Fin m) := fun c => (sigma c)⁻¹ * σ₀
          let ι : Fin out.roots.length ≃ Fin m := finCongr hlen
          let H0_gens := (out.perms.take baseCap).map fun π => σ₀⁻¹.permCongr (ι.permCongr π)
          stepsLinP ((out.perms.take baseCap).length * (m + 1) + l * (m + 1) + 1)
          let H0_els := explicitClosure baseCap H0_gens
          if _hH0 : H0_els.length ≤ baseCap then do
            let chief ← explicitChiefSeriesP m H0_els
            stepsLinP (H0_els.length + 1)
            let coord' := alignCoordSLP coordSLP piAlign
            let allFibMeasures := ((List.finRange l).flatMap fun c =>
              (List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum
            let sepBound := m * H0_els.length ^ 2
            let Δ_horner := (3 * allFibMeasures + (bitLen (sepBound : ℤ) + 9) * m + 6) ^ 3 + 1
            let sepT ← findSepIntP 0 sepBound fun t => do
              let Es := H0_els.map fun h =>
                hornerSanSLP t ((List.finRange m).map fun j => coord' c₀ (h j))
              sepBoundedSLPsP f a (l * H0_els.length) Δ_horner Es
            pure (some ⟨piAlign, H0_gens, H0_els, chief, sepT⟩)
          else pure none
      else pure none

#assert_computable GaloisGroups.E2E.Primitive.case2FiberAlignP

end Algorithm

/-! ## 3. Shared Alignment & Separation Lemmas -/

section AlignmentLemmas

lemma foldr_max_ge_one (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 1 := by
  have h1 := le_foldr_max hx
  have hfold : ∀ rs : List ℕ, rs.foldr max 0 ≤ rs.foldr max 1 := fun rs => by
    induction rs with
    | nil => simp
    | cons a tl ih => simp only [List.foldr_cons]; exact max_le_max_left a ih
  exact h1.trans (hfold l)

lemma quarter_pow_cast (K : ℕ) : (((1 / 4 : ℚ) ^ K : ℚ) : ℝ) = (((2 : ℝ) ^ K)⁻¹) ^ 2 := by
  push_cast; rw [inv_pow, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]; norm_num

lemma align_horner_approx (P_res : ℕ) (out : LandauOut)
    (hμm : out.μM.Monic) (hμ_le : polySize out.μM ≤ landauOutSize out)
    (c : List ℚ) (hc : listSize c ≤ landauOutSize out) (z : ℚ × ℚ)
    {ρ' : ℂ} (hρ : ρ' ∈ (fQ out.μM).rootSet ℂ) :
    let L₀ := landauOutSize out
    let P_align := (L₀ * L₀ + 3 * L₀ + 1) + (P_res + 3)
    ‖toC z - ρ'‖ < (2 : ℝ) ^ (-(P_align : ℤ)) →
    ‖toC (hornerR P_align c z) - aeval ρ' (listToPoly c)‖ ≤ ((2 : ℝ) ^ P_res)⁻¹ / 8 := by
  intro L₀ P_align hz
  set s' := polySize out.μM
  set R : ℝ := 2 ^ (s' + 1)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hρR : ‖ρ'‖ ≤ 2 ^ s' := norm_root_le hμm hρ
  have hzR : ‖toC z‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' (toC z) ρ'
    have h2 : (2 : ℝ) ^ s' + 1 ≤ R := by
      have : (1 : ℝ) ≤ 2 ^ s' := one_le_pow₀ (by norm_num)
      simp only [R, pow_succ]; linarith
    have hεP : (2 : ℝ) ^ (-(P_align : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    linarith
  have herr := hornerR_err P_align c z ρ' hR (hρR.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    hzR hz.le (by positivity)
  refine herr.trans ?_
  have hA := absSum_le_two_pow c
  have hlen := length_le_listSize c
  set ε : ℝ := (2 : ℝ) ^ (-(P_align : ℤ))
  have hε0 : 0 ≤ ε := by positivity
  have h1 : (c.length : ℝ) ≤ 2 ^ L₀ := by
    have : (c.length : ℝ) ≤ 2 ^ c.length := by exact_mod_cast Nat.lt_two_pow_self.le
    exact this.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h2 : R ^ c.length ≤ 2 ^ ((L₀ + 1) * L₀) := by
    simp only [R]; rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) (by omega))
  have h3 : ε + ε * absSum c ≤ ε * 2 ^ (L₀ + 1) := by
    have : absSum c ≤ 2 ^ L₀ := hA.trans (pow_le_pow_right₀ (by norm_num) hc)
    have h1' : (1 : ℝ) ≤ 2 ^ L₀ := one_le_pow₀ (by norm_num)
    rw [pow_succ]; nlinarith
  have hprod : (c.length : ℝ) * R ^ c.length * (ε + ε * absSum c) ≤
      2 ^ L₀ * 2 ^ ((L₀ + 1) * L₀) * (ε * 2 ^ (L₀ + 1)) := by
    have := absSum_nonneg c
    have : 0 ≤ ε + ε * absSum c := by positivity
    gcongr
  refine hprod.trans (le_of_eq ?_)
  have hexp : L₀ * L₀ + 3 * L₀ + 1 = L₀ + (L₀ + 1) * L₀ + (L₀ + 1) := by ring
  simp only [ε, P_align]
  rw [zpow_neg, zpow_natCast, pow_add, hexp, pow_add, pow_add, pow_add (2 : ℝ) P_res 3]
  field_simp
  norm_num

lemma rootSet_K0_sep {K₀ : NFData} (hK : K₀.Valid) :
    let S_K := (polySize K₀.μ + 1) * K₀.μ.natDegree ^ 2
    ∀ x ∈ (fQ K₀.μ).rootSet ℂ, ∀ y ∈ (fQ K₀.μ).rootSet ℂ, x ≠ y →
      ((2 : ℝ) ^ S_K)⁻¹ ≤ ‖x - y‖ := by
  intro S_K x hx y hy hxy
  have hirr : Irreducible (fQ K₀.μ) := irreducible_map_rat hK.1.isPrimitive hK.2.1
  have hmon : (fQ K₀.μ).Monic := hK.1.map (Int.castRingHom ℚ)
  have hsep : (fQ K₀.μ).Separable := hirr.separable
  have hint : ∀ e ∈ (fQ K₀.μ).rootSet ℂ, IsIntegral ℤ e := fun e he => by
    refine ⟨K₀.μ, hK.1, ?_⟩
    have h1 := (mem_rootSet_of_ne hmon.ne_zero).1 he
    rwa [fQ, ← algebraMap_int_eq, aeval_map_algebraMap, aeval_def] at h1
  let E := ((fQ K₀.μ).rootSet ℂ).toFinset
  have hE_mem : ∀ e, e ∈ E ↔ e ∈ (fQ K₀.μ).rootSet ℂ := fun e => Set.mem_toFinset
  have hE_cc : ConjClosed E := fun e he z hz => by
    rw [hE_mem] at he ⊢
    have hme : minpoly ℚ e = fQ K₀.μ :=
      (minpoly.eq_of_irreducible_of_monic hirr ((mem_rootSet_of_ne hmon.ne_zero).1 he) hmon).symm
    rw [hme] at hz
    exact (mem_rootSet_of_ne hmon.ne_zero).2 hz
  have hE_card : E.card ≤ K₀.μ.natDegree := by
    have hs : ((fQ K₀.μ).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
    have hcard := Polynomial.card_rootSet_eq_natDegree hsep hs
    rw [fQ, hK.1.natDegree_map] at hcard
    simp only [E, Set.toFinset_card]
    exact hcard.le
  have hEB : ∀ e ∈ E, ‖e‖ ≤ (2 : ℝ) ^ polySize K₀.μ := fun e he =>
    norm_root_le hK.1 ((hE_mem e).1 he)
  have hS := separation_of_card_le hE_cc (fun e he => hint e ((hE_mem e).1 he))
    (one_le_pow₀ (by norm_num)) hEB hE_card ((hE_mem x).2 hx) ((hE_mem y).2 hy) hxy
  refine le_trans ?_ hS
  have hexp : (2 * (2 : ℝ) ^ polySize K₀.μ) ^ (K₀.μ.natDegree ^ 2) =
      (2 : ℝ) ^ ((polySize K₀.μ + 1) * K₀.μ.natDegree ^ 2) := by
    rw [← pow_succ', ← pow_mul]
  rw [hexp]

lemma alignFib_sep_set {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G) :
    let Δ_fib := (alignFibΔ topSLP coordSLP).2
    let S_fib := (Δ_fib * (polySize f + 2) + 1) * (l * m) ^ 2
    let E_fib : Finset ℂ := Finset.univ.image fun p : Fin l × Fin m => slpVal ℓ (coordSLP p.1 p.2)
    ConjClosed E_fib ∧ (∀ e ∈ E_fib, IsIntegral ℤ e) ∧ E_fib.card ≤ l * m ∧
      (∀ e ∈ E_fib, ‖e‖ ≤ (2 : ℝ) ^ (Δ_fib * (polySize f + 2))) ∧
      ∀ x ∈ E_fib, ∀ y ∈ E_fib, x ≠ y → ((2 : ℝ) ^ S_fib)⁻¹ ≤ ‖x - y‖ := by
  intro Δ_fib S_fib E_fib
  have hEL : ∀ e ∈ E_fib, e ∈ rootField (fQ f) ℂ := fun e he => by
    obtain ⟨⟨c, j⟩, -, rfl⟩ := Finset.mem_image.1 he
    exact slpVal_mem_rootField ℓ (coordSLP c j)
  have hEgal : ∀ σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      ∀ x : rootField (fQ f) ℂ, (x : ℂ) ∈ E_fib → (σ x : ℂ) ∈ E_fib := by
    intro σ x hx
    obtain ⟨⟨c, j⟩, -, hcj⟩ := Finset.mem_image.1 hx
    have hπ : ∀ i : Fin f.natDegree,
        (σ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ : ℂ) = ℓ (permOfAut (fQ f) ℂ ℓ σ i) :=
      fun i => (coe_permOfAut (fQ f) ℂ ℓ σ i).symm
    have hsx : x = ⟨slpVal ℓ (coordSLP c j), slpVal_mem_rootField ℓ (coordSLP c j)⟩ :=
      Subtype.ext hcj.symm
    rw [hsx, aut_apply_slpVal ℓ σ hπ (coordSLP c j)]
    obtain ⟨w, -, -, hw_coord⟩ := hc.hG_back _ (permOfAut_mem (fQ f) ℂ ℓ σ)
    rw [hw_coord c j]
    exact Finset.mem_image.2 ⟨(w.right c, w.left (w.right c) j), Finset.mem_univ _, rfl⟩
  have hcc : ConjClosed E_fib := (conjClosed_iff_galStable (rootField (fQ f) ℂ) hEL).2 hEgal
  have hint : ∀ e ∈ E_fib, IsIntegral ℤ e := fun e he => by
    obtain ⟨⟨c, j⟩, -, rfl⟩ := Finset.mem_image.1 he
    exact slpVal_isIntegral hc.hg.1 ℓ (coordSLP c j)
  have hcard : E_fib.card ≤ l * m := by
    calc E_fib.card ≤ (Finset.univ : Finset (Fin l × Fin m)).card := Finset.card_image_le
      _ = l * m := by simp
  have hroot : ∀ k : Fin f.natDegree, ‖(ℓ k : ℂ)‖ ≤ (2 : ℝ) ^ polySize f :=
    fun k => norm_root_le hc.hg.1 (ℓ k).2
  have hEB : ∀ e ∈ E_fib, ‖e‖ ≤ (2 : ℝ) ^ (Δ_fib * (polySize f + 2)) := fun e he => by
    obtain ⟨⟨c, j⟩, -, rfl⟩ := Finset.mem_image.1 he
    have hΔ : slpΔ (coordSLP c j) ≤ Δ_fib := foldr_max_ge_one _ _ (List.mem_flatMap.2
      ⟨c, List.mem_finRange c, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
    exact (slp_val_le (coordSLP c j) (fun k => (ℓ k : ℂ)) hroot).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔ))
  refine ⟨hcc, hint, hcard, hEB, fun x hx y hy hxy => ?_⟩
  have hS := separation_of_card_le hcc hint (one_le_pow₀ (by norm_num)) hEB hcard hx hy hxy
  refine le_trans ?_ hS
  have hexp : (2 * (2 : ℝ) ^ (Δ_fib * (polySize f + 2))) ^ ((l * m) ^ 2) =
      (2 : ℝ) ^ S_fib := by
    rw [← pow_succ', ← pow_mul]
  rw [hexp]

lemma aeval_poly_in_rootField {L : IntermediateField ℚ ℂ} {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ L)
    (c : List ℚ) : aeval ρ₀ (listToPoly c) ∈ L := by
  induction c with
  | nil => simp [listToPoly, L.zero_mem]
  | cons q cs ih =>
    simp only [listToPoly, map_add, map_mul, aeval_C, aeval_X]
    exact L.add_mem (L.algebraMap_mem q) (L.mul_mem hρ₀ ih)

lemma chi_aeval_listToPoly {L : IntermediateField ℚ ℂ}
    (χ : L ≃ₐ[ℚ] L) {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ L) (c : List ℚ)
    (hcL : aeval ρ₀ (listToPoly c) ∈ L) :
    (χ ⟨aeval ρ₀ (listToPoly c), hcL⟩ : ℂ) = aeval (χ ⟨ρ₀, hρ₀⟩ : ℂ) (listToPoly c) := by
  induction c with
  | nil =>
    have h0 : (⟨aeval ρ₀ (listToPoly []), hcL⟩ : L) = 0 := Subtype.ext (by simp [listToPoly])
    rw [h0, map_zero]
    simp [listToPoly]
  | cons q cs ih =>
    have hcs : aeval ρ₀ (listToPoly cs) ∈ L := aeval_poly_in_rootField hρ₀ cs
    have hq : algebraMap ℚ ℂ q ∈ L := L.algebraMap_mem q
    have hstep : (⟨aeval ρ₀ (listToPoly (q :: cs)), hcL⟩ : L) =
        ⟨algebraMap ℚ ℂ q, hq⟩ + ⟨ρ₀, hρ₀⟩ * ⟨aeval ρ₀ (listToPoly cs), hcs⟩ := by
      apply Subtype.ext
      change aeval ρ₀ (listToPoly (q :: cs)) = algebraMap ℚ ℂ q + ρ₀ * aeval ρ₀ (listToPoly cs)
      simp only [listToPoly, map_add, map_mul, aeval_C, aeval_X]
    have hq_eq : (⟨algebraMap ℚ ℂ q, hq⟩ : L) = algebraMap ℚ L q :=
      Subtype.ext (IsScalarTower.algebraMap_apply ℚ L ℂ q)
    have hfix : (χ ⟨algebraMap ℚ ℂ q, hq⟩ : ℂ) = algebraMap ℚ ℂ q := by
      rw [hq_eq, AlgEquiv.commutes χ q, ← hq_eq]
    have hadd : ∀ u v : L, ((u + v : L) : ℂ) = (u : ℂ) + (v : ℂ) := fun _ _ => rfl
    have hmul : ∀ u v : L, ((u * v : L) : ℂ) = (u : ℂ) * (v : ℂ) := fun _ _ => rfl
    rw [hstep, map_add, map_mul, hadd, hmul, hfix, ih hcs]
    simp only [listToPoly, map_add, map_mul, aeval_C, aeval_X]

lemma conj_in_rootField_of_eq {L : IntermediateField ℚ ℂ} [Normal ℚ L]
    {x : ℂ} (hxL : x ∈ L) {y : ℂ} (hy : aeval y (minpoly ℚ x) = 0) :
    ∃ σ : L ≃ₐ[ℚ] L, (σ ⟨x, hxL⟩ : ℂ) = y := by
  have hn : Normal ℚ L := inferInstance
  let xL : L := ⟨x, hxL⟩
  have hmx : minpoly ℚ xL = minpoly ℚ x := IntermediateField.minpoly_eq xL
  have hyL : y ∈ L := by
    have hy' : y ∈ (minpoly ℚ xL).rootSet ℂ := by
      rw [mem_rootSet]; exact ⟨minpoly.ne_zero (hn.isIntegral xL), by rw [hmx]; exact hy⟩
    rw [← (hn.splits xL).image_rootSet_of_map_ne_zero (IntermediateField.val L)
      (map_ne_zero (minpoly.ne_zero (hn.isIntegral xL)))] at hy'
    obtain ⟨w, -, hw⟩ := hy'
    exact hw ▸ w.2
  let yL : L := ⟨y, hyL⟩
  have hyL' : aeval yL (minpoly ℚ xL) = 0 := by
    apply Subtype.val_injective; rw [← IntermediateField.aeval_coe, hmx]; exact hy
  obtain ⟨σ, hσ⟩ := (isConjRoot_of_aeval_eq_zero (hn.isIntegral xL) hyL').symm.exists_algEquiv
  exact ⟨σ, congrArg Subtype.val hσ⟩

lemma case2FiberAlign_core_exists_root {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G)
    {h₀ : NFPoly} (hh0 : h₀.toC (baseNF ⟨0, hc.hl⟩) =
      ∏ j : Fin m, (X - C (slpVal ℓ (coordSLP ⟨0, hc.hl⟩ j))))
    {out : LandauOut} (hout_spec : out.Spec (baseNF ⟨0, hc.hl⟩) h₀) :
    let c₀ : Fin l := ⟨0, hc.hl⟩
    ∃ e₀ : Fin m ≃ (h₀.toK (baseNF c₀)).rootSet ℂ,
      (∀ j, (e₀ j : ℂ) = slpVal ℓ (coordSLP c₀ j)) ∧
      galPermGroup (h₀.toK (baseNF c₀)) ℂ e₀ = (G.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀) ∧
      ∃ ρ₀ ∈ (fQ out.μM).rootSet ℂ, ∃ _ : ρ₀ ∈ rootField (fQ f) ℂ,
        minpoly ℚ ρ₀ = fQ out.μM ∧
        aeval ρ₀ (listToPoly out.embK) = slpVal ℓ (topSLP c₀) ∧
        ∃ lam_out : Fin out.roots.length ≃ Fin m,
          (∀ r, aeval ρ₀ (listToPoly (out.roots.get r)) = slpVal ℓ (coordSLP c₀ (lam_out r))) ∧
          (∀ π, π ∈ out.perms ↔
            lam_out.permCongr π ∈ (G.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀)) := by
  intro c₀
  set K₀ := baseNF c₀
  obtain ⟨e₀, he₀, hgal_eq, -⟩ := hc.galPermGroup_h0_eq hh0
  obtain ⟨hμm, hμi, φ, hφemb, hφrange, e_out, he_out, -, hperm_out⟩ := hout_spec
  have hirrμ : Irreducible (fQ out.μM) := irreducible_map_rat hμm.isPrimitive hμi
  have hmonμ : (fQ out.μM).Monic := hμm.map (Int.castRingHom ℚ)
  have : Fact (Irreducible (fQ out.μM)) := ⟨hirrμ⟩
  set ρ₀ : ℂ := φ (AdjoinRoot.root (fQ out.μM))
  have hρ₀_eval : aeval ρ₀ (fQ out.μM) = 0 := by
    have h0 : aeval (AdjoinRoot.root (fQ out.μM)) (fQ out.μM) = 0 := by
      erw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
    rw [show ρ₀ = φ (AdjoinRoot.root (fQ out.μM)) from rfl, Polynomial.aeval_algHom_apply, h0, map_zero]
  have hρ₀_root : ρ₀ ∈ (fQ out.μM).rootSet ℂ := (mem_rootSet_of_ne hirrμ.ne_zero).2 hρ₀_eval
  have hadj_le : IntermediateField.adjoin ℚ (insert K₀.gen ((h₀.toK K₀).rootSet ℂ)) ≤
      rootField (fQ f) ℂ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | hx)
    · rw [hc.hbase_gen c₀]; exact slpVal_mem_rootField ℓ (topSLP c₀)
    · have hmonK0 : (h₀.toK K₀).Monic := by
        rw [← Polynomial.monic_map_iff (f := algebraMap K₀.field ℂ), NFPoly.map_toK, hh0]
        exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      rw [mem_rootSet_of_ne hmonK0.ne_zero, aeval_def, eval₂_eq_eval_map, NFPoly.map_toK, hh0,
        eval_prod, Finset.prod_eq_zero_iff] at hx
      obtain ⟨j, _, hj⟩ := hx
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
      rw [hj]; exact slpVal_mem_rootField ℓ (coordSLP c₀ j)
  have hφ_in_L : ∀ x : AdjoinRoot (fQ out.μM), φ x ∈ rootField (fQ f) ℂ := fun x => by
    have hx : φ x ∈ φ.range := ⟨x, rfl⟩
    rw [hφrange] at hx
    exact hadj_le hx
  have hρ₀L : ρ₀ ∈ rootField (fQ f) ℂ := hφ_in_L _
  have hm_eq : minpoly ℚ ρ₀ = fQ out.μM :=
    (minpoly.eq_of_irreducible_of_monic hirrμ hρ₀_eval hmonμ).symm
  have hmk_eval : ∀ c : List ℚ,
      aeval ρ₀ (listToPoly c) = φ (mElt out.μM c) := fun c => by
    have ha : aeval (AdjoinRoot.root (fQ out.μM)) (listToPoly c) = mElt out.μM c := by
      induction c with
      | nil => simp [listToPoly, mElt]
      | cons q cs ih =>
        simp only [listToPoly, map_add, map_mul, aeval_C, aeval_X, ih, mElt]; rfl
    rw [show ρ₀ = φ (AdjoinRoot.root (fQ out.μM)) from rfl, Polynomial.aeval_algHom_apply, ha]
  have hemb_val : aeval ρ₀ (listToPoly out.embK) = slpVal ℓ (topSLP c₀) := by
    rw [hmk_eval, hφemb, hc.hbase_gen c₀]
  let lam_out : Fin out.roots.length ≃ Fin m := e_out.trans e₀.symm
  refine ⟨e₀, he₀, hgal_eq, ρ₀, hρ₀_root, hρ₀L, hm_eq, hemb_val, lam_out, ?_, ?_⟩
  · intro r
    rw [hmk_eval, ← he_out r]
    have heq : (e_out r : ℂ) = e₀ (lam_out r) := by simp [lam_out]
    rw [heq, he₀]
  · intro π
    have heq : e_out = lam_out.trans e₀ := by ext r; simp [lam_out]
    rw [hperm_out π, heq, mem_galPermGroup_trans_field, hgal_eq]

lemma conj_inl_right {m l : ℕ} (pi : Fin l → Perm (Fin m)) (w : Wr m l) :
    ((SemidirectProduct.inl pi : Wr m l)⁻¹ * w * SemidirectProduct.inl pi).right = w.right := by
  simp [SemidirectProduct.right_inl]

lemma conj_inl_left {m l : ℕ} (pi : Fin l → Perm (Fin m)) (w : Wr m l) (c : Fin l) :
    ((SemidirectProduct.inl pi : Wr m l)⁻¹ * w * SemidirectProduct.inl pi).left c =
      (pi c)⁻¹ * w.left c * pi (w.right⁻¹ c) := by
  rw [Wr.mul_left_apply, Wr.mul_left_apply, Wr.inv_left_apply]
  simp [SemidirectProduct.left_inl, SemidirectProduct.right_inl]

lemma conj_inl_left_stab {m l : ℕ} {pi : Fin l → Perm (Fin m)} {c₀ : Fin l} (hpi0 : pi c₀ = 1)
    {w : Wr m l} (hw_stab : w ∈ Wr.stabCoord c₀) :
    ((SemidirectProduct.inl pi : Wr m l)⁻¹ * w * SemidirectProduct.inl pi).left c₀ = w.left c₀ := by
  rw [conj_inl_left]
  have hr : w.right⁻¹ c₀ = c₀ := Equiv.Perm.inv_eq_iff_eq.2 (show w.right c₀ = c₀ from hw_stab).symm
  rw [hr, hpi0, inv_one, one_mul, mul_one]

lemma case2CoreHyp_of_align {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G)
    (piAlign : Fin l → Perm (Fin m)) (hpi0 : piAlign ⟨0, hc.hl⟩ = 1) :
    let α : Wr m l := SemidirectProduct.inl piAlign
    let G' : Subgroup (Wr m l) := G.map (MulAut.conj α⁻¹).toMonoidHom
    Case2CoreHyp a ℓ topSLP (alignCoordSLP coordSLP piAlign) baseNF topGens baseCap G' := by
  intro α G'
  set c₀ : Fin l := ⟨0, hc.hl⟩
  refine ⟨hc.hg, hc.hl, hc.hm, hc.hcap, hc.htop_inj, ?_, hc.hbase_valid, hc.hbase_gen,
    hc.hbase_deg, hc.hbase_roots, ?_, ?_, ?_, ?_⟩
  · intro c j₁ j₂ h
    exact (piAlign c).injective (hc.hcoord_inj c h)
  · ext σ
    rw [Subgroup.mem_map, ← hc.hG_top, Subgroup.mem_map]
    constructor
    · rintro ⟨w', hw', hσ⟩
      obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.1 hw'
      refine ⟨w, hw, ?_⟩
      change (α⁻¹ * w * α).right = σ at hσ
      simpa [α, conj_inl_right] using hσ
    · rintro ⟨w, hw, rfl⟩
      refine ⟨α⁻¹ * w * α, Subgroup.mem_map.2 ⟨w, hw, rfl⟩, ?_⟩
      exact conj_inl_right piAlign w
  · have heq : (G'.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀) =
        (G.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀) := by
      ext h
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, G']
      constructor
      · rintro ⟨⟨w', hw'_stab⟩, hw'G, rfl⟩
        obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.1 hw'G
        have hw_stab : w ∈ Wr.stabCoord c₀ := by
          change w.right c₀ = c₀
          simpa [α, conj_inl_right] using show (α⁻¹ * w * α).right c₀ = c₀ from hw'_stab
        refine ⟨⟨w, hw_stab⟩, hw, ?_⟩
        exact (conj_inl_left_stab hpi0 hw_stab).symm
      · rintro ⟨⟨w, hw_stab⟩, hw, rfl⟩
        have hw'_stab : α⁻¹ * w * α ∈ Wr.stabCoord c₀ := by
          change (α⁻¹ * w * α).right c₀ = c₀
          simpa [α, conj_inl_right] using show w.right c₀ = c₀ from hw_stab
        refine ⟨⟨α⁻¹ * w * α, hw'_stab⟩, Subgroup.mem_map.2 ⟨w, hw, rfl⟩, ?_⟩
        exact conj_inl_left_stab hpi0 hw_stab
    rw [heq]; exact hc.hG_card
  · intro w' hw'
    obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.1 hw'
    obtain ⟨π, hπ, hw_top, hw_coord⟩ := hc.hG_forw w hw
    refine ⟨π, hπ, fun c => ?_, fun c j => ?_⟩
    · simpa [α, conj_inl_right] using hw_top c
    · change slpVal ℓ ((coordSLP c (piAlign c j)).relabel π) =
        slpVal ℓ (coordSLP ((α⁻¹ * w * α).right c) (piAlign ((α⁻¹ * w * α).right c)
          ((α⁻¹ * w * α).left ((α⁻¹ * w * α).right c) j)))
      rw [hw_coord c (piAlign c j), conj_inl_right, conj_inl_left]
      congr 2
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  · intro π hπ
    obtain ⟨w, hw, hw_top, hw_coord⟩ := hc.hG_back π hπ
    refine ⟨α⁻¹ * w * α, Subgroup.mem_map.2 ⟨w, hw, rfl⟩, fun c => ?_, fun c j => ?_⟩
    · simpa [α, conj_inl_right] using hw_top c
    · change slpVal ℓ ((coordSLP c (piAlign c j)).relabel π) =
        slpVal ℓ (coordSLP ((α⁻¹ * w * α).right c) (piAlign ((α⁻¹ * w * α).right c)
          ((α⁻¹ * w * α).left ((α⁻¹ * w * α).right c) j)))
      rw [hw_coord c (piAlign c j), conj_inl_right, conj_inl_left]
      congr 2
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

private lemma poly_finset_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι)
    (g : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Polynomial.coeff_add, ih, Finset.sum_cons]

private lemma poly_eval_finset_sum {ι R : Type*} [CommRing R] (s : Finset ι)
    (g : ι → R[X]) (z : R) :
    (∑ i ∈ s, g i).eval z = ∑ i ∈ s, (g i).eval z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Polynomial.eval_add, ih, Finset.sum_cons]

lemma horner_pigeonhole_sep {f : ℤ[X]} {ℓ : Labelling f} {m : ℕ} (hm : 0 < m)
    {base : Fin m → SLP f.natDegree} (hinj : Function.Injective fun j => slpVal ℓ (base j))
    (H0_els : List (Perm (Fin m))) (hnd : H0_els.Nodup) (hpos : 0 < H0_els.length) :
    ∃ k : ℕ, k ≤ m * H0_els.length ^ 2 ∧
      ∀ (i₁ i₂ : Fin H0_els.length), i₁ ≠ i₂ →
        slpVal ℓ (hornerSanSLP (k : ℤ) ((List.finRange m).map fun j => base (H0_els[i₁] j))) ≠
        slpVal ℓ (hornerSanSLP (k : ℤ) ((List.finRange m).map fun j => base (H0_els[i₂] j))) := by
  classical
  let diffPoly : Fin H0_els.length × Fin H0_els.length → ℂ[X] := fun p =>
    ∑ j : Fin m, C (slpVal ℓ (base (H0_els[p.1] j)) - slpVal ℓ (base (H0_els[p.2] j))) * X ^ j.1
  have hpoly_ne : ∀ p : Fin H0_els.length × Fin H0_els.length, p.1 ≠ p.2 → diffPoly p ≠ 0 := by
    intro p hne h0
    have hperm_ne : H0_els[p.1] ≠ H0_els[p.2] := fun h =>
      hne (Fin.ext (hnd.getElem_inj_iff.1 h))
    have hex_j : ∃ j₀ : Fin m, H0_els[p.1] j₀ ≠ H0_els[p.2] j₀ := by
      by_contra hall; push Not at hall; exact hperm_ne (Equiv.Perm.ext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hcoeff := congrArg (fun P : ℂ[X] => P.coeff j₀.1) h0
    simp only [diffPoly, poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff
    have hsum : (∑ j : Fin m, if j₀.1 = j.1 then
        slpVal ℓ (base (H0_els[p.1] j)) - slpVal ℓ (base (H0_els[p.2] j)) else 0) =
        slpVal ℓ (base (H0_els[p.1] j₀)) - slpVal ℓ (base (H0_els[p.2] j₀)) := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Fin.val_ne_of_ne hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, sub_eq_zero] at hcoeff
    exact hj₀ (hinj hcoeff)
  have hdeg : ∀ p, (diffPoly p).natDegree < m := fun p => by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨hm, fun j _ => (natDegree_C_mul_X_pow_le _ _).trans_lt j.isLt⟩
  let pairs := (Finset.univ : Finset (Fin H0_els.length × Fin H0_els.length)).filter fun p => p.1 ≠ p.2
  let bad := pairs.biUnion fun p =>
    (Finset.range (m * H0_els.length ^ 2 + 1)).filter fun (k : ℕ) => (diffPoly p).IsRoot (k : ℂ)
  have hpair_card : pairs.card ≤ H0_els.length * H0_els.length - 1 := by
    let z0 : Fin H0_els.length := ⟨0, hpos⟩
    have hmem : (z0, z0) ∉ pairs := by simp [pairs]
    have hss : pairs ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => by
      have := heq ▸ Finset.mem_univ (z0, z0)
      exact hmem this⟩
    have hlt := Finset.card_lt_card hss
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hlt
    omega
  have hbad_pair : ∀ p ∈ pairs,
      ((Finset.range (m * H0_els.length ^ 2 + 1)).filter fun (k : ℕ) => (diffPoly p).IsRoot (k : ℂ)).card ≤
        m - 1 := fun p hp => by
    have hne : diffPoly p ≠ 0 := hpoly_ne p (Finset.mem_filter.1 hp).2
    let imgs := ((Finset.range (m * H0_els.length ^ 2 + 1)).filter fun (k : ℕ) =>
      (diffPoly p).IsRoot (k : ℂ)).image (fun k : ℕ => (k : ℂ))
    have hinj_c : Function.Injective (fun k : ℕ => (k : ℂ)) := Nat.cast_injective
    rw [← Finset.card_image_of_injective _ hinj_c]
    have hsub : imgs ⊆ (diffPoly p).roots.toFinset := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      rw [Multiset.mem_toFinset, mem_roots hne]
      exact (Finset.mem_filter.1 hk).2
    calc imgs.card ≤ (diffPoly p).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card (diffPoly p).roots := Multiset.toFinset_card_le _
      _ ≤ (diffPoly p).natDegree := Polynomial.card_roots' _
      _ ≤ m - 1 := by have := hdeg p; omega
  have hbad_card : bad.card < (Finset.range (m * H0_els.length ^ 2 + 1)).card := by
    have h1 : bad.card ≤ ∑ p ∈ pairs,
        ((Finset.range (m * H0_els.length ^ 2 + 1)).filter fun (k : ℕ) => (diffPoly p).IsRoot (k : ℂ)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ p ∈ pairs,
        ((Finset.range (m * H0_els.length ^ 2 + 1)).filter fun (k : ℕ) => (diffPoly p).IsRoot (k : ℂ)).card ≤
        pairs.card * (m - 1) := by
      simpa using Finset.sum_le_card_nsmul _ _ (m - 1) hbad_pair
    have h3 : pairs.card * (m - 1) ≤ (H0_els.length * H0_els.length - 1) * (m - 1) :=
      Nat.mul_le_mul_right _ hpair_card
    have hsq : 1 ≤ H0_els.length * H0_els.length := Nat.mul_pos hpos hpos
    have h4 : (H0_els.length * H0_els.length - 1) * (m - 1) < m * H0_els.length ^ 2 + 1 := by
      have e1 : H0_els.length * H0_els.length - 1 ≤ H0_els.length ^ 2 := by
        rw [sq]; exact Nat.sub_le _ 1
      have e2 := Nat.mul_le_mul e1 (Nat.sub_le m 1)
      have e3 : (H0_els.length * H0_els.length - 1) * (m - 1) ≤ m * H0_els.length ^ 2 := by
        simpa [Nat.mul_comm] using e2
      exact Nat.lt_succ_of_le e3
    rw [Finset.card_range]
    linarith [h1, h2, h3, h4]
  obtain ⟨k, hk_range, hk_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_range), fun i₁ i₂ hne => ?_⟩
  have hp : (i₁, i₂) ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
  have hnroot : ¬ (diffPoly (i₁, i₂)).IsRoot (k : ℂ) := fun hr =>
    hk_nmem (Finset.mem_biUnion.2 ⟨(i₁, i₂), hp, Finset.mem_filter.2 ⟨hk_range, hr⟩⟩)
  rw [IsRoot.def] at hnroot
  have hev : (diffPoly (i₁, i₂)).eval (k : ℂ) =
      slpVal ℓ (hornerSanSLP (k : ℤ) ((List.finRange m).map fun j => base (H0_els[i₁] j))) -
      slpVal ℓ (hornerSanSLP (k : ℤ) ((List.finRange m).map fun j => base (H0_els[i₂] j))) := by
    have hh : ∀ g : Perm (Fin m),
        slpVal ℓ (hornerSanSLP (k : ℤ) ((List.finRange m).map fun j => base (g j))) =
          ∑ j : Fin m, ((k : ℤ) : ℂ) ^ j.1 * slpVal ℓ (base (g j)) := fun g => by
      rw [slpVal, hornerSanSLP_eval]
      have hl : ((List.finRange m).map fun j => base (g j)).length = m := by simp
      refine Finset.sum_equiv (finCongr hl) (fun _ => by simp) fun x _ => ?_
      rw [Fin.getElem_fin, List.getElem_map, List.getElem_finRange]
      simp only [finCongr_apply]
      rfl
    rw [hh (H0_els[i₁]), hh (H0_els[i₂])]
    simp only [diffPoly, poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Int.cast_natCast, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hev] at hnroot
  exact sub_ne_zero.1 hnroot

lemma horner_sep_c0_to_all_blocks {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ}
    {G' : Subgroup (Wr m l)}
    (hc' : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G')
    (H0_els : List (Perm (Fin m)))
    (hH0_mem : ∀ h : Perm (Fin m), h ∈ H0_els ↔ h ∈ (G'.subgroupOf (Wr.stabCoord ⟨0, hc'.hl⟩)).map (Wr.compAt ⟨0, hc'.hl⟩))
    (hG'_fib : ∀ w ∈ G', ∀ c : Fin l, w.left c ∈ H0_els)
    (t : ℤ)
    (hc0 : ∀ h₁ h₂ : Perm (Fin m), h₁ ∈ H0_els → h₂ ∈ H0_els → h₁ ≠ h₂ →
      slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coordSLP ⟨0, hc'.hl⟩ (h₁ j))) ≠
      slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coordSLP ⟨0, hc'.hl⟩ (h₂ j)))) :
    ∀ (c : Fin l) (h₁ h₂ : Perm (Fin m)), h₁ ∈ H0_els → h₂ ∈ H0_els → h₁ ≠ h₂ →
      slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coordSLP c (h₁ j))) ≠
      slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coordSLP c (h₂ j))) := by
  intro c h₁ h₂ hh1 hh2 hne
  set c₀ : Fin l := ⟨0, hc'.hl⟩
  obtain ⟨w, hwG', hwc⟩ := hc'.top_trans c₀ c
  obtain ⟨π, hπ, -, hw_coord⟩ := hc'.hG_forw w hwG'
  have hwc_in : w.left c ∈ H0_els := hG'_fib w hwG' c
  have h1' : (w.left c)⁻¹ * h₁ ∈ H0_els := (hH0_mem _).2
    (((G'.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀)).mul_mem
      (((G'.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀)).inv_mem ((hH0_mem _).1 hwc_in))
      ((hH0_mem _).1 hh1))
  have h2' : (w.left c)⁻¹ * h₂ ∈ H0_els := (hH0_mem _).2
    (((G'.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀)).mul_mem
      (((G'.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀)).inv_mem ((hH0_mem _).1 hwc_in))
      ((hH0_mem _).1 hh2))
  have hne' : (w.left c)⁻¹ * h₁ ≠ (w.left c)⁻¹ * h₂ := fun h => hne (mul_left_cancel h)
  have hc0_ne := hc0 _ _ h1' h2' hne'
  obtain ⟨χ, hχ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
  have happly : ∀ g : Perm (Fin m),
      (χ ⟨slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coordSLP c₀ (((w.left c)⁻¹ * g) j))),
        slpVal_mem_rootField ℓ _⟩ : ℂ) =
      slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coordSLP c (g j))) := fun g => by
    rw [aut_apply_slpVal ℓ χ hχ]
    have hh : ∀ (c' : Fin l) (σ : Perm (Fin m)) (ρ : Perm (Fin f.natDegree)),
        slpVal ℓ ((hornerSanSLP t ((List.finRange m).map fun j => coordSLP c' (σ j))).relabel ρ) =
          ∑ j : Fin m, (t : ℂ) ^ j.1 * slpVal ℓ ((coordSLP c' (σ j)).relabel ρ) := fun c' σ ρ => by
      rw [hornerSanSLP_relabel]
      have hl : ((List.finRange m).map fun j => coordSLP c' (σ j)).length = m := by simp
      refine Finset.sum_equiv (finCongr hl) (fun _ => by simp) fun x _ => ?_
      rw [Fin.getElem_fin, List.getElem_map, List.getElem_finRange]
      simp only [finCongr_apply]
      rfl
    have hrel_rhs : slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coordSLP c (g j))) =
        slpVal ℓ ((hornerSanSLP t ((List.finRange m).map fun j => coordSLP c (g j))).relabel
          (1 : Perm (Fin f.natDegree))) := by
      simp only [slpVal, SLP.eval_relabel, Equiv.Perm.coe_one]
      rfl
    rw [hrel_rhs, hh c₀ ((w.left c)⁻¹ * g) π, hh c g (1 : Perm (Fin f.natDegree))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_coord c₀ (((w.left c)⁻¹ * g) j), hwc]
    simp only [slpVal, SLP.eval_relabel, Equiv.Perm.coe_one,
      Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rfl
  intro heq
  apply hc0_ne
  have heqL : (χ ⟨slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coordSLP c₀ (((w.left c)⁻¹ * h₁) j))),
        slpVal_mem_rootField ℓ _⟩) =
      (χ ⟨slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coordSLP c₀ (((w.left c)⁻¹ * h₂) j))),
        slpVal_mem_rootField ℓ _⟩) := by
    apply Subtype.ext
    rw [happly h₁, happly h₂]
    exact heq
  exact congrArg Subtype.val (χ.injective heqL)

end AlignmentLemmas

end GaloisGroups.E2E.Primitive

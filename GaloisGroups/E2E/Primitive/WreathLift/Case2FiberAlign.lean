import GaloisGroups.E2E.Primitive.WreathLift.Case2FiberAlignHelpers

/-!
# Case 2 Wreath Fiber Alignment and `H₀` Chief Series Setup (`Full_B_Algorithm.md` §3.0)

Main correctness and cost theorems for `case2FiberAlignP` (defined in `Case2FiberAlignHelpers.lean`):

1. `case2FiberAlignP_spec`: under `Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G`,
   `case2FiberAlignP` returns `some res` with:
   * `res.piAlign c₀ = 1` and `Case2CoreHyp` for the aligned coordinate SLPs `coord'` and conjugated
     group `G' = α⁻¹ G α`;
   * every fiber action `w.left c` of every `w ∈ G'` lies in `res.H0_els` (`ExplicitSubgroup`,
     `length ≤ baseCap`, exact element list of `H₀`);
   * descending chief series `ExplicitChiefSeriesSpec res.H0_els res.chief`;
   * polynomial integer `0 ≤ res.sepT ≤ m * |H₀|^2` separating all `H₀`-translates of `coord' c`
     across every fiber `c : Fin l`.
2. `case2FiberAlignP_cost`: unconditional polynomial cost in
   `l + m + baseCap + inSize f a + alignSLPMeasureSum topSLP coordSLP + Σ (baseNF c).size`.
-/

set_option autoImplicit false
set_option maxErrors 500

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Per-Fiber Landau Alignment Correctness -/

section SpecSection

private lemma aeval_ratPoly_in_rootField {L : IntermediateField ℚ ℂ} {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ L)
    (p : ℚ[X]) : aeval ρ₀ p ∈ L := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using L.add_mem hp hq
  | monomial n a =>
    simp only [aeval_monomial]
    exact L.mul_mem (L.algebraMap_mem a) (L.pow_mem hρ₀ n)

private lemma chi_aeval_ratPoly_eq_zero {L : IntermediateField ℚ ℂ}
    (χ : L ≃ₐ[ℚ] L) {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ L) (p : ℚ[X])
    (hp0 : aeval ρ₀ p = 0) :
    aeval (χ ⟨ρ₀, hρ₀⟩ : ℂ) p = 0 := by
  have aux : ∀ q : ℚ[X], ∀ hq : aeval ρ₀ q ∈ L,
      (χ ⟨aeval ρ₀ q, hq⟩ : ℂ) = aeval (χ ⟨ρ₀, hρ₀⟩ : ℂ) q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      intro hq
      have h1 := aeval_ratPoly_in_rootField hρ₀ q₁
      have h2 := aeval_ratPoly_in_rootField hρ₀ q₂
      have hstep : (⟨aeval ρ₀ (q₁ + q₂), hq⟩ : L) = ⟨aeval ρ₀ q₁, h1⟩ + ⟨aeval ρ₀ q₂, h2⟩ :=
        Subtype.ext (by simp only [map_add]; rfl)
      have hadd : ∀ u v : L, ((u + v : L) : ℂ) = (u : ℂ) + (v : ℂ) := fun _ _ => rfl
      rw [hstep, map_add, hadd, ih₁ h1, ih₂ h2, map_add]
    | monomial n a =>
      intro hq
      have hqa : algebraMap ℚ ℂ a ∈ L := L.algebraMap_mem a
      have hstep : (⟨aeval ρ₀ (monomial n a), hq⟩ : L) =
          ⟨algebraMap ℚ ℂ a, hqa⟩ * ⟨ρ₀, hρ₀⟩ ^ n :=
        Subtype.ext (by simp only [aeval_monomial]; rfl)
      have ha_eq : (⟨algebraMap ℚ ℂ a, hqa⟩ : L) = algebraMap ℚ L a :=
        Subtype.ext (IsScalarTower.algebraMap_apply ℚ L ℂ a)
      have hfix : (χ ⟨algebraMap ℚ ℂ a, hqa⟩ : ℂ) = algebraMap ℚ ℂ a := by
        rw [ha_eq, AlgEquiv.commutes χ a, ← ha_eq]
      have hmul : ∀ u v : L, ((u * v : L) : ℂ) = (u : ℂ) * (v : ℂ) := fun _ _ => rfl
      have hpow : ∀ (u : L) (k : ℕ), ((u ^ k : L) : ℂ) = (u : ℂ) ^ k := fun u k => by
        induction k with
        | zero => rfl
        | succ k ihk => change ((u ^ k * u : L) : ℂ) = _; rw [hmul, ihk, pow_succ]
      rw [hstep, map_mul, map_pow, hmul, hfix, hpow]
      simp only [aeval_monomial]
  have hpL : aeval ρ₀ p ∈ L := by rw [hp0]; exact L.zero_mem
  have h1 := aux p hpL
  have hz : (⟨aeval ρ₀ p, hpL⟩ : L) = 0 := Subtype.ext hp0
  rw [hz, map_zero] at h1
  exact h1.symm

private lemma alignOneFiber_correct {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G)
    {out : LandauOut} (hμm : out.μM.Monic) (hμi : Irreducible out.μM)
    (hlen : out.roots.length = m)
    (e₂ : Fin (ansRoots O out.μM (alignLandauPrec f l m (baseNF ⟨0, hc.hl⟩)
      (alignFibΔ topSLP coordSLP).2 out)).length ≃ (fQ out.μM).rootSet ℂ)
    (he₂ : ∀ i, ‖toC ((ansRoots O out.μM (alignLandauPrec f l m (baseNF ⟨0, hc.hl⟩)
      (alignFibΔ topSLP coordSLP).2 out)).get i) - e₂ i‖ <
      (2 : ℝ) ^ (-(alignLandauPrec f l m (baseNF ⟨0, hc.hl⟩)
        (alignFibΔ topSLP coordSLP).2 out : ℤ)))
    {ρ₀ : ℂ} (_hρ₀_root : ρ₀ ∈ (fQ out.μM).rootSet ℂ) (hρ₀L : ρ₀ ∈ rootField (fQ f) ℂ)
    (hm_eq : minpoly ℚ ρ₀ = fQ out.μM)
    (hemb_val : aeval ρ₀ (listToPoly out.embK) = slpVal ℓ (topSLP ⟨0, hc.hl⟩))
    {lam_out : Fin out.roots.length ≃ Fin m}
    (hroots_val : ∀ r, aeval ρ₀ (listToPoly (out.roots.get r)) =
      slpVal ℓ (coordSLP ⟨0, hc.hl⟩ (lam_out r)))
    {y_glob : Fin f.natDegree → ℚ × ℚ}
    (hy_glob : ∀ k : Fin f.natDegree, ‖toC (y_glob k) - (ℓ k : ℂ)‖ ≤
      ((2 : ℝ) ^ alignGlobPrec f l m (baseNF ⟨0, hc.hl⟩)
        (alignFibΔ topSLP coordSLP).1 (alignFibΔ topSLP coordSLP).2)⁻¹)
    (c : Fin l) :
    let c₀ : Fin l := ⟨0, hc.hl⟩
    let K₀ := baseNF c₀
    let Δ_top := (alignFibΔ topSLP coordSLP).1
    let Δ_fib := (alignFibΔ topSLP coordSLP).2
    let P_glob := alignGlobPrec f l m K₀ Δ_top Δ_fib
    let P_align := alignLandauPrec f l m K₀ Δ_fib out
    let S_K := (polySize K₀.μ + 1) * K₀.μ.natDegree ^ 2
    let rs := ansRoots O out.μM P_align
    let thresh : ℚ := (1 / 4 : ℚ) ^ (S_K + 3)
    let topPt := (topSLP c).evalApprox P_glob y_glob
    let fibPts := (List.finRange m).map fun j => (coordSLP c j).evalApprox P_glob y_glob
    ∃ w_c ∈ G, w_c.right c₀ = c ∧
      (alignOneFiberP P_align out rs thresh topPt fibPts).run O =
        some ((finCongr (by simp [fibPts] : m = fibPts.length)).permCongr
          ((lam_out.symm.trans (finCongr hlen)) * (w_c.left c)⁻¹)) := by
  intro c₀ K₀ Δ_top Δ_fib P_glob P_align S_K rs thresh topPt fibPts
  have : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hV0 := hc.hbase_valid c₀
  have hμ_le : polySize out.μM ≤ landauOutSize out := by unfold landauOutSize; omega
  have hemb_sz : listSize out.embK ≤ landauOutSize out := by unfold landauOutSize; omega
  have hroot_f : ∀ k : Fin f.natDegree, ‖(ℓ k : ℂ)‖ ≤ (2 : ℝ) ^ polySize f :=
    fun k => norm_root_le hc.hg.1 (ℓ k).2
  have htop_err : ‖toC topPt - slpVal ℓ (topSLP c)‖ ≤ ((2 : ℝ) ^ (S_K + 4))⁻¹ := by
    have hΔc : slpΔ (topSLP c) ≤ Δ_top :=
      foldr_max_ge_one _ _ (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩)
    have hpg : slpΔ (topSLP c) * (polySize f + 4) ≤ P_glob := by
      have h1 : slpΔ (topSLP c) * (polySize f + 4) ≤ Δ_top * (polySize f + 4) :=
        Nat.mul_le_mul_right _ hΔc
      have h2 : S_K + 4 + Δ_top * (polySize f + 4) ≤ P_glob := le_max_left _ _
      omega
    have h1 := slp_err (topSLP c) (fun k => (ℓ k : ℂ)) y_glob hroot_f hy_glob hpg
    refine h1.trans ?_
    have hm1 : S_K + 4 + slpΔ (topSLP c) * (polySize f + 4) ≤ P_glob := by
      have h1' : slpΔ (topSLP c) * (polySize f + 4) ≤ Δ_top * (polySize f + 4) :=
        Nat.mul_le_mul_right _ hΔc
      have h2 : S_K + 4 + Δ_top * (polySize f + 4) ≤ P_glob := le_max_left _ _
      omega
    calc ((2 : ℝ) ^ P_glob)⁻¹ * (2 : ℝ) ^ (slpΔ (topSLP c) * (polySize f + 4))
        ≤ ((2 : ℝ) ^ (S_K + 4 + slpΔ (topSLP c) * (polySize f + 4)))⁻¹ *
            (2 : ℝ) ^ (slpΔ (topSLP c) * (polySize f + 4)) :=
          mul_le_mul_of_nonneg_right
            (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm1)) (by positivity)
      _ = ((2 : ℝ) ^ (S_K + 4))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  set S_fib := (Δ_fib * (polySize f + 2) + 1) * (l * m) ^ 2
  set P_res := max (S_K + 4) (S_fib + 3)
  have hfib_err : ∀ j : Fin m,
      ‖toC ((coordSLP c j).evalApprox P_glob y_glob) - slpVal ℓ (coordSLP c j)‖ ≤
        ((2 : ℝ) ^ (S_fib + 3))⁻¹ := fun j => by
    have hΔj : slpΔ (coordSLP c j) ≤ Δ_fib := foldr_max_ge_one _ _ (List.mem_flatMap.2
      ⟨c, List.mem_finRange c, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
    have hpg : slpΔ (coordSLP c j) * (polySize f + 4) ≤ P_glob := by
      have h1 : slpΔ (coordSLP c j) * (polySize f + 4) ≤ Δ_fib * (polySize f + 4) :=
        Nat.mul_le_mul_right _ hΔj
      have h2 : S_fib + 3 + Δ_fib * (polySize f + 4) ≤ P_glob := le_max_right _ _
      omega
    have h1 := slp_err (coordSLP c j) (fun k => (ℓ k : ℂ)) y_glob hroot_f hy_glob hpg
    refine h1.trans ?_
    have hm1 : S_fib + 3 + slpΔ (coordSLP c j) * (polySize f + 4) ≤ P_glob := by
      have h1' : slpΔ (coordSLP c j) * (polySize f + 4) ≤ Δ_fib * (polySize f + 4) :=
        Nat.mul_le_mul_right _ hΔj
      have h2 : S_fib + 3 + Δ_fib * (polySize f + 4) ≤ P_glob := le_max_right _ _
      omega
    calc ((2 : ℝ) ^ P_glob)⁻¹ * (2 : ℝ) ^ (slpΔ (coordSLP c j) * (polySize f + 4))
        ≤ ((2 : ℝ) ^ (S_fib + 3 + slpΔ (coordSLP c j) * (polySize f + 4)))⁻¹ *
            (2 : ℝ) ^ (slpΔ (coordSLP c j) * (polySize f + 4)) :=
          mul_le_mul_of_nonneg_right
            (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm1)) (by positivity)
      _ = ((2 : ℝ) ^ (S_fib + 3))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hex_root : ∃ z ∈ rs, distSq (hornerR P_align out.embK z) topPt ≤ thresh := by
    obtain ⟨π₀, hπ₀_mem, hπ₀_rel⟩ := hc.top_conj_exists c₀ c
    obtain ⟨χ₀, hχ₀⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π₀).1 hπ₀_mem
    set ρ_0c : ℂ := (χ₀ ⟨ρ₀, hρ₀L⟩ : ℂ)
    have hρ_0c_eval : aeval ρ_0c (fQ out.μM) = 0 := by
      rw [← hm_eq]
      exact chi_aeval_ratPoly_eq_zero χ₀ hρ₀L (minpoly ℚ ρ₀) (minpoly.aeval ℚ ρ₀)
    have hρ_0c_root : ρ_0c ∈ (fQ out.μM).rootSet ℂ :=
      (mem_rootSet_of_ne (irreducible_map_rat hμm.isPrimitive hμi).ne_zero).2 hρ_0c_eval
    have hρ_0c_emb : aeval ρ_0c (listToPoly out.embK) = slpVal ℓ (topSLP c) := by
      have hembL : aeval ρ₀ (listToPoly out.embK) ∈ rootField (fQ f) ℂ :=
        aeval_poly_in_rootField hρ₀L out.embK
      rw [← chi_aeval_listToPoly χ₀ hρ₀L out.embK hembL]
      have hs : (⟨aeval ρ₀ (listToPoly out.embK), hembL⟩ : rootField (fQ f) ℂ) =
          ⟨slpVal ℓ (topSLP c₀), slpVal_mem_rootField ℓ (topSLP c₀)⟩ :=
        Subtype.ext hemb_val
      rw [hs, aut_apply_slpVal ℓ χ₀ hχ₀ (topSLP c₀), hπ₀_rel]
    set i₀ := e₂.symm ⟨ρ_0c, hρ_0c_root⟩
    set z₀ := rs.get i₀
    refine ⟨z₀, List.get_mem rs i₀, ?_⟩
    have hz₀ : ‖toC z₀ - ρ_0c‖ < (2 : ℝ) ^ (-(P_align : ℤ)) := by
      have := he₂ i₀; rwa [Equiv.apply_symm_apply] at this
    have happ : ‖toC (hornerR P_align out.embK z₀) - slpVal ℓ (topSLP c)‖ ≤
        ((2 : ℝ) ^ P_res)⁻¹ / 8 := by
      have h' := align_horner_approx P_res out hμm hμ_le out.embK hemb_sz z₀ hρ_0c_root hz₀
      rwa [hρ_0c_emb] at h'
    have hPK_le : S_K + 4 ≤ P_res := le_max_left _ _
    have hpow1 : ((2 : ℝ) ^ P_res)⁻¹ / 8 ≤ ((2 : ℝ) ^ (S_K + 4))⁻¹ / 8 := by
      have : (2 : ℝ) ^ (S_K + 4) ≤ (2 : ℝ) ^ P_res := pow_le_pow_right₀ (by norm_num) hPK_le
      gcongr
    have htri : ‖toC (hornerR P_align out.embK z₀) - toC topPt‖ < (2 : ℝ) ^ (-(S_K + 3 : ℤ)) := by
      have h1 : ‖toC (hornerR P_align out.embK z₀) - toC topPt‖ ≤
          ‖toC (hornerR P_align out.embK z₀) - slpVal ℓ (topSLP c)‖ +
          ‖toC topPt - slpVal ℓ (topSLP c)‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (toC (hornerR P_align out.embK z₀))
          (slpVal ℓ (topSLP c)) (toC topPt)
        rwa [norm_sub_rev (slpVal ℓ (topSLP c)) (toC topPt)] at this
      have h3 : (2 : ℝ) ^ (-(S_K + 3 : ℤ)) = 2 * ((2 : ℝ) ^ (S_K + 4))⁻¹ := by
        rw [show (-(S_K + 3 : ℤ)) = -((S_K + 3 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
          pow_succ, mul_inv]; ring
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ (S_K + 4))⁻¹ := by positivity
      linarith
    rw [← Rat.cast_le (K := ℝ), distSq_cast]
    have hth_cast : ((thresh : ℚ) : ℝ) = ((2 : ℝ) ^ (-(S_K + 3 : ℤ))) ^ 2 := by
      rw [quarter_pow_cast, show (-(S_K + 3 : ℤ)) = -((S_K + 3 : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast]
    rw [hth_cast]
    exact (pow_lt_pow_left₀ htri (norm_nonneg _) two_ne_zero).le
  set z_sel := (selectRootP P_align out.embK topPt thresh rs).run O
  have hz_spec := selectRootP_spec hO P_align out.embK topPt thresh rs hex_root
  change z_sel ∈ rs ∧ distSq (hornerR P_align out.embK z_sel) topPt ≤ thresh at hz_spec
  obtain ⟨iz, hiz⟩ := List.mem_iff_get.1 hz_spec.1
  set ρ_c : ℂ := ((e₂ iz : (fQ out.μM).rootSet ℂ) : ℂ)
  have hρ_c_root : ρ_c ∈ (fQ out.μM).rootSet ℂ := (e₂ iz).2
  have hρ_c_eval : aeval ρ_c (fQ out.μM) = 0 := (mem_rootSet.1 hρ_c_root).2
  have hz_close : ‖toC z_sel - ρ_c‖ < (2 : ℝ) ^ (-(P_align : ℤ)) := by
    rw [← hiz]; exact he₂ iz
  have hemb_fix : aeval ρ_c (listToPoly out.embK) = slpVal ℓ (topSLP c) := by
    have hconj_eval : aeval ρ_c (minpoly ℚ ρ₀) = 0 := by rw [hm_eq]; exact hρ_c_eval
    obtain ⟨χ_tmp, hχ_tmp⟩ := conj_in_rootField_of_eq hρ₀L hconj_eval
    have hroot_tmp : aeval ρ_c (listToPoly out.embK) ∈ (fQ K₀.μ).rootSet ℂ := by
      have hembL : aeval ρ₀ (listToPoly out.embK) ∈ rootField (fQ f) ℂ :=
        aeval_poly_in_rootField hρ₀L out.embK
      have h_eq : (χ_tmp ⟨slpVal ℓ (topSLP c₀), slpVal_mem_rootField ℓ (topSLP c₀)⟩ : ℂ) =
          aeval ρ_c (listToPoly out.embK) := by
        rw [← hχ_tmp, ← chi_aeval_listToPoly χ_tmp hρ₀L out.embK hembL]
        exact congrArg (fun w : rootField (fQ f) ℂ => (χ_tmp w : ℂ)) (Subtype.ext hemb_val.symm)
      rw [← h_eq]
      have hm0 : aeval (slpVal ℓ (topSLP c₀)) (fQ K₀.μ) = 0 :=
        (mem_rootSet.1 (hc.hbase_roots c₀ c₀)).2
      have hirrK0 : Irreducible (fQ K₀.μ) := irreducible_map_rat hV0.1.isPrimitive hV0.2.1
      refine (mem_rootSet_of_ne hirrK0.ne_zero).2 ?_
      exact chi_aeval_ratPoly_eq_zero χ_tmp (slpVal_mem_rootField ℓ (topSLP c₀)) (fQ K₀.μ) hm0
    by_contra hne
    have hsep_K := rootSet_K0_sep hV0 (slpVal ℓ (topSLP c)) (hc.hbase_roots c₀ c)
      (aeval ρ_c (listToPoly out.embK)) hroot_tmp (Ne.symm hne)
    have happ : ‖toC (hornerR P_align out.embK z_sel) - aeval ρ_c (listToPoly out.embK)‖ ≤
        ((2 : ℝ) ^ P_res)⁻¹ / 8 :=
      align_horner_approx P_res out hμm hμ_le out.embK hemb_sz z_sel hρ_c_root hz_close
    have hPK_le : S_K + 4 ≤ P_res := le_max_left _ _
    have hpow1 : ((2 : ℝ) ^ P_res)⁻¹ / 8 ≤ ((2 : ℝ) ^ (S_K + 4))⁻¹ / 8 := by
      have : (2 : ℝ) ^ (S_K + 4) ≤ (2 : ℝ) ^ P_res := pow_le_pow_right₀ (by norm_num) hPK_le
      gcongr
    have h1 : ‖toC (hornerR P_align out.embK z_sel) - aeval ρ_c (listToPoly out.embK)‖ ≤
        ((2 : ℝ) ^ S_K)⁻¹ / 128 := by
      have h16 : (2 : ℝ) ^ (S_K + 4) = (2 : ℝ) ^ S_K * 16 := by rw [pow_add]; norm_num
      rw [h16, mul_inv] at hpow1
      exact (happ.trans hpow1).trans_eq (by ring)
    have h2 : ‖toC topPt - slpVal ℓ (topSLP c)‖ ≤ ((2 : ℝ) ^ S_K)⁻¹ / 16 := by
      have h16 : (2 : ℝ) ^ (S_K + 4) = (2 : ℝ) ^ S_K * 16 := by rw [pow_add]; norm_num
      rw [h16, mul_inv] at htop_err; exact htop_err
    have htri : ((2 : ℝ) ^ S_K)⁻¹ / 2 < ‖toC (hornerR P_align out.embK z_sel) - toC topPt‖ := by
      have h_eq : slpVal ℓ (topSLP c) - aeval ρ_c (listToPoly out.embK) =
          (slpVal ℓ (topSLP c) - toC topPt) + (toC topPt - toC (hornerR P_align out.embK z_sel)) +
            (toC (hornerR P_align out.embK z_sel) - aeval ρ_c (listToPoly out.embK)) := by ring
      have hle : ‖slpVal ℓ (topSLP c) - aeval ρ_c (listToPoly out.embK)‖ ≤
          ‖toC topPt - slpVal ℓ (topSLP c)‖ + ‖toC (hornerR P_align out.embK z_sel) - toC topPt‖ +
            ‖toC (hornerR P_align out.embK z_sel) - aeval ρ_c (listToPoly out.embK)‖ := by
        rw [h_eq]
        calc ‖(slpVal ℓ (topSLP c) - toC topPt) + (toC topPt - toC (hornerR P_align out.embK z_sel)) +
              (toC (hornerR P_align out.embK z_sel) - aeval ρ_c (listToPoly out.embK))‖
            ≤ ‖(slpVal ℓ (topSLP c) - toC topPt) + (toC topPt - toC (hornerR P_align out.embK z_sel))‖ +
              ‖toC (hornerR P_align out.embK z_sel) - aeval ρ_c (listToPoly out.embK)‖ := norm_add_le _ _
          _ ≤ (‖slpVal ℓ (topSLP c) - toC topPt‖ + ‖toC topPt - toC (hornerR P_align out.embK z_sel)‖) +
              ‖toC (hornerR P_align out.embK z_sel) - aeval ρ_c (listToPoly out.embK)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ = _ := by
            rw [norm_sub_rev (slpVal ℓ (topSLP c)) (toC topPt),
              norm_sub_rev (toC topPt) (toC (hornerR P_align out.embK z_sel))]
      change ((2 : ℝ) ^ S_K)⁻¹ ≤ _ at hsep_K
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ S_K)⁻¹ := by positivity
      linarith
    have hsq : ((2 : ℝ) ^ (S_K + 3))⁻¹ < ‖toC (hornerR P_align out.embK z_sel) - toC topPt‖ := by
      have h8 : ((2 : ℝ) ^ (S_K + 3) : ℝ)⁻¹ = ((2 : ℝ) ^ S_K)⁻¹ / 8 := by
        rw [pow_add, mul_inv]; norm_num; ring
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ S_K)⁻¹ := by positivity
      linarith
    have hle_th : distSq (hornerR P_align out.embK z_sel) topPt ≤ thresh := hz_spec.2
    rw [← Rat.cast_le (K := ℝ), distSq_cast, quarter_pow_cast] at hle_th
    have hlt_th : (((2 : ℝ) ^ (S_K + 3))⁻¹) ^ 2 < ‖toC (hornerR P_align out.embK z_sel) - toC topPt‖ ^ 2 :=
      pow_lt_pow_left₀ hsq (by positivity) two_ne_zero
    linarith
  have hconj_eval : aeval ρ_c (minpoly ℚ ρ₀) = 0 := by rw [hm_eq]; exact hρ_c_eval
  obtain ⟨χ, hχ⟩ := conj_in_rootField_of_eq hρ₀L hconj_eval
  set π : Perm (Fin f.natDegree) := permOfAut (fQ f) ℂ ℓ χ
  have hπ_mem : π ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ χ
  have hπ_eq : ∀ i : Fin f.natDegree,
      (χ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ : ℂ) = ℓ (π i) :=
    fun i => (coe_permOfAut (fQ f) ℂ ℓ χ i).symm
  obtain ⟨w_c, hw_c_mem, hw_c_top, hw_c_coord⟩ := hc.hG_back π hπ_mem
  have hwc_right : w_c.right c₀ = c := hc.htop_inj (by
    have hembL : aeval ρ₀ (listToPoly out.embK) ∈ rootField (fQ f) ℂ :=
      aeval_poly_in_rootField hρ₀L out.embK
    have h1 : (χ ⟨slpVal ℓ (topSLP c₀), slpVal_mem_rootField ℓ (topSLP c₀)⟩ : ℂ) =
        aeval ρ_c (listToPoly out.embK) := by
      rw [← hχ, ← chi_aeval_listToPoly χ hρ₀L out.embK hembL]
      exact congrArg (fun w : rootField (fQ f) ℂ => (χ w : ℂ)) (Subtype.ext hemb_val.symm)
    dsimp only
    rw [← hw_c_top c₀, ← aut_apply_slpVal ℓ χ hπ_eq (topSLP c₀), h1, hemb_fix])
  have hroots_c : ∀ r : Fin out.roots.length,
      aeval ρ_c (listToPoly (out.roots.get r)) = slpVal ℓ (coordSLP c (w_c.left c (lam_out r))) := by
    intro r
    have hrL : aeval ρ₀ (listToPoly (out.roots.get r)) ∈ rootField (fQ f) ℂ :=
      aeval_poly_in_rootField hρ₀L (out.roots.get r)
    rw [← hχ, ← chi_aeval_listToPoly χ hρ₀L (out.roots.get r) hrL]
    have hs : (⟨aeval ρ₀ (listToPoly (out.roots.get r)), hrL⟩ : rootField (fQ f) ℂ) =
        ⟨slpVal ℓ (coordSLP c₀ (lam_out r)), slpVal_mem_rootField ℓ (coordSLP c₀ (lam_out r))⟩ :=
      Subtype.ext (hroots_val r)
    rw [hs, aut_apply_slpVal ℓ χ hπ_eq (coordSLP c₀ (lam_out r)), hw_c_coord c₀ (lam_out r), hwc_right]
  set ψ_c : Fin out.roots.length ≃ Fin m := lam_out.trans (w_c.left c)
  set wList := out.roots.map fun q => hornerR P_align q z_sel
  have happrox_r : ∀ r : Fin out.roots.length,
      ‖toC (wList.getD r (0, 0)) - slpVal ℓ (coordSLP c (ψ_c r))‖ ≤ ((2 : ℝ) ^ S_fib)⁻¹ / 64 := fun r => by
    have hget : wList.getD r (0, 0) = hornerR P_align (out.roots.get r) z_sel := by simp [wList]
    have hr_sz : listSize (out.roots.get r) ≤ landauOutSize out := listSize_root_le out r
    have hψ : ψ_c r = w_c.left c (lam_out r) := rfl
    have happ : ‖toC (hornerR P_align (out.roots.get r) z_sel) -
        aeval ρ_c (listToPoly (out.roots.get r))‖ ≤ ((2 : ℝ) ^ P_res)⁻¹ / 8 :=
      align_horner_approx P_res out hμm hμ_le (out.roots.get r) hr_sz z_sel hρ_c_root hz_close
    rw [hget, hψ, ← hroots_c r]
    have hPF_le : S_fib + 3 ≤ P_res := le_max_right _ _
    have hpow : ((2 : ℝ) ^ P_res)⁻¹ / 8 ≤ ((2 : ℝ) ^ (S_fib + 3))⁻¹ / 8 := by
      have : (2 : ℝ) ^ (S_fib + 3) ≤ (2 : ℝ) ^ P_res := pow_le_pow_right₀ (by norm_num) hPF_le
      gcongr
    have h64 : ((2 : ℝ) ^ (S_fib + 3))⁻¹ / 8 = ((2 : ℝ) ^ S_fib)⁻¹ / 64 := by
      rw [pow_add, mul_inv]; norm_num; ring
    exact (happ.trans hpow).trans_eq h64
  obtain ⟨-, -, -, -, hfib_sep⟩ := alignFib_sep_set hc
  have hinvLabs : ∀ j : Fin m,
      (fibPts.map fun w => (nearestIdxP w wList).run O).getD j 0 = (ψ_c.symm j : ℕ) := by
    intro j
    rw [List.getD_eq_getElem _ _ (by simp [fibPts]), List.getElem_map, List.getElem_map,
      List.getElem_finRange, Fin.cast_mk, run_nearestIdxP hO]
    have hpos_r : 0 < out.roots.length := by have := hc.hm; omega
    have hne_w : wList ≠ [] := List.ne_nil_of_length_pos (by simp [wList, hpos_r])
    set r₀ : Fin out.roots.length := ψ_c.symm j
    have hψ_r₀ : ψ_c r₀ = j := Equiv.apply_symm_apply ψ_c j
    refine nearestIdx_unique hne_w (r₀ := r₀) (by simp [wList]) ?_
    intro k hk hne_k
    have hk' : k < out.roots.length := by simp only [wList, List.length_map] at hk; exact hk
    set rk : Fin out.roots.length := ⟨k, hk'⟩
    have hne_rk : ψ_c rk ≠ j := fun h => hne_k (by
      have := congrArg ψ_c.symm h
      rw [Equiv.symm_apply_apply, ← hψ_r₀, Equiv.symm_apply_apply] at this
      exact congrArg Fin.val this)
    have hsep_val : ((2 : ℝ) ^ S_fib)⁻¹ ≤ ‖slpVal ℓ (coordSLP c (ψ_c rk)) - slpVal ℓ (coordSLP c j)‖ :=
      hfib_sep _ (Finset.mem_image.2 ⟨(c, ψ_c rk), Finset.mem_univ _, rfl⟩)
        _ (Finset.mem_image.2 ⟨(c, j), Finset.mem_univ _, rfl⟩)
        (fun hEq => hne_rk (hc.hcoord_inj c hEq))
    have he₁ := happrox_r r₀
    rw [hψ_r₀] at he₁
    have he₂_r := happrox_r rk
    have hfj : ‖toC ((coordSLP c j).evalApprox P_glob y_glob) - slpVal ℓ (coordSLP c j)‖ ≤
        ((2 : ℝ) ^ S_fib)⁻¹ / 8 := by
      have h1 := hfib_err j
      have h8 : ((2 : ℝ) ^ (S_fib + 3))⁻¹ = ((2 : ℝ) ^ S_fib)⁻¹ / 8 := by
        rw [pow_add, mul_inv]; norm_num; ring
      exact h1.trans_eq h8
    have t1 : ‖toC ((coordSLP c j).evalApprox P_glob y_glob) - toC (wList.getD r₀ (0, 0))‖ ≤
        ((2 : ℝ) ^ S_fib)⁻¹ / 8 + ((2 : ℝ) ^ S_fib)⁻¹ / 64 := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC ((coordSLP c j).evalApprox P_glob y_glob))
        (slpVal ℓ (coordSLP c j)) (toC (wList.getD r₀ (0, 0)))
      rw [norm_sub_rev (slpVal ℓ (coordSLP c j)) (toC (wList.getD r₀ (0, 0)))] at this
      linarith
    have t2 : ‖slpVal ℓ (coordSLP c (ψ_c rk)) - slpVal ℓ (coordSLP c j)‖ -
        (((2 : ℝ) ^ S_fib)⁻¹ / 8 + ((2 : ℝ) ^ S_fib)⁻¹ / 64) ≤
        ‖toC ((coordSLP c j).evalApprox P_glob y_glob) - toC (wList.getD rk (0, 0))‖ := by
      have h_eq : slpVal ℓ (coordSLP c (ψ_c rk)) - slpVal ℓ (coordSLP c j) =
          (slpVal ℓ (coordSLP c (ψ_c rk)) - toC (wList.getD rk (0, 0))) +
          (toC (wList.getD rk (0, 0)) - toC ((coordSLP c j).evalApprox P_glob y_glob)) +
          (toC ((coordSLP c j).evalApprox P_glob y_glob) - slpVal ℓ (coordSLP c j)) := by ring
      have hle : ‖slpVal ℓ (coordSLP c (ψ_c rk)) - slpVal ℓ (coordSLP c j)‖ ≤
          ‖toC (wList.getD rk (0, 0)) - slpVal ℓ (coordSLP c (ψ_c rk))‖ +
          ‖toC ((coordSLP c j).evalApprox P_glob y_glob) - toC (wList.getD rk (0, 0))‖ +
          ‖toC ((coordSLP c j).evalApprox P_glob y_glob) - slpVal ℓ (coordSLP c j)‖ := by
        rw [h_eq]
        calc ‖(slpVal ℓ (coordSLP c (ψ_c rk)) - toC (wList.getD rk (0, 0))) +
              (toC (wList.getD rk (0, 0)) - toC ((coordSLP c j).evalApprox P_glob y_glob)) +
              (toC ((coordSLP c j).evalApprox P_glob y_glob) - slpVal ℓ (coordSLP c j))‖
            ≤ ‖(slpVal ℓ (coordSLP c (ψ_c rk)) - toC (wList.getD rk (0, 0))) +
              (toC (wList.getD rk (0, 0)) - toC ((coordSLP c j).evalApprox P_glob y_glob))‖ +
              ‖toC ((coordSLP c j).evalApprox P_glob y_glob) - slpVal ℓ (coordSLP c j)‖ := norm_add_le _ _
          _ ≤ (‖slpVal ℓ (coordSLP c (ψ_c rk)) - toC (wList.getD rk (0, 0))‖ +
              ‖toC (wList.getD rk (0, 0)) - toC ((coordSLP c j).evalApprox P_glob y_glob)‖) +
              ‖toC ((coordSLP c j).evalApprox P_glob y_glob) - slpVal ℓ (coordSLP c j)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ = _ := by
            rw [norm_sub_rev (slpVal ℓ (coordSLP c (ψ_c rk))),
              norm_sub_rev (toC (wList.getD rk (0, 0))) (toC ((coordSLP c j).evalApprox P_glob y_glob))]
      linarith
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ S_fib)⁻¹ := by positivity
    have hlt_norm : ‖toC ((coordSLP c j).evalApprox P_glob y_glob) - toC (wList.getD r₀ (0, 0))‖ <
        ‖toC ((coordSLP c j).evalApprox P_glob y_glob) - toC (wList.getD rk (0, 0))‖ := by
      linarith
    rw [← Rat.cast_lt (K := ℝ), distSq_cast, distSq_cast]
    exact pow_lt_pow_left₀ hlt_norm (norm_nonneg _) two_ne_zero
  have hfib_len : m = fibPts.length := by simp [fibPts]
  let τ_m : Perm (Fin m) := (lam_out.symm.trans (finCongr hlen)) * (w_c.left c)⁻¹
  let τ : Perm (Fin fibPts.length) := (finCongr hfib_len).permCongr τ_m
  have hperm_eq : permOfList fibPts.length (fibPts.map fun w => (nearestIdxP w wList).run O) = some τ := by
    refine permOfList_eq_of_fn (by simp [fibPts, hc.hm]) τ _ (by simp) fun idx => ?_
    have hm_idx : idx.1 < m := by simpa [fibPts] using idx.isLt
    let j : Fin m := ⟨idx.1, hm_idx⟩
    have hj := hinvLabs j
    have hτ : (τ idx).1 = (ψ_c.symm j).1 := by
      have h1 : idx = finCongr hfib_len j := Fin.ext rfl
      rw [h1]
      change ((finCongr hfib_len).permCongr τ_m (finCongr hfib_len j)).1 = (ψ_c.symm j).1
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl
    simpa [j, hτ] using hj
  refine ⟨w_c, hw_c_mem, hwc_right, ?_⟩
  simp only [alignOneFiberP, Prog.run_bind, Prog.run_mapM, Prog.run_pure']
  change permOfList fibPts.length (fibPts.map fun w => (nearestIdxP w wList).run O) = some τ
  exact hperm_eq

private lemma list_sum_flatMap {α : Type*} (xs : List α) (g : α → List ℕ) :
    (xs.flatMap g).sum = (xs.map fun x => (g x).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma alignCoordSLP_fib_measure_le {n l m : ℕ}
    (coordSLP : Fin l → Fin m → SLP n) (piAlign : Fin l → Perm (Fin m))
    (c : Fin l) (h : Perm (Fin m)) :
    (((List.finRange m).map fun j => alignCoordSLP coordSLP piAlign c (h j)).map slpMeasure).sum ≤
      ((List.finRange l).flatMap fun c' => (List.finRange m).map fun j => slpMeasure (coordSLP c' j)).sum := by
  have h1 : (((List.finRange m).map fun j => alignCoordSLP coordSLP piAlign c (h j)).map slpMeasure).sum =
      ∑ j : Fin m, slpMeasure (coordSLP c (piAlign c (h j))) := by
    dsimp only [alignCoordSLP]; rw [List.map_map, Fin.sum_univ_def]; rfl
  have h2 : ∑ j : Fin m, slpMeasure (coordSLP c (piAlign c (h j))) = ∑ j : Fin m, slpMeasure (coordSLP c j) :=
    Finset.sum_equiv (h.trans (piAlign c)) (fun _ => by simp) (fun _ _ => rfl)
  have h3 : (∑ j : Fin m, slpMeasure (coordSLP c j)) =
      ((List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum := by rw [Fin.sum_univ_def]
  have h4 := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun c' : Fin l => ((List.finRange m).map fun j => slpMeasure (coordSLP c' j)).sum)
    (List.mem_finRange c))
  rw [list_sum_flatMap]; omega

private lemma case2FiberAlign_sep_conj {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ}
    {piAlign : Fin l → Perm (Fin m)} {H0_els : List (Perm (Fin m))} {G' : Subgroup (Wr m l)}
    (hc' : Case2CoreHyp a ℓ topSLP (alignCoordSLP coordSLP piAlign) baseNF topGens baseCap G')
    (hG'_fib : ∀ w ∈ G', ∀ c : Fin l, w.left c ∈ H0_els)
    (hH0_sub : ExplicitSubgroup H0_els H0_els) (c₀ : Fin l)
    {t : ℤ} (ht0 : 0 ≤ t) (ht_le : t ≤ ((m * H0_els.length ^ 2 : ℕ) : ℤ)) :
    let coord' := alignCoordSLP coordSLP piAlign
    let allFibMeasures := ((List.finRange l).flatMap fun c =>
      (List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum
    let Δ_horner := (3 * allFibMeasures + (bitLen ((m * H0_els.length ^ 2 : ℕ) : ℤ) + 9) * m + 6) ^ 3 + 1
    let Eset : Finset ℂ := Finset.univ.image fun p : Fin l × Fin H0_els.length =>
      slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coord' p.1 (H0_els[p.2] j)))
    let Es := H0_els.map fun h => hornerSanSLP t ((List.finRange m).map fun j => coord' c₀ (h j))
    (∀ e ∈ Eset, e ∈ rootField (fQ f) ℂ) ∧
    (∀ e ∈ Eset, IsIntegral ℤ e) ∧
    (∀ σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      ∀ x : rootField (fQ f) ℂ, (x : ℂ) ∈ Eset → (σ x : ℂ) ∈ Eset) ∧
    Eset.card ≤ l * H0_els.length + 1 ∧
    (∀ e ∈ Eset, ‖e‖ ≤ (2 : ℝ) ^ (max Δ_horner ((Es.map slpΔ).foldr max 1) * (polySize f + 2))) ∧
    (∀ E ∈ Es, slpVal ℓ E ∈ Eset) := by
  intro coord' allFibMeasures Δ_horner Eset Es
  have hDelta : ∀ (c : Fin l) (h : Perm (Fin m)),
      slpΔ (hornerSanSLP t ((List.finRange m).map fun j => coord' c (h j))) ≤ Δ_horner := by
    intro c h
    let Es_ch := (List.finRange m).map fun j => coord' c (h j)
    have hmeas_eq : (Es_ch.map slpMeasure).sum ≤ allFibMeasures :=
      alignCoordSLP_fib_measure_le coordSLP piAlign c h
    have hsz_eq : (Es_ch.map SLP.size).sum ≤ allFibMeasures := by
      have : (Es_ch.map SLP.size).sum ≤ (Es_ch.map slpMeasure).sum :=
        List.sum_le_sum fun E _ => by unfold slpMeasure; omega
      omega
    have hm_le := hornerSanSLP_measure_le t Es_ch
    have hbit : bitLen t ≤ bitLen ((m * H0_els.length ^ 2 : ℕ) : ℤ) := bitLen_mono_nonneg ht0 ht_le
    have hlen_ch : Es_ch.length = m := by simp [Es_ch]
    rw [hlen_ch] at hm_le
    have hm_bnd : slpMeasure (hornerSanSLP t Es_ch) ≤
        3 * allFibMeasures + (bitLen ((m * H0_els.length ^ 2 : ℕ) : ℤ) + 9) * m + 5 := by
      have hmul : (bitLen t + 9) * m ≤ (bitLen ((m * H0_els.length ^ 2 : ℕ) : ℤ) + 9) * m :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    set E := hornerSanSLP t Es_ch
    have hE_s : E.size + 1 ≤ 3 * allFibMeasures + (bitLen ((m * H0_els.length ^ 2 : ℕ) : ℤ) + 9) * m + 6 := by
      unfold slpMeasure at hm_bnd; omega
    have hE_d : E.deg + 1 ≤ 3 * allFibMeasures + (bitLen ((m * H0_els.length ^ 2 : ℕ) : ℤ) + 9) * m + 6 := by
      unfold slpMeasure at hm_bnd; omega
    unfold slpΔ
    calc (E.size + 1) ^ 2 * (E.deg + 1) + 1
        ≤ (3 * allFibMeasures + (bitLen ((m * H0_els.length ^ 2 : ℕ) : ℤ) + 9) * m + 6) ^ 2 *
          (3 * allFibMeasures + (bitLen ((m * H0_els.length ^ 2 : ℕ) : ℤ) + 9) * m + 6) + 1 :=
          Nat.succ_le_succ (Nat.mul_le_mul (Nat.pow_le_pow_left hE_s 2) hE_d)
      _ = Δ_horner := by simp [Δ_horner, pow_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨⟨c, idx⟩, -, rfl⟩ := Finset.mem_image.1 he; exact slpVal_mem_rootField ℓ _
  · intro e he; obtain ⟨⟨c, idx⟩, -, rfl⟩ := Finset.mem_image.1 he; exact slpVal_isIntegral hc'.hg.1 ℓ _
  · intro σ x hx; obtain ⟨⟨c, idx⟩, -, hcx⟩ := Finset.mem_image.1 hx
    have hπ_mem : permOfAut (fQ f) ℂ ℓ σ ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ σ
    have hπ_eq : ∀ i : Fin f.natDegree,
        (σ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ : ℂ) = ℓ (permOfAut (fQ f) ℂ ℓ σ i) :=
      fun i => (coe_permOfAut (fQ f) ℂ ℓ σ i).symm
    have hsx : x = ⟨slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coord' c (H0_els[idx] j))),
        slpVal_mem_rootField ℓ _⟩ := Subtype.ext hcx.symm
    rw [hsx, aut_apply_slpVal ℓ σ hπ_eq]
    obtain ⟨w, hwG', -, hw_coord⟩ := hc'.hG_back _ hπ_mem
    have hmul_in : w.left (w.right c) * H0_els[idx] ∈ H0_els :=
      (hH0_sub.2.2.2 _ (hG'_fib w hwG' (w.right c)) _ (List.getElem_mem idx.isLt)).1
    obtain ⟨idx', hidx'_lt, hidx'_eq⟩ := List.mem_iff_getElem.1 hmul_in
    have hval_eq : slpVal ℓ ((hornerSanSLP t ((List.finRange m).map fun j =>
          coord' c (H0_els[idx] j))).relabel (permOfAut (fQ f) ℂ ℓ σ)) =
        slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coord' (w.right c) (H0_els[idx'] j))) := by
      have hh : ∀ (c' : Fin l) (σ' : Perm (Fin m)) (ρ : Perm (Fin f.natDegree)),
          slpVal ℓ ((hornerSanSLP t ((List.finRange m).map fun j => coord' c' (σ' j))).relabel ρ) =
            ∑ j : Fin m, (t : ℂ) ^ j.1 * slpVal ℓ ((coord' c' (σ' j)).relabel ρ) := fun c' σ' ρ => by
        rw [hornerSanSLP_relabel]
        refine Finset.sum_equiv (finCongr (by simp)) (fun _ => by simp) fun y _ => ?_
        rw [Fin.getElem_fin, List.getElem_map, List.getElem_finRange]; simp only [finCongr_apply]; rfl
      have hrel_rhs : slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coord' (w.right c) (H0_els[idx'] j))) =
          slpVal ℓ ((hornerSanSLP t ((List.finRange m).map fun j => coord' (w.right c) (H0_els[idx'] j))).relabel
            (1 : Perm (Fin f.natDegree))) := by simp only [slpVal, SLP.eval_relabel, Equiv.Perm.coe_one]; rfl
      rw [hrel_rhs, hh c (H0_els[idx]) (permOfAut (fQ f) ℂ ℓ σ), hh (w.right c) (H0_els[idx']) 1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_coord c (H0_els[idx] j)]; simp only [slpVal, SLP.eval_relabel, Equiv.Perm.coe_one, hidx'_eq]; rfl
    rw [hval_eq]; exact Finset.mem_image.2 ⟨(w.right c, ⟨idx', hidx'_lt⟩), Finset.mem_univ _, rfl⟩
  · calc Eset.card ≤ (Finset.univ : Finset (Fin l × Fin H0_els.length)).card := Finset.card_image_le
      _ = l * H0_els.length := by simp
      _ ≤ l * H0_els.length + 1 := Nat.le_succ _
  · intro e he; obtain ⟨⟨c, idx⟩, -, rfl⟩ := Finset.mem_image.1 he
    let h_elem : Perm (Fin m) := H0_els[idx]
    have hΔ := (hDelta c h_elem).trans (le_max_left Δ_horner ((Es.map slpΔ).foldr max 1))
    exact (slp_val_le _ (fun k => (ℓ k : ℂ)) (fun k => norm_root_le hc'.hg.1 (ℓ k).2)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔ))
  · intro E hE; obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hE
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hh
    exact Finset.mem_image.2 ⟨(c₀, ⟨idx, hidx⟩), Finset.mem_univ _, rfl⟩

/-- Complete soundness and structural guarantees of `case2FiberAlignP` under `Case2CoreHyp`. -/
theorem case2FiberAlignP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G) :
    ∃ res : Case2AlignedData l m,
      (case2FiberAlignP f a topSLP coordSLP baseNF baseCap).run O = some res ∧
      let c₀ : Fin l := ⟨0, hc.hl⟩
      let coord' := alignCoordSLP coordSLP res.piAlign
      let α : Wr m l := SemidirectProduct.inl res.piAlign
      let G' : Subgroup (Wr m l) := G.map (MulAut.conj α⁻¹).toMonoidHom
      res.piAlign c₀ = 1 ∧
      Case2CoreHyp a ℓ topSLP coord' baseNF topGens baseCap G' ∧
      (∀ w ∈ G', ∀ c : Fin l, w.left c ∈ res.H0_els) ∧
      (∀ w : Wr m l, w ∈ G ↔ α⁻¹ * w * α ∈ G') ∧
      ExplicitSubgroup res.H0_els res.H0_els ∧
      res.H0_els.length ≤ baseCap ∧
      (∀ h : Perm (Fin m), h ∈ res.H0_els ↔
        h ∈ (G.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀)) ∧
      genGroup res.H0_gens = (G.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀) ∧
      ExplicitChiefSeriesSpec res.H0_els res.chief ∧
      (0 ≤ res.sepT ∧ res.sepT ≤ ((m * res.H0_els.length ^ 2 : ℕ) : ℤ)) ∧
      ∀ (c : Fin l) (h₁ h₂ : Perm (Fin m)), h₁ ∈ res.H0_els → h₂ ∈ res.H0_els → h₁ ≠ h₂ →
        slpVal ℓ (hornerSanSLP res.sepT ((List.finRange m).map fun j => coord' c (h₁ j))) ≠
        slpVal ℓ (hornerSanSLP res.sepT ((List.finRange m).map fun j => coord' c (h₂ j))) := by
  have hl0 : l ≠ 0 := Nat.ne_of_gt hc.hl
  have hm0 : m ≠ 0 := Nat.ne_of_gt hc.hm
  set c₀ : Fin l := ⟨0, hc.hl⟩
  set K₀ := baseNF c₀
  set Δ_pair := alignFibΔ topSLP coordSLP
  set Δ_top := Δ_pair.1
  set Δ_fib := Δ_pair.2
  set S_K := (polySize K₀.μ + 1) * K₀.μ.natDegree ^ 2
  set P_glob := alignGlobPrec f l m K₀ Δ_top Δ_fib
  set pairs := alignConjPairs topSLP coordSLP c₀
  set h₀ := (symPolyNFP f a K₀ pairs).run O
  have hh0_spec := symPolyNF_spec hO hc.symPolyNFSpec
  have hh0_prod : h₀.toC K₀ = ∏ j : Fin m, (X - C (slpVal ℓ (coordSLP c₀ j))) := by
    have hhead : (pairs.head?.map Prod.snd).getD [] = (List.finRange m).map (coordSLP c₀) := rfl
    rw [hh0_spec.2, hhead, List.map_map, list_prod_eq_fin_prod]
    refine Finset.prod_equiv (finCongr (by simp : (List.finRange m).length = m))
      (fun _ => by simp) fun i _ => ?_
    rw [Fin.getElem_fin, List.getElem_finRange]
    rfl
  obtain ⟨_, _, _, hcard0⟩ := hc.galPermGroup_h0_eq hh0_prod
  have hsepK0 : (h₀.toK K₀).Separable :=
    (Polynomial.separable_map (algebraMap K₀.field ℂ)).1 (by
      rw [NFPoly.map_toK, hh0_prod]
      exact Polynomial.separable_prod_X_sub_C_iff.2 (hc.hcoord_inj c₀))
  obtain ⟨hL1, -⟩ := hO.landau K₀ h₀ baseCap (hc.hbase_valid c₀) hsepK0 hc.hcap
  obtain ⟨out, hout, hout_spec⟩ := hL1 hcard0
  obtain ⟨_, _, _, ρ₀, hρ₀_root, hρ₀L, hm_eq, hemb_val, lam_out, hroots_val, hperm_H0⟩ :=
    case2FiberAlign_core_exists_root hc hh0_prod hout_spec
  have hlen : out.roots.length = m := by simpa using Fintype.card_congr lam_out
  obtain ⟨hμm, hμi, _, _, _, _, _, hnd_perms, _⟩ := hout_spec
  have hirrμ : Irreducible (fQ out.μM) := irreducible_map_rat hμm.isPrimitive hμi
  set P_align := alignLandauPrec f l m K₀ Δ_fib out
  set cLab := (labApproxP f a P_glob).run O
  set y_glob : Fin f.natDegree → ℚ × ℚ := fun i => cLab.getD i (0, 0)
  obtain ⟨-, hy_lab⟩ := labApprox_spec hO hc.hg P_glob
  have hy_glob : ∀ k : Fin f.natDegree, ‖toC (y_glob k) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ P_glob)⁻¹ := fun k => by
    have := (hy_lab k).le; rwa [zpow_neg, zpow_natCast] at this
  set thresh : ℚ := (1 / 4 : ℚ) ^ (S_K + 3)
  set rs := ansRoots O out.μM P_align
  obtain ⟨e₂, he₂⟩ := hO.pan out.μM P_align hμm hirrμ.separable
  have hfib_all : ∀ c : Fin l, ∃ w_c ∈ G, w_c.right c₀ = c ∧
      (alignOneFiberP P_align out rs thresh ((topSLP c).evalApprox P_glob y_glob)
        ((List.finRange m).map fun j => (coordSLP c j).evalApprox P_glob y_glob)).run O =
        some ((finCongr (by simp : m = ((List.finRange m).map fun j =>
          (coordSLP c j).evalApprox P_glob y_glob).length)).permCongr
          ((lam_out.symm.trans (finCongr hlen)) * (w_c.left c)⁻¹)) :=
    fun c => alignOneFiber_correct hO hc hμm hμi hlen e₂ he₂ hρ₀_root hρ₀L hm_eq hemb_val
      hroots_val hy_glob c
  choose w_of hw_of_G hw_of_right hw_of_run using hfib_all
  let β : Perm (Fin m) := lam_out.symm.trans (finCongr hlen)
  let σ_c : Fin l → Perm (Fin m) := fun c => β * ((w_of c).left c)⁻¹
  have hsig_run : ((List.finRange l).mapM fun c => do
      let s ← alignOneFiberP P_align out rs thresh ((topSLP c).evalApprox P_glob y_glob)
        ((List.finRange m).map fun j => (coordSLP c j).evalApprox P_glob y_glob)
      pure (s.map fun p => (finCongr (by simp)).permCongr p)).run O =
      (List.finRange l).map fun c => some (σ_c c) := by
    rw [Prog.run_mapM]
    refine List.map_congr_left fun c _ => ?_
    simp only [Prog.run_bind, Prog.run_pure', hw_of_run c, Option.map_some]
    congr 1
  set sigmas := (List.finRange l).map σ_c
  have hseq : seqOptions ((List.finRange l).map fun c => some (σ_c c)) = some sigmas := by
    rw [seqOptions_eq_some_iff]
    simp [sigmas]
  have hsig_fn : (fun c : Fin l => sigmas.getD c.1 1) = σ_c := funext fun c => by
    simp [sigmas]
  set σ₀ := σ_c c₀
  set piAlign : Fin l → Perm (Fin m) := fun c => (σ_c c)⁻¹ * σ₀
  have hpi0 : piAlign c₀ = 1 := by dsimp only [piAlign]; exact inv_mul_cancel _
  have hpi_eq : ∀ c : Fin l, piAlign c = (w_of c).left c * ((w_of c₀).left c₀)⁻¹ := fun c => by
    dsimp only [piAlign, σ_c, σ₀]
    rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc β⁻¹ β _, inv_mul_cancel, one_mul]
  let ι : Fin out.roots.length ≃ Fin m := finCongr hlen
  set H0_gens := (out.perms.take baseCap).map fun π => σ₀⁻¹.permCongr (ι.permCongr π)
  set H0_sub : Subgroup (Perm (Fin m)) := (G.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀)
  have hw0_in_H0 : (w_of c₀).left c₀ ∈ H0_sub :=
    ⟨⟨w_of c₀, hw_of_right c₀⟩, hw_of_G c₀, rfl⟩
  have hperm_conj : ∀ π : Perm (Fin out.roots.length),
      σ₀⁻¹.permCongr (ι.permCongr π) =
        ((w_of c₀).left c₀).permCongr (lam_out.permCongr π) := fun π => by
    apply Equiv.ext; intro j
    have hσ0_inv : σ₀⁻¹ = (w_of c₀).left c₀ * β⁻¹ := by
      dsimp only [σ₀, σ_c]; rw [mul_inv_rev, inv_inv]
    have h1 : ∀ x : Fin out.roots.length, σ₀⁻¹ (ι x) = (w_of c₀).left c₀ (lam_out x) := fun x => by
      rw [hσ0_inv, Equiv.Perm.mul_apply]
      change (w_of c₀).left c₀ (lam_out ((finCongr hlen).symm (finCongr hlen x))) =
        (w_of c₀).left c₀ (lam_out x)
      rw [Equiv.symm_apply_apply]
    have h2 : ι.symm (σ₀ j) = lam_out.symm (((w_of c₀).left c₀)⁻¹ j) := by
      change (finCongr hlen).symm (finCongr hlen (lam_out.symm (((w_of c₀).left c₀)⁻¹ j))) = _
      exact Equiv.symm_apply_apply _ _
    change σ₀⁻¹ (ι (π (ι.symm (σ₀ j)))) =
      (w_of c₀).left c₀ (lam_out (π (lam_out.symm (((w_of c₀).left c₀)⁻¹ j))))
    rw [h2, h1]
  have hperms_nd : (out.perms.map fun π => lam_out.permCongr π).Nodup :=
    hnd_perms.map lam_out.permCongr.injective
  have hperms_mem : ∀ π, π ∈ (out.perms.map fun π => lam_out.permCongr π) ↔ π ∈ H0_sub := by
    intro π
    constructor
    · rintro hπ; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hπ; exact (hperm_H0 p).1 hp
    · intro hπ
      have hconj_eq : lam_out.permCongr (lam_out.symm.permCongr π) = π := by
        ext j; simp [Equiv.permCongr_apply]
      refine List.mem_map.2 ⟨lam_out.symm.permCongr π, (hperm_H0 _).2 ?_, hconj_eq⟩
      rwa [hconj_eq]
  have hcard_H0_sub : Nat.card H0_sub ≤ baseCap := hc.hG_card
  have hperms_len : out.perms.length ≤ baseCap := by
    have hcG := (genGroup_eq_and_card_of_elements hperms_nd hperms_mem).2
    rw [List.length_map] at hcG
    omega
  have hH0_gens_eq : genGroup H0_gens = H0_sub := by
    have hgen_perm : genGroup (out.perms.map fun π => lam_out.permCongr π) = H0_sub :=
      (genGroup_eq_and_card_of_elements hperms_nd hperms_mem).1
    have hpc : ∀ a b : Perm (Fin m), a.permCongr b = a * b * a⁻¹ := fun a b => by
      ext j; simp
    rw [← hgen_perm]
    have htake : out.perms.take baseCap = out.perms := List.take_of_length_le hperms_len
    simp only [H0_gens, htake]
    apply le_antisymm
    · rw [genGroup_le_iff]
      intro g hg
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hg
      rw [hperm_conj π, hpc]
      have h1 : lam_out.permCongr π ∈ genGroup (out.perms.map fun π => lam_out.permCongr π) :=
        mem_genGroup_of_mem (List.mem_map.2 ⟨π, hπ, rfl⟩)
      rw [hgen_perm] at h1 ⊢
      exact H0_sub.mul_mem (H0_sub.mul_mem hw0_in_H0 h1) (H0_sub.inv_mem hw0_in_H0)
    · rw [genGroup_le_iff]
      intro g hg
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hg
      have hconj_mem : ((w_of c₀).left c₀)⁻¹ * lam_out.permCongr π * (w_of c₀).left c₀ ∈ H0_sub := by
        have h1 : lam_out.permCongr π ∈ H0_sub := (hperm_H0 π).1 hπ
        exact H0_sub.mul_mem (H0_sub.mul_mem (H0_sub.inv_mem hw0_in_H0) h1) hw0_in_H0
      obtain ⟨q, hq, hq_eq⟩ := List.mem_map.1 ((hperms_mem _).2 hconj_mem)
      have hq_val : ((w_of c₀).left c₀).permCongr (lam_out.permCongr q) = lam_out.permCongr π := by
        rw [hpc, hq_eq]; simp only [mul_assoc]; rw [mul_inv_cancel, mul_one, mul_inv_cancel_left]
      rw [← hq_val, ← hperm_conj q]
      exact mem_genGroup_of_mem (List.mem_map.2 ⟨q, hq, rfl⟩)
  set H0_els := explicitClosure baseCap H0_gens
  have hH0_cl := explicitClosure_of_card_le hH0_gens_eq hcard_H0_sub
  obtain ⟨hH0_sub, hH0_len, hH0_mem⟩ := hH0_cl
  set chief := (explicitChiefSeriesP m H0_els).run O
  have hchief_spec := explicitChiefSeriesP_spec O hH0_sub
  set α : Wr m l := SemidirectProduct.inl piAlign
  set G' : Subgroup (Wr m l) := G.map (MulAut.conj α⁻¹).toMonoidHom
  have hc' := case2CoreHyp_of_align hc piAlign hpi0
  have hG'_fib : ∀ w' ∈ G', ∀ c : Fin l, w'.left c ∈ H0_els := by
    intro w' hw' c
    obtain ⟨g, hgG, rfl⟩ := Subgroup.mem_map.1 hw'
    rw [hH0_mem]
    set c_pre : Fin l := g.right⁻¹ c
    let conj_w : Wr m l := (w_of c)⁻¹ * g * w_of c_pre
    have hconj_stab : conj_w.right c₀ = c₀ := by
      have hg_inv : g.right (g.right⁻¹ c) = c := by change (g.right * g.right⁻¹) c = c; simp
      have h1 : conj_w.right c₀ = (w_of c).right⁻¹ c := by
        simp only [conj_w, Wr.mul_right', Wr.inv_right', Equiv.Perm.mul_apply,
          hw_of_right c_pre, c_pre, hg_inv]
      rw [h1, Equiv.Perm.inv_eq_iff_eq]
      exact (hw_of_right c).symm
    have hconj_in_H0 : conj_w.left c₀ ∈ H0_sub :=
      ⟨⟨conj_w, hconj_stab⟩, G.mul_mem (G.mul_mem (G.inv_mem (hw_of_G c)) hgG) (hw_of_G c_pre), rfl⟩
    have hconj_left : conj_w.left c₀ = ((w_of c).left c)⁻¹ * g.left c * (w_of c_pre).left c_pre := by
      change (((w_of c)⁻¹ * (g * w_of c_pre)).left c₀) = _
      rw [Wr.mul_left_apply, Wr.inv_left_apply, Wr.mul_left_apply]
      have h1 : (w_of c)⁻¹.right⁻¹ c₀ = (w_of c).right c₀ := rfl
      rw [h1, hw_of_right c, show g.right⁻¹ c = c_pre from rfl]
      simp only [mul_assoc]
    have hleft_eq : (α⁻¹ * g * α).left c =
        ((w_of c₀).left c₀) * conj_w.left c₀ * ((w_of c₀).left c₀)⁻¹ := by
      rw [conj_inl_left]
      rw [show g.right⁻¹ c = c_pre from rfl, hpi_eq c, hpi_eq c_pre, hconj_left]
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    have hconj_g : (MulAut.conj α⁻¹).toMonoidHom g = α⁻¹ * g * α := by simp
    rw [hconj_g, hleft_eq]
    exact H0_sub.mul_mem (H0_sub.mul_mem hw0_in_H0 hconj_in_H0) (H0_sub.inv_mem hw0_in_H0)
  have hH0'_mem : ∀ h : Perm (Fin m), h ∈ H0_els ↔
      h ∈ (G'.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀) := by
    intro h
    rw [hH0_mem]
    simp only [H0_sub, Subgroup.mem_map, Subgroup.mem_subgroupOf, G']
    constructor
    · rintro ⟨⟨w, hw_stab⟩, hwG, rfl⟩
      have hw'_stab : α⁻¹ * w * α ∈ Wr.stabCoord c₀ := by
        change (α⁻¹ * w * α).right c₀ = c₀
        simpa [α, conj_inl_right] using show w.right c₀ = c₀ from hw_stab
      refine ⟨⟨α⁻¹ * w * α, hw'_stab⟩, Subgroup.mem_map.2 ⟨w, hwG, by simp⟩, ?_⟩
      exact conj_inl_left_stab hpi0 hw_stab
    · rintro ⟨⟨w', hw'_stab⟩, hw'G, rfl⟩
      obtain ⟨w, hwG, hw_eq⟩ := Subgroup.mem_map.1 hw'G
      have hw_eq' : α⁻¹ * w * α = w' := by simpa using hw_eq
      subst hw_eq'
      have hw_stab : w ∈ Wr.stabCoord c₀ := by
        change w.right c₀ = c₀
        simpa [α, conj_inl_right] using show (α⁻¹ * w * α).right c₀ = c₀ from hw'_stab
      refine ⟨⟨w, hw_stab⟩, hwG, ?_⟩
      exact (conj_inl_left_stab hpi0 hw_stab).symm
  set coord' := alignCoordSLP coordSLP piAlign
  set allFibMeasures := ((List.finRange l).flatMap fun c =>
    (List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum
  set sepBound := m * H0_els.length ^ 2
  set Δ_horner := (3 * allFibMeasures + (bitLen (sepBound : ℤ) + 9) * m + 6) ^ 3 + 1
  have hH0_pos : 0 < H0_els.length := List.length_pos_iff.2 (List.ne_nil_of_mem hH0_sub.2.2.1)
  have hsep_conj : ∀ (t : ℤ), 0 ≤ t → t ≤ (sepBound : ℤ) →
      let Eset : Finset ℂ := Finset.univ.image fun p : Fin l × Fin H0_els.length =>
        slpVal ℓ (hornerSanSLP t ((List.finRange m).map fun j => coord' p.1 (H0_els[p.2] j)))
      let Es := H0_els.map fun h => hornerSanSLP t ((List.finRange m).map fun j => coord' c₀ (h j))
      (∀ e ∈ Eset, e ∈ rootField (fQ f) ℂ) ∧
      (∀ e ∈ Eset, IsIntegral ℤ e) ∧
      (∀ σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
        ∀ x : rootField (fQ f) ℂ, (x : ℂ) ∈ Eset → (σ x : ℂ) ∈ Eset) ∧
      Eset.card ≤ l * H0_els.length + 1 ∧
      (∀ e ∈ Eset, ‖e‖ ≤ (2 : ℝ) ^ (max Δ_horner ((Es.map slpΔ).foldr max 1) * (polySize f + 2))) ∧
      (∀ E ∈ Es, slpVal ℓ E ∈ Eset) :=
    fun _ ht0 ht_le => case2FiberAlign_sep_conj hc' hG'_fib hH0_sub c₀ ht0 ht_le
  let testSep : ℤ → GProg Bool := fun t =>
    let Es := H0_els.map fun h => hornerSanSLP t ((List.finRange m).map fun j => coord' c₀ (h j))
    sepBoundedSLPsP f a (l * H0_els.length) Δ_horner Es
  have hex_sep : ∃ k : ℕ, k ≤ sepBound ∧ (testSep (0 + k : ℕ)).run O = true := by
    obtain ⟨k, hk_le, hk_dist⟩ := horner_pigeonhole_sep hc.hm (hc'.hcoord_inj c₀) H0_els hH0_sub.1 hH0_pos
    refine ⟨k, hk_le, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsep_conj (k : ℤ) (by omega) (by exact_mod_cast hk_le)
    rw [show ((0 + k : ℕ) : ℤ) = (k : ℤ) by omega]
    rw [sepBoundedSLPsP_spec hO hc.hg h1 h2 h3 h4 h5 h6]
    intro i j hij
    simpa using hk_dist ⟨i.1, by simpa using i.isLt⟩ ⟨j.1, by simpa using j.isLt⟩
      (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
  have hsepT_spec := findSepIntP_spec O 0 sepBound testSep hex_sep
  set sepT := (findSepIntP 0 sepBound testSep).run O
  have hsepT_0 : 0 ≤ sepT := by simpa using hsepT_spec.1
  have hsepT_le : sepT ≤ (sepBound : ℤ) := by simpa using hsepT_spec.2.1
  have hc0_sep : ∀ h₁ h₂ : Perm (Fin m), h₁ ∈ H0_els → h₂ ∈ H0_els → h₁ ≠ h₂ →
      slpVal ℓ (hornerSanSLP sepT ((List.finRange m).map fun j => coord' c₀ (h₁ j))) ≠
      slpVal ℓ (hornerSanSLP sepT ((List.finRange m).map fun j => coord' c₀ (h₂ j))) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsep_conj sepT hsepT_0 hsepT_le
    have hrun : ∀ i₁ i₂ : Fin H0_els.length, i₁ ≠ i₂ →
        slpVal ℓ (hornerSanSLP sepT ((List.finRange m).map fun j => coord' c₀ (H0_els[i₁] j))) ≠
        slpVal ℓ (hornerSanSLP sepT ((List.finRange m).map fun j => coord' c₀ (H0_els[i₂] j))) := by
      have hall := (sepBoundedSLPsP_spec hO hc.hg h1 h2 h3 h4 h5 h6).1 hsepT_spec.2.2
      intro i₁ i₂ hne
      simpa using hall ⟨i₁.1, by simp⟩ ⟨i₂.1, by simp⟩
        (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    intro h₁ h₂ hh1 hh2 hne
    obtain ⟨i₁, hi1, rfl⟩ := List.mem_iff_getElem.1 hh1
    obtain ⟨i₂, hi2, rfl⟩ := List.mem_iff_getElem.1 hh2
    exact hrun ⟨i₁, hi1⟩ ⟨i₂, hi2⟩ (fun h => hne (by have h' : i₁ = i₂ := congrArg Fin.val h; subst h'; rfl))
  have hall_sep := horner_sep_c0_to_all_blocks hc' H0_els hH0'_mem hG'_fib sepT hc0_sep
  refine ⟨⟨piAlign, H0_gens, H0_els, chief, sepT⟩, ?_, hpi0, hc', hG'_fib, ?_, hH0_sub, hH0_len,
    fun h => hH0_mem h, hH0_gens_eq, hchief_spec, ⟨hsepT_0, hsepT_le⟩, hall_sep⟩
  · have hget : ∀ c : Fin l, sigmas.getD c.1 1 = σ_c c := congrFun hsig_fn
    have hget0 : sigmas.getD 0 1 = σ₀ := hget c₀
    simp only [case2FiberAlignP, hl0, hm0, ↓reduceDIte, Prog.run_bind]
    rw [show (symPolyNFP f a K₀ pairs).run O = h₀ from rfl,
      show (landauQ K₀ h₀ baseCap).run O = some out from hout]
    simp only [hlen, ↓reduceDIte, Prog.run_bind, run_powQP hO]
    erw [hsig_run]; rw [hseq]
    simp only [hget, hget0, Prog.run_bind]
    erw [dite_eq_left hH0_len]
    simp only [Prog.run_bind, Prog.run_pure']
    rfl
  · intro w
    exact ⟨fun hw => Subgroup.mem_map.2 ⟨w, hw, rfl⟩, fun hw' => by
      obtain ⟨u, hu, heq⟩ := Subgroup.mem_map.1 hw'
      have heq' : α⁻¹ * u * α = α⁻¹ * w * α := heq
      have h1 : α⁻¹ * u = α⁻¹ * w := mul_right_cancel heq'
      have h2 : u = w := mul_left_cancel h1
      rwa [← h2]⟩

end SpecSection

/-! ## 2. Unconditional Polynomial Cost Bound (`case2FiberAlignP_cost`) -/

section CostSection

/-- Polynomial input-size parameter for `case2FiberAlignP`. -/
def alignInputMeasure (f : ℤ[X]) (a : List (ℚ × ℚ)) {l m : ℕ}
    (topSLP : Fin l → SLP f.natDegree) (coordSLP : Fin l → Fin m → SLP f.natDegree)
    (baseNF : Fin l → NFData) (baseCap : ℕ) : ℕ :=
  l + m + baseCap + inSize f a + alignSLPMeasureSum topSLP coordSLP +
    ((List.finRange l).map fun c => (baseNF c).size).sum

private lemma cost_alignOneFiberP {O : GOracle} (hO : Level0Spec O)
    (K₀ : ℕ) (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    {P_align : ℕ} {out : LandauOut} {rs : List (ℚ × ℚ)} {thresh : ℚ}
    {topPt : ℚ × ℚ} {fibPts : List (ℚ × ℚ)}
    {PB L₀ RSB θB WB TH_sz EP : ℕ}
    (_hP : P_align ≤ PB) (hL₀ : landauOutSize out ≤ L₀)
    (hrs_len : rs.length ≤ RSB) (hrs_sz : ∀ z ∈ rs, approxSize z ≤ RSB)
    (htop_sz : approxSize topPt ≤ θB)
    (hfib_sz : ∀ w ∈ fibPts, approxSize w ≤ EP) (hfib_len : fibPts.length ≤ WB)
    (hth_sz : ratSize thresh ≤ TH_sz) :
    let HB_sel := 2 * (L₀ + 1 + (RSB + 1) * L₀ + 2 * PB + 4)
    let SelSize := max 1 (8 * (HB_sel + θB) + TH_sz)
    let ZB := RSB + 6
    let WB_r := 2 * (L₀ + 1 + (ZB + 1) * L₀ + 2 * PB + 4)
    (alignOneFiberP P_align out rs thresh topPt fibPts).cost O ≤
      (RSB * L₀ + RSB * 6) * (K₀ * (SelSize + 2) ^ K₀) +
      ((L₀ * L₀ + WB * WB + 1) * (K₀ * 3 ^ K₀) +
      WB * ((5 + 6 * L₀) * (K₀ * (16 * (EP + (WB_r + 6)) + 2) ^ K₀))) := by
  intro HB_sel SelSize ZB WB_r
  have hroot_len : out.roots.length ≤ L₀ := (length_roots_le out).trans hL₀
  have hemb_len : out.embK.length ≤ L₀ := (length_le_listSize out.embK).trans (by unfold landauOutSize at hL₀; omega)
  have hHB_sel : ∀ w ∈ rs, approxSize (hornerR P_align out.embK w) ≤ HB_sel := fun w hw => by
    have hw_sz := hrs_sz w hw
    have hsz := approxSize_hornerR_le P_align out.embK w
    have hemb_sz : listSize out.embK ≤ L₀ := by unfold landauOutSize at hL₀; omega
    have e1 : (approxSize w + 1) * listSize out.embK ≤ (RSB + 1) * L₀ := Nat.mul_le_mul (by omega) hemb_sz
    simp only [HB_sel]; omega
  have hc_sel : (selectRootP P_align out.embK topPt thresh rs).cost O ≤
      (RSB * L₀ + RSB * 6) * (K₀ * (SelSize + 2) ^ K₀) := by
    have hq : (selectRootP P_align out.embK topPt thresh rs).queries O ≤ RSB * L₀ + RSB * 6 := by
      have h1 := queries_selectRootP (O := O) P_align out.embK topPt thresh rs
      have e1 : rs.length * out.embK.length ≤ RSB * L₀ := Nat.mul_le_mul hrs_len hemb_len
      have e2 : rs.length * 6 ≤ RSB * 6 := Nat.mul_le_mul_right 6 hrs_len
      omega
    have hall := allQ_selectRootP hO P_align out.embK topPt thresh rs hHB_sel
    refine (cost_le_of_allQ_size O hK₀ _ (allQ_mono O (fun q hq' => ?_) _ hall)).trans
      (Nat.mul_le_mul_right _ hq)
    refine hq'.trans (le_trans ?_ (Nat.le_max_right _ _))
    have := Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.add_le_add_left htop_sz HB_sel)) hth_sz
    omega
  set z_sel := (selectRootP P_align out.embK topPt thresh rs).run O
  have hz_sel_sz : approxSize z_sel ≤ ZB := by
    rcases selectRootP_mem hO P_align out.embK topPt thresh rs with hzmem | hzero
    · exact (hrs_sz _ hzmem).trans (by simp only [ZB]; omega)
    · change z_sel = (0, 0) at hzero
      rw [hzero, approxSize_zero]; simp only [ZB]; omega
  set wList := out.roots.map fun q => hornerR P_align q z_sel
  have hwList_sz : ∀ w ∈ wList, approxSize w ≤ WB_r := fun w hw => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
    obtain ⟨r, rfl⟩ := List.get_of_mem hq
    have hlc := (listSize_root_le out r).trans hL₀
    have hsz := approxSize_hornerR_le P_align (out.roots.get r) z_sel
    have e1 : (approxSize z_sel + 1) * listSize (out.roots.get r) ≤ (ZB + 1) * L₀ :=
      Nat.mul_le_mul (by omega) hlc
    simp only [WB_r]; omega
  have hc_st : (stepsLinP (out.roots.length * landauOutSize out + fibPts.length * fibPts.length + 1)).cost O ≤
      (L₀ * L₀ + WB * WB + 1) * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have e1 := Nat.mul_le_mul hroot_len hL₀
    have e2 := Nat.mul_le_mul hfib_len hfib_len
    omega
  have hc_map : (fibPts.mapM fun w => nearestIdxP w wList).cost O ≤
      WB * ((5 + 6 * L₀) * (K₀ * (16 * (EP + (WB_r + 6)) + 2) ^ K₀)) := by
    refine (Prog.cost_mapM_le O _ fibPts fun w hw => ?_).trans (Nat.mul_le_mul_right _ hfib_len)
    have hw_sz := hfib_sz w hw
    have hwList_len : wList.length ≤ L₀ := by simpa [wList] using hroot_len
    have hq := (queries_nearestIdxP (O := O) w wList).trans (by omega : 5 + 6 * wList.length ≤ 5 + 6 * L₀)
    have hall := allQ_nearestIdxP hO w wList hwList_sz
    refine (cost_le_of_allQ_size O hK₀ _ (allQ_mono O (fun q hq' => ?_) _ hall)).trans
      (Nat.mul_le_mul_right _ hq)
    omega
  simp only [alignOneFiberP, Prog.cost_bind, Prog.cost_pure', add_zero]
  exact add_le_add hc_sel (add_le_add hc_st hc_map)

/-- Unconditional polynomial cost of `case2FiberAlignP` in
`l + m + baseCap + inSize f a + alignSLPMeasureSum topSLP coordSLP + Σ (baseNF c).size`. -/
theorem case2FiberAlignP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {l m : ℕ}
      (topSLP : Fin l → SLP f.natDegree) (coordSLP : Fin l → Fin m → SLP f.natDegree)
      (baseNF : Fin l → NFData) (baseCap : ℕ),
      (case2FiberAlignP f a topSLP coordSLP baseNF baseCap).cost O ≤
        K * (alignInputMeasure f a topSLP coordSLP baseNF baseCap + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨K_sym, hSym⟩ := symPolyNF_cost hO hA
  obtain ⟨K_lab, hLab⟩ := labApprox_cost hO hA
  obtain ⟨K_ch, hCh⟩ := cost_explicitChiefSeriesP hO
  obtain ⟨K_sep, hSep⟩ := cost_sepBoundedSLPsP hO hA
  obtain ⟨KA, hKA⟩ := hA
  let ΔB : ℕ → ℕ := fun X => (X + 1) ^ 2 * (X + 1) + 1
  let SKB : ℕ → ℕ := fun X => (X + 1) * X ^ 2
  let SFB : ℕ → ℕ := fun X => (ΔB X * (X + 2) + 1) * (X * X) ^ 2
  let PGlobB : ℕ → ℕ := fun X => max (SKB X + 4 + ΔB X * (X + 4)) (SFB X + 3 + ΔB X * (X + 4))
  let SymIn : ℕ → ℕ := fun X => 3 * X ^ 2 + 8 * X + 2
  let SymOut : ℕ → ℕ := fun X => K_sym * (SymIn X + 2) ^ K_sym
  let OutB : ℕ → ℕ := fun X => KA * (X + SymOut X + X + 2) ^ KA
  let PAlignB : ℕ → ℕ := fun X => (OutB X ^ 2 + 3 * OutB X + 1) + (max (SKB X + 4) (SFB X + 3) + 3)
  let EGlob : ℕ → ℕ := fun X => (X + PGlobB X) + matchExp (X + PGlobB X) (X + PGlobB X + 2) + 2
  let WGlob : ℕ → ℕ := fun X => KA * (X + EGlob X + 2) ^ KA + 12
  let EvalPtB : ℕ → ℕ := fun X => 2 * ((X + WGlob X + 2) * X + 2 * PGlobB X + 4)
  let RSB : ℕ → ℕ := fun X => KA * (OutB X + PAlignB X + 2) ^ KA
  let HB_sel : ℕ → ℕ := fun X => 2 * (OutB X + 1 + (RSB X + 1) * OutB X + 2 * PAlignB X + 4)
  let TH_sz : ℕ → ℕ := fun X => 4 * (SKB X + 3) + 4
  let SelSize : ℕ → ℕ := fun X => max 1 (8 * (HB_sel X + EvalPtB X) + TH_sz X)
  let WB_r : ℕ → ℕ := fun X => 2 * (OutB X + 1 + ((RSB X + 6) + 1) * OutB X + 2 * PAlignB X + 4)
  let OneFibB : ℕ → ℕ := fun X =>
    (RSB X * OutB X + RSB X * 6) * (K₀ * (SelSize X + 2) ^ K₀) +
    ((OutB X * OutB X + X * X + 1) * (K₀ * 3 ^ K₀) +
    X * ((5 + 6 * OutB X) * (K₀ * (16 * (EvalPtB X + (WB_r X + 6)) + 2) ^ K₀)))
  let DHB : ℕ → ℕ := fun X => (3 * X + (X * X ^ 2 + 10) * X + 6) ^ 3 + 1
  let EsMeasB : ℕ → ℕ := fun X => X * (3 * X + (X * X ^ 2 + 10) * X + 5)
  let SepStepB : ℕ → ℕ := fun X => K_sep * (X * X + DHB X + X + EsMeasB X + X + 2) ^ K_sep
  let G : ℕ → ℕ := fun X =>
    ((X + 1) * (X + 1) * (X + 1) + X + X + 1) * (K₀ * 3 ^ K₀) +
    SymOut X +
    K₀ * (X + SymOut X + X + 2) ^ K₀ +
    K_lab * (X + PGlobB X + 2) ^ K_lab +
    ((X + 1) * (X + 1) + OutB X + 1) * (K₀ * 3 ^ K₀) +
    (SKB X + 3) * (K₀ * ((SKB X + 4) * ratSize (1 / 4) + ratSize 1 + 2) ^ K₀) +
    K₀ * (OutB X + PAlignB X + 2) ^ K₀ +
    X * OneFibB X +
    (X * (X + 1) + X * (X + 1) + 1) * (K₀ * 3 ^ K₀) +
    K_ch * (X + X + 2) ^ K_ch +
    (X + 1) * (K₀ * 3 ^ K₀) +
    (X * X ^ 2 + 1) * SepStepB X
  have hΔB : PolyB ΔB := polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)
    (polyB_add polyB_id (polyB_const 1))) (polyB_const 1)
  have hSKB : PolyB SKB := polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_pow polyB_id 2)
  have hSFB : PolyB SFB := polyB_mul (polyB_add (polyB_mul hΔB (polyB_add polyB_id (polyB_const 2)))
    (polyB_const 1)) (polyB_pow (polyB_mul polyB_id polyB_id) 2)
  have hPGlobB : PolyB PGlobB := polyB_mono (polyB_add (polyB_add (polyB_add hSKB (polyB_const 4))
    (polyB_mul hΔB (polyB_add polyB_id (polyB_const 4)))) (polyB_add (polyB_add hSFB (polyB_const 3))
    (polyB_mul hΔB (polyB_add polyB_id (polyB_const 4))))) fun X => by simp only [PGlobB]; omega
  have hSymIn : PolyB SymIn := polyB_add (polyB_add (polyB_mul (polyB_const 3) (polyB_pow polyB_id 2))
    (polyB_mul (polyB_const 8) polyB_id)) (polyB_const 2)
  have hSymOut : PolyB SymOut := polyB_mul (polyB_const K_sym)
    (polyB_pow (polyB_add hSymIn (polyB_const 2)) K_sym)
  have hOutB : PolyB OutB := polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add (polyB_add polyB_id hSymOut) polyB_id) (polyB_const 2)) KA)
  have hPAlignB : PolyB PAlignB := polyB_mono (polyB_add (polyB_add (polyB_pow hOutB 2)
    (polyB_add (polyB_mul (polyB_const 3) hOutB) (polyB_const 1)))
    (polyB_add (polyB_add (polyB_add hSKB (polyB_const 4)) (polyB_add hSFB (polyB_const 3)))
      (polyB_const 3))) fun X => by simp only [PAlignB]; omega
  have hXP : PolyB fun X => X + PGlobB X := polyB_add polyB_id hPGlobB
  have hEGlob : PolyB EGlob := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    polyB_matchExp hXP)) (polyB_const 2)
  have hWGlob : PolyB WGlob := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hEGlob) (polyB_const 2)) KA)) (polyB_const 12)
  have hEvalPtB : PolyB EvalPtB := polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul (polyB_add (polyB_add polyB_id hWGlob) (polyB_const 2)) polyB_id)
    (polyB_mul (polyB_const 2) hPGlobB)) (polyB_const 4))
  have hRSB : PolyB RSB := polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add hOutB hPAlignB) (polyB_const 2)) KA)
  have hHB_sel : PolyB HB_sel := polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_add (polyB_add hOutB (polyB_const 1)) (polyB_mul (polyB_add hRSB (polyB_const 1)) hOutB))
    (polyB_mul (polyB_const 2) hPAlignB)) (polyB_const 4))
  have hTH_sz : PolyB TH_sz := polyB_add (polyB_mul (polyB_const 4) (polyB_add hSKB (polyB_const 3)))
    (polyB_const 4)
  have hSelSize : PolyB SelSize := polyB_mono (polyB_add (polyB_const 1)
    (polyB_add (polyB_mul (polyB_const 8) (polyB_add hHB_sel hEvalPtB)) hTH_sz))
    fun X => by simp only [SelSize]; omega
  have hWB_r : PolyB WB_r := polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_add (polyB_add hOutB (polyB_const 1))
      (polyB_mul (polyB_add (polyB_add hRSB (polyB_const 6)) (polyB_const 1)) hOutB))
    (polyB_mul (polyB_const 2) hPAlignB)) (polyB_const 4))
  have hOneFibB : PolyB OneFibB := polyB_add
    (polyB_mul (polyB_add (polyB_mul hRSB hOutB) (polyB_mul hRSB (polyB_const 6)))
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hSelSize (polyB_const 2)) K₀)))
    (polyB_add
      (polyB_mul (polyB_add (polyB_add (polyB_mul hOutB hOutB) (polyB_mul polyB_id polyB_id)) (polyB_const 1))
        (polyB_const (K₀ * 3 ^ K₀)))
      (polyB_mul polyB_id (polyB_mul (polyB_add (polyB_const 5) (polyB_mul (polyB_const 6) hOutB))
        (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add
          (polyB_mul (polyB_const 16) (polyB_add hEvalPtB (polyB_add hWB_r (polyB_const 6))))
          (polyB_const 2)) K₀)))))
  have hDHB : PolyB DHB := polyB_add (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_const 3) polyB_id)
    (polyB_mul (polyB_add (polyB_mul polyB_id (polyB_pow polyB_id 2)) (polyB_const 10)) polyB_id))
    (polyB_const 6)) 3) (polyB_const 1)
  have hEsMeasB : PolyB EsMeasB := polyB_mul polyB_id (polyB_add (polyB_add
    (polyB_mul (polyB_const 3) polyB_id)
    (polyB_mul (polyB_add (polyB_mul polyB_id (polyB_pow polyB_id 2)) (polyB_const 10)) polyB_id))
    (polyB_const 5))
  have hSepStepB : PolyB SepStepB := polyB_mul (polyB_const K_sep) (polyB_pow
    (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_mul polyB_id polyB_id) hDHB)
      polyB_id) hEsMeasB) polyB_id) (polyB_const 2)) K_sep)
  have hG : PolyB G := by
    have p1 : PolyB fun X => ((X + 1) * (X + 1) * (X + 1) + X + X + 1) * (K₀ * 3 ^ K₀) :=
      polyB_mul (polyB_add (polyB_add (polyB_add (polyB_mul (polyB_mul (polyB_add polyB_id (polyB_const 1))
        (polyB_add polyB_id (polyB_const 1))) (polyB_add polyB_id (polyB_const 1))) polyB_id) polyB_id)
        (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))
    have p3 : PolyB fun X => K₀ * (X + SymOut X + X + 2) ^ K₀ :=
      polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_add (polyB_add polyB_id hSymOut) polyB_id)
        (polyB_const 2)) K₀)
    have p4 : PolyB fun X => K_lab * (X + PGlobB X + 2) ^ K_lab :=
      polyB_mul (polyB_const K_lab) (polyB_pow (polyB_add hXP (polyB_const 2)) K_lab)
    have p5 : PolyB fun X => ((X + 1) * (X + 1) + OutB X + 1) * (K₀ * 3 ^ K₀) :=
      polyB_mul (polyB_add (polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
        (polyB_add polyB_id (polyB_const 1))) hOutB) (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))
    have p6 : PolyB fun X => (SKB X + 3) * (K₀ * ((SKB X + 4) * ratSize (1 / 4) + ratSize 1 + 2) ^ K₀) :=
      polyB_mul (polyB_add hSKB (polyB_const 3)) (polyB_mul (polyB_const K₀)
        (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_add hSKB (polyB_const 4))
          (polyB_const (ratSize (1 / 4)))) (polyB_const (ratSize 1))) (polyB_const 2)) K₀))
    have p7 : PolyB fun X => K₀ * (OutB X + PAlignB X + 2) ^ K₀ :=
      polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_add hOutB hPAlignB) (polyB_const 2)) K₀)
    have p9 : PolyB fun X => (X * (X + 1) + X * (X + 1) + 1) * (K₀ * 3 ^ K₀) :=
      polyB_mul (polyB_add (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1)))
        (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1)))) (polyB_const 1))
        (polyB_const (K₀ * 3 ^ K₀))
    have p10 : PolyB fun X => K_ch * (X + X + 2) ^ K_ch :=
      polyB_mul (polyB_const K_ch) (polyB_pow (polyB_add (polyB_add polyB_id polyB_id) (polyB_const 2)) K_ch)
    have p11 : PolyB fun X => (X + 1) * (K₀ * 3 ^ K₀) :=
      polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))
    have p12 : PolyB fun X => (X * X ^ 2 + 1) * SepStepB X :=
      polyB_mul (polyB_add (polyB_mul polyB_id (polyB_pow polyB_id 2)) (polyB_const 1)) hSepStepB
    exact polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_add (polyB_add (polyB_add p1 hSymOut) p3) p4) p5) p6) p7)
      (polyB_mul polyB_id hOneFibB)) p9) p10) p11) p12
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a {l m} topSLP coordSLP baseNF baseCap => ?_⟩
  set X := alignInputMeasure f a topSLP coordSLP baseNF baseCap
  have hKX := hK X
  by_cases hl : l = 0
  · simp [case2FiberAlignP, hl]
  by_cases hm : m = 0
  · simp [case2FiberAlignP, hl, hm]
  set c₀ : Fin l := ⟨0, Nat.pos_of_ne_zero hl⟩
  set K₀_nf := baseNF c₀
  have hX_def : X = alignInputMeasure f a topSLP coordSLP baseNF baseCap := rfl
  unfold alignInputMeasure at hX_def
  have hl_le : l ≤ X := by rw [hX_def]; omega
  have hm_le : m ≤ X := by rw [hX_def]; omega
  have hcap_le : baseCap ≤ X := by rw [hX_def]; omega
  have hin_le : inSize f a ≤ X := by rw [hX_def]; omega
  have hps_le : polySize f ≤ X := by have := hin_le; unfold inSize at this; omega
  have hfdeg_le : f.natDegree ≤ X := (natDegree_le_polySize f).trans hps_le
  have hmeas_le : alignSLPMeasureSum topSLP coordSLP ≤ X := by rw [hX_def]; omega
  have hK0_sz : K₀_nf.size ≤ X := by
    have h1 : K₀_nf.size ≤ ((List.finRange l).map fun c => (baseNF c).size).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨c₀, List.mem_finRange c₀, rfl⟩)
    rw [hX_def]; omega
  have hK0_μ : polySize K₀_nf.μ ≤ X := by unfold NFData.size at hK0_sz; omega
  have hK0_d : K₀_nf.μ.natDegree ≤ X := (natDegree_le_polySize K₀_nf.μ).trans hK0_μ
  have htop_mem : ∀ c : Fin l, slpMeasure (topSLP c) ≤ X := fun c => by
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => slpMeasure (topSLP x)) (List.mem_finRange c))
    unfold alignSLPMeasureSum at hmeas_le; omega
  have hfib_mem : ∀ (c : Fin l) (j : Fin m), slpMeasure (coordSLP c j) ≤ X := fun c j => by
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun j' => slpMeasure (coordSLP c j')) (List.mem_finRange j))
    have h2 : ((List.finRange m).map fun j' => slpMeasure (coordSLP c j')).sum ≤
        ((List.finRange l).flatMap fun c' => (List.finRange m).map fun j' =>
          slpMeasure (coordSLP c' j')).sum := by
      have hf : ((List.finRange l).flatMap fun c' => (List.finRange m).map fun j' =>
          slpMeasure (coordSLP c' j')).sum =
          ((List.finRange l).map fun c' => ((List.finRange m).map fun j' =>
            slpMeasure (coordSLP c' j')).sum).sum := list_sum_flatMap _ _
      rw [hf]
      exact List.le_sum_of_mem (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩)
    unfold alignSLPMeasureSum at hmeas_le; omega
  set Δ_pair := alignFibΔ topSLP coordSLP
  have haux_nat : ∀ (ns : List ℕ), (∀ n ∈ ns, n ≤ ΔB X) → ns.foldr max 1 ≤ ΔB X := fun ns hns => by
    induction ns with
    | nil => simp [ΔB]
    | cons n tl ih =>
      simp only [List.foldr_cons]
      exact max_le (hns n List.mem_cons_self) (ih fun q hq => hns q (List.mem_cons_of_mem _ hq))
  have hΔ_top_le : Δ_pair.1 ≤ ΔB X := by
    dsimp only [Δ_pair]; unfold alignFibΔ
    apply haux_nat; intro n hn
    rw [List.mem_map] at hn; obtain ⟨c, -, rfl⟩ := hn
    exact slpΔ_le_measure _ (htop_mem c)
  have hΔ_fib_le : Δ_pair.2 ≤ ΔB X := by
    dsimp only [Δ_pair]; unfold alignFibΔ
    apply haux_nat; intro n hn
    rw [List.mem_flatMap] at hn; obtain ⟨c, -, hn'⟩ := hn
    rw [List.mem_map] at hn'; obtain ⟨j, -, rfl⟩ := hn'
    exact slpΔ_le_measure _ (hfib_mem c j)
  set S_K := (polySize K₀_nf.μ + 1) * K₀_nf.μ.natDegree ^ 2
  have hSK_le : S_K ≤ SKB X := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hK0_d 2)
  set S_fib := (Δ_pair.2 * (polySize f + 2) + 1) * (l * m) ^ 2
  have hSF_le : S_fib ≤ SFB X := by
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (Nat.mul_le_mul hl_le hm_le) 2)
    have := Nat.mul_le_mul hΔ_fib_le (by omega : polySize f + 2 ≤ X + 2); omega
  set P_glob := alignGlobPrec f l m K₀_nf Δ_pair.1 Δ_pair.2
  have hPG_le : P_glob ≤ PGlobB X := by
    dsimp only [P_glob]; unfold alignGlobPrec PGlobB
    dsimp only [S_K, S_fib] at hSK_le hSF_le
    have e1 := Nat.mul_le_mul hΔ_top_le (by omega : polySize f + 4 ≤ X + 4)
    have e2 := Nat.mul_le_mul hΔ_fib_le (by omega : polySize f + 4 ≤ X + 4)
    exact max_le (le_trans (by omega) (le_max_left _ _)) (le_trans (by omega) (le_max_right _ _))
  set pairs := alignConjPairs topSLP coordSLP c₀
  have hcm_le : conjMeasure pairs ≤ X ^ 2 + 4 * X + 1 := by
    unfold conjMeasure
    let mkPair : Fin l → SLP f.natDegree × List (SLP f.natDegree) := fun c =>
      (topSLP c, (List.finRange m).map (coordSLP c))
    let others := (List.finRange l).filter fun c => decide (c ≠ c₀)
    have hpairs_eq : pairs = mkPair c₀ :: others.map mkPair := rfl
    have hlen_le : (mkPair c₀ :: others.map mkPair).length ≤ l + 1 := by
      simp only [List.length_cons, List.length_map, others]
      have h1 := List.length_filter_le (fun c : Fin l => decide (c ≠ c₀)) (List.finRange l)
      rw [List.length_finRange] at h1; omega
    let g_meas : Fin l → ℕ := fun c => slpMeasure (topSLP c) + m +
      ((List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum
    have hflt_sum : (others.map g_meas).sum ≤ ((List.finRange l).map g_meas).sum :=
      ((List.filter_sublist).map g_meas).sum_le_sum (fun _ _ => Nat.zero_le _)
    have hfin_sum : ((List.finRange l).map g_meas).sum ≤ l * m + X := by
      have h1 : ((List.finRange l).map g_meas).sum = ((List.finRange l).map fun _ => m).sum +
          ((List.finRange l).map fun c => slpMeasure (topSLP c)).sum +
          ((List.finRange l).map fun c => ((List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum).sum := by
        clear hflt_sum hlen_le hpairs_eq
        induction List.finRange l with | nil => simp | cons c tl ih => simp only [List.map_cons, List.sum_cons, g_meas] at ih ⊢; omega
      have h2 : ((List.finRange l).map fun _ : Fin l => m).sum = l * m := by simp [List.map_const', List.sum_replicate]
      have hflat : ((List.finRange l).flatMap fun c => (List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum =
          ((List.finRange l).map fun c => ((List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum).sum :=
        list_sum_flatMap _ _
      unfold alignSLPMeasureSum at hmeas_le; omega
    have hgc0 : g_meas c₀ ≤ m + X := by
      have htop0 : slpMeasure (topSLP c₀) ≤ ((List.finRange l).map fun c => slpMeasure (topSLP c)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.mem_finRange c₀))
      have hflat := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun c => ((List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum) (List.mem_finRange c₀))
      have hflat_eq : ((List.finRange l).flatMap fun c => (List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum =
          ((List.finRange l).map fun c => ((List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum).sum :=
        list_sum_flatMap _ _
      unfold alignSLPMeasureSum at hmeas_le; dsimp only [g_meas]; omega
    have hm_map : ∀ c : Fin l, slpMeasure (mkPair c).1 + (mkPair c).2.length +
        ((mkPair c).2.map slpMeasure).sum = g_meas c := fun c => by
      simp only [mkPair, g_meas, List.length_map, List.length_finRange, List.map_map]; rfl
    have hsum_pair : ((mkPair c₀ :: others.map mkPair).map fun p =>
        slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum).sum =
        g_meas c₀ + (others.map g_meas).sum := by
      rw [List.map_cons, List.sum_cons]
      refine congrArg₂ (· + ·) (hm_map c₀) ?_
      rw [List.map_map]; exact congrArg List.sum (List.map_congr_left fun c _ => hm_map c)
    have hlm : l * m ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul hl_le hm_le
    rw [hpairs_eq, hsum_pair]
    omega
  obtain ⟨hh0_sz, hh0_cost⟩ := hSym f a K₀_nf pairs
  have hcm_sym : f.natDegree + inSize f a + K₀_nf.size + conjMeasure pairs ≤ SymIn X := by
    dsimp only [SymIn]
    have hX2 : X ^ 2 ≤ 3 * X ^ 2 := by nlinarith
    omega
  have hh0_sz_le : ((symPolyNFP f a K₀_nf pairs).run O).size ≤ SymOut X := by
    dsimp only [SymOut]
    exact hh0_sz.trans (Nat.mul_le_mul_left K_sym (Nat.pow_le_pow_left (by omega) K_sym))
  have hh0_cost_le : (symPolyNFP f a K₀_nf pairs).cost O ≤ SymOut X := by
    dsimp only [SymOut]
    exact hh0_cost.trans (Nat.mul_le_mul_left K_sym (Nat.pow_le_pow_left (by omega) K_sym))
  set h₀ := (symPolyNFP f a K₀_nf pairs).run O
  have hc_st0 : (stepsLinP ((l + 1) * (m + 1) * (alignSLPMeasureSum topSLP coordSLP + 1) +
      K₀_nf.size + polySize f + 1)).cost O ≤
      ((X + 1) * (X + 1) * (X + 1) + X + X + 1) * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : l + 1 ≤ X + 1) (by omega : m + 1 ≤ X + 1))
      (by omega : alignSLPMeasureSum topSLP coordSLP + 1 ≤ X + 1)
    omega
  have hc_lan : (landauQ K₀_nf h₀ baseCap).cost O ≤ K₀ * (X + SymOut X + X + 2) ^ K₀ := by
    change O.cost (.landau K₀_nf h₀ baseCap) + 0 ≤ _
    rw [add_zero]
    exact (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [Query.size]; omega) _))
  have hc_cont : (match (landauQ K₀_nf h₀ baseCap).run O with
      | none => (pure none : GProg (Option (Case2AlignedData l m)))
      | some out =>
        if hlen : out.roots.length = m then do
          let P_align := alignLandauPrec f l m K₀_nf Δ_pair.2 out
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
                let Es := H0_els.map fun (h : Perm (Fin m)) =>
                  hornerSanSLP t ((List.finRange m).map fun j => coord' c₀ (h j))
                sepBoundedSLPsP f a (l * H0_els.length) Δ_horner Es
              pure (some ⟨piAlign, H0_gens, H0_els, chief, sepT⟩)
            else pure none
        else pure none).cost O ≤
        K_lab * (X + PGlobB X + 2) ^ K_lab +
        ((X + 1) * (X + 1) + OutB X + 1) * (K₀ * 3 ^ K₀) +
        (SKB X + 3) * (K₀ * ((SKB X + 4) * ratSize (1 / 4) + ratSize 1 + 2) ^ K₀) +
        K₀ * (OutB X + PAlignB X + 2) ^ K₀ +
        X * OneFibB X +
        (X * (X + 1) + X * (X + 1) + 1) * (K₀ * 3 ^ K₀) +
        K_ch * (X + X + 2) ^ K_ch +
        (X + 1) * (K₀ * 3 ^ K₀) +
        (X * X ^ 2 + 1) * SepStepB X := by
    cases hout_r : (landauQ K₀_nf h₀ baseCap).run O with
    | none => simp
    | some out =>
      dsimp only
      by_cases hlen : out.roots.length = m
      · simp only [hlen, ↓reduceDIte]
        have hout_sz : landauOutSize out ≤ OutB X := by
          have h := hKA (.landau K₀_nf h₀ baseCap)
          change ansSize (.landau K₀_nf h₀ baseCap) (ansLandau O K₀_nf h₀ baseCap) ≤
            KA * (K₀_nf.size + h₀.size + baseCap + 2) ^ KA at h
          have hrun : ansLandau O K₀_nf h₀ baseCap = some out := hout_r
          simp only [ansSize, hrun] at h
          exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        set P_align := alignLandauPrec f l m K₀_nf Δ_pair.2 out
        have hPA_le : P_align ≤ PAlignB X := by
          dsimp only [P_align]; simp only [alignLandauPrec, PAlignB]
          dsimp only [S_K, S_fib] at hSK_le hSF_le
          have e1 : landauOutSize out * landauOutSize out ≤ OutB X * OutB X :=
            Nat.mul_le_mul hout_sz hout_sz
          have e2 : 3 * landauOutSize out ≤ 3 * OutB X := Nat.mul_le_mul_left 3 hout_sz
          have hsq : OutB X ^ 2 = OutB X * OutB X := sq (OutB X)
          have hmx : max ((polySize K₀_nf.μ + 1) * K₀_nf.μ.natDegree ^ 2 + 4)
              ((Δ_pair.2 * (polySize f + 2) + 1) * (l * m) ^ 2 + 3) ≤
              max (SKB X + 4) (SFB X + 3) :=
            max_le (le_trans (by omega) (le_max_left _ _)) (le_trans (by omega) (le_max_right _ _))
          omega
        set cLab := (labApproxP f a P_glob).run O
        set y_glob : Fin f.natDegree → ℚ × ℚ := fun i => cLab.getD i (0, 0)
        have hcLab_cost : (labApproxP f a P_glob).cost O ≤ K_lab * (X + PGlobB X + 2) ^ K_lab :=
          (hLab f a P_glob).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        have hcLab_len : cLab.length ≤ X := by
          have hl_eq : cLab.length = a.length := by simp [cLab, run_labApproxP hO]
          have ha_len : a.length ≤ approxListSize a := length_le_approxListSize a
          unfold inSize at hin_le; omega
        have hy_sz : ∀ i, approxSize (y_glob i) ≤ WGlob X := fun i => by
          have hm' : matchPrec f a P_glob ≤ EGlob X := by
            have h1 := matchPrec_le f a P_glob
            have h2 := matchExp_mono (n := inSize f a + P_glob) (n' := X + PGlobB X)
              (T := inSize f a + P_glob + 2) (T' := X + PGlobB X + 2) (by omega) (by omega)
            simp only [EGlob]; omega
          have hc_mem : ∀ w ∈ cLab, approxSize w ≤ KA * (X + EGlob X + 2) ^ KA + 6 := fun w hw => by
            rcases labApprox_mem hO hw with hw | rfl
            · have h1 := approxSize_le_of_mem hw
              have h2 := hKA (.approxRoots f (matchPrec f a P_glob))
              change approxListSize (ansRoots O f (matchPrec f a P_glob)) ≤
                KA * (polySize f + matchPrec f a P_glob + 2) ^ KA at h2
              have h3 := h2.trans (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_left (by omega : polySize f + matchPrec f a P_glob + 2 ≤ X + EGlob X + 2) KA))
              omega
            · rw [approxSize_zero]; omega
          exact (approxSize_getD_le hc_mem i).trans (by simp only [WGlob]; omega)
        have heval_sz : ∀ (E : SLP f.natDegree), slpMeasure E ≤ X →
            approxSize (E.evalApprox P_glob y_glob) ≤ EvalPtB X := fun E hE => by
          have hEs : E.size ≤ X := by unfold slpMeasure at hE; omega
          have hEd : E.deg ≤ X := by unfold slpMeasure at hE; omega
          have hcs := cSmall_evalApprox E P_glob y_glob hy_sz hEs hEd
          have hD0 : 0 < 2 ^ P_glob := by positivity
          have hDd : 2 ^ P_glob ≤ 2 ^ PGlobB X := Nat.pow_le_pow_right (by norm_num) hPG_le
          have h1 := ratSize_le_of_small hD0 hDd hcs.1
          have h2 := ratSize_le_of_small hD0 hDd hcs.2
          unfold approxSize; simp only [EvalPtB]; omega
        have hc_st1 : (stepsLinP ((alignSLPMeasureSum topSLP coordSLP + 1) * (cLab.length + 1) +
            landauOutSize out + 1)).cost O ≤
            ((X + 1) * (X + 1) + OutB X + 1) * (K₀ * 3 ^ K₀) := by
          refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
          have := Nat.mul_le_mul (by omega : alignSLPMeasureSum topSLP coordSLP + 1 ≤ X + 1)
            (by omega : cLab.length + 1 ≤ X + 1)
          omega
        have hc_pow : (powQP (1 / 4) (S_K + 3)).cost O ≤
            (SKB X + 3) * (K₀ * ((SKB X + 4) * ratSize (1 / 4) + ratSize 1 + 2) ^ K₀) := by
          refine (cost_powQP hO hK₀ (1 / 4) _).trans ?_
          refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left ?_ K₀))
          have := Nat.mul_le_mul_right (ratSize (1 / 4)) (by omega : S_K + 3 + 1 ≤ SKB X + 4)
          omega
        have hμM_le : polySize out.μM ≤ OutB X := by
          have : polySize out.μM ≤ landauOutSize out := by unfold landauOutSize; omega
          omega
        have hc_app : (approxP out.μM P_align).cost O ≤ K₀ * (OutB X + PAlignB X + 2) ^ K₀ := by
          change O.cost (.approxRoots out.μM P_align) + 0 ≤ _
          rw [add_zero]
          exact (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (by simp only [Query.size]; omega) _))
        set thresh := (powQP (1 / 4) (S_K + 3)).run O
        have hth_sz : ratSize thresh ≤ TH_sz X := by
          have htv : thresh = (1 / 4 : ℚ) ^ (S_K + 3) := run_powQP hO _ _
          rw [htv]
          have := ratSize_quarter_pow (S_K + 3)
          simp only [TH_sz]; omega
        set rs := ansRoots O out.μM P_align
        have hrs_sz_all : approxListSize rs ≤ RSB X := by
          have h := hKA (.approxRoots out.μM P_align)
          change approxListSize rs ≤ KA * (polySize out.μM + P_align + 2) ^ KA at h
          exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        have hrs_len : rs.length ≤ RSB X := (length_le_approxListSize rs).trans hrs_sz_all
        have hrs_mem : ∀ z ∈ rs, approxSize z ≤ RSB X := fun z hz =>
          (approxSize_le_of_mem hz).trans hrs_sz_all
        have hc_fibs : ((List.finRange l).mapM fun c => do
            let s ← alignOneFiberP P_align out rs thresh ((topSLP c).evalApprox P_glob y_glob)
              ((List.finRange m).map fun j => (coordSLP c j).evalApprox P_glob y_glob)
            pure (s.map fun p => (finCongr (by simp :
              (List.map (fun j => (coordSLP c j).evalApprox P_glob y_glob) (List.finRange m)).length = m)).permCongr p)).cost O ≤
            X * OneFibB X := by
          refine (Prog.cost_mapM_le (c := OneFibB X) O _ (List.finRange l) fun c _ => ?_).trans ?_
          · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
            refine cost_alignOneFiberP hO K₀ hK₀ hPA_le hout_sz hrs_len hrs_mem
              (heval_sz _ (htop_mem c)) ?_ (by simpa) hth_sz
            intro w hw
            rw [List.mem_map] at hw; obtain ⟨j, _, rfl⟩ := hw
            exact heval_sz _ (hfib_mem c j)
          · simp only [List.length_finRange]; exact Nat.mul_le_mul_right _ hl_le
        set sigmasOpt := ((List.finRange l).mapM fun c => do
          let s ← alignOneFiberP P_align out rs thresh ((topSLP c).evalApprox P_glob y_glob)
            ((List.finRange m).map fun j => (coordSLP c j).evalApprox P_glob y_glob)
          pure (s.map fun p => (finCongr (by simp :
            (List.map (fun j => (coordSLP c j).evalApprox P_glob y_glob) (List.finRange m)).length = m)).permCongr p)).run O
        have hc_after : (match seqOptions sigmasOpt with
            | none => (pure none : GProg (Option (Case2AlignedData l m)))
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
                  let Es := H0_els.map fun (h : Perm (Fin m)) =>
                    hornerSanSLP t ((List.finRange m).map fun j => coord' c₀ (h j))
                  sepBoundedSLPsP f a (l * H0_els.length) Δ_horner Es
                pure (some ⟨piAlign, H0_gens, H0_els, chief, sepT⟩)
              else pure none).cost O ≤
              (X * (X + 1) + X * (X + 1) + 1) * (K₀ * 3 ^ K₀) +
              K_ch * (X + X + 2) ^ K_ch +
              (X + 1) * (K₀ * 3 ^ K₀) +
              (X * X ^ 2 + 1) * SepStepB X := by
          cases hseq : seqOptions sigmasOpt with
          | none => simp
          | some sigmas =>
            dsimp only
            set sigma : Fin l → Perm (Fin m) := fun c => sigmas.getD c.1 1
            set piAlign : Fin l → Perm (Fin m) := fun c => (sigma c)⁻¹ * sigma c₀
            set ι : Fin out.roots.length ≃ Fin m := finCongr hlen
            set H0_gens := (out.perms.take baseCap).map fun π => (sigma c₀)⁻¹.permCongr (ι.permCongr π)
            set H0_els := explicitClosure baseCap H0_gens
            have hc_st2 : (stepsLinP ((out.perms.take baseCap).length * (m + 1) + l * (m + 1) + 1)).cost O ≤
                (X * (X + 1) + X * (X + 1) + 1) * (K₀ * 3 ^ K₀) := by
              refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
              have ht_len : (out.perms.take baseCap).length ≤ X :=
                (List.length_take_le baseCap out.perms).trans hcap_le
              have e1 := Nat.mul_le_mul ht_len (by omega : m + 1 ≤ X + 1)
              have e2 := Nat.mul_le_mul hl_le (by omega : m + 1 ≤ X + 1)
              omega
            by_cases hH0 : H0_els.length ≤ baseCap
            · simp only [hH0, ↓reduceDIte]
              have hH0_X : H0_els.length ≤ X := hH0.trans hcap_le
              have hc_ch : (explicitChiefSeriesP m H0_els).cost O ≤ K_ch * (X + X + 2) ^ K_ch :=
                (hCh m H0_els).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
              have hc_st3 : (stepsLinP (H0_els.length + 1)).cost O ≤ (X + 1) * (K₀ * 3 ^ K₀) :=
                (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
              set allFibMeasures := ((List.finRange l).flatMap fun c =>
                (List.finRange m).map fun j => slpMeasure (coordSLP c j)).sum
              have hall_fib_le : allFibMeasures ≤ X := by
                unfold alignSLPMeasureSum at hmeas_le; omega
              set sepBound := m * H0_els.length ^ 2
              have hsepB_le : sepBound ≤ X * X ^ 2 :=
                Nat.mul_le_mul hm_le (Nat.pow_le_pow_left hH0_X 2)
              have hbit_sb : bitLen (sepBound : ℤ) ≤ X * X ^ 2 + 1 :=
                (bitLen_natCast_le sepBound).trans (by omega)
              set Δ_horner := (3 * allFibMeasures + (bitLen (sepBound : ℤ) + 9) * m + 6) ^ 3 + 1
              have hDH_le : Δ_horner ≤ DHB X := by
                simp only [Δ_horner, DHB]
                refine Nat.succ_le_succ (Nat.pow_le_pow_left ?_ 3)
                have := Nat.mul_le_mul (by omega : bitLen (sepBound : ℤ) + 9 ≤ X * X ^ 2 + 10) hm_le
                omega
              have hc_find : (findSepIntP 0 sepBound fun t => do
                  let Es := H0_els.map fun (h : Perm (Fin m)) =>
                    hornerSanSLP t ((List.finRange m).map fun j => alignCoordSLP coordSLP piAlign c₀ (h j))
                  sepBoundedSLPsP f a (l * H0_els.length) Δ_horner Es).cost O ≤
                  (X * X ^ 2 + 1) * SepStepB X := by
                refine (cost_findSepIntP_le O 0 sepBound (SepStepB X) _ fun k hk => ?_).trans
                  (Nat.mul_le_mul_right _ (by omega : sepBound + 1 ≤ X * X ^ 2 + 1))
                set t := ((0 + k : ℕ) : ℤ)
                have ht0 : 0 ≤ t := by omega
                have htle : t ≤ (sepBound : ℤ) := by omega
                set Es := H0_els.map fun (h : Perm (Fin m)) =>
                  hornerSanSLP t ((List.finRange m).map fun j => alignCoordSLP coordSLP piAlign c₀ (h j))
                have hEs_len : Es.length ≤ X := by simp [Es, hH0_X]
                have hEs_meas : (Es.map slpMeasure).sum ≤ EsMeasB X := by
                  have heach : ∀ E ∈ Es, slpMeasure E ≤ 3 * X + (X * X ^ 2 + 10) * X + 5 := fun E hE => by
                    rw [List.mem_map] at hE; obtain ⟨h, _, rfl⟩ := hE
                    let Es_h := (List.finRange m).map fun j => alignCoordSLP coordSLP piAlign c₀ (h j)
                    have hm_h : (Es_h.map slpMeasure).sum ≤ allFibMeasures :=
                      alignCoordSLP_fib_measure_le coordSLP piAlign c₀ h
                    have hsz_h : (Es_h.map SLP.size).sum ≤ allFibMeasures := by
                      have : (Es_h.map SLP.size).sum ≤ (Es_h.map slpMeasure).sum :=
                        List.sum_le_sum fun Q _ => by unfold slpMeasure; omega
                      omega
                    have hml := hornerSanSLP_measure_le t Es_h
                    have hbt : bitLen t ≤ bitLen (sepBound : ℤ) := bitLen_mono_nonneg ht0 htle
                    have hlen_h : Es_h.length = m := by simp [Es_h]
                    rw [hlen_h] at hml
                    have := Nat.mul_le_mul (by omega : bitLen t + 9 ≤ X * X ^ 2 + 10) hm_le
                    change slpMeasure (hornerSanSLP t Es_h) ≤ _
                    omega
                  have hsum_le : (Es.map slpMeasure).sum ≤ Es.length * (3 * X + (X * X ^ 2 + 10) * X + 5) :=
                    List.sum_le_length_nsmul _ _ (fun x hx => by
                      rw [List.mem_map] at hx; obtain ⟨E, hE, rfl⟩ := hx; exact heach E hE) |>.trans_eq
                    (by simp)
                  exact hsum_le.trans (Nat.mul_le_mul_right _ hEs_len)
                have hsep_c := hSep f a (l * H0_els.length) Δ_horner Es
                have hM_le : l * H0_els.length ≤ X * X := Nat.mul_le_mul hl_le hH0_X
                exact hsep_c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
              simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
              refine (add_le_add hc_st2 (add_le_add hc_ch (add_le_add hc_st3 hc_find))).trans_eq ?_
              ac_rfl
            · simp only [hH0, ↓reduceDIte, Prog.cost_bind, Prog.cost_pure', add_zero]
              omega
        simp only [Prog.cost_bind]
        refine (add_le_add hcLab_cost (add_le_add hc_st1 (add_le_add hc_pow (add_le_add hc_app
          (add_le_add hc_fibs hc_after))))).trans_eq ?_
        ac_rfl
      · simp [hlen]
  simp only [case2FiberAlignP, hl, hm, ↓reduceDIte, Prog.cost_bind]
  refine le_trans ?_ hKX
  refine (add_le_add hc_st0 (add_le_add hh0_cost_le (add_le_add hc_lan hc_cont))).trans ?_
  simp only [G]
  omega

end CostSection

end GaloisGroups.E2E.Primitive

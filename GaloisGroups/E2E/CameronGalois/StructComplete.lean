import Mathlib
import GaloisGroups.E2E.CameronGalois.StructSound

/-!
# Completeness of `structProg` (Theorem 3.8, second claim, for one structure; inventory C.18)

`structProg_complete`: if `G = Gal(f) ≤ Aut Γ` is primitive and `A_m^r ≤ pull G` for the structure
`S`, then `structProg` returns an output: the searches for `c₀`, `c₁`, `λ` succeed within their
bounds (`exists_c0`, `exists_c1`, `exists_lambda_le`), `H` and `Hη` are irreducible, the tests (a),
(b), (c) pass (`conds_of_altBase_le` and the orbit and order translations), and the Landau calls
succeed with `b = r!` and `b = 2^r r!`.
-/

namespace GaloisGroups

open Polynomial Equiv E2E

theorem factorQ_length_eq_one {O : GOracle} (hLLL : LLLSpec O) {H : ℤ[X]} (hmon : H.Monic)
    (hirr : Irreducible H) : (ansFactorQ O H).length = 1 := by
  obtain ⟨hf, hprod⟩ := hLLL H hmon
  cases hl : ansFactorQ O H with
  | nil =>
    rw [hl, List.prod_nil] at hprod
    exact absurd (hprod ▸ isUnit_one) hirr.not_isUnit
  | cons g t =>
    cases t with
    | nil => rfl
    | cons g' rest =>
      exfalso
      rw [hl, List.prod_cons] at hprod
      have hg := (hf g (by rw [hl]; exact List.mem_cons_self)).2
      have hg' := (hf g' (by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)).2
      rcases hirr.isUnit_or_isUnit hprod.symm with hu | hu
      · exact hg.not_isUnit hu
      · rw [List.prod_cons] at hu
        exact hg'.not_isUnit (isUnit_of_mul_isUnit_left hu)

theorem run_ne_none_iff {α : Type} {p : GProg (Option α)} {O : GOracle} :
    p.run O ≠ none ↔ ∃ x, p.run O = some x :=
  Option.ne_none_iff_exists'

variable {f : ℤ[X]} (ℓ : Labelling f) {Γ : SimpleGraph (Fin f.natDegree)}
  (S : ProductStructure Γ)

/-- **Completeness of `structProg`**: if `A_m^r ≤ pull G`, it returns an output. -/
theorem structProg_complete {O : GOracle} {progT : TupProg} {progR : ResProg} {progL : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSepSpecO O progL)
    (hLLL : LLLSpec O) (hIM : ImrichMillerPower)
    {a : List (ℚ × ℚ)} (hgood : GoodInput f a ℓ)
    [MulAction.IsPreprimitive (galPermGroup (fQ f) ℂ ℓ) (Fin f.natDegree)]
    (hG : ∀ g ∈ galPermGroup (fQ f) ℂ ℓ, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω')
    (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) (hr : 0 < S.r)
    (hSix : SixTransitiveGiant)
    (hbase : Wr.altBase S.m S.r ≤ S.pull (galPermGroup (fQ f) ℂ ℓ)) :
    ∃ gens, (structProg S progT progR progL a).run O = some gens := by
  have hinj := S.toPerm_injective hk (by omega)
  have hle := S.le_range_toPerm hIM hk hm _ hG
  have hsep : (fQ f).Separable := (irreducible_map_rat hgood.1.isPrimitive hgood.2.1).separable
  have hm0 : 0 < S.m := by omega
  have htop := S.topTransitive_pull hIM hk hm _ hG
  obtain ⟨hCA, hCB, hCC⟩ := conds_of_altBase_le _ (by omega : 4 ≤ S.m) hr hbase
  unfold structProg
  -- the coordinate polynomial
  obtain ⟨c₀g, -, hc₀g, hθg⟩ := exists_c0 (fQ f) ℂ ℓ S hk (by omega) hr
  have hvg : Function.Injective fun j => exprVal ℓ (thetaFun S c₀g j) := by
    intro i j hij
    simp only [exprVal_thetaFun] at hij
    exact (blockEnum S).injective (hθg ((algebraMap _ ℂ).injective hij))
  obtain ⟨x₀, hx₀⟩ := run_ne_none_iff.1 fun hnone =>
    ((resSpec_of_poly hR hgood (thetaSLP S c₀g) (thetaFun S c₀g) (toMvPolynomial_thetaSLP S c₀g)
      (thetaFun_stable ℓ S hinj hle c₀g)).1.1 hnone) hvg
  obtain ⟨⟨c₀, H, b⟩, h0⟩ := firstSomeM_isSome
    (g := fun c₀ => tagSome c₀ (progR f a (S.r * S.m) (thetaSLP S c₀)))
    (List.mem_range.2 (by omega : c₀g < 2 * f.natDegree * (S.r * S.m).choose 2 + 2))
    (by rw [run_tagSome, hx₀]; rfl :
      (tagSome c₀g (progR f a _ (thetaSLP S c₀g))).run O = some (c₀g, x₀))
  obtain ⟨c₀', -, h0'⟩ := firstSomeM_eq_some h0
  obtain ⟨hc, hRrun⟩ := tagSome_eq_some h0'
  subst hc
  have hRθ := resSpec_of_poly hR hgood (thetaSLP S c₀) (thetaFun S c₀)
    (toMvPolynomial_thetaSLP S c₀) (thetaFun_stable ℓ S hinj hle c₀)
  have hvθ : Function.Injective fun j => exprVal ℓ (thetaFun S c₀ j) := by
    by_contra hni
    rw [← hRθ.1] at hni
    rw [hni] at hRrun
    exact absurd hRrun (by simp)
  obtain ⟨hH, hb⟩ := hRθ.2 H b hRrun
  have hc₀ := thetaOf_injective_of_vals ℓ S hvθ
  rw [run_optBind_of_eq_some h0]
  dsimp only
  -- `Hη`
  obtain ⟨c₁g, -, hc₁g, hηg⟩ := exists_c1 (fQ f) ℂ ℓ S hc₀ hm0
  have hvηg : Function.Injective fun c => exprVal ℓ (etaFun S c₀ c₁g c) := by
    intro i j hij
    simp only [exprVal_etaFun ℓ S hc₀] at hij
    exact hηg ((algebraMap _ ℂ).injective hij)
  obtain ⟨x₁, hx₁⟩ := run_ne_none_iff.1 fun hnone =>
    ((resSpec_of_poly hR hgood (etaSLP S c₀ c₁g) (etaFun S c₀ c₁g) (toMvPolynomial_etaSLP S c₀ c₁g)
      (etaFun_stable (c₁ := c₁g) ℓ S hinj hle hc₀)).1.1 hnone) hvηg
  obtain ⟨⟨c₁, Hη, bη⟩, h1⟩ := firstSomeM_isSome
    (g := fun c₁ => tagSome c₁ (progR f a S.r (etaSLP S c₀ c₁)))
    (List.mem_range.2 (by omega : c₁g < 2 * S.m * S.r.choose 2 + 2))
    (by rw [run_tagSome, hx₁]; rfl :
      (tagSome c₁g (progR f a _ (etaSLP S c₀ c₁g))).run O = some (c₁g, x₁))
  obtain ⟨c₁', -, h1'⟩ := firstSomeM_eq_some h1
  obtain ⟨hc', hRrun'⟩ := tagSome_eq_some h1'
  subst hc'
  have hRη := resSpec_of_poly hR hgood (etaSLP S c₀ c₁) (etaFun S c₀ c₁)
    (toMvPolynomial_etaSLP S c₀ c₁) (etaFun_stable (c₁ := c₁) ℓ S hinj hle hc₀)
  have hvη : Function.Injective fun c => exprVal ℓ (etaFun S c₀ c₁ c) := by
    by_contra hni
    rw [← hRη.1] at hni
    rw [hni] at hRrun'
    exact absurd hRrun' (by simp)
  obtain ⟨hHη, hbη⟩ := hRη.2 Hη bη hRrun'
  have hc₁ := etaOf_injective_of_vals ℓ S hc₀ hvη
  rw [run_optBind_of_eq_some h1]
  dsimp only
  simp only [Prog.run_bind]
  -- the tests
  have hirrH := irreducible_H ℓ S hinj hle hc₀ hH hsep (by omega) hr htop hCA
  have hirrHη := irreducible_Heta ℓ S hinj hle hc₀ hc₁ hHη hsep hr htop
  have hgoodH : GoodInput H b (hLab ℓ S hc₀ hH) :=
    ⟨monic_of_prod hH, hirrH, labelledBy_of_approx hvθ hH hb⟩
  have hAt : ∀ K : Subgroup (Perm (Fin S.m)),
      alternatingGroup (Fin S.m) ≤ K ↔ TupleTrans K (tA S.m) := by
    intro K
    unfold tA
    split_ifs with h8
    · exact alternating_le_iff_six hSix h8 K
    · exact alternating_le_iff_tupleTrans K
  have hdeg := natDegree_of_prod hH
  have hcond : ((askFactorQ H).run O).length = 1 ∧ ((askFactorQ Hη).run O).length = 1 ∧
      TestA S H (tA S.m) ((progT H b (tA S.m)).run O) ∧ TestB S H ((progT H b 5).run O) := by
    refine ⟨?_, ?_, (testA_iff S _ _ _).2 ⟨hdeg, fun c x y => ?_⟩,
      (testB_iff S _ _).2 ⟨hdeg, fun c c' hcc' x y y' => ?_⟩⟩
    · rw [run_askFactorQ]
      exact factorQ_length_eq_one hLLL (monic_of_prod hH) hirrH
    · rw [run_askFactorQ]
      exact factorQ_length_eq_one hLLL (monic_of_prod hHη) hirrHη
    · refine (hT H b _ _ hgoodH _ _).2 ?_
      rw [blockTup_eq ℓ S hc₀ hH, blockTup_eq ℓ S hc₀ hH]
      exact (condA_iff_orbits ℓ S hinj hle hc₀ hH hsep hm0 hAt).1 hCA c x y
    · refine (hT H b _ _ hgoodH _ _).2 ?_
      rw [blockTup5_eq ℓ S hc₀ hH, blockTup5_eq ℓ S hc₀ hH]
      exact (condB_iff_orbits ℓ S hinj hle hc₀ hH hsep hm0).1 hCB c c' hcc' x y y'
  split_ifs with hc
  -- Landau for `Hη`, then for `H`
  obtain ⟨gη, hgη, -, hcardη⟩ := lanSep_elements hL (ℓ := etaLab ℓ S hc₀ hc₁ hHη)
    (monic_of_prod hHη) (separable_of_prod hvη hHη) (labelledBy_of_approx hvη hHη hbη)
    (Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)) (card_galLab_eta_le ℓ S hc₀ hc₁ hHη)
  rw [run_optBind_of_eq_some hgη]
  simp only [Prog.run_bind]
  have hcap : gη.length ≤ S.r.factorial := hcardη ▸ card_galLab_eta_le ℓ S hc₀ hc₁ hHη
  rw [run_landauCap_of_le progL hcap]
  have hlt := (condC_iff_cards ℓ S hinj hle hc₀ hc₁ hH hHη hsep hm0).1 hCC
  have hoC : (progL H b gη.length).run O = none :=
    (hL H b (hLab ℓ S hc₀ hH) _ (monic_of_prod hH) (separable_of_prod hvθ hH)
      (labelledBy_of_approx hvθ hH hb) (by rw [← hcardη]; exact Nat.card_pos)).2
      (by rw [← hcardη]; exact hlt)
  rw [hoC]
  dsimp only
  -- the top quotient
  set D := coordSetting (fQ f) ℂ ℓ S hinj hle hc₀ hc₁
  obtain ⟨lg, hlg, hug⟩ := exists_lambda_le D.η D.η_inj D.sqrtDc D.sqrtDc_ne_zero
  have hvUg : Function.Injective fun j => exprVal ℓ (uFun S c₀ c₁ (lg : ℤ) j) := by
    intro i j hij
    simp only [exprVal_uFun ℓ S hinj hle hc₀ hc₁] at hij
    exact (uEnum S.r).injective (hug ((algebraMap _ ℂ).injective hij))
  obtain ⟨x₂, hx₂⟩ := run_ne_none_iff.1 fun hnone =>
    ((resSpec_of_poly hR hgood (uSLP S c₀ c₁ (lg : ℤ)) (uFun S c₀ c₁ (lg : ℤ))
      (toMvPolynomial_uSLP S c₀ c₁ _) (uFun_stable ℓ S hinj hle hc₀ hc₁ (lg : ℤ))).1.1 hnone) hvUg
  obtain ⟨⟨U, bU⟩, hU0⟩ := firstSomeM_isSome
    (g := fun l : ℕ => progR f a (S.r * 2) (uSLP S c₀ c₁ l))
    (List.mem_range.2 (by omega : lg < (2 * S.r) ^ 2 + 1)) hx₂
  obtain ⟨l, -, hUrun⟩ := firstSomeM_eq_some hU0
  have hRU := resSpec_of_poly hR hgood (uSLP S c₀ c₁ l) (uFun S c₀ c₁ l)
    (toMvPolynomial_uSLP S c₀ c₁ l) (uFun_stable ℓ S hinj hle hc₀ hc₁ l)
  have hvU : Function.Injective fun j => exprVal ℓ (uFun S c₀ c₁ l j) := by
    by_contra hni
    rw [← hRU.1] at hni
    rw [hni] at hUrun
    exact absurd hUrun (by simp)
  obtain ⟨hU, hbU⟩ := hRU.2 U bU hUrun
  rw [run_optBind_of_eq_some hU0]
  dsimp only
  obtain ⟨gU, hgU, -⟩ := lanSep_elements hL (ℓ := uLab ℓ S l hU hvU) (monic_of_prod hU)
    (separable_of_prod hvU hU) (labelledBy_of_approx hvU hU hbU)
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero _)))
    (card_galLab_U_le ℓ S hinj hle hc₀ hc₁ l hU hvU hsep)
  rw [run_optBind_of_eq_some hgU]
  exact ⟨_, rfl⟩

end GaloisGroups
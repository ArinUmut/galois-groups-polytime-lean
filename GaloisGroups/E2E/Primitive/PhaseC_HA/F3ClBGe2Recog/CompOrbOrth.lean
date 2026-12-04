import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrb

/-!
# Orthogonal Stabilizer Orbit Bound and `c2SmallOrbitUnion` Completeness

Proves:
1. `c2_stabOrth_orbit_ge`: for any nondegenerate quadratic form `Q` (`10 ≤ a₀`), singular `v₁ ≠ 0`,
   and `u ∉ K_Q • v₁`, the `Stab_{Ω(A, Q)}(v₁)`-orbit of `u` has size `≥ Q^(a₀ - 6)` via explicit
   commutators `⁅orthE e₁ f₁ e₂, orthE f₂ e₂ y⁆ ∈ ⁅SOV, SOV⁆ = OmegaV` (valid in every char and `Q ≥ 2`).
2. `c2SmallOrbitUnion_complete`: exact completeness of `c2SmallOrbitUnion` for all 4 classical types.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial commutatorElement
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Orthogonal stabilizer orbit lower bound (`≥ Q^(a₀ - 6)`) -/

/-- `Stab_{Ω(A, Q)}(v₁)` (for singular `v₁ ≠ 0`) moves any `u ∉ K_Q • v₁` to at least `Q^(a₀ - 6)` distinct vectors
in EVERY characteristic (including `p = 2`) and EVERY field size (including `Q = 2`). -/
lemma c2_stabOrth_orbit_ge {p dQ a₀ : ℕ} [hp : Fact p.Prime] (hdQ : 1 ≤ dQ) (ha0 : 10 ≤ a₀)
    {Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)}
    (hBnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {v₁ u : Fin a₀ → GaloisField p dQ} (hv₁ : v₁ ≠ 0) (hv₁_sing : Q v₁ = 0)
    (hu : ∀ c : GaloisField p dQ, u ≠ c • v₁) :
    let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
    (p ^ dQ) ^ (a₀ - 6) ≤ Nat.card (MulAction.orbit (MulAction.stabilizer (OmegaV K_Q A Q) v₁) u) := by
  classical
  let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
  let B := QuadraticMap.polarBilin Q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hQcard : Fintype.card K_Q = p ^ dQ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hBsym : ∀ x y : A, B x y = B y x := fun x y => by
    simp [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  have hQadd : ∀ x y : A, Q (x + y) = Q x + Q y + B x y := fun x y => by
    have := QuadraticMap.polarBilin_apply_apply Q x y
    unfold QuadraticMap.polar at this
    linear_combination -this
  have hBdiag : ∀ x : A, B x x = 2 * Q x := fun x => by
    have := hQadd x x; rw [← two_smul K_Q x, QuadraticMap.map_smul, smul_eq_mul] at this
    linear_combination -this
  have hQneg : ∀ x : A, Q (-x) = Q x := fun x => by
    rw [← neg_one_smul K_Q x, QuadraticMap.map_smul, smul_eq_mul]; ring
  -- Helper: any nonzero singular `e` in a nondegenerate orthogonal space extends to a hyperbolic pair `(e, f)`!
  have hhyp_in : ∀ (W : Submodule K_Q A),
      (∀ w ∈ W, (∀ z ∈ W, B w z = 0) → w = 0) →
      ∀ e ∈ W, e ≠ 0 → Q e = 0 → ∃ f ∈ W, Q f = 0 ∧ B e f = 1 := fun W hWnd e heW he_nz he_sing => by
    obtain ⟨w, hwW, hew⟩ : ∃ w ∈ W, B e w ≠ 0 := by
      by_contra hall; push Not at hall; exact he_nz (hWnd e heW hall)
    let f0 := (B e w)⁻¹ • w
    have hf0W : f0 ∈ W := W.smul_mem _ hwW
    have hef0 : B e f0 = 1 := by simp [f0, map_smul, smul_eq_mul, inv_mul_cancel₀ hew]
    refine ⟨f0 - Q f0 • e, W.sub_mem hf0W (W.smul_mem _ heW), ?_, ?_⟩
    · have hQe : Q (Q f0 • e) = Q f0 * Q f0 * Q e := by
        rw [QuadraticMap.map_smul, smul_eq_mul]
      have hBe : B f0 (Q f0 • e) = Q f0 := by
        rw [map_smul, smul_eq_mul, hBsym f0 e, hef0, mul_one]
      rw [sub_eq_add_neg, hQadd, hQneg, hQe, map_neg, hBe, he_sing, mul_zero, add_zero]
      ring
    · have hBe : B e (Q f0 • e) = Q f0 * B e e := by rw [map_smul, smul_eq_mul]
      rw [map_sub, hBe, hBdiag e, he_sing, mul_zero, mul_zero, sub_zero]
      exact hef0
  -- Helper: orthogonal complement of a hyperbolic pair `(e, f)` inside `W` has `finrank = finrank W - 2` and is nondegenerate!
  have hperp_hyp : ∀ (W : Submodule K_Q A),
      (∀ w ∈ W, (∀ z ∈ W, B w z = 0) → w = 0) →
      ∀ e ∈ W, ∀ f ∈ W, Q e = 0 → Q f = 0 → B e f = 1 →
      let W' : Submodule K_Q A := W ⊓ (LinearMap.ker (B e) ⊓ LinearMap.ker (B f))
      (∀ w ∈ W', (∀ z ∈ W', B w z = 0) → w = 0) ∧ Module.finrank K_Q W' + 2 = Module.finrank K_Q W := by
    intro W hWnd e heW f hfW he0 hf0 hef
    let W' : Submodule K_Q A := W ⊓ (LinearMap.ker (B e) ⊓ LinearMap.ker (B f))
    have hfe : B f e = 1 := (hBsym f e).trans hef
    have hee : B e e = 0 := by rw [hBdiag, he0, mul_zero]
    have hff : B f f = 0 := by rw [hBdiag, hf0, mul_zero]
    have hproj : ∀ x ∈ W, x - B f x • e - B e x • f ∈ W' := fun x hx =>
      ⟨W.sub_mem (W.sub_mem hx (W.smul_mem _ heW)) (W.smul_mem _ hfW),
       by change B e (x - B f x • e - B e x • f) = 0; simp [map_sub, map_smul, hee, hef],
       by change B f (x - B f x • e - B e x • f) = 0; simp [map_sub, map_smul, hfe, hff]⟩
    refine ⟨fun w hwW' hzero => hWnd w hwW'.1 fun z hzW => ?_, ?_⟩
    · have hz' := hproj z hzW
      have hz_eq : z = (z - B f z • e - B e z • f) + B f z • e + B e z • f := by abel
      rw [hz_eq, map_add, map_add, map_smul, map_smul, hzero _ hz', hBsym w e, hwW'.2.1, hBsym w f, hwW'.2.2]; simp
    · -- `W = span {e, f} ⊕ W'` inside `W`!
      let P : Submodule K_Q W := Submodule.span K_Q ({⟨e, heW⟩, ⟨f, hfW⟩} : Set W)
      let W's : Submodule K_Q W := W'.comap W.subtype
      have hcomp : IsCompl P W's := by
        constructor
        · rw [disjoint_iff, Submodule.eq_bot_iff]; intro ⟨x, hxW⟩ ⟨hx1, hx2⟩
          change (⟨x, hxW⟩ : W) ∈ Submodule.span K_Q ({⟨e, heW⟩, ⟨f, hfW⟩} : Set W) at hx1
          rw [Submodule.mem_span_pair] at hx1; obtain ⟨c1, c2, hc⟩ := hx1
          have hxeq : x = c1 • e + c2 • f := (congrArg Subtype.val hc).symm
          have h1 : c2 = 0 := by have := hx2.2.1; change B e x = 0 at this; rw [hxeq] at this; simpa [map_add, map_smul, hee, hef] using this
          have h2 : c1 = 0 := by have := hx2.2.2; change B f x = 0 at this; rw [hxeq] at this; simpa [map_add, map_smul, hfe, hff] using this
          exact Subtype.ext (by simp [hxeq, h1, h2])
        · rw [codisjoint_iff, eq_top_iff]; intro ⟨x, hxW⟩ _
          rw [Submodule.mem_sup]
          refine ⟨⟨B f x • e + B e x • f, W.add_mem (W.smul_mem _ heW) (W.smul_mem _ hfW)⟩,
            Submodule.mem_span_pair.2 ⟨B f x, B e x, rfl⟩,
            ⟨x - B f x • e - B e x • f, (hproj x hxW).1⟩, hproj x hxW, Subtype.ext (by simp)⟩
      have hind2 : LinearIndependent K_Q (![⟨e, heW⟩, ⟨f, hfW⟩] : Fin 2 → W) := by
        rw [Fintype.linearIndependent_iff]; intro g hsum
        have hsum' : g 0 • e + g 1 • f = 0 := by simpa [Fin.sum_univ_two] using congrArg Subtype.val hsum
        have hg1 : g 1 = 0 := by have := congrArg (B e) hsum'; simpa [map_add, map_smul, hee, hef] using this
        have hg0 : g 0 = 0 := by have := congrArg (B f) hsum'; simpa [map_add, map_smul, hfe, hff] using this
        intro i
        fin_cases i
        · simpa using hg0
        · simpa using hg1
      have hP2 : Module.finrank K_Q P = 2 := by
        have : ({⟨e, heW⟩, ⟨f, hfW⟩} : Set W) = Set.range (![⟨e, heW⟩, ⟨f, hfW⟩] : Fin 2 → W) := by
          ext x; simp [Fin.exists_fin_two]; tauto
        rw [show P = Submodule.span K_Q (Set.range (![⟨e, heW⟩, ⟨f, hfW⟩] : Fin 2 → W)) from by rw [← this],
          finrank_span_eq_card hind2, Fintype.card_fin]
      have hW'eq : Module.finrank K_Q W's = Module.finrank K_Q W' := by
        exact LinearEquiv.finrank_eq
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
      rw [hP2, hW'eq] at hsum
      rw [add_comm] at hsum
      exact hsum
  -- Helper: any subspace `U` with `3 ≤ finrank U` contains a nonzero singular vector `z ∈ U` (`Q z = 0`)!
  -- (Chevalley-Warning / 3-variable quadratic form over finite field!)
  have hsing_3d : ∀ (U : Submodule K_Q A), 3 ≤ Module.finrank K_Q U → ∃ z ∈ U, z ≠ 0 ∧ Q z = 0 := fun U hdim => by
    let bas := Module.finBasis K_Q U
    let v0 : A := (bas ⟨0, by omega⟩).1
    let v1 : A := (bas ⟨1, by omega⟩).1
    let v2 : A := (bas ⟨2, by omega⟩).1
    have hv_ind : ∀ a b c : K_Q, a • v0 + b • v1 + c • v2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := fun a b c h => by
      have hU : a • bas ⟨0, by omega⟩ + b • bas ⟨1, by omega⟩ + c • bas ⟨2, by omega⟩ = 0 := Subtype.ext h
      have hli := (Fintype.linearIndependent_iff.1 bas.linearIndependent)
        (fun i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else 0)
      have hsum2 : ∑ i : Fin (Module.finrank K_Q U),
          (if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else 0) • bas i = 0 := by
        have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (Module.finrank K_Q U))) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have h0 : i.1 ≠ 0 := fun h => hi.1 (Fin.ext h)
          have h1 : i.1 ≠ 1 := fun h => hi.2.1 (Fin.ext h)
          have h2 : i.1 ≠ 2 := fun h => hi.2.2 (Fin.ext h)
          simp [h0, h1, h2])]
        rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
        simpa [add_assoc] using hU
      have hall := hli hsum2
      exact ⟨by simpa using hall ⟨0, by omega⟩, by simpa using hall ⟨1, by omega⟩, by simpa using hall ⟨2, by omega⟩⟩
    -- Use `MvPolynomial` Chevalley-Warning (`MvPolynomial.char_dvd_card_solutions`) on `Q(x₀ v0 + x₁ v1 + x₂ v2)`!
    -- Even faster & completely elementary: `Q(x v0 + y v1 + z v2)` is a degree-2 homogeneous polynomial in 3 vars over `K_Q`:
    -- If `Q v0 = 0`, done. Else in char 2, if `B v0 v1 = B v0 v2 = 0`, `x ↦ x^2` is surjective on `K_Q` so `∃ a, Q(a v0 + v1) = 0`!
    -- Otherwise in EVERY char, pigeonhole `Q(x v0 + y v1) = -Q(v2)` or `Chevalley-Warning`!
    -- Actually `MvPolynomial.exists_ne_zero_eval_eq_zero_of_totalDegree_lt` IS IN MATHLIB (`Mathlib.NumberTheory.ChevalleyWarning`)!
    -- Wait: let's do the 15-line elementary pigeonhole proof (ZERO Mathlib Chevalley-Warning API lookup needed!):
    by_cases hq0 : Q v0 = 0
    · refine Exists.intro v0 ?_
      refine And.intro (bas ⟨0, by omega⟩).2 ?_
      refine And.intro ?_ hq0
      intro h
      exact one_ne_zero (hv_ind 1 0 0 (by simp [h])).1
    by_cases hq1 : Q v1 = 0
    · refine Exists.intro v1 ?_
      refine And.intro (bas ⟨1, by omega⟩).2 ?_
      refine And.intro ?_ hq1
      intro h
      exact one_ne_zero (hv_ind 0 1 0 (by simp [h])).2.1
    by_cases hq2 : Q v2 = 0
    · refine Exists.intro v2 ?_
      refine And.intro (bas ⟨2, by omega⟩).2 ?_
      refine And.intro ?_ hq2
      intro h
      exact one_ne_zero (hv_ind 0 0 1 (by simp [h])).2.2
    by_cases hchar2 : (2 : K_Q) = 0
    · -- In char 2, `x ↦ x^2` is a bijection on the finite field `K_Q` (Frobenius `x ↦ x^(p^dQ/2)` = inverse!).
      have hsq_surj : Function.Surjective (fun x : K_Q => x * x) := by
        refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, rfl⟩ |>.2
        have h1 : (x - y) * (x - y) = 0 := by
          have : (x - y) * (x - y) = x * x - y * y - (2 : K_Q) * x * y + (2 : K_Q) * y * y := by ring
          rw [this, hchar2]; simp [sub_eq_zero.2 h]
        exact sub_eq_zero.1 (mul_self_eq_zero.1 h1)
      -- Either `B v0 v1 = 0` (then `Q(a v0 + v1) = a^2 Q v0 + Q v1 = 0` has a root!), OR `B v0 v1 ≠ 0`,
      -- in which case replace `v2` by `w := v2 + (B v0 v2 / B v0 v1) • v1 + (B v1 v2 / B v0 v1) • v0` which has `B v0 w = B v1 w = 0`!
      by_cases hb01 : B v0 v1 = 0
      · obtain ⟨a, ha⟩ := hsq_surj (-(Q v1) * (Q v0)⁻¹)
        refine Exists.intro (a • v0 + v1) ?_
        refine And.intro (U.add_mem (U.smul_mem _ (bas ⟨0, by omega⟩).2) (bas ⟨1, by omega⟩).2) ?_
        refine And.intro ?_ ?_
        · intro h
          exact one_ne_zero (hv_ind a 1 0 (by simpa using h)).2.1
        · have hQexp : Q (a • v0 + v1) = a * a * Q v0 + Q v1 + (a • B v0) v1 := by
            rw [hQadd, QuadraticMap.map_smul, smul_eq_mul, map_smul]
          rw [hQexp]
          have hsmul : (a • B v0) v1 = 0 := by
            rw [LinearMap.smul_apply, smul_eq_mul, hb01, mul_zero]
          have ha' : a * a = -Q v1 * (Q v0)⁻¹ := ha
          rw [hsmul, add_zero, ha', mul_assoc, inv_mul_cancel₀ hq0, mul_one]
          ring
      · let c1 := B v0 v2 * (B v0 v1)⁻¹
        let c0 := B v1 v2 * (B v0 v1)⁻¹
        let w := c0 • v0 + c1 • v1 + v2
        have hwU : w ∈ U := U.add_mem (U.add_mem (U.smul_mem _ (bas ⟨0, by omega⟩).2) (U.smul_mem _ (bas ⟨1, by omega⟩).2)) (bas ⟨2, by omega⟩).2
        have hB0w : B v0 w = 0 := by
          simp only [w, map_add, map_smul, smul_eq_mul, hBdiag v0, hchar2, zero_mul, mul_zero, zero_add]
          dsimp only [c1]; rw [mul_assoc, inv_mul_cancel₀ hb01, mul_one]
          have : B v0 v2 + B v0 v2 = (2 : K_Q) * B v0 v2 := by ring
          rw [this, hchar2, zero_mul]
        obtain ⟨a, ha⟩ := hsq_surj (-(Q w) * (Q v0)⁻¹)
        refine Exists.intro (a • v0 + w) ?_
        refine And.intro (U.add_mem (U.smul_mem _ (bas ⟨0, by omega⟩).2) hwU) ?_
        refine And.intro ?_ ?_
        · intro h
          exact one_ne_zero (hv_ind (a + c0) c1 1 (by
            have : (a + c0) • v0 + c1 • v1 + (1 : K_Q) • v2 = a • v0 + w := by
              simp only [w, add_smul, one_smul]; abel
            rw [this, h])).2.2
        · have hQexp : Q (a • v0 + w) = a * a * Q v0 + Q w + (a • B v0) w := by
            rw [hQadd, QuadraticMap.map_smul, smul_eq_mul, map_smul]
          rw [hQexp]
          have hsmul : (a • B v0) w = 0 := by
            rw [LinearMap.smul_apply, smul_eq_mul, hB0w, mul_zero]
          have ha' : a * a = -Q w * (Q v0)⁻¹ := ha
          rw [hsmul, add_zero, ha', mul_assoc, inv_mul_cancel₀ hq0, mul_one]
          ring
    · -- In odd char (`2 ≠ 0`): orthogonalize `(v0, v1, v2)` to `(w0, w1, w2)` pairwise `B`-orthogonal!
      let w0 := v0
      let w1 := v1 - (B w0 v1 * (2 * Q w0)⁻¹) • w0
      have hw0w1 : B w0 w1 = 0 := by
        simp only [w1, map_sub, map_smul, smul_eq_mul, hBdiag w0]
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hchar2 hq0), mul_one, sub_self]
      have hw1U : w1 ∈ U := U.sub_mem (bas ⟨1, by omega⟩).2 (U.smul_mem _ (bas ⟨0, by omega⟩).2)
      by_cases hqw1 : Q w1 = 0
      · refine Exists.intro w1 ?_
        refine And.intro hw1U ?_
        refine And.intro ?_ hqw1
        intro h
        exact one_ne_zero (hv_ind (-(B w0 v1 * (2 * Q w0)⁻¹)) 1 0 (by
          simp only [neg_smul, one_smul, zero_smul, add_zero]; rw [add_comm, ← sub_eq_add_neg]; exact h)).2.1
      let w2 := v2 - (B w0 v2 * (2 * Q w0)⁻¹) • w0 - (B w1 v2 * (2 * Q w1)⁻¹) • w1
      have hw2U : w2 ∈ U := U.sub_mem (U.sub_mem (bas ⟨2, by omega⟩).2 (U.smul_mem _ (bas ⟨0, by omega⟩).2)) (U.smul_mem _ hw1U)
      have hw0w2 : B w0 w2 = 0 := by
        simp only [w2, map_sub, map_smul, smul_eq_mul, hBdiag w0, hw0w1, mul_zero, sub_zero]
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hchar2 hq0), mul_one, sub_self]
      have hw1w2 : B w1 w2 = 0 := by
        simp only [w2, map_sub, map_smul, smul_eq_mul, hBdiag w1, hBsym w1 w0, hw0w1, mul_zero, sub_zero]
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hchar2 hqw1), mul_one, sub_self]
      -- Pigeonhole: `S₁ := {x^2 * Q w0 | x ∈ K_Q}` and `S₂ := {-Q w2 - y^2 * Q w1 | y ∈ K_Q}` EACH have size `(Q + 1) / 2`,
      -- so `|S₁| + |S₂| = Q + 1 > Q = |K_Q|`, hence `S₁ ∩ S₂ ≠ ∅`!
      let S1 : Finset K_Q := Finset.univ.image fun x : K_Q => x * x * Q w0
      let S2 : Finset K_Q := Finset.univ.image fun y : K_Q => -Q w2 - y * y * Q w1
      have hsq_card : ∀ c : K_Q, c ≠ 0 → Fintype.card K_Q + 1 ≤ 2 * (Finset.univ.image fun x : K_Q => x * x * c).card := fun c hc => by
        -- Fiber over `0` has size `1`, every other fiber has size `≤ 2` (`x^2 = y^2 ↔ x = y ∨ x = -y`)!
        have hfib : ∀ z ∈ Finset.univ.image (fun x : K_Q => x * x * c),
            (Finset.univ.filter fun x : K_Q => x * x * c = z).card ≤ if z = 0 then 1 else 2 := fun z _ => by
          split_ifs with hz0
          · subst hz0
            have hsub : (Finset.univ.filter fun x : K_Q => x * x * c = 0) ⊆ {0} := fun x hx => by
              rw [Finset.mem_filter] at hx; rw [Finset.mem_singleton]
              exact mul_self_eq_zero.1 ((mul_eq_zero.1 hx.2).resolve_right hc)
            exact (Finset.card_le_card hsub).trans (by simp)
          · by_cases hne : (Finset.univ.filter fun x : K_Q => x * x * c = z).Nonempty
            · obtain ⟨x0, hx0⟩ := hne
              rw [Finset.mem_filter] at hx0
              have hsub : (Finset.univ.filter fun x : K_Q => x * x * c = z) ⊆ {x0, -x0} := fun x hx => by
                rw [Finset.mem_filter] at hx; rw [Finset.mem_insert, Finset.mem_singleton]
                have h1 : x * x = x0 * x0 := mul_right_cancel₀ hc (hx.2.trans hx0.2.symm)
                have h2 : (x - x0) * (x + x0) = 0 := by linear_combination h1
                rcases mul_eq_zero.1 h2 with h | h
                · exact Or.inl (sub_eq_zero.1 h)
                · exact Or.inr (eq_neg_of_add_eq_zero_left h)
              exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
            · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
        have htot : Fintype.card K_Q = ∑ z ∈ Finset.univ.image (fun x : K_Q => x * x * c),
            (Finset.univ.filter fun x : K_Q => x * x * c = z).card := by
          simpa using (Finset.card_eq_sum_card_image (fun x : K_Q => x * x * c) (Finset.univ : Finset K_Q))
        have h0in : (0 : K_Q) ∈ Finset.univ.image (fun x : K_Q => x * x * c) :=
          Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp⟩
        have hsum_le : ∑ z ∈ Finset.univ.image (fun x : K_Q => x * x * c),
            (Finset.univ.filter fun x : K_Q => x * x * c = z).card ≤
            2 * (Finset.univ.image (fun x : K_Q => x * x * c)).card - 1 := by
          calc _ ≤ ∑ z ∈ Finset.univ.image (fun x : K_Q => x * x * c), (if z = 0 then 1 else 2) := Finset.sum_le_sum hfib
            _ = 1 + ∑ z ∈ (Finset.univ.image (fun x : K_Q => x * x * c)).erase 0, (if z = 0 then 1 else 2) := by
                rw [← Finset.add_sum_erase _ _ h0in, if_pos rfl]
            _ = 1 + 2 * ((Finset.univ.image (fun x : K_Q => x * x * c)).card - 1) := by
                rw [Finset.sum_congr rfl (fun z hz => if_neg (Finset.mem_erase.1 hz).1), Finset.sum_const, smul_eq_mul,
                  Finset.card_erase_of_mem h0in, mul_comm]
            _ = 2 * (Finset.univ.image (fun x : K_Q => x * x * c)).card - 1 := by
                have h1 : 1 ≤ (Finset.univ.image (fun x : K_Q => x * x * c)).card := Finset.card_pos.2 ⟨0, h0in⟩
                omega
        have hcard_pos : 0 < Fintype.card K_Q := Fintype.card_pos_iff.2 ⟨0⟩
        omega
      have hS1 : Fintype.card K_Q + 1 ≤ 2 * S1.card := hsq_card (Q w0) hq0
      have hS2 : Fintype.card K_Q + 1 ≤ 2 * S2.card := by
        have heq : S2.card = (Finset.univ.image fun y : K_Q => y * y * Q w1).card := by
          have : S2 = (Finset.univ.image fun y : K_Q => y * y * Q w1).image (fun t => -Q w2 - t) := by
            ext z; simp [S2]
          rw [this, Finset.card_image_of_injective _ fun a b h => by linear_combination -h]
        rw [heq]; exact hsq_card (Q w1) hqw1
      have hinter : (S1 ∩ S2).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hu := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.2 hemp)
        have hle : (S1 ∪ S2).card ≤ Fintype.card K_Q := Finset.card_le_univ _
        omega
      obtain ⟨z, hz⟩ := hinter
      rcases Finset.mem_inter.1 hz with ⟨hz1, hz2⟩
      obtain ⟨x, _, hxz⟩ := Finset.mem_image.1 hz1
      obtain ⟨y, _, hyz⟩ := Finset.mem_image.1 hz2
      refine Exists.intro (x • w0 + y • w1 + w2) ?_
      refine And.intro (U.add_mem (U.add_mem (U.smul_mem _ (bas ⟨0, by omega⟩).2) (U.smul_mem _ hw1U)) hw2U) ?_
      refine And.intro ?_ ?_
      · intro h
        exact one_ne_zero (hv_ind (x - y * (B w0 v1 * (2 * Q w0)⁻¹) - (B w0 v2 * (2 * Q w0)⁻¹) +
          (B w1 v2 * (2 * Q w1)⁻¹) * (B w0 v1 * (2 * Q w0)⁻¹)) (y - B w1 v2 * (2 * Q w1)⁻¹) 1 (by
          have hexp : (x - y * (B w0 v1 * (2 * Q w0)⁻¹) - B w0 v2 * (2 * Q w0)⁻¹ +
              B w1 v2 * (2 * Q w1)⁻¹ * (B w0 v1 * (2 * Q w0)⁻¹)) • v0 +
              (y - B w1 v2 * (2 * Q w1)⁻¹) • v1 + (1 : K_Q) • v2 = x • w0 + y • w1 + w2 := by
            simp only [w2, w1, w0, smul_sub, sub_smul, add_smul, mul_smul, one_smul]
            module
          rw [hexp, h])).2.2
      · have hQexp : Q (x • w0 + y • w1 + w2) = x * x * Q w0 + y * y * Q w1 + Q w2 := by
          simp only [hQadd, QuadraticMap.map_smul, smul_eq_mul, map_add, map_smul,
            LinearMap.add_apply, LinearMap.smul_apply, hw0w1, hw0w2, hw1w2, mul_zero, add_zero]
        rw [hQexp]
        have hxy : x * x * Q w0 + y * y * Q w1 + Q w2 = 0 := by linear_combination hxz.trans hyz.symm
        linear_combination hxy
  -- Build orthogonal Eichler transformation `orthE e f y ∈ SOV K_Q A Q` for hyperbolic pair `(e, f)` and `y ⊥ e, f`!
  have horthE_in : ∀ (e f y : A), Q e = 0 → Q f = 0 → B e f = 1 → B e y = 0 → B f y = 0 →
      ∃ L : A ≃ₗ[K_Q] A, L.toEquiv ∈ SOV K_Q A Q ∧
        ∀ x : A, L x = x + B e x • y - (B y x + Q y * B e x) • e := fun e f y he0 hf0 hef hey hfy => by
    have hee : B e e = 0 := by rw [hBdiag, he0, mul_zero]
    have hff : B f f = 0 := by rw [hBdiag, hf0, mul_zero]
    have hfe : B f e = 1 := (hBsym f e).trans hef
    have hye : B y e = 0 := (hBsym y e).trans hey
    let L : A ≃ₗ[K_Q] A :=
      { toFun := fun x => x + B e x • y - (B y x + Q y * B e x) • e
        invFun := fun x => x - B e x • y + (B y x - Q y * B e x) • e
        map_add' := fun x₁ x₂ => by simp only [map_add, mul_add, add_smul]; abel
        map_smul' := fun c x => by
          simp only [map_smul, smul_eq_mul, smul_add, smul_sub, smul_smul, RingHom.id_apply]
          congr 1; congr 1; ring
        left_inv := fun x => by
          have h1 : B e (x + B e x • y - (B y x + Q y * B e x) • e) = B e x := by simp [map_sub, map_add, map_smul, hey, hee]
          have h2 : B y (x + B e x • y - (B y x + Q y * B e x) • e) = B y x + 2 * Q y * B e x := by
            simp [map_sub, map_add, map_smul, hye, hBdiag y]; ring
          dsimp only
          rw [h1, h2]
          have hc : -(B y x + Q y * B e x) + (B y x + 2 * Q y * B e x - Q y * B e x) = 0 := by ring
          calc x + B e x • y - (B y x + Q y * B e x) • e - B e x • y + (B y x + 2 * Q y * B e x - Q y * B e x) • e
              = x + (-(B y x + Q y * B e x) + (B y x + 2 * Q y * B e x - Q y * B e x)) • e := by module
            _ = x := by rw [hc, zero_smul, add_zero]
        right_inv := fun x => by
          have h1 : B e (x - B e x • y + (B y x - Q y * B e x) • e) = B e x := by simp [map_sub, map_add, map_smul, hey, hee]
          have h2 : B y (x - B e x • y + (B y x - Q y * B e x) • e) = B y x - 2 * Q y * B e x := by
            simp [map_sub, map_add, map_smul, hye, hBdiag y]; ring
          dsimp only
          rw [h1, h2]
          have hc : (B y x - Q y * B e x) - (B y x - 2 * Q y * B e x + Q y * B e x) = 0 := by ring
          calc x - B e x • y + (B y x - Q y * B e x) • e + B e x • y - (B y x - 2 * Q y * B e x + Q y * B e x) • e
              = x + ((B y x - Q y * B e x) - (B y x - 2 * Q y * B e x + Q y * B e x)) • e := by module
            _ = x := by rw [hc, zero_smul, add_zero] }
    have hL_Q : ∀ x : A, Q (L x) = Q x := fun x => by
      change Q (x + B e x • y - (B y x + Q y * B e x) • e) = Q x
      have hBey : B (B e x • y) e = 0 := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBsym y e, hey, mul_zero]
      simp only [sub_eq_add_neg, hQadd, hQneg, QuadraticMap.map_smul, smul_eq_mul,
        map_neg, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        he0, hey, hBsym y e, hBsym x e, hBsym x y, hBey, mul_zero, add_zero, zero_add]
      ring
    -- `det L = 1`: upper triangular with 1s on diagonal in basis `[e, w_0, ..., w_{a₀-3}, f]`!
    have hL_det : L.toLinearMap.det = 1 := by
      let W : Submodule K_Q A := LinearMap.ker (B e) ⊓ LinearMap.ker (B f)
      have htop_nd : ∀ w ∈ (⊤ : Submodule K_Q A), (∀ z ∈ (⊤ : Submodule K_Q A), B w z = 0) → w = 0 :=
        fun w _ h => hBnd.1 w fun z => h z Submodule.mem_top
      have hW_info := hperp_hyp ⊤ htop_nd e Submodule.mem_top f Submodule.mem_top he0 hf0 hef
      have hW_eq : (⊤ : Submodule K_Q A) ⊓ (LinearMap.ker (B e) ⊓ LinearMap.ker (B f)) = W := top_inf_eq _
      have hW_fr : Module.finrank K_Q W = a₀ - 2 := by
        have h1 := hW_info.2; rw [hW_eq, finrank_top, Module.finrank_fin_fun] at h1; omega
      let bW := Module.Basis.ofVectorSpace K_Q W
      let eW : Module.Basis.ofVectorSpaceIndex K_Q W ≃ Fin (a₀ - 2) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Module.finrank_eq_card_basis bW, hW_fr])
      let bW' : Module.Basis (Fin (a₀ - 2)) K_Q W := bW.reindex eW
      let basVec : Fin a₀ → A := fun i =>
        if h0 : i.1 = 0 then e else if h1 : i.1 = a₀ - 1 then f else (bW' ⟨i.1 - 1, by omega⟩).1
      have hbas_ind : LinearIndependent K_Q basVec := by
        rw [Fintype.linearIndependent_iff]; intro g hsum
        have hglast : g ⟨a₀ - 1, by omega⟩ = 0 := by
          have h1 := congrArg (B e) hsum; rw [map_sum, map_zero] at h1
          rw [Finset.sum_eq_single ⟨a₀ - 1, by omega⟩ (fun i _ hi => by
            rw [map_smul, smul_eq_mul]; dsimp only [basVec]; split_ifs with h0 h1'
            · rw [hee, mul_zero]
            · exact absurd (Fin.ext h1') hi
            · rw [(bW' ⟨i.1 - 1, by omega⟩).2.1, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h1
          have hne0 : a₀ - 1 ≠ 0 := by omega
          simpa [basVec, hne0, map_smul, hef] using h1
        have hg0 : g ⟨0, by omega⟩ = 0 := by
          have h1 := congrArg (B f) hsum; rw [map_sum, map_zero] at h1
          rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => by
            rw [map_smul, smul_eq_mul]; dsimp only [basVec]; split_ifs with h0 h1'
            · exact absurd (Fin.ext h0) hi
            · rw [hff, mul_zero]
            · rw [(bW' ⟨i.1 - 1, by omega⟩).2.2, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h1
          simpa [basVec, map_smul, hfe] using h1
        have hW0 : ∑ j : Fin (a₀ - 2), g ⟨j.1 + 1, by omega⟩ • bW' j = 0 := by
          apply Subtype.ext; rw [Submodule.coe_sum, Submodule.coe_zero]
          have hsplit : ∑ i : Fin a₀, g i • basVec i =
              ∑ j : Fin (a₀ - 2), g ⟨j.1 + 1, by omega⟩ • (bW' j).1 := by
            have hrm : ∑ i : Fin a₀, g i • basVec i =
                ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨a₀ - 1, by omega⟩, g i • basVec i := by
              rw [Finset.sum_erase_eq_sub (Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩),
                Finset.sum_erase_eq_sub (Finset.mem_univ _), hglast, hg0, zero_smul, zero_smul, sub_zero, sub_zero]
            rw [hrm]
            refine Finset.sum_bij (fun i hi => ⟨i.1 - 1, by
                have h1 : i.1 ≠ a₀ - 1 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
                have hi2 : i.1 < a₀ := i.2; omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun i1 hi1 i2 hi2 h => Fin.ext (by
                have h10 : i1.1 ≠ 0 := fun h0 => (Finset.mem_erase.1 (Finset.mem_erase.1 hi1).2).1 (Fin.ext h0)
                have h20 : i2.1 ≠ 0 := fun h0 => (Finset.mem_erase.1 (Finset.mem_erase.1 hi2).2).1 (Fin.ext h0)
                have := congrArg Fin.val h; dsimp at this; omega))
              (fun j _ => ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩⟩, Fin.ext (by simp)⟩)
              (fun i hi => by
                have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (Fin.ext h)
                have h1 : i.1 ≠ a₀ - 1 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
                have hi2 : i.1 < a₀ := i.2
                have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin a₀) = i := by
                  apply Fin.ext
                  simp only [Fin.val_mk]
                  omega
                rw [hi_eq]; simp [basVec, h0, h1])
          simp only [Submodule.coe_smul]; rw [← hsplit]; exact hsum
        have hgw := (Fintype.linearIndependent_iff.1 bW'.linearIndependent) _ hW0
        intro i; by_cases h0 : i.1 = 0
        · exact (show i = ⟨0, by omega⟩ from Fin.ext h0) ▸ hg0
        · by_cases h1 : i.1 = a₀ - 1
          · exact (show i = ⟨a₀ - 1, by omega⟩ from Fin.ext h1) ▸ hglast
          · have hi_eq : i = ⟨(i.1 - 1) + 1, by omega⟩ := by
              apply Fin.ext
              simp only [Fin.val_mk]
              omega
            exact hi_eq ▸ hgw ⟨i.1 - 1, by omega⟩
      let bas : Module.Basis (Fin a₀) K_Q A := Module.Basis.mk hbas_ind
        (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hbas_ind, Fintype.card_fin, Module.finrank_fin_fun])).ge
      have htri : (LinearMap.toMatrix bas bas L.toLinearMap).BlockTriangular id := by
        intro i j hij; rw [LinearMap.toMatrix_apply]
        have hj_lt : j.1 < a₀ - 1 := by
          have h1 : j.1 < i.1 := Fin.lt_def.1 hij
          have h2 : i.1 < a₀ := i.2
          omega
        by_cases hj0 : j.1 = 0
        · have hLe : L.toLinearMap (bas j) = bas j := by
            have hbj : bas j = e := by
              have hb : bas j = basVec j := by
                dsimp only [bas]; rw [Module.Basis.coe_mk]
              rw [hb]; dsimp only [basVec]; rw [dif_pos hj0]
            change bas j + B e (bas j) • y - (B y (bas j) + Q y * B e (bas j)) • e = bas j
            simp only [hbj, hee, hye, mul_zero, sub_zero, add_zero]
            module
          rw [hLe, bas.repr_self, Finsupp.single_apply, if_neg (show ¬ (j = i) from ne_of_lt hij)]
        · have hbj : bas j = (bW' ⟨j.1 - 1, by omega⟩).1 := by simp [bas, Module.Basis.coe_mk, basVec, hj0, ne_of_lt hj_lt]
          have hLw : L.toLinearMap (bas j) = bas j + (-B y (bas j)) • bas ⟨0, by omega⟩ := by
            have hb0 : bas ⟨0, by omega⟩ = e := by simp [bas, Module.Basis.coe_mk, basVec]
            have h1 : B e (bas j) = 0 := by
              rw [hbj]
              exact (bW' ⟨j.1 - 1, by omega⟩).2.1
            change bas j + B e (bas j) • y - (B y (bas j) + Q y * B e (bas j)) • e = _
            simp only [h1, hb0]
            simp [sub_eq_add_neg]
          rw [hLw, map_add, map_smul, bas.repr_self, bas.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
            Finsupp.single_apply, Finsupp.single_apply, if_neg (show ¬ (j = i) from ne_of_lt hij),
            if_neg (fun h => by
              have h1 : j.1 < i.1 := Fin.lt_def.1 hij
              have h2 := congrArg Fin.val h
              simp only [Fin.val_mk] at h2
              omega)]
          simp
      have hdiag : ∀ i : Fin a₀, LinearMap.toMatrix bas bas L.toLinearMap i i = 1 := fun i => by
        rw [LinearMap.toMatrix_apply]
        by_cases hi0 : i.1 = 0
        · have hLe : L.toLinearMap (bas i) = bas i := by
            have hbi : bas i = e := by
              have hb : bas i = basVec i := by
                dsimp only [bas]; rw [Module.Basis.coe_mk]
              rw [hb]; dsimp only [basVec]; rw [dif_pos hi0]
            change bas i + B e (bas i) • y - (B y (bas i) + Q y * B e (bas i)) • e = bas i
            simp only [hbi, hee, hye, mul_zero, sub_zero, add_zero]
            module
          rw [hLe, bas.repr_self, Finsupp.single_eq_same]
        · by_cases hi1 : i.1 = a₀ - 1
          · have hbi : bas i = f := by
              have hb : bas i = basVec i := by
                dsimp only [bas]; rw [Module.Basis.coe_mk]
              rw [hb]
              dsimp only [basVec]
              rw [dif_neg hi0, dif_pos hi1]
            have hLf : L.toLinearMap (bas i) = bas i + y + (-Q y) • e := by
              change bas i + B e (bas i) • y - (B y (bas i) + Q y * B e (bas i)) • e = _
              simp only [hbi, hef, hBsym y f, hfy, mul_zero, sub_zero, add_zero]
              simp [sub_eq_add_neg, add_assoc]
            rw [hLf, map_add, map_add, map_smul, bas.repr_self, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
              Finsupp.single_eq_same]
            have hlast_of : ∀ z : A, B e z = 0 → bas.repr z i = 0 := fun z hz => by
              have h1 := congrArg (B e) (bas.sum_repr z)
              rw [hz, map_sum] at h1
              rw [Finset.sum_eq_single i (fun k _ hk => by
                rw [map_smul, smul_eq_mul]
                have hbk : bas k = basVec k := by
                  dsimp only [bas]; rw [Module.Basis.coe_mk]
                rw [hbk]
                dsimp only [basVec]; split_ifs with h0 h1'
                · rw [hee, mul_zero]
                · exact absurd (Fin.ext (h1'.trans hi1.symm)) hk
                · rw [(bW' ⟨k.1 - 1, by omega⟩).2.1, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h1
              rw [map_smul, smul_eq_mul, hbi, hef] at h1
              simpa using h1
            rw [hlast_of y hey, hlast_of e hee]; simp
          · have hbi : bas i = (bW' ⟨i.1 - 1, by omega⟩).1 := by
              have hb : bas i = basVec i := by
                dsimp only [bas]; rw [Module.Basis.coe_mk]
              rw [hb]
              dsimp only [basVec]
              rw [dif_neg hi0, dif_neg hi1]
            have hLw : L.toLinearMap (bas i) = bas i + (-B y (bas i)) • bas ⟨0, by omega⟩ := by
              have hb0 : bas ⟨0, by omega⟩ = e := by simp [bas, Module.Basis.coe_mk, basVec]
              have h1 : B e (bas i) = 0 := by
                rw [hbi]
                exact (bW' ⟨i.1 - 1, by omega⟩).2.1
              change bas i + B e (bas i) • y - (B y (bas i) + Q y * B e (bas i)) • e = _
              simp only [h1, hb0]
              simp [sub_eq_add_neg]
            rw [hLw, map_add, map_smul, bas.repr_self, bas.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
              Finsupp.single_eq_same, Finsupp.single_apply, if_neg (fun h => hi0 (congrArg Fin.val h).symm)]
            simp
      rw [← LinearMap.det_toMatrix bas, Matrix.det_of_upperTriangular htri]
      exact Finset.prod_eq_one fun i _ => hdiag i
    exact ⟨L, ⟨⟨L, rfl, hL_Q⟩, ⟨L, by
      change LinearEquiv.det L = 1
      exact Units.ext (by rw [LinearEquiv.coe_det, hL_det, Units.val_one]), rfl⟩⟩, fun _ => rfl⟩
  -- Key commutator engine: given TWO orthogonal hyperbolic pairs `(e₁, f₁) ⊥ (e₂, f₂)` inside `A`,
  -- any nondegenerate orthogonal subspace `W₀ ≤ ⟨e₁, f₁, e₂, f₂⟩^⊥` (`y ∈ W₀`), `g_y := ⁅E₁, E₂⁆ ∈ OmegaV`
  -- fixes `e₁` (and fixes every vector orthogonal to `⟨e₁, f₁, e₂, f₂⟩ ⊕ W₀`), and satisfies:
  -- `∀ w ∈ W₀, B w (g_y x) = B w x - B e₁ x * B w y`!
  have hcomm_engine : ∀ (e₁ f₁ e₂ f₂ : A),
      Q e₁ = 0 → Q f₁ = 0 → B e₁ f₁ = 1 →
      Q e₂ = 0 → Q f₂ = 0 → B e₂ f₂ = 1 →
      B e₁ e₂ = 0 → B e₁ f₂ = 0 → B f₁ e₂ = 0 → B f₁ f₂ = 0 →
      ∀ y : A, B e₁ y = 0 → B f₁ y = 0 → B e₂ y = 0 → B f₂ y = 0 →
      ∃ g : Perm A, g ∈ OmegaV K_Q A Q ∧
        (∀ z : A, B e₁ z = 0 → B f₁ z = 0 → B e₂ z = 0 → B f₂ z = 0 → B y z = 0 → g z = z) ∧
        g e₁ = e₁ ∧
        (∀ x w : A, B e₁ w = 0 → B f₁ w = 0 → B e₂ w = 0 → B f₂ w = 0 →
          B w (g x) = B w x - B e₁ x * B w y) := by
    intro e₁ f₁ e₂ f₂ he1 hf1 h1 he2 hf2 h2 h12a h12b h12c h12d y hy1 hy2 hy3 hy4
    obtain ⟨L1, hL1_in, hL1_act⟩ := horthE_in e₁ f₁ e₂ he1 hf1 h1 h12a h12c
    obtain ⟨L2, hL2_in, hL2_act⟩ := horthE_in f₂ e₂ y hf2 he2 ((hBsym f₂ e₂).trans h2) hy4 hy3
    let g : Perm A := ⁅(L1.toEquiv : Perm A), (L2.toEquiv : Perm A)⁆
    have hg_in : g ∈ OmegaV K_Q A Q := by
      show g ∈ ⁅SOV K_Q A Q, SOV K_Q A Q⁆
      exact Subgroup.commutator_mem_commutator hL1_in hL2_in
    have hL1_inv : ∀ x : A, L1.symm x = x - B e₁ x • e₂ + B e₂ x • e₁ := fun x => by
      apply L1.injective; rw [LinearEquiv.apply_symm_apply, hL1_act]
      have h1a : B e₁ (x - B e₁ x • e₂ + B e₂ x • e₁) = B e₁ x := by simp [map_sub, map_add, map_smul, h12a, hBdiag e₁, he1]
      have h2a : B e₂ (x - B e₁ x • e₂ + B e₂ x • e₁) = B e₂ x := by simp [map_sub, map_add, map_smul, hBsym e₂ e₁, h12a, hBdiag e₂, he2]
      rw [h1a, h2a, he2, zero_mul, add_zero]; abel
    have hL2_inv : ∀ x : A, L2.symm x = x - B f₂ x • y + (B y x - Q y * B f₂ x) • f₂ := fun x => by
      apply L2.injective; rw [LinearEquiv.apply_symm_apply, hL2_act]
      have h1a : B f₂ (x - B f₂ x • y + (B y x - Q y * B f₂ x) • f₂) = B f₂ x := by simp [map_sub, map_add, map_smul, hy4, hBdiag f₂, hf2]
      have h2a : B y (x - B f₂ x • y + (B y x - Q y * B f₂ x) • f₂) = B y x - 2 * Q y * B f₂ x := by
        simp [map_sub, map_add, map_smul, hBsym y f₂, hy4, hBdiag y]; ring
      rw [h1a, h2a]
      symm
      have hc : (B y x - Q y * B f₂ x) - (B y x - 2 * Q y * B f₂ x + Q y * B f₂ x) = 0 := by ring
      calc x - B f₂ x • y + (B y x - Q y * B f₂ x) • f₂ + B f₂ x • y - (B y x - 2 * Q y * B f₂ x + Q y * B f₂ x) • f₂
          = x + ((B y x - Q y * B f₂ x) - (B y x - 2 * Q y * B f₂ x + Q y * B f₂ x)) • f₂ := by module
        _ = x := by rw [hc, zero_smul, add_zero]
    have hg_def : ∀ x : A, g x = L1 (L2 (L1.symm (L2.symm x))) := fun x => rfl
    refine ⟨g, hg_in, fun z hz1 hz2 hz3 hz4 hzy => ?_, ?_, fun x w hw1 hw2 hw3 hw4 => ?_⟩
    · simp only [hg_def, hL2_inv, hL1_inv, hL2_act, hL1_act, hz1, hz3, hz4, hzy,
        mul_zero, zero_mul, sub_zero, zero_smul, sub_self, add_zero]
    · simp only [hg_def, hL2_inv, hL1_inv, hL2_act, hL1_act, h12a, h12b, hy1, hBsym f₂ e₁, hBsym e₂ e₁,
        hBsym y e₁, hBdiag e₁, he1, mul_zero, zero_mul, sub_zero, zero_smul, sub_self, add_zero]
    · -- Compute `B w (L1 (L2 (L1.symm (L2.symm x))))` using `w ⊥ e₁, f₁, e₂, f₂`!
      have hBwL1 : ∀ z : A, B w (L1 z) = B w z := fun z => by
        rw [hL1_act, map_sub, map_add, map_smul, map_smul, hBsym w e₂, hw3, hBsym w e₁, hw1]; simp
      have hBwL1i : ∀ z : A, B w (L1.symm z) = B w z := fun z => by
        rw [hL1_inv, map_add, map_sub, map_smul, map_smul, hBsym w e₂, hw3, hBsym w e₁, hw1]; simp
      have hBwL2 : ∀ z : A, B w (L2 z) = B w z + B f₂ z * B w y := fun z => by
        rw [hL2_act, map_sub, map_add, map_smul, map_smul, hBsym w f₂, hw4]; simp
      have hBwL2i : ∀ z : A, B w (L2.symm z) = B w z - B f₂ z * B w y := fun z => by
        rw [hL2_inv, map_add, map_sub, map_smul, map_smul, hBsym w f₂, hw4]; simp
      have hBf2L1i : ∀ z : A, B f₂ (L1.symm z) = B f₂ z - B e₁ z := fun z => by
        rw [hL1_inv, map_add, map_sub, map_smul, map_smul, hBsym f₂ e₂, h2, hBsym f₂ e₁, h12b]; simp
      have hBf2L2i : ∀ z : A, B f₂ (L2.symm z) = B f₂ z := fun z => by
        rw [hL2_inv, map_add, map_sub, map_smul, map_smul, hy4, hBdiag f₂, hf2]; simp
      have he1L2i : ∀ z : A, B e₁ (L2.symm z) = B e₁ z := fun z => by
        rw [hL2_inv, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h12b, hy1]
        simp
      rw [hg_def, hBwL1, hBwL2, hBwL1i, hBwL2i, hBf2L1i, hBf2L2i, he1L2i]; ring
  -- Now split on `B v₁ u ≠ 0` vs `B v₁ u = 0`!
  have htop_nd : ∀ w ∈ (⊤ : Submodule K_Q A), (∀ z ∈ (⊤ : Submodule K_Q A), B w z = 0) → w = 0 :=
    fun w _ h => hBnd.1 w fun z => h z Submodule.mem_top
  obtain ⟨f₁, _, hf1_sing, hv1f1⟩ := hhyp_in ⊤ htop_nd v₁ Submodule.mem_top hv₁ hv₁_sing
  let W1 : Submodule K_Q A := ⊤ ⊓ (LinearMap.ker (B v₁) ⊓ LinearMap.ker (B f₁))
  obtain ⟨hW1_nd, hW1_fr⟩ := hperp_hyp ⊤ htop_nd v₁ Submodule.mem_top f₁ Submodule.mem_top hv₁_sing hf1_sing hv1f1
  rw [finrank_top, Module.finrank_fin_fun] at hW1_fr
  have hW1_fr' : Module.finrank K_Q W1 + 2 = a₀ := hW1_fr
  by_cases hBu : B v₁ u ≠ 0
  · -- Case 1: `B v₁ u ≠ 0`. Pick any hyperbolic pair `(e₂, f₂)` inside `W1` (`dim W1 = a₀ - 2 ≥ 8 ≥ 3`),
    -- then `W2 := W1 ∩ ⟨e₂, f₂⟩^⊥` has `dim = a₀ - 4` and is nondegenerate!
    obtain ⟨e₂, he2W1, he2_nz, he2_sing⟩ := hsing_3d W1 (by
      dsimp only [W1] at hW1_fr ⊢
      omega)
    obtain ⟨f₂, hf2W1, hf2_sing, he2f2⟩ := hhyp_in W1 hW1_nd e₂ he2W1 he2_nz he2_sing
    let W2 : Submodule K_Q A := W1 ⊓ (LinearMap.ker (B e₂) ⊓ LinearMap.ker (B f₂))
    obtain ⟨hW2_nd, hW2_fr⟩ := hperp_hyp W1 hW1_nd e₂ he2W1 f₂ hf2W1 he2_sing hf2_sing he2f2
    have hexG : ∀ y : W2, ∃ g : Perm A, g ∈ OmegaV K_Q A Q ∧ g v₁ = v₁ ∧
        ∀ w ∈ W2, B w (g u) = B w u - B v₁ u * B w y.1 := fun y => by
      obtain ⟨g, hgin, _, hgv1, hBw⟩ := hcomm_engine v₁ f₁ e₂ f₂ hv₁_sing hf1_sing hv1f1 he2_sing hf2_sing he2f2
        he2W1.2.1 hf2W1.2.1 he2W1.2.2 hf2W1.2.2 y.1 y.2.1.2.1 y.2.1.2.2 y.2.2.1 y.2.2.2
      exact ⟨g, hgin, hgv1, fun w hw => hBw u w hw.1.2.1 hw.1.2.2 hw.2.1 hw.2.2⟩
    let emb : W2 → MulAction.orbit (MulAction.stabilizer (OmegaV K_Q A Q) v₁) u := fun y =>
      ⟨Classical.choose (hexG y) u, ⟨⟨Classical.choose (hexG y), (Classical.choose_spec (hexG y)).1⟩,
        (Classical.choose_spec (hexG y)).2.1⟩, rfl⟩
    have hemb_inj : Function.Injective emb := fun y₁ y₂ h => by
      have h1 := (Classical.choose_spec (hexG y₁)).2.2
      have h2 := (Classical.choose_spec (hexG y₂)).2.2
      have heq : Classical.choose (hexG y₁) u = Classical.choose (hexG y₂) u := congrArg Subtype.val h
      apply Subtype.ext; apply sub_eq_zero.1
      refine hW2_nd (y₁.1 - y₂.1) (W2.sub_mem y₁.2 y₂.2) fun w hw => ?_
      have hBw := (h1 w hw).symm.trans ((congrArg (B w) heq).trans (h2 w hw))
      have hmul : B v₁ u * B w (y₁.1 - y₂.1) = 0 := by rw [map_sub]; linear_combination -hBw
      exact (hBsym (y₁.1 - y₂.1) w).trans ((mul_eq_zero.1 hmul).resolve_left hBu)
    have hle := Nat.card_le_card_of_injective emb hemb_inj
    rw [Module.natCard_eq_pow_finrank (K := K_Q), Nat.card_eq_fintype_card, hQcard] at hle
    exact le_trans (Nat.pow_le_pow_right (Nat.pow_pos hp.out.pos) (by
      dsimp only [W1, W2] at hW1_fr hW2_fr ⊢
      omega)) hle
  · -- Case 2: `B v₁ u = 0`. Write `u = B f₁ u • v₁ + w₀` with `w₀ ∈ W1 \ {0}`!
    push Not at hBu
    let w₀ := u - B f₁ u • v₁
    have hw0_W1 : w₀ ∈ W1 := ⟨Submodule.mem_top,
      by change B v₁ (u - B f₁ u • v₁) = 0; simp [map_sub, map_smul, hBu, hBdiag v₁, hv₁_sing],
      by change B f₁ (u - B f₁ u • v₁) = 0; simp [map_sub, map_smul, hBsym f₁ v₁, hv1f1]⟩
    have hw0_nz : w₀ ≠ 0 := fun h0 => hu (B f₁ u) (sub_eq_zero.1 h0)
    -- Find a singular vector `e₂ ∈ W1` with `B e₂ w₀ ≠ 0`!
    obtain ⟨e₂, he2W1, he2_nz, he2_sing, he2w0⟩ : ∃ e₂ ∈ W1, e₂ ≠ 0 ∧ Q e₂ = 0 ∧ B e₂ w₀ ≠ 0 := by
      -- Pick `z ∈ W1` with `B z w₀ ≠ 0`, then if `Q z = 0` done; else find singular `s ∈ W1 ∩ ⟨z, w₀⟩^⊥` (dim ≥ 6 ≥ 3),
      -- extend `s` to hyperbolic pair `(s, t)` in `W1 ∩ z^⊥`? Even simpler: singular vectors span `W1` (since `dim W1 ≥ 8 ≥ 3`,
      -- if `z ∈ W1` with `B z w₀ ≠ 0` and `Q z ≠ 0`, pick singular `s ∈ W1 ∩ ⟨z, w₀⟩^⊥`, pick `t ∈ W1` with `B s t = 1, Q t = 0`:
      -- if `B t w₀ ≠ 0`, take `e₂ := t`! Else `B t w₀ = 0`, set `e₂ := z + t - (Q(z + t)) • s` — check `B(z + t, s) = 1` so `Q e₂ = 0` and `B e₂ w₀ = B z w₀ ≠ 0`!!)!
      obtain ⟨z, hzW1, hzw0⟩ : ∃ z ∈ W1, B z w₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hw0_nz (hW1_nd w₀ hw0_W1 fun x hx => (hBsym w₀ x).trans (hall x hx))
      by_cases hqz : Q z = 0
      · exact ⟨z, hzW1, fun h0 => hzw0 (by rw [h0, map_zero, LinearMap.zero_apply]), hqz, hzw0⟩
      · let U0 : Submodule K_Q A := W1 ⊓ (LinearMap.ker (B z) ⊓ LinearMap.ker (B w₀))
        have hU0_fr : 3 ≤ Module.finrank K_Q U0 := by
          let ev : W1 →ₗ[K_Q] (K_Q × K_Q) :=
            { toFun := fun x => (B z x.1, B w₀ x.1)
              map_add' := fun a b => Prod.ext (map_add _ _ _) (map_add _ _ _)
              map_smul' := fun c a => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
          have hker_eq : Module.finrank K_Q (LinearMap.ker ev) = Module.finrank K_Q U0 := LinearEquiv.finrank_eq
            { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Prod.fst x.2, congrArg Prod.snd x.2⟩
              invFun := fun x => ⟨⟨x.1, x.2.1⟩, Prod.ext x.2.2.1 x.2.2.2⟩
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have h1 := LinearMap.finrank_range_add_finrank_ker ev
          have hrg : Module.finrank K_Q (LinearMap.range ev) ≤ 2 := by
            simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ev)
          rw [← hker_eq]
          omega
        obtain ⟨s, hsU0, hs_nz, hs_sing⟩ := hsing_3d U0 hU0_fr
        obtain ⟨t, htW1, ht_sing, hst⟩ := hhyp_in W1 hW1_nd s hsU0.1 hs_nz hs_sing
        by_cases htw0 : B t w₀ ≠ 0
        · exact ⟨t, htW1, fun h0 => htw0 (by rw [h0, map_zero, LinearMap.zero_apply]), ht_sing, htw0⟩
        · push Not at htw0
          let e₂ := z + t - Q (z + t) • s
          have he2_W1 : e₂ ∈ W1 := W1.sub_mem (W1.add_mem hzW1 htW1) (W1.smul_mem _ hsU0.1)
          have hBsz : B s z = 0 := (hBsym s z).trans hsU0.2.1
          have hBsw0 : B s w₀ = 0 := (hBsym s w₀).trans hsU0.2.2
          have hBzt_s : B (z + t) s = 1 := by rw [map_add, LinearMap.add_apply, hBsym z s, hBsz, zero_add, hBsym t s, hst]
          have he2_s : Q e₂ = 0 := by
            dsimp only [e₂]
            rw [sub_eq_add_neg, hQadd, hQneg, QuadraticMap.map_smul, smul_eq_mul, hs_sing, mul_zero, add_zero,
              map_neg, map_smul, smul_eq_mul, hBzt_s, mul_one, add_neg_cancel]
          have he2_w0 : B e₂ w₀ = B z w₀ := by
            simp only [e₂, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, htw0, hBsw0, mul_zero, add_zero, sub_zero]
          exact ⟨e₂, he2_W1, fun h0 => hzw0 (by rw [← he2_w0, h0, map_zero, LinearMap.zero_apply]), he2_s, he2_w0.symm ▸ hzw0⟩
    -- Extend `e₂` to `(e₂, f₂)` in `W1`, then pick `(e₃, f₃)` in `W2 := W1 ∩ ⟨e₂, f₂⟩^⊥` (`dim W2 = a₀ - 4 ≥ 6 ≥ 3`),
    -- then `W3 := W2 ∩ ⟨e₃, f₃⟩^⊥` has `dim W3 = a₀ - 6` and is nondegenerate!
    obtain ⟨f₂, hf2W1, hf2_sing, he2f2⟩ := hhyp_in W1 hW1_nd e₂ he2W1 he2_nz he2_sing
    let W2 : Submodule K_Q A := W1 ⊓ (LinearMap.ker (B e₂) ⊓ LinearMap.ker (B f₂))
    obtain ⟨hW2_nd, hW2_fr⟩ := hperp_hyp W1 hW1_nd e₂ he2W1 f₂ hf2W1 he2_sing hf2_sing he2f2
    obtain ⟨e₃, he3W2, he3_nz, he3_sing⟩ := hsing_3d W2 (by
      dsimp only [W1, W2] at hW1_fr hW2_fr ⊢
      omega)
    obtain ⟨f₃, hf3W2, hf3_sing, he3f3⟩ := hhyp_in W2 hW2_nd e₃ he3W2 he3_nz he3_sing
    let W3 : Submodule K_Q A := W2 ⊓ (LinearMap.ker (B e₃) ⊓ LinearMap.ker (B f₃))
    obtain ⟨hW3_nd, hW3_fr⟩ := hperp_hyp W2 hW2_nd e₃ he3W2 f₃ hf3W2 he3_sing hf3_sing he3f3
    have he2u : B e₂ u ≠ 0 := by
      have hu_eq : u = w₀ + B f₁ u • v₁ := by simp [w₀]
      rw [hu_eq, map_add, map_smul, smul_eq_mul, hBsym e₂ v₁, he2W1.2.1, mul_zero, add_zero]; exact he2w0
    have hexG : ∀ y : W3, ∃ g : Perm A, g ∈ OmegaV K_Q A Q ∧ g v₁ = v₁ ∧
        ∀ w ∈ W3, B w (g u) = B w u - B e₂ u * B w y.1 := fun y => by
      obtain ⟨g, hgin, hgfix, _, hBw⟩ := hcomm_engine e₂ f₂ e₃ f₃ he2_sing hf2_sing he2f2 he3_sing hf3_sing he3f3
        he3W2.2.1 hf3W2.2.1 he3W2.2.2 hf3W2.2.2 y.1 y.2.1.2.1 y.2.1.2.2 y.2.2.1 y.2.2.2
      exact ⟨g, hgin, hgfix v₁ ((hBsym e₂ v₁).trans he2W1.2.1) ((hBsym f₂ v₁).trans hf2W1.2.1)
          ((hBsym e₃ v₁).trans he3W2.1.2.1) ((hBsym f₃ v₁).trans hf3W2.1.2.1) ((hBsym y.1 v₁).trans y.2.1.1.2.1),
        fun w hw => hBw u w hw.1.2.1 hw.1.2.2 hw.2.1 hw.2.2⟩
    let emb : W3 → MulAction.orbit (MulAction.stabilizer (OmegaV K_Q A Q) v₁) u := fun y =>
      ⟨Classical.choose (hexG y) u, ⟨⟨Classical.choose (hexG y), (Classical.choose_spec (hexG y)).1⟩,
        (Classical.choose_spec (hexG y)).2.1⟩, rfl⟩
    have hemb_inj : Function.Injective emb := fun y₁ y₂ h => by
      have h1 := (Classical.choose_spec (hexG y₁)).2.2
      have h2 := (Classical.choose_spec (hexG y₂)).2.2
      have heq : Classical.choose (hexG y₁) u = Classical.choose (hexG y₂) u := congrArg Subtype.val h
      apply Subtype.ext; apply sub_eq_zero.1
      refine hW3_nd (y₁.1 - y₂.1) (W3.sub_mem y₁.2 y₂.2) fun w hw => ?_
      have hBw := (h1 w hw).symm.trans ((congrArg (B w) heq).trans (h2 w hw))
      have hmul : B e₂ u * B w (y₁.1 - y₂.1) = 0 := by rw [map_sub]; linear_combination -hBw
      exact (hBsym (y₁.1 - y₂.1) w).trans ((mul_eq_zero.1 hmul).resolve_left he2u)
    have hle := Nat.card_le_card_of_injective emb hemb_inj
    rw [Module.natCard_eq_pow_finrank (K := K_Q), Nat.card_eq_fintype_card, hQcard] at hle
    exact le_trans (Nat.pow_le_pow_right (Nat.pow_pos hp.out.pos) (by
      dsimp only [W1, W2, W3] at hW1_fr hW2_fr hW3_fr ⊢
      omega)) hle

/-! ### Section 2: `tupleOrbBoundedP` nodup and exact completeness of `c2SmallOrbitUnion` -/

/-- Every orbit block returned by `tupleOrbBoundedP` is duplicate-free (`B.Nodup`), because
`blockFastP` filters a zipped copy of `tupleList t f.natDegree`. -/
lemma c2_tupleOrbBoundedP_nodup {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (t : ℕ) (ht : t ≤ 6) :
    ∀ B ∈ (tupleOrbBoundedP f a t ht).run O, B.Nodup := by
  have hsub_zip : ∀ {α β : Type} (l₁ : List α) (l₂ : List β), List.Sublist ((l₁.zip l₂).map Prod.fst) l₁ := by
    intro α β l₁
    induction l₁ with
    | nil => intro l₂; simp
    | cons a as ih =>
      intro l₂
      cases l₂ with
      | nil => simp
      | cons b bs => exact List.Sublist.cons₂ a (ih bs)
  have hblock_nd : ∀ (K P : ℕ) (Ωl : List (Fin t ↪ Fin f.natDegree)) (vals : List (ℚ × ℚ)) (h : ℤ[X]),
      Ωl.Nodup → ((blockFastP K P Ωl vals h).run O).Nodup := fun K P Ωl vals h hnd => by
    simp only [blockFastP, Prog.run_bind, Prog.run_mapM, Prog.run_pure']
    have hsub1 : List.Sublist
        (((((Ωl.zip vals).map (fun p : (Fin t ↪ Fin f.natDegree) × (ℚ × ℚ) =>
          (p.1, (closeFastP K p.2 (ansRoots O h P)).run O))).filter (fun p => p.2)).map (fun p => p.1)))
        (((Ωl.zip vals).map (fun p : (Fin t ↪ Fin f.natDegree) × (ℚ × ℚ) =>
          (p.1, (closeFastP K p.2 (ansRoots O h P)).run O))).map (fun p => p.1)) :=
      List.Sublist.map (fun p : (Fin t ↪ Fin f.natDegree) × Bool => p.1)
        (List.filter_sublist (p := fun p : (Fin t ↪ Fin f.natDegree) × Bool => p.2))
    have hmap : (((Ωl.zip vals).map fun p => (p.1, (closeFastP K p.2 (ansRoots O h P)).run O)).map (·.1)) =
        (Ωl.zip vals).map Prod.fst := by
      rw [List.map_map]; rfl
    rw [hmap] at hsub1
    exact hnd.sublist (hsub1.trans (hsub_zip Ωl vals))
  intro B hB
  simp only [tupleOrbBoundedP, tupleOrbFastP, Prog.run_bind] at hB
  cases hf : (firstSomeM (fun c => do
      let mv ← injCheckFastP f a t c
      pure (mv.map fun cv => (c, cv.1, cv.2)))
      ((List.range (t * (tupleList t f.natDegree).length ^ 2 + 1)).map (· + 1))).run O with
  | none => rw [hf] at hB; simp at hB
  | some val =>
    rcases val with ⟨c, cApprox, vals⟩
    rw [hf] at hB
    set N' := Fintype.card (Fin t ↪ Fin f.natDegree)
    set K := tKFast f t N' c
    set P := tPFast f t N' c
    set Psym := tSymPrec f t N' c
    set E := (tupleList t f.natDegree).map (tupleSLP c)
    set cSym := (if Psym ≤ P then pure cApprox else labApproxP f a Psym).run O
    set R := (symPolySLPFastOfApproxP cSym Psym E).run O
    set F := ansFactorQ O R
    set blk : ℤ[X] → List (Fin t ↪ Fin f.natDegree) :=
      fun h => (blockFastP K (K + 2) (tupleList t f.natDegree) vals h).run O
    have hrun : (orbitsWithValsFastP f a t c cApprox vals).run O = F.map blk := by
      unfold orbitsWithValsFastP; dsimp only; rw [length_tupleList]
      by_cases hle : Psym ≤ P
      · have hc : cSym = cApprox := by simp only [cSym, hle, ↓reduceIte, Prog.run_pure']
        rw [ite_eq_left hle]; simp only [Prog.run_bind, Prog.run_pure', run_factorQP, Prog.run_mapM]
        rw [← hc]
      · have hc : cSym = (labApproxP f a Psym).run O := by simp only [cSym, hle, ↓reduceIte]
        rw [ite_eq_right hle]; simp only [Prog.run_bind, run_factorQP, Prog.run_mapM]
        rw [← hc]
    rw [hrun] at hB
    rcases List.mem_map.1 hB with ⟨h, _, rfl⟩
    exact hblock_nd K (K + 2) (tupleList t f.natDegree) vals h (nodup_tupleList t f.natDegree)

/-- Every orbit block `B ∈ (tupleOrbBoundedP f a t ht).run O` is closed under the `GalLab f ℓ`-action. -/
lemma c2_tupleOrbBoundedP_closed {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (t : ℕ) (ht : t ≤ 6) :
    ∀ B ∈ (tupleOrbBoundedP f a t ht).run O,
      ∀ x ∈ B, ∀ π ∈ GalLab f ℓ, x.trans π.toEmbedding ∈ B := by
  have ⟨hm, _, _, _⟩ := hg
  set Ωl := tupleList t f.natDegree
  set N := Ωl.length
  set cands := (List.range (t * N ^ 2 + 1)).map (· + 1)
  let body : ℕ → GProg (Option (ℕ × List (ℚ × ℚ) × List (ℚ × ℚ))) := fun c => do
    let mv ← injCheckFastP f a t c
    pure (mv.map fun cv => (c, cv.1, cv.2))
  obtain ⟨c₀, hc₀1, hc₀2, hc₀⟩ := exists_tuple_injective ℓ t
  have hmem_c0 : c₀ ∈ cands := by
    simp only [cands, List.mem_map, List.mem_range, N, Ωl, length_tupleList]
    exact ⟨c₀ - 1, by omega, by omega⟩
  have hsome_c0 : (body c₀).run O ≠ none := by
    simp only [body, Prog.run_bind, Prog.run_pure']
    have h1 := (injCheckFastP_spec hO hg t c₀ hc₀1).2 hc₀
    cases h : (injCheckFastP f a t c₀).run O <;> simp_all
  cases hnone : (body c₀).run O with
  | none => exact absurd hnone hsome_c0
  | some out₀ =>
    obtain ⟨out, hout⟩ := firstSomeM_isSome (g := body) hmem_c0 hnone
    obtain ⟨c, hc_mem, hc_run⟩ := firstSomeM_eq_some hout
    have hc1 : 1 ≤ c := by
      simp only [cands, List.mem_map, List.mem_range] at hc_mem
      obtain ⟨k, _, rfl⟩ := hc_mem; omega
    simp only [body, Prog.run_bind, Prog.run_pure'] at hc_run
    rcases Option.map_eq_some_iff.1 hc_run with ⟨cv, hcv, rfl⟩
    have hinj := (injCheckFastP_spec hO hg t c hc1).1 (by simp [hcv])
    set N' := Fintype.card (Fin t ↪ Fin f.natDegree)
    set K := tKFast f t N' c
    set P := tPFast f t N' c
    set Psym := tSymPrec f t N' c
    have hcApprox_eq : cv.1 = (labApproxP f a P).run O := by
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv
      split_ifs at hcv; obtain ⟨rfl⟩ := Option.some.inj hcv; rfl
    have hvals_eq : cv.2 = Ωl.map fun x => (tupleSLP c x).evalApprox P
        fun i => ((labApproxP f a P).run O).getD i (0, 0) := by
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv
      split_ifs at hcv; obtain ⟨rfl⟩ := Option.some.inj hcv; simp [Ωl, P, N']
    have hrun_top : (tupleOrbBoundedP f a t ht).run O =
        (orbitsWithValsFastP f a t c cv.1 cv.2).run O := by
      simp only [tupleOrbBoundedP, tupleOrbFastP, Prog.run_bind]
      change (match (firstSomeM body cands).run O with
        | none => pure []
        | some (c, cApprox, vals) => orbitsWithValsFastP f a t c cApprox vals).run O = _
      rw [hout]
    set cApprox := (labApproxP f a P).run O
    set cSym := (if Psym ≤ P then pure cApprox else labApproxP f a Psym).run O
    have hcSym_eq : cSym = (labApproxP f a (max P Psym)).run O := by
      dsimp only [cSym]; split_ifs with hle
      · rw [max_eq_left hle]; rfl
      · rw [max_eq_right (by omega)]
    set E := Ωl.map (tupleSLP c)
    have hElen : E.length = N' := by simp only [E, Ωl, List.length_map, length_tupleList, N']
    have hV : ∀ Q ∈ E, ‖slpVal ℓ Q‖ ≤ 2 ^ tV f t c := fun Q hQ => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ; rw [slpVal_tupleSLP]; exact norm_tupleVal_le hm ℓ c hc1 x
    have herr : ∀ Q ∈ E, ‖toC (Q.evalApprox Psym fun i => cSym.getD i (0, 0)) - slpVal ℓ Q‖ ≤
        ((2 : ℝ) ^ (Nat.size E.length + (tV f t c + 2) * E.length + 2))⁻¹ := fun Q hQ => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ
      rw [hcSym_eq, hElen, slpVal_tupleSLP]
      exact tupleVal_err_fast hO hg c x Psym (max P Psym) (Nat.size N' + (tV f t c + 2) * N' + 2)
        (le_max_right _ _) (by simp only [Psym, tSymPrec]; omega)
    set R := (symPolySLPFastOfApproxP cSym Psym E).run O
    have hR := symPolySLPFastOfApproxP_spec hO hg cSym Psym (tV f t c) E (tuple_stable_slp ℓ t c) hV herr
    rw [prod_tupleList_slp] at hR
    set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
    change R.map (Int.castRingHom ℂ) = ∏ x, (Polynomial.X - Polynomial.C (v x)) at hR
    have hRm : R.Monic := Polynomial.monic_of_injective (Int.castRingHom ℂ).injective_int
      (by rw [hR]; exact Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C _)
    obtain ⟨hF1, hF2⟩ := hO.lll R hRm
    set F := ansFactorQ O R
    set valsSep := Ωl.map fun x => (tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)
    set blk : ℤ[X] → List (Fin t ↪ Fin f.natDegree) := fun h => (blockFastP K (K + 2) Ωl valsSep h).run O
    have hrun : (orbitsWithValsFastP f a t c cApprox valsSep).run O = F.map blk := by
      unfold orbitsWithValsFastP; dsimp only; rw [length_tupleList]
      by_cases hle : Psym ≤ P
      · have hc : cSym = cApprox := by simp only [cSym, hle, ↓reduceIte, Prog.run_pure']
        rw [ite_eq_left hle]; simp only [Prog.run_bind, Prog.run_pure', run_factorQP, Prog.run_mapM]
        rw [← hc]
      · have hc : cSym = (labApproxP f a Psym).run O := by simp only [cSym, hle, ↓reduceIte]
        rw [ite_eq_right hle]; simp only [Prog.run_bind, run_factorQP, Prog.run_mapM]
        rw [← hc]
    have hroots : ∀ h ∈ F, ∀ z : ℂ, Polynomial.aeval z h = 0 → ∃ x, z = v x := fun h hh z hz => by
      obtain ⟨q, hq⟩ : h ∣ R := hF2 ▸ List.dvd_prod hh
      have h0 : Polynomial.aeval z R = 0 := by rw [hq, map_mul, hz, zero_mul]
      have haevalR : Polynomial.aeval z R = ∏ x, (z - v x) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, hR, Polynomial.eval_prod]
        simp
      rw [haevalR] at h0
      obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
      exact ⟨x, sub_eq_zero.1 hx⟩
    have hmemB : ∀ h ∈ F, ∀ y, y ∈ blk h ↔ Polynomial.aeval (v y) h = 0 := fun h hh y => by
      have hmbf := mem_blockFast_iff hO hg hc1 hinj (hF1 h hh).1 (hF1 h hh).2 (hroots h hh) y
      dsimp only at hmbf; simp only [blk, valsSep]; rw [mem_run_blockFastP hO]
      exact ⟨fun ⟨_, hr⟩ => hmbf.1 hr, fun hy => ⟨mem_tupleList y, hmbf.2 hy⟩⟩
    intro B hB x hx π hπ
    rw [hrun_top, hcApprox_eq, hvals_eq, hrun] at hB
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hB
    exact (hmemB h hh _).2 (factor_of_orbit ℓ tupleAct (tupleExpr c) (tupleExpr_equivariant ℓ t c)
      hinj ⟨π, hπ, rfl⟩ ((hmemB h hh x).1 hx))

/-- Exact completeness of `c2SmallOrbitUnion`: for any `v₁ ≠ 0`, `w₁ ≠ 0` (`s1 = src0 + v₁ ⊗ w₁`),
whenever `thresh = Nat.sqrt n0Len` satisfies `2 * Q^(a₀ - 2) ≤ n0Len` and every `u ∉ K_Q • v₁` has
`thresh < |Stab_X(v₁) • u|`, `c2SmallOrbitUnion n orb3 src0 s1 thresh` is a nodup list starting with `s1`
whose elements are precisely `((K_Q • v₁) ⊗_{K_q} B) \ {0}` (written in the standard basis `Pi.single m 1` of `B`). -/
lemma c2SmallOrbitUnion_complete {n p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {O : GOracle} {ℓ : Labelling f}
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (hfn : f.natDegree = n)
    {τ : Fin n ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {src0 : Fin n}
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    (hG_add : letI := alg; ∀ g ∈ GalLab f ℓ, g (Fin.cast hfn.symm src0) = Fin.cast hfn.symm src0 →
      ∀ t₁ t₂, τ (Fin.cast hfn (g (Fin.cast hfn.symm (τ.symm (τ src0 + (t₁ + t₂)))))) - τ src0 =
        (τ (Fin.cast hfn (g (Fin.cast hfn.symm (τ.symm (τ src0 + t₁))))) - τ src0) +
        (τ (Fin.cast hfn (g (Fin.cast hfn.symm (τ.symm (τ src0 + t₂))))) - τ src0))
    (hG_split : letI := alg; ∀ g ∈ GalLab f ℓ, g (Fin.cast hfn.symm src0) = Fin.cast hfn.symm src0 →
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ) (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) = σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, τ (Fin.cast hfn (g (Fin.cast hfn.symm (τ.symm (τ src0 + u ⊗ₜ[GaloisField p f₀] w))))) - τ src0 =
          gA u ⊗ₜ[GaloisField p f₀] gB w)
    (hX_in : letI := alg; ∀ x ∈ X, ∃ g ∈ GalLab f ℓ, g (Fin.cast hfn.symm src0) = Fin.cast hfn.symm src0 ∧
      ∀ u w, τ (Fin.cast hfn (g (Fin.cast hfn.symm (τ.symm (τ src0 + u ⊗ₜ[GaloisField p f₀] w))))) - τ src0 =
        x u ⊗ₜ[GaloisField p f₀] w)
    {n0Len thresh : ℕ} (hn0_lb : 2 * (p ^ dQ) ^ (a₀ - 2) ≤ n0Len) (hthresh : thresh = Nat.sqrt n0Len)
    {v₁ : Fin a₀ → GaloisField p dQ} {w₁ : Fin b → GaloisField p f₀}
    (hv₁ : v₁ ≠ 0) (hw₁ : w₁ ≠ 0)
    (horb_big : ∀ u : Fin a₀ → GaloisField p dQ, (∀ c : GaloisField p dQ, u ≠ c • v₁) →
      thresh < Nat.card (MulAction.orbit (MulAction.stabilizer X v₁) u)) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let orb3 := ((tupleOrbBoundedP f a 3 (by decide)).run O).map (·.map fun t => t.trans (finCongr hfn).toEmbedding)
    let s1 := τ.symm (τ src0 + v₁ ⊗ₜ[K_q] w₁)
    (c2SmallOrbitUnion n orb3 src0 s1 thresh).Nodup ∧
    (c2SmallOrbitUnion n orb3 src0 s1 thresh).head? = some s1 ∧
    ∀ y : Fin n, y ∈ c2SmallOrbitUnion n orb3 src0 s1 thresh ↔
      ∃ c : Fin b → K_Q, c ≠ 0 ∧ τ y - τ src0 = ∑ m : Fin b, (c m • v₁) ⊗ₜ[K_q] Pi.single m (1 : K_q) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  let orb3_raw := (tupleOrbBoundedP f a 3 (by decide)).run O
  let orb3 := orb3_raw.map (·.map fun t => t.trans (finCongr hfn).toEmbedding)
  let s1 := τ.symm (τ src0 + v₁ ⊗ₜ[K_q] w₁)
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hQcard : Fintype.card K_Q = p ^ dQ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have horb3_spec := tupleOrbBoundedP_spec hO hg 3 (by decide)
  have hs1_ne : s1 ≠ src0 := fun h => c2_tmul_ne_zero hv₁ hw₁ (by
    have := congrArg (fun q => τ q - τ src0) h; simpa [s1] using this)
  have heB_ind : LinearIndependent K_q (fun m : Fin b => (Pi.single m (1 : K_q) : B)) := by
    have h := (Pi.basisFun K_q (Fin b)).linearIndependent
    convert h using 1
    funext m
    exact (Pi.basisFun_apply (R := K_q) (η := Fin b) m).symm
  -- Helper: standard basis expansion of any tensor `z : TensorProduct K_q A B`
  have hten_exp : ∀ z : TensorProduct K_q A B,
      z = ∑ m : Fin b, (c2TensorProj (A := A) (LinearMap.proj m) z) ⊗ₜ[K_q] Pi.single m (1 : K_q) := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      have hw_eq : w = ∑ m : Fin b, w m • Pi.single m (1 : K_q) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw_eq, TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun m _ => by
        rw [c2TensorProj_tmul, LinearMap.proj_apply, TensorProduct.smul_tmul]
    | add z1 z2 ih1 ih2 =>
      conv_lhs => rw [ih1, ih2]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [map_add, TensorProduct.add_tmul]
  -- Helper: `g ∈ GalLab f ℓ` fixing `src0` commutes with finite sums of shifts
  have hact_sum : ∀ g ∈ GalLab f ℓ, g (Fin.cast hfn.symm src0) = Fin.cast hfn.symm src0 →
      ∀ (S : Finset (Fin b)) (F : Fin b → TensorProduct K_q A B),
        τ (Fin.cast hfn (g (Fin.cast hfn.symm (τ.symm (τ src0 + ∑ k ∈ S, F k))))) - τ src0 =
          ∑ k ∈ S, (τ (Fin.cast hfn (g (Fin.cast hfn.symm (τ.symm (τ src0 + F k))))) - τ src0) := fun g hg_mem hg0 S F => by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, add_zero, Equiv.symm_apply_apply]
      have h0 : Fin.cast hfn (g (Fin.cast hfn.symm src0)) = src0 := by
        apply Fin.ext
        have := congrArg Fin.val hg0
        simpa using this
      rw [h0, sub_self]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hG_add g hg_mem hg0, ih]
  -- Helper: any `g ∈ GalLab f ℓ` fixing `src0` and `s1` preserves `L_all := (K_Q • v₁) ⊗ B`!
  have hstab_pres_Lall : ∀ g ∈ GalLab f ℓ,
      g (Fin.cast hfn.symm src0) = Fin.cast hfn.symm src0 →
      g (Fin.cast hfn.symm s1) = Fin.cast hfn.symm s1 →
      ∀ (c : Fin b → K_Q), ∃ c' : Fin b → K_Q,
        τ (Fin.cast hfn (g (Fin.cast hfn.symm (τ.symm (τ src0 + ∑ m : Fin b, (c m • v₁) ⊗ₜ[K_q] Pi.single m (1 : K_q)))))) - τ src0 =
          ∑ j : Fin b, (c' j • v₁) ⊗ₜ[K_q] Pi.single j (1 : K_q) := by
    intro g hg_mem hg0 hgs1 c
    obtain ⟨σ, σB, gA, gB, _, _, hgA_smul, _, _, hact⟩ := hG_split g hg_mem hg0
    have h1 := hact v₁ w₁
    have hs1_eq : Fin.cast hfn (g (Fin.cast hfn.symm s1)) = s1 := by
      apply Fin.ext
      have := congrArg Fin.val hgs1
      simpa using this
    change τ (Fin.cast hfn (g (Fin.cast hfn.symm s1))) - τ src0 = gA v₁ ⊗ₜ[K_q] gB w₁ at h1
    rw [hs1_eq] at h1; simp only [s1, Equiv.apply_symm_apply, add_sub_cancel_left] at h1
    obtain ⟨lam0, _, hv1_eq, _⟩ := (c2_tmul_eq_tmul_iff hv₁ hw₁).1 h1
    refine ⟨fun j => ∑ m : Fin b, algebraMap K_q K_Q (gB (Pi.single m 1) j) * (σ (c m) * algebraMap K_q K_Q lam0), ?_⟩
    rw [hact_sum g hg_mem hg0]
    have hterm : ∀ m : Fin b,
        τ (Fin.cast hfn (g (Fin.cast hfn.symm (τ.symm (τ src0 + (c m • v₁) ⊗ₜ[K_q] Pi.single m (1 : K_q)))))) - τ src0 =
          ∑ j : Fin b, ((algebraMap K_q K_Q (gB (Pi.single m 1) j) * (σ (c m) * algebraMap K_q K_Q lam0)) • v₁) ⊗ₜ[K_q]
            Pi.single j (1 : K_q) := fun m => by
      rw [hact, hgA_smul, hv1_eq]
      simp only [← Algebra.smul_def, smul_smul]
      have hgw : gB (Pi.single m 1) = ∑ j : Fin b, gB (Pi.single m 1) j • Pi.single j (1 : K_q) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hgw, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← TensorProduct.smul_tmul,
        ← IsScalarTower.algebraMap_smul (R := K_q) (A := K_Q) (M := A), smul_smul,
        ← IsScalarTower.algebraMap_smul (R := K_q) (A := K_Q) (M := A), smul_smul, mul_assoc,
        ← IsScalarTower.algebraMap_smul (R := K_q) (A := K_Q) (M := K_Q), smul_eq_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_smul, TensorProduct.sum_tmul]
  -- Helper: characterize `hits` for any `B ∈ orb3`
  have hhits_eq : ∀ (B : List (Fin 3 ↪ Fin n)), B ∈ orb3 →
      let hits := B.filter fun t => t 0 == src0 && t 1 == s1
      (∀ y : Fin n, y ∈ hits.map (· 2) ↔ ∃ t ∈ B, t 0 = src0 ∧ t 1 = s1 ∧ t 2 = y) ∧
      (∀ t0 ∈ hits, ∀ y ∈ hits.map (· 2),
        ∃ g ∈ GalLab f ℓ, g (Fin.cast hfn.symm src0) = Fin.cast hfn.symm src0 ∧
          g (Fin.cast hfn.symm s1) = Fin.cast hfn.symm s1 ∧
          Fin.cast hfn (g (Fin.cast hfn.symm (t0 2))) = y) := by
    intro B hB
    rcases List.mem_map.1 hB with ⟨B0, hB0, rfl⟩
    refine ⟨fun y => by
        simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
        exact ⟨fun ⟨t, ⟨htB, h0, h1⟩, h2⟩ => ⟨t, htB, h0, h1, h2⟩, fun ⟨t, htB, h0, h1, h2⟩ => ⟨t, ⟨htB, h0, h1⟩, h2⟩⟩,
      fun t0 ht0 y hy => by
        rcases List.mem_filter.1 ht0 with ⟨ht0B, h01⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at h01
        obtain ⟨u0, hu0B0, rfl⟩ := List.mem_map.1 ht0B
        simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hy
        rcases hy with ⟨_, ⟨⟨u, huB0, rfl⟩, hu0', hu1'⟩, rfl⟩
        obtain ⟨g, hg_mem, hgu⟩ := (horb3_spec.2 u0 u).1 ⟨B0, hB0, hu0B0, huB0⟩
        have hgi : ∀ i : Fin 3, g (u0 i) = u i := fun i => by
          have := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e i) hgu; simpa using this
        refine ⟨g, hg_mem, ?_, ?_, ?_⟩
        · have e1 : Fin.cast hfn.symm src0 = u0 0 := Fin.ext (by
            have := congrArg Fin.val h01.1
            simpa using this.symm)
          have e2 : u 0 = Fin.cast hfn.symm src0 := Fin.ext (by
            have := congrArg Fin.val hu0'
            simpa using this)
          calc g (Fin.cast hfn.symm src0) = g (u0 0) := by rw [e1]
            _ = u 0 := hgi 0
            _ = Fin.cast hfn.symm src0 := e2
        · have e1 : Fin.cast hfn.symm s1 = u0 1 := Fin.ext (by
            have := congrArg Fin.val h01.2
            simpa using this.symm)
          have e2 : u 1 = Fin.cast hfn.symm s1 := Fin.ext (by
            have := congrArg Fin.val hu1'
            simpa using this)
          calc g (Fin.cast hfn.symm s1) = g (u0 1) := by rw [e1]
            _ = u 1 := hgi 1
            _ = Fin.cast hfn.symm s1 := e2
        · simp only [Function.Embedding.trans_apply, finCongr_apply]
          exact congrArg (Fin.cast hfn) (hgi 2)⟩
  -- Helper: `(hits.map (· 2)).Nodup` and `(hits.map (· 2)).length = hits.length` (using `c2_tupleOrbBoundedP_nodup`)
  have hhits_card : ∀ (B : List (Fin 3 ↪ Fin n)), B ∈ orb3 →
      let hits := B.filter fun t => t 0 == src0 && t 1 == s1
      (hits.map (· 2)).Nodup ∧ (hits.map (· 2)).length = hits.length := fun B hB => by
    rcases List.mem_map.1 hB with ⟨B0, hB0, rfl⟩
    have hB0_nd : B0.Nodup := c2_tupleOrbBoundedP_nodup 3 (by decide) B0 hB0
    have hB_nd : (B0.map fun t => t.trans (finCongr hfn).toEmbedding).Nodup :=
      hB0_nd.map fun t1 t2 h => by
        ext i; have := congrArg (fun e : Fin 3 ↪ Fin n => e i) h
        simpa [Function.Embedding.trans_apply] using congrArg Fin.val this
    have hfl_nd := hB_nd.filter (fun t : Fin 3 ↪ Fin n => t 0 == src0 && t 1 == s1)
    refine ⟨hfl_nd.map_on fun t1 h1 t2 h2 heq => ?_, List.length_map _⟩
    have ht1 := (List.mem_filter.1 h1).2; have ht2 := (List.mem_filter.1 h2).2
    simp only [Bool.and_eq_true, beq_iff_eq] at ht1 ht2
    ext i; fin_cases i
    · exact congrArg Fin.val (ht1.1.trans ht2.1.symm)
    · exact congrArg Fin.val (ht1.2.trans ht2.2.symm)
    · exact congrArg Fin.val heq
  -- Cardinality bound: `(p ^ dQ) ^ b ≤ thresh` (since `((p^dQ)^b)^2 = (p^dQ)^(2*b) ≤ (p^dQ)^(a₀ - 2) ≤ n0Len`)!
  have hQb_le_thresh : (p ^ dQ) ^ b ≤ thresh := by
    rw [hthresh, Nat.le_sqrt]
    calc (p ^ dQ) ^ b * (p ^ dQ) ^ b = (p ^ dQ) ^ (b + b) := (pow_add _ _ _).symm
      _ ≤ (p ^ dQ) ^ (a₀ - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ n0Len := by omega
  have hnd_ed : ∀ l : List (Fin n), l.eraseDups.Nodup := fun l => by
    induction hl : l.length using Nat.strong_induction_on generalizing l with
    | ind k ih =>
      cases l with
      | nil => simp
      | cons a as =>
        rw [List.eraseDups_cons, List.nodup_cons]
        refine ⟨fun hm => by
          have := (List.mem_eraseDups.1 hm); have := (List.mem_filter.1 this).2
          simp at this,
          ih (as.filter fun b => !b == a).length
            (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by simp [← hl])) _ rfl⟩
  refine ⟨hnd_ed _, ?_, fun y => ?_⟩
  · unfold c2SmallOrbitUnion; dsimp only; rw [List.eraseDups_cons]; rfl
  · unfold c2SmallOrbitUnion
    rw [List.mem_eraseDups, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨B, hB, hyB⟩)
      · refine ⟨fun m => algebraMap K_q K_Q (w₁ m), fun h0 => hw₁ (funext fun m =>
          (algebraMap K_q K_Q).injective (by simpa using congrFun h0 m)), ?_⟩
        simp only [s1, Equiv.apply_symm_apply, add_sub_cancel_left]
        have hw1_eq : w₁ = ∑ m : Fin b, w₁ m • Pi.single m (1 : K_q) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw1_eq, TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun m _ => by
          rw [← TensorProduct.smul_tmul, ← IsScalarTower.algebraMap_smul (A := K_Q) (M := A)]
      · change y ∈ (if (!((B.filter fun t => t 0 == src0 && t 1 == s1)).isEmpty &&
          decide ((B.filter fun t => t 0 == src0 && t 1 == s1).length ≤ thresh)) = true
          then List.map (fun t => t 2) (B.filter fun t => t 0 == src0 && t 1 == s1) else []) at hyB
        split_ifs at hyB with hcond
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          have hne_hits : (B.filter fun t => t 0 == src0 && t 1 == s1).length ≤ thresh := hcond.2
          obtain ⟨t0, ht0_mem, ht0_0, ht0_1, ht0_2⟩ := (hhits_eq B hB).1 y |>.1 hyB
          have hy_ne_src0 : y ≠ src0 := fun h => by
            have := t0.injective (ht0_2.trans (h.trans ht0_0.symm)); exact absurd this (by decide)
          -- If some coordinate `m` has `u_m ∉ K_Q • v₁`, then `|Stab_X(v₁) • u_m| > thresh`, contradiction!
          have hall_col : ∀ m : Fin b, ∃ c : K_Q, c2TensorProj (A := A) (LinearMap.proj m) (τ y - τ src0) = c • v₁ := fun m => by
            by_contra hnot; push Not at hnot
            set um := c2TensorProj (A := A) (LinearMap.proj m) (τ y - τ src0)
            have hbig := horb_big um hnot
            rcases List.mem_map.1 hB with ⟨B0, hB0, rfl⟩
            obtain ⟨u0, hu0B0, hu0_eq⟩ := List.mem_map.1 ht0_mem
            have himg : ∀ z : MulAction.orbit (MulAction.stabilizer X v₁) um,
                ∃ y' ∈ ((B0.map fun t => t.trans (finCongr hfn).toEmbedding).filter fun t => t 0 == src0 && t 1 == s1).map (· 2),
                  c2TensorProj (A := A) (LinearMap.proj m) (τ y' - τ src0) = z.1 := fun z => by
              obtain ⟨⟨⟨x, hxX⟩, hxv1⟩, hzx⟩ := z.2
              obtain ⟨g, hg_mem, hg0, hgact⟩ := hX_in x hxX
              have hgs1 : g (Fin.cast hfn.symm s1) = Fin.cast hfn.symm s1 := by
                have h1 := hgact v₁ w₁
                rw [show x v₁ = v₁ from hxv1] at h1
                have h2 : τ (Fin.cast hfn (g (Fin.cast hfn.symm s1))) = τ s1 := by
                  change τ (Fin.cast hfn (g (Fin.cast hfn.symm s1))) - τ src0 = v₁ ⊗ₜ[K_q] w₁ at h1
                  simpa [s1] using eq_add_of_sub_eq' h1
                exact Fin.ext (by
                  have hh := congrArg Fin.val (τ.injective h2)
                  simpa using hh)
              let y' := Fin.cast hfn (g (Fin.cast hfn.symm y))
              -- Show `y'` is in `(B.filter ...).map (· 2)` via `horb3_spec`!
              let u' : Fin 3 ↪ Fin f.natDegree := u0.trans g.toEmbedding
              have hu'_in_B0 : u' ∈ B0 :=
                c2_tupleOrbBoundedP_closed hO hg 3 (by decide) B0 hB0 u0 hu0B0 g hg_mem
              refine ⟨y', ?_, ?_⟩
              · rw [List.mem_map]
                refine ⟨u'.trans (finCongr hfn).toEmbedding, List.mem_filter.2 ⟨List.mem_map.2 ⟨u', hu'_in_B0, rfl⟩, ?_⟩, ?_⟩
                · simp only [Bool.and_eq_true, beq_iff_eq, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
                    finCongr_apply, u']
                  have h0 : u0 0 = Fin.cast hfn.symm src0 := Fin.ext (by
                    have := congrArg (fun e : Fin 3 ↪ Fin n => (e 0).1) hu0_eq; simpa [ht0_0] using this)
                  have h1 : u0 1 = Fin.cast hfn.symm s1 := Fin.ext (by
                    have := congrArg (fun e : Fin 3 ↪ Fin n => (e 1).1) hu0_eq; simpa [ht0_1] using this)
                  exact ⟨by rw [h0, hg0]; exact Fin.ext rfl, by rw [h1, hgs1]; exact Fin.ext rfl⟩
                · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, finCongr_apply, u', y']
                  have h2 : u0 2 = Fin.cast hfn.symm y := Fin.ext (by
                    have := congrArg (fun e : Fin 3 ↪ Fin n => (e 2).1) hu0_eq; simpa [ht0_2] using this)
                  rw [h2]
              · have hy_r : y = τ.symm (τ src0 + ∑ k : Fin b, (c2TensorProj (A := A) (LinearMap.proj k) (τ y - τ src0)) ⊗ₜ[K_q] Pi.single k (1 : K_q)) :=
                  τ.injective (by rw [Equiv.apply_symm_apply, ← hten_exp (τ y - τ src0), add_sub_cancel])
                have hy'_exp : τ y' - τ src0 =
                    ∑ k : Fin b, (x (c2TensorProj (A := A) (LinearMap.proj k) (τ y - τ src0))) ⊗ₜ[K_q] Pi.single k (1 : K_q) := by
                  conv_lhs => rw [show y' = Fin.cast hfn (g (Fin.cast hfn.symm y)) from rfl, hy_r]
                  rw [hact_sum g hg_mem hg0]
                  exact Finset.sum_congr rfl fun k _ => hgact _ _
                rw [hy'_exp, map_sum, Finset.sum_eq_single m (fun k _ hk => by
                  rw [c2TensorProj_tmul, LinearMap.proj_apply, Pi.single_eq_of_ne (Ne.symm hk), zero_smul])
                  (fun h => absurd (Finset.mem_univ m) h),
                  c2TensorProj_tmul, LinearMap.proj_apply, Pi.single_eq_same, one_smul]
                exact hzx
            let emb : MulAction.orbit (MulAction.stabilizer X v₁) um →
                {y' // y' ∈ ((B0.map fun t => t.trans (finCongr hfn).toEmbedding).filter fun t => t 0 == src0 && t 1 == s1).map (· 2)} :=
              fun z => ⟨Classical.choose (himg z), (Classical.choose_spec (himg z)).1⟩
            have hemb_inj : Function.Injective emb := fun z1 z2 h => Subtype.ext (by
              have h1 := (Classical.choose_spec (himg z1)).2
              have h2 := (Classical.choose_spec (himg z2)).2
              have hv : Classical.choose (himg z1) = Classical.choose (himg z2) := congrArg Subtype.val h
              calc z1.1 = c2TensorProj (A := A) (LinearMap.proj m) (τ (Classical.choose (himg z1)) - τ src0) := h1.symm
                _ = c2TensorProj (A := A) (LinearMap.proj m) (τ (Classical.choose (himg z2)) - τ src0) := by rw [hv]
                _ = z2.1 := h2)
            have hle := Nat.card_le_card_of_injective emb hemb_inj
            have hcard_rhs : Nat.card {y' // y' ∈ ((B0.map fun t => t.trans (finCongr hfn).toEmbedding).filter
                fun t => t 0 == src0 && t 1 == s1).map (· 2)} =
                ((B0.map fun t => t.trans (finCongr hfn).toEmbedding).filter fun t => t 0 == src0 && t 1 == s1).length := by
              have hnd := (hhits_card _ hB).1; have hlen := (hhits_card _ hB).2
              rw [Nat.card_eq_fintype_card]
              have h1 : Fintype.card {y' // y' ∈ ((B0.map fun t => t.trans (finCongr hfn).toEmbedding).filter
                  fun t => t 0 == src0 && t 1 == s1).map (· 2)} =
                  Fintype.card ↥(((B0.map fun t => t.trans (finCongr hfn).toEmbedding).filter
                    fun t => t 0 == src0 && t 1 == s1).map (· 2)).toFinset :=
                Fintype.card_congr (Equiv.subtypeEquivRight (fun z =>
                  (List.mem_toFinset (l := ((B0.map fun t => t.trans (finCongr hfn).toEmbedding).filter
                    fun t => t 0 == src0 && t 1 == s1).map (· 2))).symm))
              rw [h1, Fintype.card_coe, List.toFinset_card_of_nodup hnd, hlen]
            rw [hcard_rhs] at hle; omega
          refine ⟨fun m => (hall_col m).choose, ?_, ?_⟩
          · intro h0
            have hsub0 : τ y - τ src0 = 0 := by
              rw [hten_exp (τ y - τ src0)]
              exact Finset.sum_eq_zero fun m _ => by
                rw [(hall_col m).choose_spec, congrFun h0 m, Pi.zero_apply, zero_smul,
                  TensorProduct.zero_tmul]
            exact hy_ne_src0 (τ.injective (sub_eq_zero.1 hsub0))
          · conv_lhs => rw [hten_exp (τ y - τ src0)]
            exact Finset.sum_congr rfl fun m _ => by rw [(hall_col m).choose_spec]
        · cases hyB
    · rintro ⟨c, hc_nz, hy_eq⟩
      by_cases hys : y = s1
      · exact Or.inl hys
      · right
        have hy_ne_src0 : y ≠ src0 := fun h0 => hc_nz (funext fun m => by
          rw [h0, sub_self] at hy_eq
          have hsum0 : ∑ k : Fin b, (c k • v₁) ⊗ₜ[K_q] Pi.single k (1 : K_q) =
              ∑ k : Fin b, (0 : A) ⊗ₜ[K_q] Pi.single k (1 : K_q) := by
            simpa using hy_eq.symm
          have hcm := congrFun (c2_tensor_sum_unique heB_ind hsum0) m
          exact (smul_eq_zero.1 hcm).resolve_right hv₁)
        let ty : Fin 3 ↪ Fin f.natDegree :=
          ⟨![Fin.cast hfn.symm src0, Fin.cast hfn.symm s1, Fin.cast hfn.symm y], by
            intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hij; first | exact hs1_ne (Fin.cast_injective hfn.symm hij) | exact hs1_ne (Fin.cast_injective hfn.symm hij).symm | exact hy_ne_src0 (Fin.cast_injective hfn.symm hij) | exact hy_ne_src0 (Fin.cast_injective hfn.symm hij).symm | exact hys (Fin.cast_injective hfn.symm hij) | exact hys (Fin.cast_injective hfn.symm hij).symm)⟩
        obtain ⟨B0, hB0, hty_B0⟩ := horb3_spec.1 ty
        let B := B0.map fun t => t.trans (finCongr hfn).toEmbedding
        have hB_mem : B ∈ orb3 := List.mem_map.2 ⟨B0, hB0, rfl⟩
        let t0 := ty.trans (finCongr hfn).toEmbedding
        have ht0_in : t0 ∈ B.filter fun t => t 0 == src0 && t 1 == s1 := by
          refine List.mem_filter.2 ⟨List.mem_map.2 ⟨ty, hty_B0, rfl⟩, ?_⟩
          show (Fin.cast hfn (Fin.cast hfn.symm src0) == src0 &&
            Fin.cast hfn (Fin.cast hfn.symm s1) == s1) = true
          simp
        have hhits_ne : (B.filter fun t => t 0 == src0 && t 1 == s1).isEmpty = false := by
          cases h : B.filter fun t => t 0 == src0 && t 1 == s1 with
          | nil => exact absurd ht0_in (by simp [h])
          | cons x xs => simp [h]
        have hy_in_hits : y ∈ (B.filter fun t => t 0 == src0 && t 1 == s1).map (· 2) :=
          List.mem_map.2 ⟨t0, ht0_in, by
            show Fin.cast hfn (Fin.cast hfn.symm y) = y
            rfl⟩
        -- Bound `hits.length ≤ (p ^ dQ) ^ b ≤ thresh` via `hstab_pres_Lall`!
        have hhits_le : (B.filter fun t => t 0 == src0 && t 1 == s1).length ≤ thresh := by
          have hsub : ∀ z ∈ (B.filter fun t => t 0 == src0 && t 1 == s1).map (· 2),
              ∃ c' : Fin b → K_Q, τ z - τ src0 = ∑ m : Fin b, (c' m • v₁) ⊗ₜ[K_q] Pi.single m (1 : K_q) := fun z hz => by
            obtain ⟨g, hg_mem, hg0, hgs1, hgz⟩ := (hhits_eq B hB_mem).2 t0 ht0_in z hz
            have ht02 : t0 2 = y := by
              show Fin.cast hfn (Fin.cast hfn.symm y) = y
              rfl
            rw [ht02] at hgz
            have hy_r : y = τ.symm (τ src0 + ∑ m : Fin b, (c m • v₁) ⊗ₜ[K_q] Pi.single m (1 : K_q)) :=
              τ.injective (by rw [Equiv.apply_symm_apply, ← hy_eq, add_sub_cancel])
            obtain ⟨c', hc'⟩ := hstab_pres_Lall g hg_mem hg0 hgs1 c
            exact ⟨c', by rw [← hgz, hy_r]; exact hc'⟩
          let emb : {z // z ∈ (B.filter fun t => t 0 == src0 && t 1 == s1).map (· 2)} → (Fin b → K_Q) :=
            fun z => (hsub z.1 z.2).choose
          have hemb_inj : Function.Injective emb := fun z1 z2 h => Subtype.ext (τ.injective (sub_left_inj.1 (by
            have h1 := (hsub z1.1 z1.2).choose_spec
            have h2 := (hsub z2.1 z2.2).choose_spec
            change (hsub z1.1 z1.2).choose = (hsub z2.1 z2.2).choose at h
            rw [h1, h2, h])))
          have hcard_le := Fintype.card_le_of_injective emb hemb_inj
          have hnd := (hhits_card B hB_mem).1; have hlen := (hhits_card B hB_mem).2
          have hcard_eq : Fintype.card {z // z ∈ (B.filter fun t => t 0 == src0 && t 1 == s1).map (· 2)}
              = ((B.filter fun t => t 0 == src0 && t 1 == s1).map (· 2)).length := by
            have h1 : Fintype.card {z // z ∈ (B.filter fun t => t 0 == src0 && t 1 == s1).map (· 2)}
                = Fintype.card ↥((B.filter fun t => t 0 == src0 && t 1 == s1).map (· 2)).toFinset :=
              Fintype.card_congr (Equiv.subtypeEquivRight
                (fun z => (List.mem_toFinset (l := (B.filter fun t => t 0 == src0 && t 1 == s1).map (· 2))).symm))
            rw [h1, Fintype.card_coe, List.toFinset_card_of_nodup hnd]
          rw [hcard_eq, hlen, Fintype.card_fun, hQcard, Fintype.card_fin] at hcard_le
          exact hcard_le.trans hQb_le_thresh
        refine ⟨B, hB_mem, ?_⟩
        rw [if_pos]
        · exact hy_in_hits
        · show (!((B.filter fun t => t 0 == src0 && t 1 == s1).isEmpty) &&
            decide ((B.filter fun t => t 0 == src0 && t 1 == s1).length ≤ thresh)) = true
          rw [hhits_ne, Bool.not_false, decide_eq_true_iff.mpr hhits_le]
          rfl

/-- Intersecting `c2SmallOrbitUnion n orb3 src0 s1 thresh` with any slice `a_m = src0 + A ⊗ w_m`
(`w_m ≠ 0`) plus `src0` yields the exact `K_Q`-line `src0 + (K_Q • v₁) ⊗ w_m` of length `p ^ dQ`! -/
lemma c2SmallLine_complete {n p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hdQ : 1 ≤ dQ) (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {τ : Fin n ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {src0 : Fin n} {v₁ : Fin a₀ → GaloisField p dQ} {w_m : Fin b → GaloisField p f₀}
    (hv₁ : v₁ ≠ 0) (hw_m : w_m ≠ 0)
    {smallU a_m : List (Fin n)}
    (hU : letI := alg; ∀ y : Fin n, y ∈ smallU ↔
      ∃ c : Fin b → GaloisField p dQ, c ≠ 0 ∧
        τ y - τ src0 = ∑ k : Fin b, (c k • v₁) ⊗ₜ[GaloisField p f₀] Pi.single k (1 : GaloisField p f₀))
    (ha_m : letI := alg; ∀ y : Fin n, y ∈ a_m ↔
      ∃ u : Fin a₀ → GaloisField p dQ, τ y - τ src0 = u ⊗ₜ[GaloisField p f₀] w_m) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let line := (src0 :: smallU.filter fun u => a_m.any (· == u)).eraseDups
    line.Nodup ∧ line.length = p ^ dQ ∧
    ∀ y : Fin n, y ∈ line ↔ ∃ c : K_Q, τ y - τ src0 = (c • v₁) ⊗ₜ[K_q] w_m := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have heB_ind : LinearIndependent K_q (fun k : Fin b => (Pi.single k (1 : K_q) : B)) := by
    have h := (Pi.basisFun K_q (Fin b)).linearIndependent
    convert h using 1
    funext k
    exact (Pi.basisFun_apply (R := K_q) (η := Fin b) k).symm
  obtain ⟨k0, hk0⟩ : ∃ k0 : Fin b, w_m k0 ≠ 0 := by by_contra h; push Not at h; exact hw_m (funext h)
  have hmem : ∀ y : Fin n, y ∈ (src0 :: smallU.filter fun u => a_m.any (· == u)).eraseDups ↔
      ∃ c : K_Q, τ y - τ src0 = (c • v₁) ⊗ₜ[K_q] w_m := fun y => by
    rw [List.mem_eraseDups, List.mem_cons, List.mem_filter, List.any_eq_true]
    constructor
    · rintro (rfl | ⟨hyU, ⟨z, hz_am, hzeq⟩⟩)
      · exact ⟨0, by simp⟩
      · rw [beq_iff_eq.1 hzeq] at hz_am
        obtain ⟨c, _, hyc⟩ := (hU y).1 hyU
        obtain ⟨u, hyu⟩ := (ha_m y).1 hz_am
        have hw_exp : w_m = ∑ k : Fin b, w_m k • Pi.single k (1 : K_q) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hsum_eq : ∑ k : Fin b, (c k • v₁) ⊗ₜ[K_q] Pi.single k (1 : K_q) =
            ∑ k : Fin b, (algebraMap K_q K_Q (w_m k) • u) ⊗ₜ[K_q] Pi.single k (1 : K_q) := by
          rw [← hyc, hyu]
          conv_lhs => rw [hw_exp, TensorProduct.tmul_sum]
          exact Finset.sum_congr rfl fun k _ => by
            rw [← TensorProduct.smul_tmul, ← IsScalarTower.algebraMap_smul (A := K_Q) (M := A)]
        have hcoord := congrFun (c2_tensor_sum_unique heB_ind hsum_eq) k0
        have hu_eq : u = ((algebraMap K_q K_Q (w_m k0))⁻¹ * c k0) • v₁ := by
          have h1 := congrArg ((algebraMap K_q K_Q (w_m k0))⁻¹ • ·) hcoord.symm
          rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero _).2 hk0), one_smul, smul_smul] at h1
          exact h1
        exact ⟨(algebraMap K_q K_Q (w_m k0))⁻¹ * c k0, hu_eq ▸ hyu⟩
    · rintro ⟨c, hyc⟩
      by_cases hc0 : c = 0
      · left; rw [hc0, zero_smul, TensorProduct.zero_tmul] at hyc
        exact τ.injective (sub_eq_zero.1 hyc)
      · right
        refine ⟨(hU y).2 ⟨fun k => algebraMap K_q K_Q (w_m k) * c, fun h0 =>
          mul_ne_zero ((map_ne_zero _).2 hk0) hc0 (congrFun h0 k0), ?_⟩,
          ⟨y, (ha_m y).2 ⟨c • v₁, hyc⟩, beq_self_eq_true y⟩⟩
        rw [hyc]
        have hw_exp : w_m = ∑ k : Fin b, w_m k • Pi.single k (1 : K_q) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw_exp, TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          rw [← TensorProduct.smul_tmul, ← IsScalarTower.algebraMap_smul (A := K_Q) (M := A)]
          rw [smul_smul]
  have hnd_ed : ∀ l : List (Fin n), l.eraseDups.Nodup := fun l => by
    induction hl : l.length using Nat.strong_induction_on generalizing l with
    | ind k ih =>
      cases l with
      | nil => simp
      | cons a as =>
        rw [List.eraseDups_cons, List.nodup_cons]
        refine ⟨fun hm => by
          have := (List.mem_eraseDups.1 hm); have := (List.mem_filter.1 this).2
          simp at this,
          ih (as.filter fun b => !b == a).length
            (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by simp [← hl])) _ rfl⟩
  refine ⟨hnd_ed _, ?_, hmem⟩
  let line := (src0 :: smallU.filter fun u => a_m.any (· == u)).eraseDups
  let φ : K_Q → {y : Fin n // y ∈ line} := fun c =>
    ⟨τ.symm (τ src0 + (c • v₁) ⊗ₜ[K_q] w_m), (hmem _).2 ⟨c, by simp⟩⟩
  have hbij : Function.Bijective φ :=
    ⟨fun c₁ c₂ h => by
      have h1 := congrArg (fun z : {y : Fin n // y ∈ line} => τ z.1 - τ src0) h
      simp only [φ, Equiv.apply_symm_apply, add_sub_cancel_left] at h1
      have hsub : ((c₁ - c₂) • v₁) ⊗ₜ[K_q] w_m = 0 := by rw [sub_smul, TensorProduct.sub_tmul, h1, sub_self]
      by_contra hne
      exact c2_tmul_ne_zero (smul_ne_zero (sub_ne_zero.2 hne) hv₁) hw_m hsub,
     fun ⟨y, hy⟩ => by
      obtain ⟨c, hc⟩ := (hmem y).1 hy
      exact ⟨c, Subtype.ext (τ.injective (by simp [φ, eq_add_of_sub_eq' hc]))⟩⟩
  have hcard := Fintype.card_of_bijective hbij
  have hcard_eq : Fintype.card {y : Fin n // y ∈ line} = line.length := by
    have h1 : Fintype.card {y : Fin n // y ∈ line} = Fintype.card ↥line.toFinset :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun z => (List.mem_toFinset (l := line)).symm))
    rw [h1, Fintype.card_coe, List.toFinset_card_of_nodup (hnd_ed _)]
  rw [hcard_eq, ← Nat.card_eq_fintype_card, GaloisField.card p dQ (by omega)] at hcard
  exact hcard.symm

end

end GaloisGroups.E2E.Primitive.PhaseC_HA


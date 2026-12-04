import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompNorm
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrder
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetASU

/-!
# Completeness Setup: Orthogonal (`Ω`) Classical Vector Set and `G''`-Irreducibility on `B`

Constructs `c2_goodSetA_orth` for `OmegaV(A, Q)` (`26 ≤ a₀`, every characteristic including `p = 2`)
and proves `c2_G''_irred_on_B` from `IsPreprimitive`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial commutatorElement
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-- Clean hyperbolic-pair extractor for quadratic spaces: given `S : Finset A`, inside
`W := {w | ∀ s ∈ S, B s w = 0}` when `2 * S.card + 3 ≤ a₀`, there exists a hyperbolic pair
`e, f ∈ W` (`Q e = 0, Q f = 0, B e f = 1`). Works in every characteristic (including `p = 2`). -/
lemma c2_quad_hyp_in_perp {p dQ a₀ : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (S : Finset (Fin a₀ → GaloisField p dQ)) (hdim : 2 * S.card + 3 ≤ a₀) :
    let B := QuadraticMap.polarBilin Q
    ∃ e f : Fin a₀ → GaloisField p dQ,
      (∀ s ∈ S, B s e = 0) ∧ (∀ s ∈ S, B s f = 0) ∧ Q e = 0 ∧ Q f = 0 ∧ B e f = 1 := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K; let B := QuadraticMap.polarBilin Q
  let W : Submodule K A :=
    { carrier := {w : A | ∀ s ∈ S, B s w = 0}
      zero_mem' := fun s _ => map_zero (B s)
      add_mem' := fun ha hb s hs => by rw [map_add, ha s hs, hb s hs, add_zero]
      smul_mem' := fun c _ ha s hs => by rw [map_smul, ha s hs, smul_zero] }
  let ev : A →ₗ[K] (S → K) :=
    { toFun := fun w s => B s.1 w
      map_add' := fun u v => by ext s; exact map_add (B s.1) u v
      map_smul' := fun c u => by ext s; exact map_smul (B s.1) c u }
  have hW_ker : W = LinearMap.ker ev := by ext w; simp [W, ev, funext_iff]
  have hW_dim : a₀ - S.card ≤ Module.finrank K W := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ev
    rw [Module.finrank_fin_fun, ← hW_ker] at h1
    have h2 : Module.finrank K (LinearMap.range ev) ≤ S.card :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
    omega
  let R : Submodule K W := (Submodule.span K (S : Set A)).comap W.subtype
  have hR_dim : Module.finrank K R ≤ S.card := by
    let f : R →ₗ[K] Submodule.span K (S : Set A) :=
      { toFun := fun r => ⟨r.1.1, r.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (LinearMap.finrank_le_finrank_of_injective (f := f) fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : Submodule.span K (S : Set A) → A) h))).trans
        ((finrank_span_le_card (S : Set A)).trans (by simp))
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl R
  have hC_dim : 3 ≤ Module.finrank K C := by have := Submodule.finrank_add_eq_of_isCompl hC; omega
  let W₀ : Submodule K A := C.map W.subtype
  have hW₀_dim : 3 ≤ Module.finrank K W₀ := by
    rwa [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype W.subtype_injective C).symm]
  obtain ⟨e, heW₀, he_nz, he_sing⟩ := c2_quad_exists_singular_3d Q hW₀_dim
  rcases Submodule.mem_map.1 heW₀ with ⟨⟨e', he'W⟩, he'C, rfl⟩
  have he_nspan : e' ∉ Submodule.span K (S : Set A) := fun hsp => by
    have h0 : (⟨e', he'W⟩ : W) = 0 := by
      have : (⟨e', he'W⟩ : W) ∈ R ⊓ C := ⟨hsp, he'C⟩; rwa [hC.inf_eq_bot] at this
    exact he_nz (congrArg Subtype.val h0)
  have hf0_ex : ∃ f₀ ∈ W, B e' f₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hmem_span : B e' ∈ Submodule.span K (Set.range fun s : S => B s.1) := by
      let U : Submodule K (Module.Dual K A) := Submodule.span K (Set.range fun s : S => B s.1)
      by_contra hnot
      let evU (M : Submodule K (Module.Dual K A)) : A →ₗ[K] (M →ₗ[K] K) :=
        { toFun := fun w => ⟨⟨fun f => f.1 w, fun _ _ => rfl⟩, fun _ _ => rfl⟩
          map_add' := fun u v => by ext f; exact map_add f.1 u v
          map_smul' := fun c u => by ext f; exact map_smul f.1 c u }
      have hkerU_dim : ∀ M : Submodule K (Module.Dual K A),
          Module.finrank K (LinearMap.ker (evU M)) + Module.finrank K M = a₀ := fun M => by
        have h1 := LinearMap.finrank_range_add_finrank_ker (evU M)
        rw [Module.finrank_fin_fun] at h1
        haveI : Module.Free K M := Module.Free.of_divisionRing K M
        let bM := Module.finBasis K M
        let dualEquiv : (M →ₗ[K] K) ≃ₗ[K] (Fin (Module.finrank K M) → K) :=
          { toFun := fun f i => f (bM i)
            invFun := fun c =>
              { toFun := fun m => ∑ i, bM.repr m i * c i
                map_add' := fun x y => by simp [map_add, add_mul, Finset.sum_add_distrib]
                map_smul' := fun r x => by simp [map_smul, mul_assoc, Finset.mul_sum] }
            left_inv := fun f => LinearMap.ext fun m => by
              conv_rhs => rw [← bM.sum_repr m]
              simp only [map_sum, map_smul, smul_eq_mul]; rfl
            right_inv := fun c => funext fun i => by
              change ∑ j, bM.repr (bM i) j * c j = c i
              rw [Finset.sum_eq_single i (fun j _ hj => by rw [bM.repr_self, Finsupp.single_eq_of_ne hj, zero_mul])
                (fun h => absurd (Finset.mem_univ i) h), bM.repr_self, Finsupp.single_eq_same, one_mul]
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hsurj : Function.Surjective (evU M) := by
          rw [← LinearMap.range_eq_top]; by_contra hne
          obtain ⟨ψ, hψ_ne, hψ_ker⟩ := (evU M).range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
          let m₀ : M := ∑ i, ψ (dualEquiv.symm (Pi.single i 1)) • bM i
          have hψ_eval : ∀ f : M →ₗ[K] K, ψ f = f m₀ := fun f => by
            have hf_exp : f = ∑ i, f (bM i) • dualEquiv.symm (Pi.single i 1) := by
              apply dualEquiv.injective; ext j
              simp only [map_sum, map_smul, dualEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne (Ne.symm hi), mul_zero])
                (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one]; rfl
            conv_lhs => rw [hf_exp]
            simp only [map_sum, map_smul, smul_eq_mul, m₀]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          have hm₀_zero : m₀.1 = 0 := LinearMap.ext fun w => by
            have h := hψ_ker (LinearMap.mem_range_self (evU M) w)
            change ψ (evU M w) = 0 at h
            rw [hψ_eval] at h; exact h
          apply hψ_ne; ext f
          rw [hψ_eval f, show m₀ = 0 from Subtype.ext hm₀_zero, map_zero, LinearMap.zero_apply]
        rw [LinearMap.range_eq_top.2 hsurj, finrank_top, LinearEquiv.finrank_eq dualEquiv, Module.finrank_fin_fun] at h1; omega
      change B e' ∉ U at hnot
      let U' := U ⊔ Submodule.span K {B e'}
      have hdim_lt : Module.finrank K U < Module.finrank K U' :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun heq =>
          hnot (by rw [heq]; exact (le_sup_right : Submodule.span K {B e'} ≤ U') (Submodule.subset_span (Set.mem_singleton (B e')))))
      have hker_eq' : LinearMap.ker (evU U) = LinearMap.ker (evU U') := by
        ext w; simp only [LinearMap.mem_ker, LinearMap.ext_iff, evU, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
        constructor
        · intro hw ⟨f, hf⟩
          rcases Submodule.mem_sup.1 hf with ⟨u, hu, v, hv, rfl⟩
          rw [LinearMap.add_apply, hw ⟨u, hu⟩, zero_add]
          rcases Submodule.mem_span_singleton.1 hv with ⟨c, rfl⟩
          rw [LinearMap.smul_apply, smul_eq_mul,
            hall w (fun s hs => hw ⟨B s, Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩⟩), mul_zero]
        · intro hw ⟨u, hu⟩; exact hw ⟨u, (le_sup_left : U ≤ U') hu⟩
      have h1 := hkerU_dim U; have h2 := hkerU_dim U'; rw [hker_eq'] at h1; omega
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span
    obtain ⟨c, hc⟩ := hmem_span
    let linComb : A := ∑ s : S, c s • s.1
    have he_eq : e' = linComb := sub_eq_zero.1 (hQnd.1 _ fun w => by
      have hw : B e' w = (c.sum fun s a => a • B s.1) w := congrArg (fun f : Module.Dual K A => f w) hc.symm
      change B (e' - linComb) w = 0
      rw [map_sub, LinearMap.sub_apply, hw, Finsupp.sum_fintype c (fun s a => a • B s.1) (fun _ => zero_smul K _)]
      simp [linComb, map_sum, LinearMap.sum_apply])
    exact he_nspan (he_eq ▸ Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span s.2))
  obtain ⟨f₀, hf₀W, hef₀⟩ := hf0_ex
  let f₁ : A := (B e' f₀)⁻¹ • f₀
  have hf₁W : f₁ ∈ W := W.smul_mem _ hf₀W
  have hef₁ : B e' f₁ = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hef₀]
  have hBsym : ∀ x y : A, B x y = B y x := fun x y => by
    simp [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  have hQadd0 : ∀ x y : A, Q (x + y) = Q x + Q y + B x y := fun x y => by
    have := QuadraticMap.polarBilin_apply_apply Q x y; unfold QuadraticMap.polar at this; linear_combination -this
  have he'_sing : Q e' = 0 := he_sing
  have hee : B e' e' = 0 := by
    have := hQadd0 e' e'; rw [← two_smul K e', QuadraticMap.map_smul, he'_sing] at this
    simp at this; linear_combination -this
  let f : A := f₁ - Q f₁ • e'
  refine ⟨e', f, he'W, W.sub_mem hf₁W (W.smul_mem _ he'W), he'_sing, ?_, ?_⟩
  · change Q (f₁ - Q f₁ • e') = 0
    rw [sub_eq_add_neg, ← neg_smul, hQadd0, Q.map_smul (-Q f₁) e', he'_sing, smul_zero, add_zero,
      (B f₁).map_smul, smul_eq_mul, hBsym f₁ e', hef₁]; ring
  · change B e' (f₁ - Q f₁ • e') = 1
    rw [map_sub, hef₁, map_smul, smul_eq_mul, hee, mul_zero, sub_zero]

/-- Build `OmegaV = ⁅SOV, SOV⁆` elements acting on 3 mutually orthogonal hyperbolic planes
(`e₁, f₁, e₂, f₂, e₃, f₃`) and `id` on their orthogonal complement:
1. `[d₁, s₁] ∈ OmegaV` maps `e₁ ↦ α • e₁` for any `α ≠ 0`;
2. `[t, s₁] ∈ OmegaV` maps `e₁ ↦ f₁`. -/
private lemma c2_omega_mem_of_3hyp {p dQ a₀ : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    {v : Fin 6 → Fin a₀ → GaloisField p dQ}
    (hQ0 : ∀ i : Fin 6, Q (v i) = 0)
    (hB : ∀ i j : Fin 6, QuadraticMap.polarBilin Q (v i) (v j) =
      if (i.1 / 2 = j.1 / 2) ∧ i ≠ j then 1 else 0) :
    (∀ α : GaloisField p dQ, α ≠ 0 → ∃ g ∈ OmegaV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Q, g (v 0) = α • v 0) ∧
    (∃ g ∈ OmegaV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Q, g (v 0) = v 1) := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K; let B := QuadraticMap.polarBilin Q
  let dualIdx : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
  have hdual2 : ∀ i : Fin 6, dualIdx (dualIdx i) = i := fun i => by fin_cases i <;> decide
  have hgram : ∀ i j : Fin 6, B (v (dualIdx i)) (v j) = if i = j then 1 else 0 := fun i j => by
    rw [hB]; fin_cases i <;> fin_cases j <;> simp [dualIdx]
  let proj (x : A) : A := ∑ i : Fin 6, B (v (dualIdx i)) x • v i
  have hproj_v : ∀ j : Fin 6, proj (v j) = v j := fun j => by
    simp only [proj, hgram]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  let U : Submodule K A :=
    { carrier := {x : A | ∀ i : Fin 6, B (v (dualIdx i)) x = 0}
      zero_mem' := fun i => map_zero _
      add_mem' := fun ha hb i => by rw [map_add, ha i, hb i, add_zero]
      smul_mem' := fun c _ ha i => by rw [map_smul, ha i, smul_zero] }
  have hrem_U : ∀ x : A, x - proj x ∈ U := fun x j => by
    rw [map_sub, map_sum]
    have h1 : ∑ i : Fin 6, B (v (dualIdx j)) (B (v (dualIdx i)) x • v i) = B (v (dualIdx j)) x := by
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [map_smul, smul_eq_mul, hgram, if_neg (Ne.symm hi), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), map_smul, smul_eq_mul, hgram, if_pos rfl, mul_one]
    rw [h1, sub_self]
  let basU := Module.finBasis K U
  let r := Module.finrank K U
  let basAll_fn : Fin 6 ⊕ Fin r → A := Sum.elim v (fun j => (basU j).1)
  have hli_all : LinearIndependent K basAll_fn := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hzero_l : ∀ i0 : Fin 6, Sum.inl i0 ∈ s → g (Sum.inl i0) = 0 := fun i0 hi0 => by
      have h0 := congrArg (B (v (dualIdx i0))) hsum; rw [map_zero, map_sum] at h0
      rw [Finset.sum_eq_single (Sum.inl i0) (fun x _ hx => by
        cases x with
        | inl j => rw [map_smul, smul_eq_mul]; change g (Sum.inl j) * B (v (dualIdx i0)) (v j) = 0
                   rw [hgram, if_neg (fun h => hx (congrArg Sum.inl h.symm)), mul_zero]
        | inr j => rw [map_smul, smul_eq_mul]; change g (Sum.inr j) * B (v (dualIdx i0)) (basU j).1 = 0
                   rw [(basU j).2 i0, mul_zero]) (fun h => absurd hi0 h)] at h0
      rw [map_smul, smul_eq_mul] at h0; change g (Sum.inl i0) * B (v (dualIdx i0)) (v i0) = 0 at h0
      rwa [hgram, if_pos rfl, mul_one] at h0
    cases i with
    | inl i0 => exact hzero_l i0 hi
    | inr j0 =>
      let sR : Finset (Fin r) := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
      have hsumU : ∑ j ∈ sR, g (Sum.inr j) • basU j = 0 := Subtype.ext (by
        rw [Submodule.coe_sum, Submodule.coe_zero, ← hsum]; symm
        refine Finset.sum_bij_ne_zero (fun x _ _ => by cases x with | inl _ => exact j0 | inr j => exact j) ?_ ?_ ?_ ?_
        · intro x hx hne; cases x with
          | inl i => exact absurd (by simp [hzero_l i hx]) hne
          | inr j => exact Finset.mem_preimage.2 hx
        · intro x₁ hx₁ hne₁ x₂ hx₂ hne₂ heq; cases x₁ with
          | inl i => exact absurd (by simp [hzero_l i hx₁]) hne₁
          | inr j₁ => cases x₂ with
            | inl i => exact absurd (by simp [hzero_l i hx₂]) hne₂
            | inr j₂ => exact congrArg Sum.inr heq
        · intro j hj hne; exact ⟨Sum.inr j, Finset.mem_preimage.1 hj, hne, rfl⟩
        · intro x hx hne; cases x with | inl i => exact absurd (by simp [hzero_l i hx]) hne | inr j => rfl)
      exact linearIndependent_iff'.1 basU.linearIndependent sR (fun j => g (Sum.inr j)) hsumU j0 (Finset.mem_preimage.2 hi)
  have hsp_all : ⊤ ≤ Submodule.span K (Set.range basAll_fn) := fun x _ => by
    rw [show x = proj x + (x - proj x) from (add_sub_cancel _ _).symm]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)) ?_
    have hcoe := congrArg Subtype.val (basU.sum_repr ⟨x - proj x, hrem_U x⟩)
    rw [Submodule.coe_sum] at hcoe
    change _ = x - proj x at hcoe
    rw [← hcoe]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  let basAll : Module.Basis (Fin 6 ⊕ Fin r) K A := Module.Basis.mk hli_all hsp_all
  have haddQ : ∀ a b : A, Q (a + b) = Q a + Q b + B a b := fun a b => by
    have := QuadraticMap.polarBilin_apply_apply Q a b; unfold QuadraticMap.polar at this; linear_combination -this
  have hQ_split : ∀ x : A, Q x = Q (proj x) + Q (x - proj x) := fun x => by
    have h1 := haddQ (proj x) (x - proj x)
    have hB0 : B (proj x) (x - proj x) = 0 := by
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
          show v i = v (dualIdx (dualIdx i)) by rw [hdual2],
          (hrem_U x) (dualIdx i), mul_zero]
    rw [add_sub_cancel, hB0, add_zero] at h1; exact h1
  have hQ_sum : ∀ c : Fin 6 → K, Q (∑ i : Fin 6, c i • v i) = c 0 * c 1 + c 2 * c 3 + c 4 * c 5 := fun c => by
    rw [Fin.sum_univ_six, haddQ, haddQ, haddQ, haddQ, haddQ]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      QuadraticMap.map_smul, hQ0, smul_zero, B, hB]
    have h01 : (0 : Fin 6) ≠ 1 := by decide
    have h23 : (2 : Fin 6) ≠ 3 := by decide
    have h45 : (4 : Fin 6) ≠ 5 := by decide
    norm_num [Fin.ext_iff]; ring
  have hdet_block : ∀ (L : A ≃ₗ[K] A) (M : Matrix (Fin 6) (Fin 6) K),
      (∀ j : Fin 6, L (v j) = ∑ i : Fin 6, M i j • v i) → (∀ u ∈ U, L u = u) → (L : A →ₗ[K] A).det = M.det := fun L M hLv hLU => by
    rw [← LinearMap.det_toMatrix basAll]
    have hmat : LinearMap.toMatrix basAll basAll (L : A →ₗ[K] A) = Matrix.fromBlocks M 0 0 1 := by
      ext a b; cases a with
      | inl i => cases b with
        | inl j =>
          simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, LinearEquiv.coe_coe]
          change basAll.coord (Sum.inl i) (L (basAll (Sum.inl j))) = M i j
          rw [show basAll (Sum.inl j) = v j by simp [basAll, basAll_fn], hLv j, map_sum]
          simp only [map_smul, smul_eq_mul]
          rw [Finset.sum_eq_single i (fun k _ hk => by
            rw [show v k = basAll (Sum.inl k) by simp [basAll, basAll_fn], Module.Basis.coord_apply, basAll.repr_self,
              Finsupp.single_eq_of_ne (fun h => hk (Sum.inl.inj h).symm), mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
          rw [show v i = basAll (Sum.inl i) by simp [basAll, basAll_fn], Module.Basis.coord_apply, basAll.repr_self,
            Finsupp.single_eq_same, mul_one]
        | inr j =>
          simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, LinearEquiv.coe_coe]
          have h1 : basAll (Sum.inr j) = (basU j).1 := by simp [basAll, basAll_fn]
          rw [h1, hLU _ (basU j).2, ← h1, basAll.repr_self, Finsupp.single_eq_of_ne (by simp)]
      | inr i => cases b with
        | inl j =>
          simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearEquiv.coe_coe]
          change basAll.coord (Sum.inr i) (L (basAll (Sum.inl j))) = 0
          rw [show basAll (Sum.inl j) = v j by simp [basAll, basAll_fn], hLv j, map_sum]
          simp only [map_smul, smul_eq_mul]
          exact Finset.sum_eq_zero fun k _ => by
            rw [show v k = basAll (Sum.inl k) by simp [basAll, basAll_fn], Module.Basis.coord_apply, basAll.repr_self,
              Finsupp.single_eq_of_ne (by simp), mul_zero]
        | inr j =>
          simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, LinearEquiv.coe_coe]
          have h1 : basAll (Sum.inr j) = (basU j).1 := by simp [basAll, basAll_fn]
          rw [h1, hLU _ (basU j).2, ← h1, basAll.repr_self, Finsupp.single_apply]
          by_cases hij : j = i
          · subst hij; simp
          · simp [hij, Ne.symm hij]
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  let mkPermSO (σ : Perm (Fin 6)) (hsign : Equiv.Perm.sign σ = 1)
      (hpair : ∀ c : Fin 6 → K,
        c (σ.symm 0) * c (σ.symm 1) + c (σ.symm 2) * c (σ.symm 3) + c (σ.symm 4) * c (σ.symm 5) =
        c 0 * c 1 + c 2 * c 3 + c 4 * c 5) :
      {g : Perm A // g ∈ SOV K A Q ∧ ∀ j : Fin 6, g (v j) = v (σ j)} := by
    let fn (τ : Perm (Fin 6)) (x : A) : A := (∑ i : Fin 6, B (v (dualIdx i)) x • v (τ i)) + (x - proj x)
    have hproj_fn : ∀ τ x, proj (fn τ x) = ∑ i : Fin 6, B (v (dualIdx i)) x • v (τ i) := fun τ x => by
      have hpa : ∀ a b, proj (a + b) = proj a + proj b := fun a b => by simp [proj, map_add, add_smul, Finset.sum_add_distrib]
      have hpU : ∀ u ∈ U, proj u = 0 := fun u hu => Finset.sum_eq_zero fun i _ => by rw [hu i, zero_smul]
      have hps : ∀ (r : K) (a : A), proj (r • a) = r • proj a := fun r a => by simp [proj, map_smul, mul_smul, Finset.smul_sum]
      have hpsum : ∀ (t : Finset (Fin 6)) (g : Fin 6 → A), proj (∑ i ∈ t, g i) = ∑ i ∈ t, proj (g i) := fun t g => by
        induction t using Finset.induction_on with
        | empty => simp [proj]
        | insert a t ha ih => rw [Finset.sum_insert ha, hpa, ih, Finset.sum_insert ha]
      rw [hpa, hpU _ (hrem_U x), add_zero, hpsum]
      exact Finset.sum_congr rfl fun i _ => by rw [hps, hproj_v]
    have hrem_fn : ∀ τ x, fn τ x - proj (fn τ x) = x - proj x := fun τ x => by rw [hproj_fn]; exact add_sub_cancel_left _ _
    have hdual_fn : ∀ τ x j, B (v (dualIdx j)) (fn τ x) = B (v (dualIdx (τ.symm j))) x := fun τ x j => by
      simp only [fn, map_add, (hrem_U x) j, add_zero, map_sum]
      rw [Finset.sum_eq_single (τ.symm j) (fun i _ hi => by
        rw [map_smul, smul_eq_mul, hgram, if_neg (fun h => hi (by rw [h, Equiv.symm_apply_apply])), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), map_smul, smul_eq_mul, hgram, if_pos (Equiv.apply_symm_apply τ j).symm, mul_one]
    have hcomp : ∀ τ₁ τ₂ x, fn τ₁ (fn τ₂ x) = fn (τ₂.trans τ₁) x := fun τ₁ τ₂ x => by
      simp only [fn, hrem_fn, hdual_fn]
      congr 1; exact Fintype.sum_equiv τ₂.symm _ _ fun i => by simp
    have h1fn : ∀ x, fn 1 x = x := fun x => by simp [fn, proj]
    let L : A ≃ₗ[K] A :=
      { toFun := fn σ
        invFun := fn σ.symm
        left_inv := fun x => by rw [hcomp, Equiv.self_trans_symm]; exact h1fn x
        right_inv := fun x => by rw [hcomp, Equiv.symm_trans_self]; exact h1fn x
        map_add' := fun x y => by simp only [fn, proj, map_add, add_smul, Finset.sum_add_distrib]; abel
        map_smul' := fun r x => by simp only [fn, proj, map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_sub, Finset.smul_sum, smul_smul] }
    have hLv : ∀ j : Fin 6, L (v j) = v (σ j) := fun j => by
      change fn σ (v j) = v (σ j); simp only [fn, hproj_v, sub_self, add_zero, hgram]
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hLU : ∀ u ∈ U, L u = u := fun u hu => by
      have hu' : ∀ i : Fin 6, B (v (dualIdx i)) u = 0 := hu
      change fn σ u = u; simp only [fn, proj, hu', zero_smul, Finset.sum_const_zero, zero_add, sub_zero]
    have hdet : LinearEquiv.det L = 1 := by
      apply Units.ext
      rw [LinearEquiv.coe_det, Units.val_one]
      let M : Matrix (Fin 6) (Fin 6) K := fun i j => if i = σ j then 1 else 0
      rw [hdet_block L M (fun j => by
        rw [hLv j, Finset.sum_eq_single (σ j) (fun i _ hi => by simp [M, hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp [M]) hLU]
      have hM : M = (1 : Matrix (Fin 6) (Fin 6) K).submatrix σ.symm id := by
        ext i j; simp only [M, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
        by_cases h : i = σ j
        · subst h; simp
        · have h' : σ.symm i ≠ j := fun hi => h (by rw [← hi, Equiv.apply_symm_apply])
          simp [h, h']
      rw [hM, Matrix.det_permute, Matrix.det_one, mul_one, show σ.symm = σ⁻¹ from rfl, map_inv, hsign]; simp
    have hQpres : ∀ x : A, Q (L x) = Q x := fun x => by
      rw [hQ_split (L x), hQ_split x]
      change Q (proj (fn σ x)) + Q (fn σ x - proj (fn σ x)) = _
      rw [hrem_fn, hproj_fn]; congr 1
      have hreidx : ∑ i : Fin 6, B (v (dualIdx i)) x • v (σ i) = ∑ i : Fin 6, B (v (dualIdx (σ.symm i))) x • v i :=
        Fintype.sum_equiv σ _ _ fun i => by simp
      rw [hreidx, hQ_sum, hQ_sum]
      exact hpair fun i => B (v (dualIdx i)) x
    exact ⟨linearToPerm K A L, ⟨⟨L, rfl, hQpres⟩, ⟨L, hdet, rfl⟩⟩, hLv⟩
  let σ_cyc : Perm (Fin 6) :=
    { toFun := ![2, 3, 4, 5, 0, 1], invFun := ![4, 5, 0, 1, 2, 3]
      left_inv := fun i => by fin_cases i <;> rfl, right_inv := fun i => by fin_cases i <;> rfl }
  obtain ⟨s₁, hs₁_mem, hs₁_v⟩ := mkPermSO σ_cyc (by decide) fun c => by
    change c 4 * c 5 + c 0 * c 1 + c 2 * c 3 = _; ring
  constructor
  · intro α hα
    let d : Fin 6 → K := ![α, α⁻¹, 1, 1, 1, 1]
    let dInv : Fin 6 → K := ![α⁻¹, α, 1, 1, 1, 1]
    have hd_inv : ∀ i : Fin 6, dInv i * d i = 1 := fun i => by fin_cases i <;> simp [d, dInv, inv_mul_cancel₀ hα, mul_inv_cancel₀ hα]
    have hd_inv2 : ∀ i : Fin 6, d i * dInv i = 1 := fun i => by rw [mul_comm]; exact hd_inv i
    let fFn (c : Fin 6 → K) (x : A) : A := (∑ i : Fin 6, (c i * B (v (dualIdx i)) x) • v i) + (x - proj x)
    have hf_proj : ∀ c x, proj (fFn c x) = ∑ i : Fin 6, (c i * B (v (dualIdx i)) x) • v i := fun c x => by
      have hpa : ∀ a b, proj (a + b) = proj a + proj b := fun a b => by simp [proj, map_add, add_smul, Finset.sum_add_distrib]
      have hpU : ∀ u ∈ U, proj u = 0 := fun u hu => Finset.sum_eq_zero fun i _ => by rw [hu i, zero_smul]
      have hps : ∀ (r : K) (a : A), proj (r • a) = r • proj a := fun r a => by simp [proj, map_smul, mul_smul, Finset.smul_sum]
      have hpsum : ∀ (t : Finset (Fin 6)) (g : Fin 6 → A), proj (∑ i ∈ t, g i) = ∑ i ∈ t, proj (g i) := fun t g => by
        induction t using Finset.induction_on with | empty => simp [proj] | insert a t ha ih => rw [Finset.sum_insert ha, hpa, ih, Finset.sum_insert ha]
      rw [hpa, hpU _ (hrem_U x), add_zero, hpsum]
      exact Finset.sum_congr rfl fun i _ => by rw [hps, hproj_v]
    have hrem_f : ∀ c x, fFn c x - proj (fFn c x) = x - proj x := fun c x => by rw [hf_proj]; exact add_sub_cancel_left _ _
    have hf_comp : ∀ c₁ c₂ x, fFn c₁ (fFn c₂ x) = fFn (fun i => c₁ i * c₂ i) x := fun c₁ c₂ x => by
      have hdual_f : ∀ j : Fin 6, B (v (dualIdx j)) (fFn c₂ x) = c₂ j * B (v (dualIdx j)) x := fun j => by
        simp only [fFn, map_add, (hrem_U x) j, add_zero, map_sum]
        rw [Finset.sum_eq_single j (fun i _ hi => by rw [map_smul, smul_eq_mul, hgram, if_neg (Ne.symm hi), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), map_smul, smul_eq_mul, hgram, if_pos rfl, mul_one]
      simp only [fFn, hrem_f, hdual_f, mul_assoc]
    let L : A ≃ₗ[K] A :=
      { toFun := fFn d
        invFun := fFn dInv
        left_inv := fun x => by rw [hf_comp]; simp [fFn, hd_inv, proj]
        right_inv := fun x => by rw [hf_comp]; simp [fFn, hd_inv2, proj]
        map_add' := fun x y => by simp only [fFn, proj, map_add, mul_add, add_smul, Finset.sum_add_distrib]; abel
        map_smul' := fun r x => by
          simp only [fFn, proj, map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_sub, Finset.smul_sum, smul_smul]
          congr 1; exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm] }
    have hLv : ∀ j : Fin 6, L (v j) = d j • v j := fun j => by
      change fFn d (v j) = d j • v j; simp only [fFn, hproj_v, sub_self, add_zero, hgram]
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hLU : ∀ u ∈ U, L u = u := fun u hu => by
      have hu' : ∀ i : Fin 6, B (v (dualIdx i)) u = 0 := hu
      change fFn d u = u; simp only [fFn, proj, hu', mul_zero, zero_smul, Finset.sum_const_zero, zero_add, sub_zero]
    have hd1_det : LinearEquiv.det L = 1 := by
      apply Units.ext
      rw [LinearEquiv.coe_det, Units.val_one]
      rw [hdet_block L (Matrix.diagonal d) (fun j => by
        rw [hLv j, Finset.sum_eq_single j (fun i _ hi => by simp [Matrix.diagonal_apply, hi]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [Matrix.diagonal_apply]) hLU, Matrix.det_diagonal, Fin.prod_univ_six]
      simp [d, mul_inv_cancel₀ hα]
    have hd1_Q : ∀ x : A, Q (L x) = Q x := fun x => by
      rw [hQ_split (L x), hQ_split x]
      change Q (proj (fFn d x)) + Q (fFn d x - proj (fFn d x)) = _
      rw [hrem_f, hf_proj, hQ_sum, hQ_sum]
      have hd0 : d 0 = α := rfl; have hd1 : d 1 = α⁻¹ := rfl; have hd2 : d 2 = 1 := rfl
      have hd3 : d 3 = 1 := rfl; have hd4 : d 4 = 1 := rfl; have hd5 : d 5 = 1 := rfl
      simp only [hd0, hd1, hd2, hd3, hd4, hd5, one_mul]
      have h1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
      linear_combination (B (v (dualIdx 0)) x * B (v (dualIdx 1)) x) * h1
    let d₁ : Perm (Fin a₀ → GaloisField p dQ) := linearToPerm K A L
    let s₁' : Perm (Fin a₀ → GaloisField p dQ) := s₁
    have hd₁_mem : d₁ ∈ SOV K A Q := ⟨⟨L, rfl, hd1_Q⟩, ⟨L, hd1_det, rfl⟩⟩
    refine ⟨⁅d₁, s₁'⁆, Subgroup.commutator_mem_commutator hd₁_mem hs₁_mem, ?_⟩
    rw [commutatorElement_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
    have hs1_inv0 : s₁'⁻¹ (v 0) = v 4 := s₁'.injective (by rw [Perm.inv_def, Equiv.apply_symm_apply, hs₁_v 4]; rfl)
    have hd1_inv4 : d₁⁻¹ (v 4) = v 4 := d₁.injective (by rw [Perm.inv_def, Equiv.apply_symm_apply]; exact ((hLv 4).trans (one_smul K (v 4))).symm)
    rw [hs1_inv0, hd1_inv4, hs₁_v 4]
    exact hLv 0
  · let σ_sw : Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3
    obtain ⟨t, ht_mem, ht_v⟩ := mkPermSO σ_sw (by decide) fun c => by
      change c 1 * c 0 + c 3 * c 2 + c 4 * c 5 = _; ring
    let t' : Perm (Fin a₀ → GaloisField p dQ) := t
    let s₁' : Perm (Fin a₀ → GaloisField p dQ) := s₁
    refine ⟨⁅t', s₁'⁆, Subgroup.commutator_mem_commutator ht_mem hs₁_mem, ?_⟩
    rw [commutatorElement_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
    have hs1_inv0 : s₁'⁻¹ (v 0) = v 4 := s₁'.injective (by rw [Perm.inv_def, Equiv.apply_symm_apply, hs₁_v 4]; rfl)
    have ht_inv4 : t'⁻¹ (v 4) = v 4 := t'.injective (by rw [Perm.inv_def, Equiv.apply_symm_apply, ht_v 4]; rfl)
    rw [hs1_inv0, ht_inv4, hs₁_v 4]
    change t (v 0) = v 1
    rw [ht_v 0]; rfl

/-- `C2GoodSetA` for `OmegaV(A, Q)` (`26 ≤ a₀`). -/
def c2_goodSetA_orth {p f₀ dQ a₀ : ℕ} [hp : Fact p.Prime] (hdQ1 : 1 ≤ dQ) (ha0 : 26 ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    (hG''_mem : ∀ gA ∈ G''_A, gA ∈ GammaOV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Q) :
    C2GoodSetA alg (OmegaV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Q) G''_A := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K; let B := QuadraticMap.polarBilin Q
  haveI : Fintype K := Fintype.ofFinite K
  have hQcard : Fintype.card K = p ^ dQ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hBsym : ∀ x y : A, B x y = B y x := fun x y => by
    simp [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  have hQadd : ∀ x y : A, Q (x + y) = Q x + Q y + B x y := fun x y => by
    have := QuadraticMap.polarBilin_apply_apply Q x y; unfold QuadraticMap.polar at this; linear_combination -this
  have hQsub : ∀ x y : A, Q (x - y) = Q x + Q y - B x y := fun x y => by
    rw [sub_eq_add_neg, hQadd, QuadraticMap.map_neg, map_neg]; ring
  have hBself : ∀ x : A, Q x = 0 → B x x = 0 := fun x hx => by
    have := hQadd x x; rw [← two_smul K x, QuadraticMap.map_smul, hx] at this; simp at this; linear_combination -this
  have hSA_count : ∀ (S : Finset A), S.card ≤ 2 →
      (p ^ dQ) ^ (a₀ - 4) + 2 ≤ Nat.card {v : A // (∀ s ∈ S, B s v = 0) ∧ Q v = 0 ∧ v ≠ 0} := fun S hSc => by
    obtain ⟨e, f, heS, hfS, he0, hf0, hef1⟩ := c2_quad_hyp_in_perp Q hQnd S (by omega)
    let W' : Submodule K A :=
      { carrier := {w : A | (∀ s ∈ S, B s w = 0) ∧ B e w = 0 ∧ B f w = 0}
        zero_mem' := ⟨fun s _ => map_zero _, map_zero _, map_zero _⟩
        add_mem' := fun ha hb => ⟨fun s hs => by rw [map_add, ha.1 s hs, hb.1 s hs, add_zero],
          by rw [map_add, ha.2.1, hb.2.1, add_zero], by rw [map_add, ha.2.2, hb.2.2, add_zero]⟩
        smul_mem' := fun c _ ha => ⟨fun s hs => by rw [map_smul, ha.1 s hs, smul_zero],
          by rw [map_smul, ha.2.1, smul_zero], by rw [map_smul, ha.2.2, smul_zero]⟩ }
    let ev : A →ₗ[K] (S → K) × K × K :=
      { toFun := fun w => (fun s => B s.1 w, B e w, B f w)
        map_add' := fun u v => by ext <;> simp [map_add]
        map_smul' := fun c u => by ext <;> simp [map_smul] }
    have hW'_dim : a₀ - 4 ≤ Module.finrank K W' := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      rw [Module.finrank_fin_fun, show LinearMap.ker ev = W' by ext w; simp [W', ev, funext_iff]] at h1
      have h2 : Module.finrank K (LinearMap.range ev) ≤ S.card + 2 :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_prod, Module.finrank_prod,
          Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Module.finrank_self])
      omega
    obtain ⟨e₂, he₂W', he₂_nz, he₂0⟩ := c2_quad_exists_singular_3d Q (by omega : 3 ≤ Module.finrank K W')
    let mkV : Option (Option W') → {v : A // (∀ s ∈ S, B s v = 0) ∧ Q v = 0 ∧ v ≠ 0}
      | none => ⟨e, heS, he0, fun h => one_ne_zero (by rw [h, map_zero, LinearMap.zero_apply] at hef1; exact hef1.symm)⟩
      | some none => ⟨e₂, he₂W'.1, he₂0, he₂_nz⟩
      | some (some x) => ⟨(-Q x.1) • e + f + x.1,
          ⟨fun s hs => by rw [map_add, map_add, map_smul, smul_eq_mul, heS s hs, hfS s hs, x.2.1 s hs]; simp,
           by have hx1 : B e x.1 = 0 := x.2.2.1; have hx2 : B f x.1 = 0 := x.2.2.2; have hef1' : B e f = 1 := hef1
              simp only [hQadd, QuadraticMap.map_smul, he0, hf0, smul_zero, zero_add,
                map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
                hef1', hx1, hx2]; ring,
           fun h0 => (one_ne_zero (α := K)) (by
             have := congrArg (B e) h0
             have hef1' : B e f = 1 := hef1
             rw [map_add, map_add, map_smul, smul_eq_mul, hBself e he0, hef1', x.2.2.1, map_zero] at this
             simpa using this.symm)⟩⟩
    have hmk_inj : Function.Injective mkV := fun a b h => by
      have hv := congrArg Subtype.val h
      have hBe_e : B e e = 0 := hBself e he0
      have hBf_e : B f e = 1 := by rw [hBsym, hef1]
      have hBe_x : ∀ x : W', B e ((-Q x.1) • e + f + x.1) = 1 := fun x => by
        rw [map_add, map_add, map_smul, smul_eq_mul, hBe_e, hef1, x.2.2.1]; ring
      cases a with
      | none => cases b with
        | none => rfl
        | some b' => cases b' with
          | none => exfalso; have := congrArg (B f) hv; rw [hBf_e, he₂W'.2.2] at this; exact one_ne_zero this
          | some x => exfalso; have := congrArg (B e) hv; rw [hBe_e, hBe_x x] at this; exact one_ne_zero this.symm
      | some a' => cases a' with
        | none => cases b with
          | none => exfalso; have := congrArg (B f) hv; rw [he₂W'.2.2, hBf_e] at this; exact one_ne_zero this.symm
          | some b' => cases b' with
            | none => rfl
            | some x => exfalso; have := congrArg (B e) hv; rw [he₂W'.2.1, hBe_x x] at this; exact one_ne_zero this.symm
        | some x₁ => cases b with
          | none => exfalso; have := congrArg (B e) hv; rw [hBe_x x₁, hBe_e] at this; exact one_ne_zero this
          | some b' => cases b' with
            | none => exfalso; have := congrArg (B e) hv; rw [hBe_x x₁, he₂W'.2.1] at this; exact one_ne_zero this
            | some x₂ =>
              have hq : Q x₁.1 = Q x₂.1 := by
                have := congrArg (B f) hv
                rw [map_add, map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                  hBf_e, hBself f hf0, x₁.2.2.2, x₂.2.2.2] at this
                linear_combination -this
              dsimp only [mkV] at hv
              rw [hq] at hv
              exact congrArg (some ∘ some) (Subtype.ext (add_left_cancel hv))
    have hle := Nat.card_le_card_of_injective mkV hmk_inj
    have hcard_opt : Nat.card (Option (Option W')) = (p ^ dQ) ^ Module.finrank K W' + 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_option,
        Module.card_eq_pow_finrank (K := K) (V := W'), hQcard]
    rw [hcard_opt] at hle
    exact (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hW'_dim) 2).trans hle
  have hne_SA : ({v : A | v ≠ 0 ∧ Q v = 0}).Nonempty := by
    obtain ⟨e, f, _, _, he0, _, hef1⟩ := c2_quad_hyp_in_perp Q hQnd ∅ (by simp; omega)
    exact ⟨e, fun h => one_ne_zero (by rw [h, map_zero, LinearMap.zero_apply] at hef1; exact hef1.symm), he0⟩
  refine
    { SA := {v : A | v ≠ 0 ∧ Q v = 0}
      zero_nmem := fun h => h.1 rfl
      nonempty := hne_SA
      smul_closed := fun c hc v hv =>
        ⟨fun h => hv.1 ((smul_eq_zero.1 h).resolve_left hc), by rw [QuadraticMap.map_smul, hv.2, smul_zero]⟩
      X_trans := ?_
      G''_pres := fun gA hgA v hv => by
        obtain ⟨hgL, τ, c, hc, _, hQg⟩ := hG''_mem gA hgA
        refine ⟨fun h0 => hv.1 (gA.injective (h0.trans (GammaL_map_zero K A hgL).symm)), ?_⟩
        rw [hQg v, hv.2, map_zero, mul_zero]
      sum_two := ?_
      card_ge := ?_
      common_ge := ?_ }
  · have hmk3 : ∀ (e₁ f₁ : A), Q e₁ = 0 → Q f₁ = 0 → B e₁ f₁ = 1 →
        (∀ α : K, α ≠ 0 → ∃ g ∈ OmegaV K A Q, g e₁ = α • e₁) ∧ (∃ g ∈ OmegaV K A Q, g e₁ = f₁) := by
      intro e₁ f₁ he₁ hf₁ hef₁
      obtain ⟨e₂, f₂, he₂S, hf₂S, he₂, hf₂, hef₂⟩ :=
        c2_quad_hyp_in_perp Q hQnd {e₁, f₁} (by have := Finset.card_insert_le e₁ {f₁}; simp at this; omega)
      have hcard4 : ({e₁, f₁, e₂, f₂} : Finset A).card ≤ 4 := by
        calc ({e₁, f₁, e₂, f₂} : Finset A).card
            ≤ ({f₁, e₂, f₂} : Finset A).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({e₂, f₂} : Finset A).card + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ (({f₂} : Finset A).card + 1 + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp
      obtain ⟨e₃, f₃, he₃S, hf₃S, he₃, hf₃, hef₃⟩ :=
        c2_quad_hyp_in_perp Q hQnd {e₁, f₁, e₂, f₂} (by omega)
      let v : Fin 6 → A := ![e₁, f₁, e₂, f₂, e₃, f₃]
      have hsymm := hBsym
      have hv0 : v 0 = e₁ := rfl; have hv1 : v 1 = f₁ := rfl; have hv2 : v 2 = e₂ := rfl
      have hv3 : v 3 = f₂ := rfl; have hv4 : v 4 = e₃ := rfl; have hv5 : v 5 = f₃ := rfl
      have h12e : B e₁ e₂ = 0 := he₂S e₁ (by simp)
      have h12f : B e₁ f₂ = 0 := hf₂S e₁ (by simp)
      have hf12e : B f₁ e₂ = 0 := he₂S f₁ (by simp)
      have hf12f : B f₁ f₂ = 0 := hf₂S f₁ (by simp)
      have h13e : B e₁ e₃ = 0 := he₃S e₁ (by simp)
      have h13f : B e₁ f₃ = 0 := hf₃S e₁ (by simp)
      have hf13e : B f₁ e₃ = 0 := he₃S f₁ (by simp)
      have hf13f : B f₁ f₃ = 0 := hf₃S f₁ (by simp)
      have h23e : B e₂ e₃ = 0 := he₃S e₂ (by simp)
      have h23f : B e₂ f₃ = 0 := hf₃S e₂ (by simp)
      have hf23e : B f₂ e₃ = 0 := he₃S f₂ (by simp)
      have hf23f : B f₂ f₃ = 0 := hf₃S f₂ (by simp)
      exact c2_omega_mem_of_3hyp Q (v := v)
        (fun i => by fin_cases i; exact he₁; exact hf₁; exact he₂; exact hf₂; exact he₃; exact hf₃)
        (fun i j => by
          have hB_if : ∀ i j : Fin 6, B (v i) (v j) = if (i.1 / 2 = j.1 / 2) ∧ i ≠ j then 1 else 0 := by
            intro a b
            fin_cases a <;> fin_cases b <;> dsimp only [hv0, hv1, hv2, hv3, hv4, hv5]
            · rw [if_neg (by decide)]; exact hBself _ he₁
            · rw [if_pos (by decide)]; exact hef₁
            · rw [if_neg (by decide)]; exact h12e
            · rw [if_neg (by decide)]; exact h12f
            · rw [if_neg (by decide)]; exact h13e
            · rw [if_neg (by decide)]; exact h13f
            · rw [if_pos (by decide), hsymm]; exact hef₁
            · rw [if_neg (by decide)]; exact hBself _ hf₁
            · rw [if_neg (by decide)]; exact hf12e
            · rw [if_neg (by decide)]; exact hf12f
            · rw [if_neg (by decide)]; exact hf13e
            · rw [if_neg (by decide)]; exact hf13f
            · rw [if_neg (by decide), hsymm]; exact h12e
            · rw [if_neg (by decide), hsymm]; exact hf12e
            · rw [if_neg (by decide)]; exact hBself _ he₂
            · rw [if_pos (by decide)]; exact hef₂
            · rw [if_neg (by decide)]; exact h23e
            · rw [if_neg (by decide)]; exact h23f
            · rw [if_neg (by decide), hsymm]; exact h12f
            · rw [if_neg (by decide), hsymm]; exact hf12f
            · rw [if_pos (by decide), hsymm]; exact hef₂
            · rw [if_neg (by decide)]; exact hBself _ hf₂
            · rw [if_neg (by decide)]; exact hf23e
            · rw [if_neg (by decide)]; exact hf23f
            · rw [if_neg (by decide), hsymm]; exact h13e
            · rw [if_neg (by decide), hsymm]; exact hf13e
            · rw [if_neg (by decide), hsymm]; exact h23e
            · rw [if_neg (by decide), hsymm]; exact hf23e
            · rw [if_neg (by decide)]; exact hBself _ he₃
            · rw [if_pos (by decide)]; exact hef₃
            · rw [if_neg (by decide), hsymm]; exact h13f
            · rw [if_neg (by decide), hsymm]; exact hf13f
            · rw [if_neg (by decide), hsymm]; exact h23f
            · rw [if_neg (by decide), hsymm]; exact hf23f
            · rw [if_pos (by decide), hsymm]; exact hef₃
            · rw [if_neg (by decide)]; exact hBself _ hf₃
          exact hB_if i j)
    have hcase1 : ∀ u : A, u ≠ 0 → Q u = 0 → ∀ α : K, α ≠ 0 → ∃ g ∈ OmegaV K A Q, g u = α • u := by
      intro u hu hu0 α hα
      obtain ⟨w0, hw0⟩ : ∃ w0, B u w0 ≠ 0 := by by_contra h; push Not at h; exact hu (hQnd.1 u h)
      let f₁ := (B u w0)⁻¹ • w0
      have huf₁ : B u f₁ = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw0]
      let f := f₁ - Q f₁ • u
      have hf0 : Q f = 0 := by
        change Q (f₁ - Q f₁ • u) = 0
        rw [hQsub, Q.map_smul (Q f₁) u, hu0, smul_zero, add_zero, (B f₁).map_smul, smul_eq_mul,
          hBsym f₁ u, huf₁]; ring
      have huf : B u f = 1 := by
        change B u (f₁ - Q f₁ • u) = 1
        rw [map_sub, huf₁, map_smul, smul_eq_mul, hBself u hu0, mul_zero, sub_zero]
      exact (hmk3 u f hu0 hf0 huf).1 α hα
    have hcase2 : ∀ u v : A, u ≠ 0 → Q u = 0 → v ≠ 0 → Q v = 0 → B u v ≠ 0 → ∃ g ∈ OmegaV K A Q, g u = v := by
      intro u v hu hu0 hv hv0 huv
      let v' := (B u v)⁻¹ • v
      have hv'0 : Q v' = 0 := by rw [QuadraticMap.map_smul, hv0, smul_zero]
      have huv' : B u v' = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ huv]
      obtain ⟨g₁, hg₁, hg₁u⟩ := (hmk3 u v' hu0 hv'0 huv').2
      obtain ⟨g₂, hg₂, hg₂v'⟩ := hcase1 v' (fun h => hv ((smul_eq_zero.1 h).resolve_left (inv_ne_zero huv))) hv'0 (B u v) huv
      refine ⟨g₂ * g₁, (OmegaV K A Q).mul_mem hg₂ hg₁, ?_⟩
      rw [Perm.mul_apply, hg₁u, hg₂v', smul_smul, mul_inv_cancel₀ huv, one_smul]
    intro u hu v hv
    by_cases huv : B u v ≠ 0
    · exact hcase2 u v hu.1 hu.2 hv.1 hv.2 huv
    · push Not at huv
      by_cases hdep : ∃ α : K, v = α • u
      · obtain ⟨α, rfl⟩ := hdep; exact hcase1 u hu.1 hu.2 α fun h0 => hv.1 (by simp [h0])
      · let ev2 : A →ₗ[K] K × K :=
          { toFun := fun z => (B u z, B v z)
            map_add' := fun x y => Prod.ext (map_add _ x y) (map_add _ x y)
            map_smul' := fun c x => Prod.ext (map_smul _ c x) (map_smul _ c x) }
        have hsurj2 : Function.Surjective ev2 := by
          rw [← LinearMap.range_eq_top]; by_contra hne
          obtain ⟨ψ, hψ_ne, hψ_ker⟩ := ev2.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
          let c₁ := ψ (1, 0); let c₂ := ψ (0, 1)
          have hnz : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
            by_contra h0; push Not at h0; apply hψ_ne; apply LinearMap.ext; rintro ⟨a, b⟩
            have : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
            rw [this, map_add, map_smul, map_smul]; simp [c₁, c₂, h0.1, h0.2]
          have hlin : c₁ • u + c₂ • v = 0 := hQnd.1 _ fun z => by
            rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
            have h1 : ψ (ev2 z) = 0 := hψ_ker (LinearMap.mem_range_self ev2 z)
            have h2 : ev2 z = B u z • (1, 0) + B v z • (0, 1) := by ext <;> simp [ev2]
            rw [h2, map_add, map_smul, map_smul] at h1
            change c₁ * B u z + c₂ * B v z = 0
            simpa [c₁, c₂, mul_comm] using h1
          rcases hnz with hc₁ | hc₂
          · have hc₂' : c₂ ≠ 0 := fun h0 => by rw [h0, zero_smul, add_zero] at hlin; exact hu.1 ((smul_eq_zero.1 hlin).resolve_left hc₁)
            have h2 := congrArg (c₂⁻¹ • ·) (eq_neg_of_add_eq_zero_right hlin)
            rw [smul_smul, inv_mul_cancel₀ hc₂', one_smul, smul_neg, smul_smul, ← neg_smul] at h2
            exact hdep ⟨_, h2⟩
          · have h2 := congrArg (c₂⁻¹ • ·) (eq_neg_of_add_eq_zero_right hlin)
            rw [smul_smul, inv_mul_cancel₀ hc₂, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
            exact hdep ⟨_, h2⟩
        obtain ⟨z, hz⟩ := hsurj2 (1, 1)
        have huz : B u z = 1 := congrArg Prod.fst hz
        have hvz : B v z = 1 := congrArg Prod.snd hz
        let w := z - Q z • u
        have hw0 : Q w = 0 := by
          change Q (z - Q z • u) = 0
          rw [hQsub, QuadraticMap.map_smul, hu.2, smul_zero, add_zero, map_smul, smul_eq_mul,
            hBsym, huz]; ring
        have huw : B u w = 1 := by
          change B u (z - Q z • u) = 1
          rw [map_sub, map_smul, smul_eq_mul, hBself u hu.2, mul_zero, sub_zero, huz]
        have hvw : B v w = 1 := by
          have hvu : B v u = 0 := by rw [hBsym, huv]
          change B v (z - Q z • u) = 1
          rw [map_sub, map_smul, smul_eq_mul, hvu, mul_zero, sub_zero, hvz]
        have hw_nz : w ≠ 0 := fun h => one_ne_zero (by rw [h, map_zero] at huw; exact huw.symm)
        obtain ⟨g₁, hg₁, hg₁u⟩ := hcase2 u w hu.1 hu.2 hw_nz hw0 (by rw [huw]; exact one_ne_zero)
        obtain ⟨g₂, hg₂, hg₂w⟩ := hcase2 w v hw_nz hw0 hv.1 hv.2 (by rw [hBsym, hvw]; exact one_ne_zero)
        exact ⟨g₂ * g₁, (OmegaV K A Q).mul_mem hg₂ hg₁, by rw [Perm.mul_apply, hg₁u, hg₂w]⟩
  · intro a ha
    by_cases ha0 : Q a = 0
    · exact Or.inl ⟨ha, ha0⟩
    · right
      obtain ⟨w0, hw0⟩ : ∃ w0, B a w0 ≠ 0 := by by_contra h; push Not at h; exact ha (hQnd.1 a h)
      let w := (Q a * (B a w0)⁻¹) • w0
      have hBaw : B a w = Q a := by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
      obtain ⟨e, f, heS, hfS, he0, hf0, hef1⟩ :=
        c2_quad_hyp_in_perp Q hQnd {a, w} (by have := Finset.card_insert_le a {w}; simp at this; omega)
      have hae : B a e = 0 := heS a (by simp)
      have haf : B a f = 0 := hfS a (by simp)
      have hwe : B w e = 0 := heS w (by simp)
      have hwf : B w f = 0 := hfS w (by simp)
      let v₁ : A := w + (-Q w) • e + f
      let v₂ : A := a - v₁
      have hv₁0 : Q v₁ = 0 := by
        change Q (w + (-Q w) • e + f) = 0
        have hef1' : B e f = 1 := hef1
        simp only [hQadd, QuadraticMap.map_smul, he0, hf0, smul_zero, add_zero,
          map_smul, smul_eq_mul, hwe, map_add, LinearMap.add_apply, hwf,
          LinearMap.smul_apply, hef1']; ring
      have hBav₁ : B a v₁ = Q a := by
        change B a (w + (-Q w) • e + f) = Q a
        rw [map_add, map_add, hBaw, (B a).map_smul, smul_eq_mul, hae, haf]; ring
      have hv₂0 : Q v₂ = 0 := by change Q (a - v₁) = 0; rw [hQsub, hv₁0, hBav₁]; ring
      have hv₁_nz : v₁ ≠ 0 := fun h0 => (one_ne_zero (α := K)) (by
        have := congrArg (B e) h0
        have hef1' : B e f = 1 := hef1
        change B e (w + (-Q w) • e + f) = B e 0 at this
        rw [map_add, map_add, hBsym e w, hwe, (B e).map_smul, smul_eq_mul,
          hBself e he0, hef1', map_zero] at this
        simpa using this.symm)
      have hv₂_nz : v₂ ≠ 0 := fun h0 => (one_ne_zero (α := K)) (by
        have := congrArg (B e) h0
        have hef1' : B e f = 1 := hef1
        change B e (a - (w + (-Q w) • e + f)) = B e 0 at this
        rw [map_sub, hBsym e a, hae, map_add, map_add, hBsym e w, hwe, (B e).map_smul, smul_eq_mul,
          hBself e he0, hef1', map_zero] at this
        simpa using this.symm)
      exact ⟨v₁, ⟨hv₁_nz, hv₁0⟩, v₂, ⟨hv₂_nz, hv₂0⟩, add_sub_cancel _ _⟩
  · obtain ⟨e, f, _, _, he0, hf0, hef1⟩ := c2_quad_hyp_in_perp Q hQnd ∅ (by simp; omega)
    let W' : Submodule K A :=
      { carrier := {w : A | B e w = 0 ∧ B f w = 0}
        zero_mem' := ⟨map_zero _, map_zero _⟩
        add_mem' := fun ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [map_add, ha.2, hb.2, add_zero]⟩
        smul_mem' := fun c _ ha => ⟨by rw [map_smul, ha.1, smul_zero], by rw [map_smul, ha.2, smul_zero]⟩ }
    let ev : A →ₗ[K] K × K :=
      { toFun := fun w => (B e w, B f w), map_add' := fun u v => Prod.ext (map_add _ u v) (map_add _ u v)
        map_smul' := fun c u => Prod.ext (map_smul _ c u) (map_smul _ c u) }
    have hW'_dim : a₀ - 2 ≤ Module.finrank K W' := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      rw [Module.finrank_fin_fun, show LinearMap.ker ev = W' by ext w; simp [W', ev]] at h1
      have h2 : Module.finrank K (LinearMap.range ev) ≤ 2 :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_prod, Module.finrank_self])
      omega
    let mkV : W' → {v : A // v ≠ 0 ∧ Q v = 0} := fun x =>
      ⟨(-Q x.1) • e + f + x.1,
        ⟨fun h0 => (one_ne_zero (α := K)) (by
          have := congrArg (B e) h0
          rw [map_add, map_add, map_smul, smul_eq_mul, hBself e he0, hef1, x.2.1, map_zero] at this
          simpa using this.symm),
         by have hx1 : B e x.1 = 0 := x.2.1; have hx2 : B f x.1 = 0 := x.2.2; have hef1' : B e f = 1 := hef1
            simp only [hQadd, QuadraticMap.map_smul, he0, hf0, smul_zero, zero_add,
              map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
              hef1', hx1, hx2]; ring⟩⟩
    have hmk_inj : Function.Injective mkV := fun x₁ x₂ h => by
      have hv := congrArg Subtype.val h
      have hq : Q x₁.1 = Q x₂.1 := by
        have := congrArg (B f) hv
        rw [map_add, map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hBsym, hef1, hBself f hf0, x₁.2.2, x₂.2.2] at this
        linear_combination -this
      dsimp only [mkV] at hv
      rw [hq] at hv; exact Subtype.ext (add_left_cancel hv)
    have hle := Nat.card_le_card_of_injective mkV hmk_inj
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K) (V := W'), hQcard] at hle
    exact (Nat.pow_le_pow_right (by omega) hW'_dim).trans hle
  · intro v₁ hv₁ v₂ hv₂ _
    have hc := hSA_count {v₁, v₂} (by have := Finset.card_insert_le v₁ {v₂}; simp at this; omega)
    let T := {v : A // (∀ s ∈ ({v₁, v₂} : Finset A), B s v = 0) ∧ Q v = 0 ∧ v ≠ 0}
    let bad : Finset T := Finset.univ.filter fun x => x.1 = v₁ ∨ x.1 = v₂
    have hbad_le : bad.card ≤ 2 := by
      have hsub : bad.image Subtype.val ⊆ {v₁, v₂} := fun x hx => by
        rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩; simpa using (Finset.mem_filter.1 hy).2
      rw [← Finset.card_image_of_injective bad Subtype.val_injective]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    let good : Finset T := Finset.univ \ bad
    have hgood_ge : (p ^ dQ) ^ (a₀ - 4) ≤ good.card := by
      have h1 : good.card + bad.card = Fintype.card T := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad); simpa [good] using this
      change (p ^ dQ) ^ (a₀ - 4) + 2 ≤ Nat.card T at hc
      rw [Nat.card_eq_fintype_card] at hc; omega
    refine hgood_ge.trans ?_
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
    let Target := {v : A // (v ≠ 0 ∧ Q v = 0) ∧ (v - v₁ ≠ 0 ∧ Q (v - v₁) = 0) ∧ (v - v₂ ≠ 0 ∧ Q (v - v₂) = 0)}
    let fEmb : good → Target := fun x => ⟨x.1.1, by
      have hx := x.1.2
      have hnb : x.1.1 ≠ v₁ ∧ x.1.1 ≠ v₂ := by simpa [bad, not_or] using (Finset.mem_sdiff.1 x.2).2
      have hv₁x : B x.1.1 v₁ = 0 := by rw [hBsym]; exact hx.1 v₁ (by simp)
      have hv₂x : B x.1.1 v₂ = 0 := by rw [hBsym]; exact hx.1 v₂ (by simp)
      exact ⟨⟨hx.2.2, hx.2.1⟩, ⟨sub_ne_zero.2 hnb.1, by rw [hQsub, hx.2.1, hv₁.2, hv₁x]; ring⟩,
        ⟨sub_ne_zero.2 hnb.2, by rw [hQsub, hx.2.1, hv₂.2, hv₂x]; ring⟩⟩⟩
    exact Fintype.card_le_of_injective fEmb (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : Target => z.1) h)))

/-! ### `G''`-irreducibility on `B` from `IsPreprimitive` -/

/-- If `G = GalLab f ℓ` is primitive (`IsPreprimitive G (Fin n)`) and acts as `V ⋊ G''` on
`V = A ⊗_{K_q} B`, then `G''` acts irreducibly on `B` (`∀ W₀ : Submodule K_q B` invariant under
all `gB` factors of `G''`, `W₀ = ⊥ ∨ W₀ = ⊤`). -/
lemma c2_G''_irred_on_B {n p f₀ dQ a₀ b : ℕ} [Fact p.Prime] (ha0 : 1 ≤ a₀) (hb : 2 ≤ b)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {G : Subgroup (Perm (Fin n))} (hPrim : IsPreprimitive G (Fin n))
    (τ : Fin n ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)))
    {G'' : Subgroup (Perm (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)))}
    (hG_trans : ∀ t, τ.symm.permCongr (Equiv.addLeft t) ∈ G)
    (hG_lin : ∀ g ∈ G, ∃ g'' ∈ G'', ∀ x : Fin n, τ (g x) = g'' (τ x) + τ (g (τ.symm 0)))
    (hG''_add : letI := alg; ∀ g'' ∈ G'', ∀ u v, (g'' : Perm _) (u + v) = g'' u + g'' v)
    (hG''_split : letI := alg; ∀ g'' ∈ G'', ∃ (gA : Perm (Fin a₀ → GaloisField p dQ))
      (gB : Perm (Fin b → GaloisField p f₀)),
      ∀ u w, (g'' : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    (W₀ : Submodule (GaloisField p f₀) (Fin b → GaloisField p f₀))
    (hW_inv : ∀ g'' ∈ G'', ∀ (gA : Perm (Fin a₀ → GaloisField p dQ))
      (gB : Perm (Fin b → GaloisField p f₀)),
      (letI := alg; ∀ u w, (g'' : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) →
      ∀ w ∈ W₀, gB w ∈ W₀) :
    W₀ = ⊥ ∨ W₀ = ⊤ := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q; let V := TensorProduct K_q A B
  let U₀ : Submodule K_q V := LinearMap.range (TensorProduct.map (LinearMap.id : A →ₗ[K_q] A) W₀.subtype)
  have hU₀_inv : ∀ g'' ∈ G'', ∀ t ∈ U₀, (g'' : Perm V) t ∈ U₀ := fun g'' hg'' t ht => by
    obtain ⟨gA, gB, htm⟩ := hG''_split g'' hg''
    rcases ht with ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero =>
      have hg0 : (g'' : Perm V) 0 = 0 := by
        have h0 := hG''_add g'' hg'' 0 0; rw [add_zero] at h0
        exact add_left_cancel (a := (g'' : Perm V) 0) (by rw [add_zero]; exact h0.symm)
      rw [map_zero, hg0]; exact U₀.zero_mem
    | tmul u w =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply, htm]
      exact ⟨gA u ⊗ₜ[K_q] ⟨gB w.1, hW_inv g'' hg'' gA gB htm w.1 w.2⟩, rfl⟩
    | add z₁ z₂ ih₁ ih₂ => rw [map_add, hG''_add g'' hg'']; exact U₀.add_mem ih₁ ih₂
  let Blk : Set (Fin n) := τ ⁻¹' (U₀ : Set V)
  have hBlk : MulAction.IsBlock G Blk := by
    rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
    intro g
    obtain ⟨g'', hg'', hgx⟩ := hG_lin g.1 g.2
    let t0 : V := τ (g.1 (τ.symm 0))
    by_cases ht0 : t0 ∈ U₀
    · left
      ext x; simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, SetLike.mem_coe, Blk]
      have hg_inv_eq : ∀ y : Fin n, τ (g.1⁻¹ y) = g''⁻¹ (τ y - t0) := fun y =>
        g''.injective (by
          have h1 := hgx (g.1⁻¹ y)
          rw [Perm.inv_def, Equiv.apply_symm_apply] at h1
          have h2 : g'' (g''⁻¹ (τ y - t0)) = τ y - t0 := by rw [Perm.inv_def, Equiv.apply_symm_apply]
          rw [h2]; exact eq_sub_of_add_eq h1.symm)
      change τ (g.1⁻¹ x) ∈ U₀ ↔ τ x ∈ U₀
      rw [hg_inv_eq]
      constructor
      · intro h
        have h1 : g'' (g''⁻¹ (τ x - t0)) ∈ U₀ := hU₀_inv g'' hg'' _ h
        rw [Perm.inv_def, Equiv.apply_symm_apply] at h1
        simpa using U₀.add_mem h1 ht0
      · intro h
        have hsub : τ x - t0 ∈ U₀ := U₀.sub_mem h ht0
        exact hU₀_inv g''⁻¹ (G''.inv_mem hg'') _ hsub
    · right
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases hx1 with ⟨y, hy, rfl⟩
      have h1 : τ (g.1 y) = g'' (τ y) + t0 := hgx y
      have h2 : g'' (τ y) ∈ U₀ := hU₀_inv g'' hg'' (τ y) hy
      have h3 : g'' (τ y) + t0 ∈ U₀ := h1 ▸ hx2
      exact ht0 (by simpa using U₀.sub_mem h3 h2)
  rcases hPrim.isTrivialBlock_of_isBlock hBlk with hsub | huniv
  · left; rw [Submodule.eq_bot_iff]; intro w hw
    by_contra hw0
    let e0 : A := Pi.single ⟨0, by omega⟩ 1
    have ht_nz : e0 ⊗ₜ[K_q] w ≠ 0 := by
      intro h0
      have h1 := congrArg (fun t => (c2MatTensorEquiv (K_q := K_q) (K_Q := K_Q) a₀ b).symm t ⟨0, by omega⟩) h0
      have h2 : ∀ m : Fin b, algebraMap K_q K_Q (w m) * e0 ⟨0, by omega⟩ = 0 := fun m => by
        have hm := congrFun h1 m
        rw [c2MatTensorEquiv_symm_tmul, map_zero] at hm
        exact hm
      exact hw0 (funext fun m => by
        have hm := h2 m
        simp only [e0, Pi.single_eq_same, mul_one] at hm
        exact (map_eq_zero_iff (algebraMap K_q K_Q) (RingHom.injective _)).1 hm)
    have hmem0 : τ.symm 0 ∈ Blk := by simp [Blk]
    have hmem1 : τ.symm (e0 ⊗ₜ[K_q] w) ∈ Blk := by
      simp only [Blk, Set.mem_preimage, SetLike.mem_coe, Equiv.apply_symm_apply]
      exact ⟨e0 ⊗ₜ[K_q] ⟨w, hw⟩, rfl⟩
    exact ht_nz (by simpa using congrArg τ (hsub hmem1 hmem0))
  · right; rw [eq_top_iff]; intro w _
    let e0 : A := Pi.single ⟨0, by omega⟩ 1
    have hmem : e0 ⊗ₜ[K_q] w ∈ U₀ := by
      have : τ.symm (e0 ⊗ₜ[K_q] w) ∈ Blk := by rw [huniv]; trivial
      simpa [Blk] using this
    rcases hmem with ⟨z, hz⟩
    have hφ : ∃ φ : K_Q →ₗ[K_q] K_q, φ 1 = 1 := by
      obtain ⟨s, hs⟩ := Submodule.exists_isCompl (Submodule.span K_q ({(1 : K_Q)} : Set K_Q))
      let p1 : K_Q →ₗ[K_q] Submodule.span K_q ({(1 : K_Q)} : Set K_Q) := Submodule.linearProjOfIsCompl _ s hs
      let coord1 : Submodule.span K_q ({(1 : K_Q)} : Set K_Q) →ₗ[K_q] K_q :=
        { toFun := fun x => (Submodule.mem_span_singleton.1 x.2).choose
          map_add' := fun x y => by
            have hx := (Submodule.mem_span_singleton.1 x.2).choose_spec
            have hy := (Submodule.mem_span_singleton.1 y.2).choose_spec
            have hxy := (Submodule.mem_span_singleton.1 (x + y).2).choose_spec
            have heq : ((Submodule.mem_span_singleton.1 (x + y).2).choose -
                ((Submodule.mem_span_singleton.1 x.2).choose + (Submodule.mem_span_singleton.1 y.2).choose)) • (1 : K_Q) = 0 := by
              rw [sub_smul, add_smul, hxy, hx, hy, Submodule.coe_add, sub_self]
            exact sub_eq_zero.1 ((smul_eq_zero.1 heq).resolve_right one_ne_zero)
          map_smul' := fun c x => by
            have hx := (Submodule.mem_span_singleton.1 x.2).choose_spec
            have hcx := (Submodule.mem_span_singleton.1 (c • x).2).choose_spec
            have heq : ((Submodule.mem_span_singleton.1 (c • x).2).choose -
                c * (Submodule.mem_span_singleton.1 x.2).choose) • (1 : K_Q) = 0 := by
              rw [sub_smul, mul_smul, hcx, hx, Submodule.coe_smul, sub_self]
            exact sub_eq_zero.1 ((smul_eq_zero.1 heq).resolve_right one_ne_zero) }
      refine ⟨coord1.comp p1, ?_⟩
      have h1 : p1 1 = ⟨1, Submodule.subset_span (R := K_q) (Set.mem_singleton (1 : K_Q))⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hs ⟨1, Submodule.subset_span (R := K_q) (Set.mem_singleton (1 : K_Q))⟩
      change coord1 (p1 1) = 1; rw [h1]
      have h1mem : (1 : K_Q) ∈ Submodule.span K_q ({(1 : K_Q)} : Set K_Q) :=
        Submodule.subset_span (Set.mem_singleton (1 : K_Q))
      have hc := (Submodule.mem_span_singleton.1 h1mem).choose_spec
      have heq : ((Submodule.mem_span_singleton.1 h1mem).choose - 1) • (1 : K_Q) = 0 := by
        rw [sub_smul, one_smul, hc, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 heq).resolve_right one_ne_zero)
    obtain ⟨φ, hφ1⟩ := hφ
    let ev0 : V →ₗ[K_q] B := TensorProduct.lift (LinearMap.mk₂ K_q (fun u b => φ (u ⟨0, by omega⟩) • b)
      (fun u₁ u₂ b => by simp only [A, Pi.add_apply, map_add, add_smul])
      (fun c u b => by simp only [A, Pi.smul_apply, map_smul, smul_eq_mul, mul_smul])
      (fun u b₁ b₂ => by simp only [smul_add])
      (fun c u b => smul_comm (φ (u ⟨0, by omega⟩)) c b))
    have hev_all : ∀ z', ev0 (TensorProduct.map (LinearMap.id : A →ₗ[K_q] A) W₀.subtype z') ∈ W₀ := fun z' => by
      induction z' using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact W₀.zero_mem
      | tmul u w' =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply, ev0,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        exact W₀.smul_mem _ w'.2
      | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add]; exact W₀.add_mem ih₁ ih₂
    have hev_z := hev_all z
    rw [hz] at hev_z
    dsimp only [ev0] at hev_z
    rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply] at hev_z
    simpa [e0, hφ1] using hev_z

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompCoords

/-!
# Completeness of `c2SmallOrbitUnion` via Stabilizer Orbit Lower Bounds

Proves:
1. `c2_stabX_orbit_card_ge`: for all 4 classical groups (`SL`, `Sp`, `SU`, `Ω`) and any
   `v₁ ∈ SA.SA` and `u ∈ A \ (K_Q • v₁)`, the `Stab_X(v₁)`-orbit of `u` has size
   `≥ Q^(a₀ - 1) - Q` (`SL`), `≥ Q^(a₀ - 3)` (`Sp`), `≥ Q^(a₀ - 4)` (`SU`), `≥ Q^(a₀ - 6)` (`Ω`).
2. `c2SmallOrbitUnion_complete`: exact characterization of `c2SmallOrbitUnion` as `((K_Q • v₁) ⊗ B) \ {0}`
   with `s1` as head element, and its intersection with any slice `A ⊗ w_m` as `(K_Q • v₁) ⊗ w_m`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Classical stabilizer orbit lower bounds -/

/-- `Stab_{SL(A)}(v₁)` moves any `u ∉ K_Q • v₁` to at least `Q^(a₀ - 1)` distinct vectors. -/
lemma c2_stabSL_orbit_ge {p dQ a₀ : ℕ} [hp : Fact p.Prime] (hdQ : 1 ≤ dQ) (ha0 : 3 ≤ a₀)
    {v₁ u : Fin a₀ → GaloisField p dQ} (hv₁ : v₁ ≠ 0) (hu : ∀ c : GaloisField p dQ, u ≠ c • v₁) :
    let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
    (p ^ dQ) ^ (a₀ - 2) ≤ Nat.card (MulAction.orbit (MulAction.stabilizer (SLV K_Q A) v₁) u) := by
  classical
  let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hQcard : Fintype.card K_Q = p ^ dQ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  -- Pick linear functional `φ : A →ₗ[K_Q] K_Q` with `φ v₁ = 0` and `φ u = 1`!
  have hind : LinearIndependent K_Q (![v₁, u] : Fin 2 → A) := by
    rw [Fintype.linearIndependent_iff]; intro g hsum
    have hsum' : g 0 • v₁ + g 1 • u = 0 := by simpa [Fin.sum_univ_two] using hsum
    have hg1 : g 1 = 0 := by
      by_contra h1; apply hu (-(g 1)⁻¹ * g 0)
      have h2 := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum')
      rw [inv_smul_smul₀ h1, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2; exact h2
    rw [hg1, zero_smul, add_zero] at hsum'
    have hg0 : g 0 = 0 := (smul_eq_zero.1 hsum').resolve_right hv₁
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  obtain ⟨φs, hφs⟩ := c2_tensor_exists_proj (A := K_Q) hind
  let φ : A →ₗ[K_Q] K_Q := φs 1
  have hφ_v1 : φ v₁ = 0 := by simpa [φ] using hφs 1 0
  have hφ_u : φ u = 1 := by simpa [φ] using hφs 1 1
  -- For EVERY `y ∈ ker φ` (card `Q^(a₀ - 1)`), the transvection `T_y(x) = x + φ x • y` is in `SLV` and fixes `v₁`,
  -- mapping `u ↦ u + y`!
  let T (y : LinearMap.ker φ) : A ≃ₗ[K_Q] A :=
    { toFun := fun x => x + φ x • y.1
      invFun := fun x => x - φ x • y.1
      map_add' := fun x₁ x₂ => by rw [map_add, add_smul]; abel
      map_smul' := fun c x => by simp [map_smul, smul_add, smul_smul]
      left_inv := fun x => by simp [map_add, map_smul, y.2]
      right_inv := fun x => by simp [map_sub, map_smul, y.2] }
  have hT_det : ∀ y : LinearMap.ker φ, LinearEquiv.det (T y) = 1 := fun y => by
    apply Units.ext
    rw [LinearEquiv.coe_det, Units.val_one]
    by_cases hy0 : y.1 = 0
    · have h1 : (T y).toLinearMap = LinearMap.id := LinearMap.ext fun x => by simp [T, hy0]
      rw [h1, LinearMap.det_id]
    · -- `T y = id + φ ⊗ y` with `φ y = 0` is a transvection: transpose of matrix in `[u, bW']` is upper-triangular with 1s on diagonal!
      let W := LinearMap.ker φ
      have hW_fin : Module.finrank K_Q W = a₀ - 1 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker φ
        have hrg : LinearMap.range φ = ⊤ := eq_top_iff.2 fun c _ => ⟨c • u, by simp [map_smul, hφ_u]⟩
        rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
        dsimp only [W, K_Q, A] at h1 ⊢; omega
      let bW := Module.Basis.ofVectorSpace K_Q W
      let eW : Module.Basis.ofVectorSpaceIndex K_Q W ≃ Fin (a₀ - 1) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Module.finrank_eq_card_basis bW, hW_fin])
      let bW' : Module.Basis (Fin (a₀ - 1)) K_Q W := bW.reindex eW
      let basVec : Fin a₀ → A := fun i =>
        if h0 : i.1 = 0 then u else (bW' ⟨i.1 - 1, by omega⟩).1
      have hbas_ind : LinearIndependent K_Q basVec := by
        rw [Fintype.linearIndependent_iff]; intro g hsum
        have hφ_sum := congrArg φ hsum
        rw [map_sum, map_zero] at hφ_sum
        have hterm : ∀ i : Fin a₀, φ (g i • basVec i) = if i.1 = 0 then g i else 0 := fun i => by
          rw [map_smul]; dsimp only [basVec]; split_ifs with h0
          · rw [hφ_u, smul_eq_mul, mul_one]
          · rw [(bW' ⟨i.1 - 1, by omega⟩).2, smul_eq_mul, mul_zero]
        simp_rw [hterm] at hφ_sum
        have hg0 : g ⟨0, by omega⟩ = 0 := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => if_neg (fun h => hi (Fin.ext h)))
            (fun h => absurd (Finset.mem_univ _) h)] at hφ_sum
          simpa using hφ_sum
        have hsumW : ∑ j : Fin (a₀ - 1), g ⟨j.1 + 1, by omega⟩ • bW' j = 0 := by
          apply Subtype.ext; rw [Submodule.coe_sum, Submodule.coe_zero]
          have hsplit : ∑ i : Fin a₀, g i • basVec i =
              g ⟨0, by omega⟩ • u + ∑ j : Fin (a₀ - 1), g ⟨j.1 + 1, by omega⟩ • (bW' j).1 := by
            let e0 : Fin (a₀ - 1 + 1) ≃ Fin a₀ := finCongr (by omega)
            rw [← Fintype.sum_equiv e0 (fun k => g (e0 k) • basVec (e0 k)) _ (fun _ => rfl), Fin.sum_univ_succ]
            exact congrArg₂ (· + ·)
              (by
                have h0' : e0 0 = (⟨0, by omega⟩ : Fin a₀) := Fin.ext rfl
                rw [h0']
                simp [basVec])
              (Finset.sum_congr rfl fun j _ => by
                have hj : e0 j.succ = (⟨j.1 + 1, by omega⟩ : Fin a₀) := Fin.ext rfl
                rw [hj]
                simp [basVec])
          rw [hsplit, hg0, zero_smul, zero_add] at hsum
          simpa only [Submodule.coe_smul] using hsum
        have hgrest := (Fintype.linearIndependent_iff.1 bW'.linearIndependent) _ hsumW
        intro i; have hi2 : i.1 < a₀ := i.2
        by_cases h0 : i.1 = 0
        · exact (show i = ⟨0, by omega⟩ from Fin.ext h0) ▸ hg0
        · have hi_lt : i.1 - 1 < a₀ - 1 := by omega
          have hi_eq : i = ⟨(i.1 - 1) + 1, by omega⟩ := by
            apply Fin.ext
            simp only [Fin.val_mk]
            omega
          exact hi_eq ▸ hgrest ⟨i.1 - 1, hi_lt⟩
      let bas : Module.Basis (Fin a₀) K_Q A := Module.Basis.mk hbas_ind
        (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hbas_ind, Fintype.card_fin, Module.finrank_fin_fun])).ge
      have hmat_tri : (LinearMap.toMatrix bas bas (T y).toLinearMap).transpose.BlockTriangular id := by
        intro i j hij
        have hji : j < i := hij
        rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
        have hi0 : i.1 ≠ 0 := by have := Fin.lt_def.1 hji; omega
        have hi2 : i.1 < a₀ := i.2
        have hTy_i : (T y).toLinearMap (bas i) = bas i := by
          have hbi : bas i = (bW' ⟨i.1 - 1, by omega⟩).1 := by simp [bas, Module.Basis.coe_mk, basVec, hi0]
          change bas i + φ (bas i) • y.1 = bas i
          rw [hbi, (bW' ⟨i.1 - 1, by omega⟩).2, zero_smul, add_zero]
        rw [hTy_i, bas.repr_self, Finsupp.single_apply, if_neg (ne_of_gt hji)]
      have hmat_diag : ∀ i : Fin a₀, ((LinearMap.toMatrix bas bas (T y).toLinearMap).transpose) i i = 1 := fun i => by
        rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
        by_cases hi0 : i.1 = 0
        · have hbu : bas i = u := by simp [bas, Module.Basis.coe_mk, basVec, hi0]
          have hTy_0 : (T y).toLinearMap (bas i) = bas i + y.1 := by
            change bas i + φ (bas i) • y.1 = bas i + y.1; rw [hbu, hφ_u, one_smul]
          rw [hTy_0, map_add, bas.repr_self, Finsupp.add_apply, Finsupp.single_eq_same]
          have hy_coord0 : bas.repr y.1 i = 0 := by
            have h1 := congrArg φ (bas.sum_repr y.1)
            rw [y.2, map_sum] at h1
            have ht : ∀ k : Fin a₀, φ (bas.repr y.1 k • bas k) = if k = i then bas.repr y.1 k else 0 := fun k => by
              rw [map_smul]
              by_cases hk0 : k.1 = 0
              · have hki : k = i := Fin.ext (by omega)
                rw [if_pos hki, show bas k = u by simp [bas, Module.Basis.coe_mk, basVec, hk0], hφ_u, smul_eq_mul, mul_one]
              · have hk2 : k.1 < a₀ := k.2
                rw [if_neg (fun h => hk0 (by rw [h]; exact hi0)),
                  show bas k = (bW' ⟨k.1 - 1, by omega⟩).1 by simp [bas, Module.Basis.coe_mk, basVec, hk0],
                  (bW' ⟨k.1 - 1, by omega⟩).2, smul_eq_mul, mul_zero]
            simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
            exact h1
          simp [hy_coord0]
        · have hi2 : i.1 < a₀ := i.2
          have hTy_i : (T y).toLinearMap (bas i) = bas i := by
            have hbi : bas i = (bW' ⟨i.1 - 1, by omega⟩).1 := by simp [bas, Module.Basis.coe_mk, basVec, hi0]
            change bas i + φ (bas i) • y.1 = bas i; rw [hbi, (bW' ⟨i.1 - 1, by omega⟩).2, zero_smul, add_zero]
          rw [hTy_i, bas.repr_self, Finsupp.single_eq_same]
      rw [← LinearMap.det_toMatrix bas, ← Matrix.det_transpose, Matrix.det_of_upperTriangular hmat_tri]
      exact Finset.prod_eq_one fun i _ => hmat_diag i
  -- Map `y : ker φ ↦ (T y) u = u + y` into `MulAction.orbit (stabilizer (SLV K_Q A) v₁) u` (injective!)
  let emb : LinearMap.ker φ → MulAction.orbit (MulAction.stabilizer (SLV K_Q A) v₁) u :=
    fun y => ⟨u + y.1, ⟨⟨(T y).toEquiv, ⟨T y, hT_det y, rfl⟩⟩, by
      change (T y).toEquiv v₁ = v₁; simp [T, hφ_v1]⟩, by
      change (T y).toEquiv u = u + y.1; simp [T, hφ_u]⟩
  have hemb_inj : Function.Injective emb := fun y₁ y₂ h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  have hker_card : Nat.card (LinearMap.ker φ) = (p ^ dQ) ^ (a₀ - 1) := by
    have hfr : Module.finrank K_Q (LinearMap.ker φ) = a₀ - 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have hrg : LinearMap.range φ = ⊤ := eq_top_iff.2 fun c _ => ⟨c • u, by simp [map_smul, hφ_u]⟩
      rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
      dsimp only [K_Q, A] at h1 ⊢; omega
    rw [Module.natCard_eq_pow_finrank (K := K_Q), hfr, Nat.card_eq_fintype_card, hQcard]
  haveI : Finite A := inferInstance
  haveI : Finite (MulAction.orbit (MulAction.stabilizer (SLV K_Q A) v₁) u) := inferInstance
  have hle := Nat.card_le_card_of_injective emb hemb_inj
  rw [hker_card] at hle
  exact le_trans (Nat.pow_le_pow_right (Nat.pow_pos hp.out.pos) (by omega)) hle

/-- `Stab_{Sp(A, B)}(v₁)` moves any `u ∉ K_Q • v₁` to at least `Q^(a₀ - 3)` distinct vectors. -/
lemma c2_stabSp_orbit_ge {p dQ a₀ : ℕ} [hp : Fact p.Prime] (hdQ : 1 ≤ dQ) (ha0 : 6 ≤ a₀)
    {B : LinearMap.BilinForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)}
    (hBalt : B.IsAlt) (hBnd : B.Nondegenerate)
    {v₁ u : Fin a₀ → GaloisField p dQ} (hv₁ : v₁ ≠ 0) (hu : ∀ c : GaloisField p dQ, u ≠ c • v₁) :
    let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
    (p ^ dQ) ^ (a₀ - 3) ≤ Nat.card (MulAction.orbit (MulAction.stabilizer (Sp K_Q A B) v₁) u) := by
  classical
  let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hQcard : Fintype.card K_Q = p ^ dQ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hBskew : ∀ x y : A, B x y = -B y x := fun x y => by
    have := hBalt (x + y); simp only [map_add, LinearMap.add_apply, hBalt x, hBalt y, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  -- Symplectic Eichler map `E e y (x) = x + B x y • e + B x e • y` for `B e y = 0` is in `Sp K_Q A B`!
  let sympE (e y : A) (hey : B e y = 0) : A ≃ₗ[K_Q] A :=
    { toFun := fun x => x + B x y • e + B x e • y
      invFun := fun x => x - B x y • e - B x e • y
      map_add' := fun x₁ x₂ => by simp only [map_add, LinearMap.add_apply, add_smul]; abel
      map_smul' := fun c x => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      left_inv := fun x => by
        have hye : B y e = 0 := by rw [hBskew, hey, neg_zero]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hBalt e, hBalt y, hey, hye,
          mul_zero, add_zero, zero_add, smul_eq_mul]; abel
      right_inv := fun x => by
        have hye : B y e = 0 := by rw [hBskew, hey, neg_zero]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hBalt e, hBalt y, hey, hye,
          mul_zero, sub_zero, smul_eq_mul]; abel }
  have hsympE_in : ∀ (e y : A) (hey : B e y = 0), (sympE e y hey).toEquiv ∈ Sp K_Q A B := fun e y hey => by
    have hye : B y e = 0 := by rw [hBskew, hey, neg_zero]
    refine ⟨sympE e y hey, fun x₁ x₂ => ?_, rfl⟩
    simp only [sympE, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, hBalt e, hBalt y, hey, hye, smul_eq_mul, mul_zero, add_zero, zero_add]
    have h1 : B e x₂ = -B x₂ e := hBskew e x₂
    have h2 : B y x₂ = -B x₂ y := hBskew y x₂
    rw [h1, h2]; ring
  haveI : Finite A := inferInstance
  haveI : Finite (MulAction.orbit (MulAction.stabilizer (Sp K_Q A B) v₁) u) := inferInstance
  by_cases hBu : B u v₁ ≠ 0
  · -- Case 1: `B u v₁ ≠ 0`. Take `e := v₁` and `y ∈ ker (B v₁)` (`dim = a₀ - 1`), modulo `K_Q • v₁` (`dim = a₀ - 2`)!
    let W := LinearMap.ker (B v₁)
    let L : Submodule K_Q W := Submodule.span K_Q ({⟨v₁, hBalt v₁⟩} : Set W)
    obtain ⟨U, hLU⟩ := Submodule.exists_isCompl L
    have hU_card : Nat.card U = (p ^ dQ) ^ (a₀ - 2) := by
      have hW_fr : Module.finrank K_Q W = a₀ - 1 := by
        have hBu' : B v₁ u ≠ 0 := fun h => hBu (by rw [hBskew, h, neg_zero])
        have h1 := LinearMap.finrank_range_add_finrank_ker (B v₁)
        have hrg : LinearMap.range (B v₁) = ⊤ := eq_top_iff.2 fun c _ =>
          ⟨(c * (B v₁ u)⁻¹) • u, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hBu']⟩
        rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
        dsimp only [W, K_Q, A] at h1 ⊢; omega
      have hL_fr : Module.finrank K_Q L = 1 := finrank_span_singleton (fun h => hv₁ (congrArg Subtype.val h))
      have hsum := Submodule.finrank_add_eq_of_isCompl hLU
      have hU_fr : Module.finrank K_Q U = a₀ - 2 := by omega
      rw [Module.natCard_eq_pow_finrank (K := K_Q), hU_fr, Nat.card_eq_fintype_card, hQcard]
    let emb : U → MulAction.orbit (MulAction.stabilizer (Sp K_Q A B) v₁) u := fun y =>
      have hy0 : B v₁ y.1.1 = 0 := y.1.2
      ⟨sympE v₁ y.1.1 hy0 u, ⟨⟨(sympE v₁ y.1.1 hy0).toEquiv, hsympE_in v₁ y.1.1 hy0⟩, by
        change v₁ + B v₁ y.1.1 • v₁ + B v₁ v₁ • y.1.1 = v₁; rw [hy0, hBalt v₁]; simp⟩, rfl⟩
    have hemb_inj : Function.Injective emb := fun y₁ y₂ h => by
      have heq : B u y₁.1.1 • v₁ + B u v₁ • y₁.1.1 = B u y₂.1.1 • v₁ + B u v₁ • y₂.1.1 := by
        have h1 := congrArg Subtype.val h; change u + _ + _ = u + _ + _ at h1
        rw [add_assoc, add_assoc] at h1; exact add_left_cancel h1
      have hdiff : B u v₁ • (y₁.1.1 - y₂.1.1) = (B u y₂.1.1 - B u y₁.1.1) • v₁ := by
        rw [smul_sub, sub_smul]
        exact sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm, heq, add_comm])
      have hinL : (y₁.1 - y₂.1 : W) ∈ L := Submodule.mem_span_singleton.2
        ⟨(B u v₁)⁻¹ * (B u y₂.1.1 - B u y₁.1.1), Subtype.ext (by
          change ((B u v₁)⁻¹ * (B u y₂.1.1 - B u y₁.1.1)) • v₁ = y₁.1.1 - y₂.1.1
          rw [mul_smul, ← hdiff, inv_smul_smul₀ hBu])⟩
      have hinU : (y₁.1 - y₂.1 : W) ∈ U := U.sub_mem y₁.2 y₂.2
      have h0 : (y₁.1 - y₂.1 : W) = 0 := by
        have := hLU.inf_eq_bot; rw [Submodule.eq_bot_iff] at this; exact this _ ⟨hinL, hinU⟩
      exact Subtype.ext (sub_eq_zero.1 h0)
    have hle := Nat.card_le_card_of_injective emb hemb_inj
    rw [hU_card] at hle
    exact le_trans (Nat.pow_le_pow_right (Nat.pow_pos hp.out.pos) (by omega)) hle
  · -- Case 2: `B u v₁ = 0`. Pick `e₂ ∈ ker (B v₁)` with `B u e₂ = 1`!
    push Not at hBu
    have he2_ex : ∃ e₂ : A, B v₁ e₂ = 0 ∧ B u e₂ = 1 := by
      have hne : LinearMap.ker (B v₁) ≠ LinearMap.ker (B u) := by
        intro heq
        -- Both functionals have the same kernel, so `B u = c • B v₁`, hence `B (u - c • v₁) = 0`, contradicting `hBnd`!
        obtain ⟨z, hz⟩ : ∃ z : A, B v₁ z ≠ 0 := by
          by_contra hall; push Not at hall; exact hv₁ (hBnd.1 v₁ hall)
        let c := B u z * (B v₁ z)⁻¹
        have hker_sub : ∀ x : A, B (u - c • v₁) x = 0 := fun x => by
          let w := x - (B v₁ x * (B v₁ z)⁻¹) • z
          have hw : w ∈ LinearMap.ker (B v₁) := by
            change B v₁ (x - (B v₁ x * (B v₁ z)⁻¹) • z) = 0
            simp [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz]
          have hwu : B u w = 0 := by rw [heq] at hw; exact hw
          dsimp only [w] at hwu
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hwu ⊢
          have h1 : B u x = B v₁ x * (B v₁ z)⁻¹ * B u z := sub_eq_zero.1 hwu
          rw [h1]; dsimp only [c]; ring
        exact hu c (sub_eq_zero.1 (hBnd.1 _ hker_sub))
      have hex : ∃ w ∈ LinearMap.ker (B v₁), B u w ≠ 0 := by
        by_contra hall; push Not at hall
        have hle : LinearMap.ker (B v₁) ≤ LinearMap.ker (B u) := fun w hw => hall w hw
        have hfr1 : Module.finrank K_Q (LinearMap.ker (B v₁)) = a₀ - 1 := by
          obtain ⟨z, hz⟩ : ∃ z, B v₁ z ≠ 0 := by by_contra h; push Not at h; exact hv₁ (hBnd.1 v₁ h)
          have h1 := LinearMap.finrank_range_add_finrank_ker (B v₁)
          have hrg : LinearMap.range (B v₁) = ⊤ := eq_top_iff.2 fun c _ => ⟨(c * (B v₁ z)⁻¹) • z, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz]⟩
          rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
          dsimp only [K_Q, A] at h1 ⊢; omega
        have hfr2 : Module.finrank K_Q (LinearMap.ker (B u)) = a₀ - 1 := by
          have hu_nz : u ≠ 0 := fun h => hu 0 (by simp [h])
          obtain ⟨z, hz⟩ : ∃ z, B u z ≠ 0 := by by_contra h; push Not at h; exact hu_nz (hBnd.1 u h)
          have h1 := LinearMap.finrank_range_add_finrank_ker (B u)
          have hrg : LinearMap.range (B u) = ⊤ := eq_top_iff.2 fun c _ => ⟨(c * (B u z)⁻¹) • z, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz]⟩
          rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
          dsimp only [K_Q, A] at h1 ⊢; omega
        exact hne (Submodule.eq_of_le_of_finrank_eq hle (hfr1.trans hfr2.symm))
      obtain ⟨w, hw1, hwu⟩ := hex
      have hw1' : B v₁ w = 0 := hw1
      exact ⟨(B u w)⁻¹ • w, by simp [map_smul, smul_eq_mul, hw1'], by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hwu]⟩
    obtain ⟨e₂, hv1e2, hue2⟩ := he2_ex
    have he2_nz : e₂ ≠ 0 := fun h0 => one_ne_zero (by rw [h0, map_zero] at hue2; exact hue2.symm)
    -- Take `W := ker (B v₁) ⊓ ker (B e₂)` (`dim ≥ a₀ - 2`), complement `L := span {e₂}` (`dim 1`), so `dim U ≥ a₀ - 3`!
    let W := LinearMap.ker (B v₁) ⊓ LinearMap.ker (B e₂)
    let L : Submodule K_Q W := Submodule.span K_Q ({⟨e₂, ⟨hv1e2, hBalt e₂⟩⟩} : Set W)
    obtain ⟨U, hLU⟩ := Submodule.exists_isCompl L
    have hU_fr : a₀ - 3 ≤ Module.finrank K_Q U := by
      have hW_fr : a₀ - 2 ≤ Module.finrank K_Q W := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (B v₁)) (LinearMap.ker (B e₂))
        have hsup : Module.finrank K_Q (LinearMap.ker (B v₁) ⊔ LinearMap.ker (B e₂) : Submodule K_Q A) ≤ a₀ := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.ker (B v₁) ⊔ LinearMap.ker (B e₂))
        have hfr1 : Module.finrank K_Q (LinearMap.ker (B v₁)) = a₀ - 1 := by
          obtain ⟨z, hz⟩ : ∃ z, B v₁ z ≠ 0 := by by_contra h; push Not at h; exact hv₁ (hBnd.1 v₁ h)
          have h2 := LinearMap.finrank_range_add_finrank_ker (B v₁)
          have hrg : LinearMap.range (B v₁) = ⊤ := eq_top_iff.2 fun c _ => ⟨(c * (B v₁ z)⁻¹) • z, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz]⟩
          rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h2
          dsimp only [K_Q, A] at h2 ⊢; omega
        have hfr2 : Module.finrank K_Q (LinearMap.ker (B e₂)) = a₀ - 1 := by
          obtain ⟨z, hz⟩ : ∃ z, B e₂ z ≠ 0 := by by_contra h; push Not at h; exact he2_nz (hBnd.1 e₂ h)
          have h2 := LinearMap.finrank_range_add_finrank_ker (B e₂)
          have hrg : LinearMap.range (B e₂) = ⊤ := eq_top_iff.2 fun c _ => ⟨(c * (B e₂ z)⁻¹) • z, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz]⟩
          rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h2
          dsimp only [K_Q, A] at h2 ⊢; omega
        dsimp only [W, K_Q, A] at h1 hsup hfr1 hfr2 ⊢; omega
      have hL_fr : Module.finrank K_Q L = 1 := finrank_span_singleton (fun h => he2_nz (congrArg Subtype.val h))
      have hsum := Submodule.finrank_add_eq_of_isCompl hLU
      omega
    let emb : U → MulAction.orbit (MulAction.stabilizer (Sp K_Q A B) v₁) u := fun y =>
      have hy_e2 : B e₂ y.1.1 = 0 := y.1.2.2
      ⟨sympE e₂ y.1.1 hy_e2 u, ⟨⟨(sympE e₂ y.1.1 hy_e2).toEquiv, hsympE_in e₂ y.1.1 hy_e2⟩, by
        change v₁ + B v₁ y.1.1 • e₂ + B v₁ e₂ • y.1.1 = v₁; rw [y.1.2.1, hv1e2]; simp⟩, rfl⟩
    have hemb_inj : Function.Injective emb := fun y₁ y₂ h => by
      have heq : B u y₁.1.1 • e₂ + y₁.1.1 = B u y₂.1.1 • e₂ + y₂.1.1 := by
        have h1 := congrArg Subtype.val h
        change u + B u y₁.1.1 • e₂ + B u e₂ • y₁.1.1 = u + B u y₂.1.1 • e₂ + B u e₂ • y₂.1.1 at h1
        simp only [hue2, one_smul] at h1
        rw [add_assoc, add_assoc] at h1; exact add_left_cancel h1
      have hinL : (y₁.1 - y₂.1 : W) ∈ L := Submodule.mem_span_singleton.2
        ⟨B u y₂.1.1 - B u y₁.1.1, Subtype.ext (by
          change (B u y₂.1.1 - B u y₁.1.1) • e₂ = y₁.1.1 - y₂.1.1
          rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm y₁.1.1]
          exact heq.symm)⟩
      have hinU : (y₁.1 - y₂.1 : W) ∈ U := U.sub_mem y₁.2 y₂.2
      have h0 : (y₁.1 - y₂.1 : W) = 0 := by
        have := hLU.inf_eq_bot; rw [Submodule.eq_bot_iff] at this; exact this _ ⟨hinL, hinU⟩
      exact Subtype.ext (sub_eq_zero.1 h0)
    have hle := Nat.card_le_card_of_injective emb hemb_inj
    rw [Module.natCard_eq_pow_finrank (K := K_Q), Nat.card_eq_fintype_card, hQcard] at hle
    exact le_trans (Nat.pow_le_pow_right (Nat.pow_pos hp.out.pos) hU_fr) hle

set_option maxHeartbeats 400000 in
/-- `Stab_{SU(A, H)}(v₁)` (for isotropic `v₁ ≠ 0`) moves any `u ∉ K_Q • v₁` to at least `Q^(a₀ - 4)` distinct vectors. -/
lemma c2_stabSU_orbit_ge {p dQ f_u a₀ : ℕ} [hp : Fact p.Prime] (hdQ : 1 ≤ dQ) (h2f : dQ = 2 * f_u) (ha0 : 8 ≤ a₀)
    {σ₀ : GaloisField p dQ ≃+* GaloisField p dQ} (hσ_inv : σ₀.symm = σ₀) (hσ_ne : σ₀ ≠ RingEquiv.refl _)
    {H : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ}
    (hH : IsHermitianForm σ₀ H)
    {v₁ u : Fin a₀ → GaloisField p dQ} (hv₁ : v₁ ≠ 0) (hv₁_iso : H v₁ v₁ = 0)
    (hu : ∀ c : GaloisField p dQ, u ≠ c • v₁) :
    let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
    (p ^ dQ) ^ (a₀ - 4) ≤ Nat.card (MulAction.orbit (MulAction.stabilizer (SUV K_Q A H) v₁) u) := by
  classical
  let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hQcard : Fintype.card K_Q = p ^ dQ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hσ_idem : ∀ x : K_Q, σ₀ (σ₀ x) = x := fun x => by
    calc σ₀ (σ₀ x) = σ₀.symm (σ₀ x) := by rw [hσ_inv]
      _ = x := σ₀.symm_apply_apply x
  have hH_add_l : ∀ x₁ x₂ y, H (x₁ + x₂) y = H x₁ y + H x₂ y := fun x₁ x₂ y => by
    rw [hH.2.2.1 (x₁ + x₂) y, hH.1 y x₁ x₂, map_add, ← hH.2.2.1, ← hH.2.2.1]
  have hH_smul_l : ∀ c x y, H (c • x) y = σ₀ c * H x y := fun c x y => by
    rw [hH.2.2.1 (c • x) y, hH.2.1 c y x, map_mul, ← hH.2.2.1]
  have hH_zero_l : ∀ y, H 0 y = 0 := fun y => by have := hH_smul_l 0 0 y; simpa using this
  have hH_zero_r : ∀ x, H x 0 = 0 := fun x => by have := hH.2.1 0 x 0; simpa using this
  have hH_sum_r : ∀ (w : A) (s : Finset (Fin a₀)) (F : Fin a₀ → A), H w (∑ i ∈ s, F i) = ∑ i ∈ s, H w (F i) :=
    fun w s F => by
      induction s using Finset.induction_on with
      | empty => simp [hH_zero_r]
      | insert a s ha ih => simp [Finset.sum_insert ha, hH.1, ih]
  -- Trace surjectivity `Tr : K_Q → Fix(σ₀)`: for every `a ∈ K_Q` with `σ₀ a = a`, ∃ α, α + σ₀ α = a!
  have hTr_surj : ∀ a : K_Q, σ₀ a = a → ∃ α : K_Q, α + σ₀ α = a := fun a ha => by
    obtain ⟨t, ht⟩ : ∃ t : K_Q, σ₀ t ≠ t := by
      by_contra hall; push Not at hall; exact hσ_ne (RingEquiv.ext hall)
    by_cases htr : t + σ₀ t = 0
    · -- `char ≠ 2` if `t + σ₀ t = 0` and `σ₀ t ≠ t`, or `t + σ₀ t = 0` gives `σ₀ t = -t`:
      -- check `1 + σ₀ 1 = 2`: if `2 ≠ 0`, `α = 2⁻¹ * a` works! If `2 = 0`, then `σ₀ t = -t = t`, contradiction!
      have h2 : (2 : K_Q) ≠ 0 := fun h20 => ht (by
        have hneg : ∀ z : K_Q, -z = z := fun z => by
          have : z + z = 0 :=
            calc z + z = (2 : K_Q) * z := by ring
              _ = 0 := by rw [h20, zero_mul]
          exact (eq_neg_of_add_eq_zero_left this).symm
        have hst : σ₀ t = -t := eq_neg_of_add_eq_zero_right htr
        rw [hst, hneg t])
      refine ⟨(2 : K_Q)⁻¹ * a, ?_⟩
      rw [map_mul, ha, map_inv₀, map_ofNat, ← add_mul]
      have : (2 : K_Q)⁻¹ + (2 : K_Q)⁻¹ = 1 := by field_simp [h2]; ring
      rw [this, one_mul]
    · refine ⟨(t + σ₀ t)⁻¹ * t * a, ?_⟩
      have hfix_inv : σ₀ (t + σ₀ t) = t + σ₀ t := by rw [map_add, hσ_idem, add_comm]
      rw [map_mul, map_mul, map_inv₀, hfix_inv, ha]
      calc (t + σ₀ t)⁻¹ * t * a + (t + σ₀ t)⁻¹ * σ₀ t * a = (t + σ₀ t)⁻¹ * (t + σ₀ t) * a := by ring
        _ = a := by rw [inv_mul_cancel₀ htr, one_mul]
  -- Helper: any isotropic `e ≠ 0` extends to a hyperbolic pair `(e, f)` (`H e f = 1, H f f = 0`)!
  have hhyp_pair : ∀ e : A, e ≠ 0 → H e e = 0 → ∃ f : A, H e f = 1 ∧ H f f = 0 := fun e he he_iso => by
    obtain ⟨w, hw⟩ : ∃ w : A, H e w ≠ 0 := by
      by_contra hall; push Not at hall; exact he (hH.2.2.2 e hall)
    set f0 := (H e w)⁻¹ • w
    have hef0 : H e f0 = 1 := by simp [f0, hH.2.1, inv_mul_cancel₀ hw]
    have hfix : σ₀ (-H f0 f0) = -H f0 f0 := by rw [map_neg, ← hH.2.2.1 f0 f0]
    obtain ⟨α, hα⟩ := hTr_surj (-H f0 f0) hfix
    refine ⟨f0 + α • e, ?_, ?_⟩
    · rw [hH.1, hef0, hH.2.1, he_iso, mul_zero, add_zero]
    · have h1 : H (α • e) f0 = σ₀ α := by rw [hH_smul_l, hef0, mul_one]
      have h2 : H (α • e) (α • e) = 0 := by rw [hH.2.1, hH_smul_l, he_iso, mul_zero, mul_zero]
      have hfe : H f0 e = 1 := by rw [hH.2.2.1, hef0, map_one]
      rw [hH_add_l, hH.1, hH.1, h1, h2, hH.2.1 α, hfe, mul_one, add_zero]
      linear_combination hα
  -- Unitary Eichler map `unitE e f y α` for hyperbolic pair `(e, f)`, `y ⊥ e, f`, `α + σ₀ α = -H y y`:
  -- `E(x) = x + H e x • y - H y x • e + (α * H e x) • e` is in `SUV K_Q A H`!
  have hunitE_in : ∀ (e f y : A) (α : K_Q), H e e = 0 → H f f = 0 → H e f = 1 →
      H e y = 0 → H f y = 0 → α + σ₀ α = -H y y →
      ∃ L : A ≃ₗ[K_Q] A, L.toEquiv ∈ SUV K_Q A H ∧
        ∀ x : A, L x = x + H e x • y + (α * H e x - H y x) • e := fun e f y α hee hff hef hey hfy hα => by
    have hfe : H f e = 1 := by rw [hH.2.2.1, hef, map_one]
    have hye : H y e = 0 := by rw [hH.2.2.1, hey, map_zero]
    have hyf : H y f = 0 := by rw [hH.2.2.1, hfy, map_zero]
    let L : A ≃ₗ[K_Q] A :=
      { toFun := fun x => x + H e x • y + (α * H e x - H y x) • e
        invFun := fun x => x - H e x • y + (σ₀ α * H e x + H y x) • e
        map_add' := fun x₁ x₂ => by simp only [hH.1, mul_add, add_smul, sub_smul]; abel
        map_smul' := fun c x => by
          simp only [hH.2.1, smul_add, smul_smul, RingHom.id_apply]
          congr 1; congr 1; ring
        left_inv := fun x => by
          dsimp only
          have h1 : H e (x + H e x • y + (α * H e x - H y x) • e) = H e x := by
            simp [hH.1, hH.2.1, hey, hee]
          have h2 : H y (x + H e x • y + (α * H e x - H y x) • e) = H y x + H e x * H y y := by
            simp [hH.1, hH.2.1, hye]
          rw [h1, h2]
          have hcoeff : (α * H e x - H y x) + (σ₀ α * H e x + (H y x + H e x * H y y)) = 0 := by
            linear_combination H e x * hα
          calc x + H e x • y + (α * H e x - H y x) • e - H e x • y +
                (σ₀ α * H e x + (H y x + H e x * H y y)) • e
              = x + ((α * H e x - H y x) + (σ₀ α * H e x + (H y x + H e x * H y y))) • e := by module
            _ = x := by rw [hcoeff, zero_smul, add_zero]
        right_inv := fun x => by
          dsimp only
          have h1 : H e (x - H e x • y + (σ₀ α * H e x + H y x) • e) = H e x := by
            simp [sub_eq_add_neg, hH.1, hH.2.1, hey, hee, show H e (- (H e x • y)) = 0 by
              rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hey, mul_zero, mul_zero]]
          have h2 : H y (x - H e x • y + (σ₀ α * H e x + H y x) • e) = H y x - H e x * H y y := by
            have hneg : H y (-(H e x • y)) = -(H e x * H y y) := by
              rw [← neg_one_smul K_Q, hH.2.1, hH.2.1]; ring
            simp [sub_eq_add_neg, hH.1, hH.2.1, hye, hneg]
          rw [h1, h2]
          have hcoeff : (σ₀ α * H e x + H y x) + (α * H e x - (H y x - H e x * H y y)) = 0 := by
            linear_combination H e x * hα
          calc x - H e x • y + (σ₀ α * H e x + H y x) • e + H e x • y +
                (α * H e x - (H y x - H e x * H y y)) • e
              = x + ((σ₀ α * H e x + H y x) + (α * H e x - (H y x - H e x * H y y))) • e := by module
            _ = x := by rw [hcoeff, zero_smul, add_zero] }
    have hL_pres : ∀ x₁ x₂ : A, H (L x₁) (L x₂) = H x₁ x₂ := fun x₁ x₂ => by
      simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hH_add_l, hH.1, hH_smul_l, hH.2.1,
        hee, hey, hye, mul_zero, zero_mul, add_zero, zero_add]
      have h1 : σ₀ (α * H e x₁ - H y x₁) = σ₀ α * σ₀ (H e x₁) - σ₀ (H y x₁) := by rw [map_sub, map_mul]
      have h2 : H x₁ e = σ₀ (H e x₁) := hH.2.2.1 x₁ e
      have h3 : H x₁ y = σ₀ (H y x₁) := hH.2.2.1 x₁ y
      rw [h1, h2, h3]
      linear_combination σ₀ (H e x₁) * H e x₂ * hα
    -- Prove `det L = 1` via block-triangular matrix in basis `[f, w₁, ..., w_{a₀-2}, e]` (`L e = e`, `L w = w - H y w • e`, `L f = f + y + α • e`)!
    have hL_det : LinearEquiv.det L = 1 := by
      apply Units.ext
      rw [LinearEquiv.coe_det, Units.val_one]
      let W : Submodule K_Q A :=
        { carrier := {x | H e x = 0 ∧ H f x = 0}
          add_mem' := fun {a b} ha hb => ⟨by rw [hH.1, ha.1, hb.1, add_zero], by rw [hH.1, ha.2, hb.2, add_zero]⟩
          zero_mem' := ⟨hH_zero_r e, hH_zero_r f⟩
          smul_mem' := fun c {x} hx => ⟨by rw [hH.2.1, hx.1, mul_zero], by rw [hH.2.1, hx.2, mul_zero]⟩ }
      have hW_compl : IsCompl (Submodule.span K_Q ({e, f} : Set A)) W := by
        constructor
        · rw [disjoint_iff, Submodule.eq_bot_iff]; intro x ⟨hx1, hx2⟩
          rw [SetLike.mem_coe, Submodule.mem_span_pair] at hx1; obtain ⟨c1, c2, rfl⟩ := hx1
          have h1 : c2 = 0 := by simpa [hH.1, hH.2.1, hee, hef] using hx2.1
          have h2 : c1 = 0 := by simpa [hH.1, hH.2.1, hfe, hff] using hx2.2
          simp [h1, h2]
        · rw [codisjoint_iff, eq_top_iff]; intro x _
          let z := x - H f x • e - H e x • f
          have hz : z ∈ W := ⟨by simp [z, sub_eq_add_neg, hH.1, hH.2.1, hee, hef,
              show H e (-(H f x • e)) = 0 by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hee]; ring,
              show H e (-(H e x • f)) = -H e x by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hef]; ring],
            by simp [z, sub_eq_add_neg, hH.1, hH.2.1, hfe, hff,
              show H f (-(H f x • e)) = -H f x by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hfe]; ring,
              show H f (-(H e x • f)) = 0 by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hff]; ring]⟩
          rw [Submodule.mem_sup]
          refine ⟨H f x • e + H e x • f, Submodule.mem_span_pair.2 ⟨H f x, H e x, rfl⟩, z, hz, by simp [z]⟩
      have hef_ind : LinearIndependent K_Q (![e, f] : Fin 2 → A) := by
        rw [Fintype.linearIndependent_iff]; intro g hsum
        have hsum' : g 0 • e + g 1 • f = 0 := by simpa [Fin.sum_univ_two] using hsum
        have hg1 : g 1 = 0 := by have := congrArg (H e) hsum'; simpa [hH.1, hH.2.1, hee, hef, hH_zero_r] using this
        have hg0 : g 0 = 0 := by have := congrArg (H f) hsum'; simpa [hH.1, hH.2.1, hfe, hff, hH_zero_r] using this
        intro i; fin_cases i
        · exact hg0
        · exact hg1
      have hW_fr : Module.finrank K_Q W = a₀ - 2 := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hW_compl
        have hsp : Module.finrank K_Q (Submodule.span K_Q ({e, f} : Set A)) = 2 := by
          have : ({e, f} : Set A) = Set.range (![e, f] : Fin 2 → A) := by ext x; simp [Fin.exists_fin_two]; tauto
          rw [this, finrank_span_eq_card hef_ind, Fintype.card_fin]
        rw [Module.finrank_fin_fun] at hsum; omega
      let bW := Module.Basis.ofVectorSpace K_Q W
      let eW : Module.Basis.ofVectorSpaceIndex K_Q W ≃ Fin (a₀ - 2) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Module.finrank_eq_card_basis bW, hW_fr])
      let bW' : Module.Basis (Fin (a₀ - 2)) K_Q W := bW.reindex eW
      -- Basis `[e, w_0, ..., w_{a₀-3}, f]`: `L` is UPPER triangular with all 1s on diagonal (`L e = e`, `L w_i = w_i - H y w_i • e`, `L f = f + y + α • e`)!
      let basVec : Fin a₀ → A := fun i =>
        if h0 : i.1 = 0 then e else if h1 : i.1 = a₀ - 1 then f else (bW' ⟨i.1 - 1, by omega⟩).1
      have hbas_ind : LinearIndependent K_Q basVec := by
        rw [Fintype.linearIndependent_iff]; intro g hsum
        have he_s : H e (∑ i : Fin a₀, g i • basVec i) = g ⟨a₀ - 1, by omega⟩ := by
          rw [hH_sum_r]
          rw [Finset.sum_eq_single ⟨a₀ - 1, by omega⟩ (fun i _ hi => by
            rw [hH.2.1]; dsimp only [basVec]; split_ifs with h0 h1
            · rw [hee, mul_zero]
            · exact absurd (Fin.ext h1) hi
            · rw [(bW' ⟨i.1 - 1, by omega⟩).2.1, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
          have hne0 : a₀ - 1 ≠ 0 := by omega
          simp [basVec, hne0, hH.2.1, hef]
        have hf_s : H f (∑ i : Fin a₀, g i • basVec i) = g ⟨0, by omega⟩ := by
          have hsum_r : ∀ (s : Finset (Fin a₀)) (F : Fin a₀ → A), H f (∑ i ∈ s, F i) = ∑ i ∈ s, H f (F i) := fun s F => by
            induction s using Finset.induction_on with | empty => simp [hH_zero_r] | insert a s ha ih => simp [Finset.sum_insert ha, hH.1, ih]
          rw [hsum_r, Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => by
            rw [hH.2.1]; dsimp only [basVec]; split_ifs with h0 h1
            · exact absurd (Fin.ext h0) hi
            · rw [hff, mul_zero]
            · rw [(bW' ⟨i.1 - 1, by omega⟩).2.2, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
          simp [basVec, hH.2.1, hfe]
        have hglast : g ⟨a₀ - 1, by omega⟩ = 0 := by rw [← he_s, hsum, hH_zero_r]
        have hg0 : g ⟨0, by omega⟩ = 0 := by rw [← hf_s, hsum, hH_zero_r]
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
        intro i; have hi2 : i.1 < a₀ := i.2
        by_cases h0 : i.1 = 0
        · exact (show i = ⟨0, by omega⟩ from Fin.ext h0) ▸ hg0
        · by_cases h1 : i.1 = a₀ - 1
          · exact (show i = ⟨a₀ - 1, by omega⟩ from Fin.ext h1) ▸ hglast
          · have hi_lt : i.1 - 1 < a₀ - 2 := by omega
            have hi_eq : i = ⟨(i.1 - 1) + 1, by omega⟩ := by
              apply Fin.ext
              simp only [Fin.val_mk]
              omega
            exact hi_eq ▸ hgw ⟨i.1 - 1, hi_lt⟩
      let bas : Module.Basis (Fin a₀) K_Q A := Module.Basis.mk hbas_ind
        (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hbas_ind, Fintype.card_fin, Module.finrank_fin_fun])).ge
      have htri : (LinearMap.toMatrix bas bas L.toLinearMap).BlockTriangular id := by
        intro i j hij
        have hji : j < i := hij
        rw [LinearMap.toMatrix_apply]
        have hj_lt : j.1 < a₀ - 1 := by have := Fin.lt_def.1 hji; have := i.2; omega
        by_cases hj0 : j.1 = 0
        · have hbj : bas j = e := by simp [bas, Module.Basis.coe_mk, basVec, hj0]
          have hLe : L.toLinearMap (bas j) = bas j := by
            change bas j + H e (bas j) • y + (α * H e (bas j) - H y (bas j)) • e = bas j
            rw [hbj, hee, hye]; simp
          rw [hLe, bas.repr_self, Finsupp.single_apply, if_neg (ne_of_lt hji)]
        · have hbj : bas j = (bW' ⟨j.1 - 1, by omega⟩).1 := by simp [bas, Module.Basis.coe_mk, basVec, hj0, ne_of_lt hj_lt]
          have hLw : L.toLinearMap (bas j) = bas j + (-H y (bas j)) • bas ⟨0, by omega⟩ := by
            have hb0 : bas ⟨0, by omega⟩ = e := by simp [bas, Module.Basis.coe_mk, basVec]
            change bas j + H e (bas j) • y + (α * H e (bas j) - H y (bas j)) • e = _
            rw [hb0, hbj, (bW' ⟨j.1 - 1, by omega⟩).2.1]; simp
          rw [hLw, map_add, map_smul, bas.repr_self, bas.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
            Finsupp.single_apply, Finsupp.single_apply, if_neg (ne_of_lt hji),
            if_neg (fun h => by have := Fin.lt_def.1 hji; have := congrArg Fin.val h; dsimp at this; omega)]
          simp
      have hdiag : ∀ i : Fin a₀, LinearMap.toMatrix bas bas L.toLinearMap i i = 1 := fun i => by
        rw [LinearMap.toMatrix_apply]
        by_cases hi0 : i.1 = 0
        · have hbi : bas i = e := by simp [bas, Module.Basis.coe_mk, basVec, hi0]
          have hLe : L.toLinearMap (bas i) = bas i := by
            change bas i + H e (bas i) • y + (α * H e (bas i) - H y (bas i)) • e = bas i
            rw [hbi, hee, hye]; simp
          rw [hLe, bas.repr_self, Finsupp.single_eq_same]
        · by_cases hi1 : i.1 = a₀ - 1
          · have hbi : bas i = f := by
              have hb : bas i = basVec i := by
                dsimp only [bas]; rw [Module.Basis.coe_mk]
              rw [hb]
              dsimp only [basVec]
              rw [dif_neg hi0, dif_pos hi1]
            have hLf : L.toLinearMap (bas i) = bas i + y + α • e := by
              change bas i + H e (bas i) • y + (α * H e (bas i) - H y (bas i)) • e = _
              rw [hbi, hef, hyf]; simp [add_assoc]
            rw [hLf, map_add, map_add, map_smul, bas.repr_self, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
              Finsupp.single_eq_same]
            have hlast_of : ∀ z : A, H e z = 0 → bas.repr z i = 0 := fun z hz => by
              have h1 := congrArg (H e) (bas.sum_repr z)
              rw [hz, hH_sum_r] at h1
              rw [Finset.sum_eq_single i (fun k _ hk => by
                rw [hH.2.1]
                have hbk : bas k = basVec k := by
                  dsimp only [bas]; rw [Module.Basis.coe_mk]
                rw [hbk]
                dsimp only [basVec]; split_ifs with h0 h1'
                · rw [hee, mul_zero]
                · exact absurd (Fin.ext (h1'.trans hi1.symm)) hk
                · have hk2 : k.1 < a₀ := k.2; rw [(bW' ⟨k.1 - 1, by omega⟩).2.1, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h1
              rw [hH.2.1, hbi, hef, mul_one] at h1; exact h1
            rw [hlast_of y hey, hlast_of e hee]; simp
          · have hi2 : i.1 < a₀ := i.2
            have hbi : bas i = (bW' ⟨i.1 - 1, by omega⟩).1 := by
              dsimp only [bas]; rw [Module.Basis.coe_mk]; simp [basVec, hi0, hi1]
            have hLw : L.toLinearMap (bas i) = bas i + (-H y (bas i)) • bas ⟨0, by omega⟩ := by
              have hb0 : bas ⟨0, by omega⟩ = e := by simp [bas, Module.Basis.coe_mk, basVec]
              change bas i + H e (bas i) • y + (α * H e (bas i) - H y (bas i)) • e = _
              rw [hb0, hbi, (bW' ⟨i.1 - 1, by omega⟩).2.1]; simp
            rw [hLw, map_add, map_smul, bas.repr_self, bas.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
              Finsupp.single_eq_same, Finsupp.single_apply, if_neg (fun h => hi0 (congrArg Fin.val h).symm)]
            simp
      rw [← LinearMap.det_toMatrix bas, Matrix.det_of_upperTriangular htri]
      exact Finset.prod_eq_one fun i _ => hdiag i
    exact ⟨L, ⟨⟨L, rfl, hL_pres⟩, ⟨L, hL_det, rfl⟩⟩, fun _ => rfl⟩
  -- Pick hyperbolic pair `(v₁, f₁)` and `W := ⟨v₁, f₁⟩^⊥` (`dim W = a₀ - 2`)!
  obtain ⟨f₁, hv1f1, hf1f1⟩ := hhyp_pair v₁ hv₁ hv₁_iso
  let W : Submodule K_Q A :=
    { carrier := {x | H v₁ x = 0 ∧ H f₁ x = 0}
      add_mem' := fun {a b} ha hb => ⟨by rw [hH.1, ha.1, hb.1, add_zero], by rw [hH.1, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨hH_zero_r v₁, hH_zero_r f₁⟩
      smul_mem' := fun c {x} hx => ⟨by rw [hH.2.1, hx.1, mul_zero], by rw [hH.2.1, hx.2, mul_zero]⟩ }
  have hW_fr : Module.finrank K_Q W = a₀ - 2 := by
    have hcomp : IsCompl (Submodule.span K_Q ({v₁, f₁} : Set A)) W := by
      constructor
      · rw [disjoint_iff, Submodule.eq_bot_iff]; intro x ⟨hx1, hx2⟩
        rw [SetLike.mem_coe, Submodule.mem_span_pair] at hx1; obtain ⟨c1, c2, rfl⟩ := hx1
        have h1 : c2 = 0 := by simpa [hH.1, hH.2.1, hv₁_iso, hv1f1] using hx2.1
        have h2 : c1 = 0 := by simpa [hH.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one], hf1f1] using hx2.2
        simp [h1, h2]
      · rw [codisjoint_iff, eq_top_iff]; intro x _
        let z := x - H f₁ x • v₁ - H v₁ x • f₁
        have hz : z ∈ W := ⟨by simp [z, sub_eq_add_neg, hH.1, hH.2.1, hv₁_iso, hv1f1,
            show H v₁ (-(H f₁ x • v₁)) = 0 by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hv₁_iso]; ring,
            show H v₁ (-(H v₁ x • f₁)) = -H v₁ x by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hv1f1]; ring],
          by simp [z, sub_eq_add_neg, hH.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one], hf1f1,
            show H f₁ (-(H f₁ x • v₁)) = -H f₁ x by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one]]; ring,
            show H f₁ (-(H v₁ x • f₁)) = 0 by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hf1f1]; ring]⟩
        rw [Submodule.mem_sup]; exact ⟨_, Submodule.mem_span_pair.2 ⟨H f₁ x, H v₁ x, rfl⟩, z, hz, by simp [z]⟩
    have hind2 : LinearIndependent K_Q (![v₁, f₁] : Fin 2 → A) := by
      rw [Fintype.linearIndependent_iff]; intro g hsum
      have hsum' : g 0 • v₁ + g 1 • f₁ = 0 := by simpa [Fin.sum_univ_two] using hsum
      have hg1 : g 1 = 0 := by have := congrArg (H v₁) hsum'; simpa [hH.1, hH.2.1, hv₁_iso, hv1f1, hH_zero_r] using this
      have hg0 : g 0 = 0 := by have := congrArg (H f₁) hsum'; simpa [hH.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one], hf1f1, hH_zero_r] using this
      intro i; fin_cases i
      · exact hg0
      · exact hg1
    have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
    have hsp : Module.finrank K_Q (Submodule.span K_Q ({v₁, f₁} : Set A)) = 2 := by
      have : ({v₁, f₁} : Set A) = Set.range (![v₁, f₁] : Fin 2 → A) := by ext x; simp [Fin.exists_fin_two]; tauto
      rw [this, finrank_span_eq_card hind2, Fintype.card_fin]
    rw [Module.finrank_fin_fun] at hsum; omega
  haveI : Finite A := inferInstance
  haveI : Finite (MulAction.orbit (MulAction.stabilizer (SUV K_Q A H) v₁) u) := inferInstance
  by_cases hHu : H v₁ u ≠ 0
  · -- Case 1: `H v₁ u ≠ 0`. Apply `hunitE_in v₁ f₁ y α` for all `y ∈ W` (`|W| = Q^(a₀ - 2)`)!
    have hexE : ∀ y : W, ∃ L : A ≃ₗ[K_Q] A, L.toEquiv ∈ SUV K_Q A H ∧ L v₁ = v₁ ∧
        ∃ c : K_Q, L u = u + H v₁ u • y.1 + c • v₁ := fun y => by
      obtain ⟨α, hα⟩ := hTr_surj (-H y.1 y.1) (by rw [map_neg, ← hH.2.2.1 y.1 y.1])
      obtain ⟨L, hLin, hLact⟩ := hunitE_in v₁ f₁ y.1 α hv₁_iso hf1f1 hv1f1 y.2.1 y.2.2 hα
      exact ⟨L, hLin, by rw [hLact, hv₁_iso, show H y.1 v₁ = 0 by rw [hH.2.2.1, y.2.1, map_zero]]; simp,
        α * H v₁ u - H y.1 u, hLact u⟩
    let emb : W → MulAction.orbit (MulAction.stabilizer (SUV K_Q A H) v₁) u := fun y =>
      ⟨Classical.choose (hexE y) u, ⟨⟨(Classical.choose (hexE y)).toEquiv, (Classical.choose_spec (hexE y)).1⟩,
        (Classical.choose_spec (hexE y)).2.1⟩, rfl⟩
    have hemb_inj : Function.Injective emb := fun y₁ y₂ h => by
      obtain ⟨c₁, hc₁⟩ := (Classical.choose_spec (hexE y₁)).2.2
      obtain ⟨c₂, hc₂⟩ := (Classical.choose_spec (hexE y₂)).2.2
      have h1 : H v₁ u • (y₁.1 - y₂.1) = (c₂ - c₁) • v₁ := by
        have heq := hc₁.symm.trans ((congrArg Subtype.val h).trans hc₂)
        rw [add_assoc, add_assoc] at heq; have h2 := add_left_cancel heq
        rw [smul_sub, sub_smul]; exact sub_eq_sub_iff_add_eq_add.2 (by rw [h2, add_comm])
      have hf := congrArg (H f₁) h1
      rw [hH.2.1, hH.2.1, show H f₁ (y₁.1 - y₂.1) = 0 by rw [sub_eq_add_neg, hH.1, y₁.2.2,
          show H f₁ (-y₂.1) = 0 by rw [← neg_one_smul K_Q, hH.2.1, y₂.2.2, mul_zero], add_zero],
        show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one], mul_zero, mul_one] at hf
      rw [← hf, zero_smul] at h1
      exact Subtype.ext (sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hHu))
    have hle := Nat.card_le_card_of_injective emb hemb_inj
    rw [Module.natCard_eq_pow_finrank (K := K_Q), hW_fr, Nat.card_eq_fintype_card, hQcard] at hle
    exact le_trans (Nat.pow_le_pow_right (Nat.pow_pos hp.out.pos) (by omega)) hle
  · -- Case 2: `H v₁ u = 0`. Write `u = H f₁ u • v₁ + w₀` with `w₀ ∈ W \ {0}`.
    push Not at hHu
    let w₀ := u - H f₁ u • v₁
    have hw0_W : w₀ ∈ W := ⟨by
        have hneg : H v₁ (-(H f₁ u • v₁)) = 0 := by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hv₁_iso]; ring
        simp [w₀, sub_eq_add_neg, hH.1, hHu, hneg],
      by
        have hneg : H f₁ (-(H f₁ u • v₁)) = -H f₁ u := by
          rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one]]; ring
        simp [w₀, sub_eq_add_neg, hH.1, hneg]⟩
    have hw0_nz : w₀ ≠ 0 := fun h0 => hu (H f₁ u) (sub_eq_zero.1 h0)
    -- Find an isotropic vector `e₂ ∈ W` with `H e₂ w₀ ≠ 0`!
    -- Since `H|_W` is nondegenerate on `W` (dim `a₀ - 2 ≥ 6`), `W` contains a hyperbolic pair `(e₂, f₂)` with `H e₂ w₀ ≠ 0`!
    have he2_ex : ∃ e₂ ∈ W, ∃ f₂ ∈ W, H e₂ e₂ = 0 ∧ H f₂ f₂ = 0 ∧ H e₂ f₂ = 1 ∧ H e₂ w₀ ≠ 0 := by
      -- First check `∃ z ∈ W, H z w₀ ≠ 0`:
      obtain ⟨z, hzW, hzw0⟩ : ∃ z ∈ W, H z w₀ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hw0_nz; apply hH.2.2.2; intro x
        have h1 : x - H f₁ x • v₁ - H v₁ x • f₁ ∈ W := ⟨by simp [sub_eq_add_neg, hH.1, hH.2.1, hv₁_iso, hv1f1,
            show H v₁ (-(H f₁ x • v₁)) = 0 by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hv₁_iso]; ring,
            show H v₁ (-(H v₁ x • f₁)) = -H v₁ x by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hv1f1]; ring],
          by simp [sub_eq_add_neg, hH.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one], hf1f1,
            show H f₁ (-(H f₁ x • v₁)) = -H f₁ x by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one]]; ring,
            show H f₁ (-(H v₁ x • f₁)) = 0 by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hf1f1]; ring]⟩
        have h2 := hall _ h1
        rw [hH.2.2.1 w₀ x]
        have hx : x = (x - H f₁ x • v₁ - H v₁ x • f₁) + H f₁ x • v₁ + H v₁ x • f₁ := by abel
        rw [hx, hH_add_l, hH_add_l, hH_smul_l, hH_smul_l, h2, hw0_W.1, hw0_W.2, mul_zero, mul_zero, add_zero, add_zero, map_zero]
      -- Find ANY nonzero isotropic `e₂ ∈ W` with `H e₂ w₀ ≠ 0`:
      -- Pick a 2-plane `⟨z, z'⟩ ⊆ W` with `z' ⊥ z, w₀` and `H z' z' ≠ 0` (or `z'` already isotropic):
      have hiso_ex : ∃ e₂ ∈ W, H e₂ e₂ = 0 ∧ H e₂ w₀ ≠ 0 := by
        by_cases hzz : H z z = 0
        · exact ⟨z, hzW, hzz, hzw0⟩
        · -- Pick `z' ∈ W` with `H z z' = 0` and `H w₀ z' = 0` and `z' ≠ 0` (possible since `dim W = a₀ - 2 ≥ 6 > 2`)!
          let ev2 : W →ₗ[K_Q] K_Q × K_Q :=
            { toFun := fun x : W => (H z x.1, H w₀ x.1)
              map_add' := fun a b => Prod.ext (hH.1 z _ _) (hH.1 w₀ _ _)
              map_smul' := fun c a => Prod.ext (hH.2.1 c z _) (hH.2.1 c w₀ _) }
          let W2 : Submodule K_Q W := LinearMap.ker ev2
          have hW2_pos : 0 < Module.finrank K_Q W2 := by
            have h1 := LinearMap.finrank_range_add_finrank_ker ev2
            have hrg : Module.finrank K_Q (LinearMap.range ev2) ≤ 2 := by
              simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ev2)
            rw [hW_fr] at h1; dsimp only [W2] at ⊢; omega
          have hW2_ne : W2 ≠ ⊥ := fun h => by rw [h, finrank_bot] at hW2_pos; omega
          obtain ⟨⟨z', hz'W⟩, hz'2, hz'ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW2_ne
          have hz'z : H z z' = 0 := congrArg Prod.fst hz'2
          have hz'w0 : H w₀ z' = 0 := congrArg Prod.snd hz'2
          have hz'nz : z' ≠ 0 := fun h => hz'ne (Subtype.ext h)
          by_cases hz'iso : H z' z' = 0
          · -- `z'` is isotropic and `z' ⊥ z, w₀`. Find `y ∈ W` with `H z' y ≠ 0` and take `z + c z'`? No, `H(z + c z', z + c z') = H z z ≠ 0`!
            -- Instead: if `z'` is isotropic, scale `z'`: pick `y ∈ W` with `H z' y = 1`, then `z'' := y + α z'` is isotropic,
            -- and either `H (z + c z') w₀`... Wait: just take `e₂ := z + c • (z' + d • y)`! Better: if `H z' z' = 0`, pick `y ∈ W` with `H z' y = 1`,
            -- modify `y` by `c z'` to make `y` isotropic (`H y y = 0`), then either `H y w₀ ≠ 0` (done!) or `H y w₀ = 0`, in which case
            -- `⟨z', y⟩ ⊆ W ∩ w₀^⊥` is a hyperbolic plane! Pick `s := z' + y` (or `t • z' + y`) which has `H s s = t + σ₀ t ≠ 0`!
            -- Wait: `H (z + c z' + d y, z + c z' + d y) = H z z + ...`: choose `d := 1`, `c := -(H z z + H y y + H z y + H y z)`?
            -- Let's make `y ∈ W` with `H z' y = 1`:
            obtain ⟨y0, hy0W, hz'y0⟩ : ∃ y0 ∈ W, H z' y0 ≠ 0 := by
              by_contra hall; push Not at hall
              apply hz'nz; apply hH.2.2.2; intro x
              have hxW : x - H f₁ x • v₁ - H v₁ x • f₁ ∈ W := ⟨by simp [sub_eq_add_neg, hH.1, hH.2.1, hv₁_iso, hv1f1,
                  show H v₁ (-(H f₁ x • v₁)) = 0 by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hv₁_iso]; ring,
                  show H v₁ (-(H v₁ x • f₁)) = -H v₁ x by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hv1f1]; ring],
                by simp [sub_eq_add_neg, hH.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one], hf1f1,
                  show H f₁ (-(H f₁ x • v₁)) = -H f₁ x by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one]]; ring,
                  show H f₁ (-(H v₁ x • f₁)) = 0 by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hf1f1]; ring]⟩
              have hx : x = (x - H f₁ x • v₁ - H v₁ x • f₁) + H f₁ x • v₁ + H v₁ x • f₁ := by abel
              rw [hx, hH.1, hH.1, hH.2.1, hH.2.1, hall _ hxW,
                show H z' v₁ = 0 by rw [hH.2.2.1, hz'W.1, map_zero],
                show H z' f₁ = 0 by rw [hH.2.2.1, hz'W.2, map_zero]]; simp
            set y1 := (H z' y0)⁻¹ • y0
            have hy1W : y1 ∈ W := W.smul_mem _ hy0W
            have hz'y1 : H z' y1 = 1 := by simp [y1, hH.2.1, inv_mul_cancel₀ hz'y0]
            obtain ⟨α, hα⟩ := hTr_surj (-H y1 y1) (by rw [map_neg, ← hH.2.2.1 y1 y1])
            let y := y1 + α • z'
            have hyW : y ∈ W := W.add_mem hy1W (W.smul_mem _ hz'W)
            have hy_iso : H y y = 0 := by
              change H (y1 + α • z') (y1 + α • z') = 0
              have hy1z' : H y1 z' = 1 := by rw [hH.2.2.1, hz'y1, map_one]
              rw [hH_add_l y1 (α • z') (y1 + α • z')]
              rw [hH.1 y1 y1 (α • z'), hH.1 (α • z') y1 (α • z')]
              rw [hH.2.1 α y1 z', hH.2.1 α (α • z') z']
              rw [hH_smul_l α z' y1, hH_smul_l α z' z']
              rw [hz'y1, hy1z', hz'iso]
              simp only [mul_one, mul_zero, add_zero, zero_add]
              linear_combination hα
            by_cases hyw0 : H y w₀ ≠ 0
            · exact ⟨y, hyW, hy_iso, hyw0⟩
            · push Not at hyw0
              -- `H(z + y + β • z', z + y + β • z') = H(z + y, z + y) + β + σ₀ β = 0` for suitable `β`!
              have hzy' : H (z + y) z' = 1 := by rw [hH_add_l, hz'z, zero_add, hH.2.2.1, show H z' y = 1 by rw [hH.1, hz'y1, hH.2.1, hz'iso, mul_zero, add_zero], map_one]
              obtain ⟨β, hβ⟩ := hTr_surj (-H (z + y) (z + y)) (by rw [map_neg, ← hH.2.2.1])
              refine ⟨z + y + β • z', W.add_mem (W.add_mem hzW hyW) (W.smul_mem _ hz'W), ?_, ?_⟩
              · have h1 : ∀ w : A, H (β • z') w = σ₀ β * H z' w := fun w => by
                  rw [hH_smul_l β z' w]
                have hzy1 : H z' (z + y) = 1 := by rw [hH.2.2.1, hzy', map_one]
                rw [hH_add_l (z + y) (β • z') (z + y + β • z')]
                rw [hH.1 (z + y) (z + y) (β • z'), hH.1 (β • z') (z + y) (β • z')]
                rw [hH.2.1 β (z + y) z', hH.2.1 β (β • z') z']
                rw [h1 (z + y), h1 z', hzy1, hzy', hz'iso]
                simp only [mul_one, mul_zero, add_zero, zero_add]
                linear_combination hβ
              · rw [hH_add_l, hH_add_l, hH_smul_l, hyw0, show H z' w₀ = 0 by rw [hH.2.2.1, hz'w0, map_zero],
                  mul_zero, add_zero, add_zero]; exact hzw0
          · -- `H z' z' ≠ 0`: norm map `N(c) = σ₀ c * c` is surjective from `K_Q` onto `Fix(σ₀)`
            obtain ⟨c, hc⟩ := (c2_herm_norm_surj h2f (by omega) σ₀ hσ_inv hσ_ne).2 (-(H z z) * (H z' z')⁻¹) (by
              rw [map_mul, map_neg, map_inv₀, ← hH.2.2.1 z z, ← hH.2.2.1 z' z'])
            refine ⟨z + c • z', W.add_mem hzW (W.smul_mem _ hz'W), ?_, ?_⟩
            · have h3 : H (c • z') (c • z') = σ₀ c * (c * H z' z') := by
                rw [hH_smul_l c z' (c • z'), hH.2.1 c z' z']
              have hz'z0 : H z' z = 0 := by rw [hH.2.2.1, hz'z, map_zero]
              rw [hH_add_l z (c • z') (z + c • z')]
              rw [hH.1 z z (c • z'), hH.1 (c • z') z (c • z')]
              rw [hH.2.1 c z z', h3]
              rw [hH_smul_l c z' z, hz'z, hz'z0]
              simp only [mul_zero, add_zero, zero_add]
              calc H z z + σ₀ c * (c * H z' z') = H z z + (σ₀ c * c) * H z' z' := by ring
                _ = H z z + (-(H z z) * (H z' z')⁻¹) * H z' z' := by rw [hc]
                _ = 0 := by rw [mul_assoc, inv_mul_cancel₀ hz'iso, mul_one, add_neg_cancel]
            · rw [hH_add_l, hH_smul_l, show H z' w₀ = 0 by rw [hH.2.2.1, hz'w0, map_zero], mul_zero, add_zero]; exact hzw0
      obtain ⟨e₂, he2W, he2_iso, he2w0⟩ := hiso_ex
      have he2_nz : e₂ ≠ 0 := fun h0 => he2w0 (by rw [h0, hH_zero_l])
      obtain ⟨y0, hy0W, he2y0⟩ : ∃ y0 ∈ W, H e₂ y0 ≠ 0 := by
        by_contra hall; push Not at hall
        apply he2_nz; apply hH.2.2.2; intro x
        have hxW : x - H f₁ x • v₁ - H v₁ x • f₁ ∈ W := ⟨by simp [sub_eq_add_neg, hH.1, hH.2.1, hv₁_iso, hv1f1,
            show H v₁ (-(H f₁ x • v₁)) = 0 by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hv₁_iso]; ring,
            show H v₁ (-(H v₁ x • f₁)) = -H v₁ x by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hv1f1]; ring],
          by simp [sub_eq_add_neg, hH.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one], hf1f1,
            show H f₁ (-(H f₁ x • v₁)) = -H f₁ x by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, show H f₁ v₁ = 1 by rw [hH.2.2.1, hv1f1, map_one]]; ring,
            show H f₁ (-(H v₁ x • f₁)) = 0 by rw [← neg_one_smul K_Q, hH.2.1, hH.2.1, hf1f1]; ring]⟩
        have hx : x = (x - H f₁ x • v₁ - H v₁ x • f₁) + H f₁ x • v₁ + H v₁ x • f₁ := by abel
        rw [hx, hH.1, hH.1, hH.2.1, hH.2.1, hall _ hxW,
          show H e₂ v₁ = 0 by rw [hH.2.2.1, he2W.1, map_zero],
          show H e₂ f₁ = 0 by rw [hH.2.2.1, he2W.2, map_zero]]; simp
      set f20 := (H e₂ y0)⁻¹ • y0
      have hf20W : f20 ∈ W := W.smul_mem _ hy0W
      have he2f20 : H e₂ f20 = 1 := by simp [f20, hH.2.1, inv_mul_cancel₀ he2y0]
      obtain ⟨α, hα⟩ := hTr_surj (-H f20 f20) (by rw [map_neg, ← hH.2.2.1])
      exact ⟨e₂, he2W, f20 + α • e₂, W.add_mem hf20W (W.smul_mem _ he2W), he2_iso,
        by
          have hfe : H f20 e₂ = 1 := by rw [hH.2.2.1, he2f20, map_one]
          rw [hH_add_l f20 (α • e₂) (f20 + α • e₂)]
          rw [hH.1 f20 f20 (α • e₂), hH.1 (α • e₂) f20 (α • e₂)]
          rw [hH.2.1 α f20 e₂, hH.2.1 α (α • e₂) e₂]
          rw [hH_smul_l α e₂ f20, hH_smul_l α e₂ e₂]
          rw [he2f20, hfe, he2_iso]
          simp only [mul_one, mul_zero, add_zero, zero_add]
          linear_combination hα,
        by rw [hH.1, he2f20, hH.2.1, he2_iso, mul_zero, add_zero], he2w0⟩
    obtain ⟨e₂, he2W, f₂, hf2W, he2_iso, hf2_iso, he2f2, he2w0⟩ := he2_ex
    -- Apply `hunitE_in e₂ f₂ y α` for all `y ∈ W_perp := ⟨v₁, f₁, e₂, f₂⟩^⊥` (`dim = a₀ - 4`)!
    let Wp : Submodule K_Q A :=
      { carrier := {x | H v₁ x = 0 ∧ H f₁ x = 0 ∧ H e₂ x = 0 ∧ H f₂ x = 0}
        add_mem' := fun {a b} ha hb => ⟨by rw [hH.1, ha.1, hb.1, add_zero], by rw [hH.1, ha.2.1, hb.2.1, add_zero],
          by rw [hH.1, ha.2.2.1, hb.2.2.1, add_zero], by rw [hH.1, ha.2.2.2, hb.2.2.2, add_zero]⟩
        zero_mem' := ⟨hH_zero_r _, hH_zero_r _, hH_zero_r _, hH_zero_r _⟩
        smul_mem' := fun c {x} hx => ⟨by rw [hH.2.1, hx.1, mul_zero], by rw [hH.2.1, hx.2.1, mul_zero],
          by rw [hH.2.1, hx.2.2.1, mul_zero], by rw [hH.2.1, hx.2.2.2, mul_zero]⟩ }
    have hWp_fr : a₀ - 4 ≤ Module.finrank K_Q Wp := by
      let ev : A →ₗ[K_Q] (Fin 4 → K_Q) :=
        { toFun := fun x i => match i with | 0 => H v₁ x | 1 => H f₁ x | 2 => H e₂ x | 3 => H f₂ x
          map_add' := fun a b => by funext i; fin_cases i <;> exact hH.1 _ a b
          map_smul' := fun c a => by funext i; fin_cases i <;> exact hH.2.1 c _ a }
      have hker_eq : LinearMap.ker ev = Wp := by
        ext x; simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply]
        exact ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by fin_cases i <;> assumption⟩
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      have hrg : Module.finrank K_Q (LinearMap.range ev) ≤ 4 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range ev)
      rw [hker_eq, Module.finrank_fin_fun] at h1; omega
    have he2u : H e₂ u ≠ 0 := by
      have hu_eq : u = w₀ + H f₁ u • v₁ := by simp [w₀]
      rw [hu_eq, hH.1, hH.2.1, show H e₂ v₁ = 0 by rw [hH.2.2.1, he2W.1, map_zero], mul_zero, add_zero]; exact he2w0
    have hexE : ∀ y : Wp, ∃ L : A ≃ₗ[K_Q] A, L.toEquiv ∈ SUV K_Q A H ∧ L v₁ = v₁ ∧
        ∃ c : K_Q, L u = u + H e₂ u • y.1 + c • e₂ := fun y => by
      obtain ⟨α, hα⟩ := hTr_surj (-H y.1 y.1) (by rw [map_neg, ← hH.2.2.1 y.1 y.1])
      obtain ⟨L, hLin, hLact⟩ := hunitE_in e₂ f₂ y.1 α he2_iso hf2_iso he2f2 y.2.2.2.1 y.2.2.2.2 hα
      exact ⟨L, hLin, by rw [hLact, show H e₂ v₁ = 0 by rw [hH.2.2.1, he2W.1, map_zero],
        show H y.1 v₁ = 0 by rw [hH.2.2.1, y.2.1, map_zero]]; simp, α * H e₂ u - H y.1 u, hLact u⟩
    let emb : Wp → MulAction.orbit (MulAction.stabilizer (SUV K_Q A H) v₁) u := fun y =>
      ⟨Classical.choose (hexE y) u, ⟨⟨(Classical.choose (hexE y)).toEquiv, (Classical.choose_spec (hexE y)).1⟩,
        (Classical.choose_spec (hexE y)).2.1⟩, rfl⟩
    have hemb_inj : Function.Injective emb := fun y₁ y₂ h => by
      obtain ⟨c₁, hc₁⟩ := (Classical.choose_spec (hexE y₁)).2.2
      obtain ⟨c₂, hc₂⟩ := (Classical.choose_spec (hexE y₂)).2.2
      have h1 : H e₂ u • (y₁.1 - y₂.1) = (c₂ - c₁) • e₂ := by
        have heq := hc₁.symm.trans ((congrArg Subtype.val h).trans hc₂)
        rw [add_assoc, add_assoc] at heq; have h2 := add_left_cancel heq
        rw [smul_sub, sub_smul]; exact sub_eq_sub_iff_add_eq_add.2 (by rw [h2, add_comm])
      have hf := congrArg (H f₂) h1
      rw [hH.2.1, hH.2.1, show H f₂ (y₁.1 - y₂.1) = 0 by rw [sub_eq_add_neg, hH.1, y₁.2.2.2.2,
          show H f₂ (-y₂.1) = 0 by rw [← neg_one_smul K_Q, hH.2.1, y₂.2.2.2.2, mul_zero], add_zero],
        show H f₂ e₂ = 1 by rw [hH.2.2.1, he2f2, map_one], mul_zero, mul_one] at hf
      rw [← hf, zero_smul] at h1
      exact Subtype.ext (sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left he2u))
    have hle := Nat.card_le_card_of_injective emb hemb_inj
    rw [Module.natCard_eq_pow_finrank (K := K_Q), Nat.card_eq_fintype_card, hQcard] at hle
    exact le_trans (Nat.pow_le_pow_right (Nat.pow_pos hp.out.pos) hWp_fr) hle

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

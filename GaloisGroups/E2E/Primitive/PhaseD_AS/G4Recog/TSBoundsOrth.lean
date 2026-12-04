import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSBoundsSpU

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4TSBoundsOrth

private lemma bilin_surj_dual {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Finite W]
    (B : LinearMap.BilinForm K W) (hB : B.Nondegenerate) (ℓ : W →ₗ[K] K) :
    ∃ y : W, ∀ x : W, B y x = ℓ x := by
  classical
  let _ : Module.Finite K W := Module.Finite.of_finite
  let b := Module.finBasis K W
  let Φ : W →ₗ[K] (Fin (Module.finrank K W) → K) :=
    { toFun := fun y i => B y (b i)
      map_add' := fun _ _ => funext fun _ => by simp
      map_smul' := fun _ _ => funext fun _ => by simp }
  have hΦ_inj : Function.Injective Φ := fun x y hxy => sub_eq_zero.1 (hB.1 (x - y) fun z => by
    have hz : z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    rw [hz, map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    have hΦi : B x (b i) = B y (b i) := congrFun hxy i
    rw [map_smul, smul_eq_mul, map_sub, LinearMap.sub_apply, sub_eq_zero.2 hΦi, mul_zero])
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_fin_fun])).1 hΦ_inj
  obtain ⟨y, hy⟩ := hΦ_surj (fun i => ℓ (b i))
  refine ⟨y, fun x => ?_⟩
  have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
  rw [hx, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  have hyi : B y (b i) = ℓ (b i) := congrFun hy i
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hyi]

private lemma orth_ts_arith {d k : ℕ} (hd5 : 5 ≤ d) (hk2 : 2 ≤ k) (h2k : 2 * k ≤ d)
    (hkd_ineq : 8 * k * (2 * d - 3 * k - 1) ≤ d * (d + 1) / 2 + 8) :
    24 ≤ d ∧ 3 * k + 6 ≤ d ∧ 2 * d ≤ k * (2 * d - 3 * k - 1) := by
  have h2 : 16 * k * (2 * d - 3 * k - 1) ≤ d * (d + 1) + 16 := by
    have hmul : 2 * (8 * k * (2 * d - 3 * k - 1)) = 16 * k * (2 * d - 3 * k - 1) := by ring
    omega
  have h2z : (16 : ℤ) * k * (2 * d - 3 * k - 1) ≤ d * (d + 1) + 16 := by
    have hle1 : 3 * k ≤ 2 * d := by omega
    have hle2 : 1 ≤ 2 * d - 3 * k := by omega
    zify [hle1, hle2] at h2; linarith
  have hd24 : 24 ≤ d := by
    by_contra hlt
    by_cases hd14 : 14 ≤ d
    · have hp1 : (0 : ℤ) ≤ (k - 2) * (d - 2 * k) := mul_nonneg (by omega) (by omega)
      have hp2 : (0 : ℤ) ≤ (k - 2) * (d - 14) := mul_nonneg (by omega) (by omega)
      have hp3 : (0 : ℤ) ≤ (d - 14) * (23 - d) := mul_nonneg (by omega) (by omega)
      nlinarith
    · have hk6 : k ≤ 6 := by omega
      have hp : (0 : ℤ) ≤ (d - 5) * (13 - d) := mul_nonneg (by omega) (by omega)
      interval_cases k <;> (norm_num at h2z; nlinarith)
  have h3k6 : 3 * k + 6 ≤ d := by
    by_contra hlt
    have hprod : (0 : ℤ) ≤ (3 * k - d + 5) * (d - 2 * k) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have h2d : 2 * d ≤ k * (2 * d - 3 * k - 1) := by
    have hle1 : 3 * k ≤ 2 * d := by omega
    have hle2 : 1 ≤ 2 * d - 3 * k := by omega
    zify [hle1, hle2]
    have hprod : (0 : ℤ) ≤ (k - 2) * (2 * d - 3 * k - 1) := mul_nonneg (by omega) (by omega)
    nlinarith
  exact ⟨hd24, h3k6, h2d⟩

theorem card_S_vec_quad_of_witt {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Finite W]
    (Q : QuadraticForm K W) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {r : ℕ} (hr : 1 ≤ r) (U : SubspaceK K W r) (hU : ∀ u ∈ U.1, Q u = 0) :
    (Fintype.card K ^ r - 1) * Fintype.card K ^ (Module.finrank K W - r - 1) ≤
      Nat.card {w : W // w ≠ 0 ∧ Q w = 0} := by
  classical
  let _ : Module.Finite K W := Module.Finite.of_finite
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  revert W
  induction r with
  | zero => omega
  | succ r' ih =>
    intro W _ _ _ Q hQ U hU
    let _ : Module.Finite K W := Module.Finite.of_finite
    -- Split `U = K ∙ e ⊕ U₁` with `dim U₁ = r'`.
    have : Nontrivial U.1 := Module.nontrivial_of_finrank_pos (R := K) (by rw [U.2]; omega)
    let bU : Module.Basis (Fin (r' + 1)) K U.1 := (Module.finBasis K U.1).reindex (finCongr U.2)
    let e : W := (bU ⟨0, by omega⟩).1
    have he0 : e ≠ 0 := fun h0 => bU.ne_zero ⟨0, by omega⟩ (Subtype.ext h0)
    have hQe : Q e = 0 := hU e (bU ⟨0, by omega⟩).2
    let U₁ : Submodule K W := Submodule.span K (Set.range fun i : Fin r' => (bU i.succ).1)
    have he_notin : e ∉ U₁ := by
      intro hmem
      have hli : LinearIndependent K (fun i : Fin (r' + 1) => (bU i).1) :=
        bU.linearIndependent.map' U.1.subtype U.1.ker_subtype
      rw [Fintype.linearIndependent_iff] at hli
      have hmap : U₁ = Submodule.map U.1.subtype (Submodule.span K (Set.range fun i : Fin r' => bU i.succ)) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [hmap] at hmem
      obtain ⟨y, hy, hye⟩ := hmem
      have hy_eq : y = bU ⟨0, by omega⟩ := Subtype.ext hye
      rw [hy_eq] at hy
      have hrepr : bU ⟨0, by omega⟩ ∈ Submodule.span K (Set.range fun i : Fin r' => bU i.succ) := hy
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hrepr
      obtain ⟨c, hc⟩ := hrepr
      have hsum : ∑ i : Fin (r' + 1), (Fin.cons (α := fun _ => K) (-1 : K) (fun j => c j) i) • (bU i).1 = 0 := by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        have h1 : (∑ i : Fin r', c i • bU i.succ).1 = (bU ⟨0, by omega⟩).1 := by
          have := congrArg Subtype.val hc
          simpa [Finsupp.sum_fintype] using this
        have h2 : ∑ i : Fin r', c i • (bU i.succ).1 = (bU ⟨0, by omega⟩).1 := by
          rw [← h1]; simp
        rw [h2, show (⟨0, by omega⟩ : Fin (r' + 1)) = 0 from rfl, neg_one_smul, neg_add_cancel]
      exact neg_ne_zero.2 one_ne_zero (hli (Fin.cons (α := fun _ => K) (-1 : K) (fun j => c j)) hsum ⟨0, by omega⟩)
    -- Find `y ∈ U₁^⊥` with `polarBilin Q e y = 1`.
    have hex_y : ∃ y : W, (∀ u ∈ U₁, QuadraticMap.polarBilin Q u y = 0) ∧ QuadraticMap.polarBilin Q e y = 1 := by
      let qMap := Submodule.mkQ U₁
      have hqe0 : qMap e ≠ 0 := fun h0 => he_notin ((Submodule.Quotient.mk_eq_zero U₁).1 h0)
      obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl (K ∙ qMap e)
      let eQ : (K × Q') ≃ₗ[K] (W ⧸ U₁) :=
        ((LinearEquiv.toSpanNonzeroSingleton K (W ⧸ U₁) (qMap e) hqe0).prodCongr (LinearEquiv.refl K Q')).trans
          (Submodule.prodEquivOfIsCompl (K ∙ qMap e) Q' hQ')
      let ℓ : W →ₗ[K] K := (LinearMap.fst K K Q').comp (eQ.symm.toLinearMap.comp qMap)
      obtain ⟨y, hy⟩ := bilin_surj_dual (QuadraticMap.polarBilin Q) hQ ℓ
      refine ⟨y, fun u hu => ?_, ?_⟩
      · rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]
        rw [hy u]; simp [ℓ, qMap, (Submodule.Quotient.mk_eq_zero U₁).2 hu]
      · rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]
        rw [hy e]; change (eQ.symm (qMap e)).1 = 1
        have hpair : eQ (1, 0) = qMap e := by simp [eQ]
        rw [← hpair, LinearEquiv.symm_apply_apply]
    obtain ⟨y, hyU1, hey⟩ := hex_y
    let f : W := y - Q y • e
    have hQf : Q f = 0 := by
      dsimp only [f]
      rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQe,
        smul_zero, add_zero, ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul,
        show QuadraticMap.polarBilin Q y e = 1 from by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hey]
      ring
    have hef : QuadraticMap.polarBilin Q e f = 1 := by
      have hee : QuadraticMap.polarBilin Q e e = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQe, smul_zero]
      dsimp only [f]; rw [map_sub, map_smul, smul_eq_mul, hey, hee, mul_zero, sub_zero]
    have hfe : QuadraticMap.polarBilin Q f e = 1 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hef
    have hee : QuadraticMap.polarBilin Q e e = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQe, smul_zero]
    have hff : QuadraticMap.polarBilin Q f f = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQf, smul_zero]
    let H : Submodule K W := K ∙ e ⊔ K ∙ f
    let W' : Submodule K W :=
      LinearMap.ker (QuadraticMap.polarBilin Q e) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q f)
    have hHW'_disj : Disjoint H W' := by
      rw [Submodule.disjoint_def]; intro x hxH hxW'
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxH
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
      have h1 : QuadraticMap.polarBilin Q e (c₁ • e + c₂ • f) = 0 := hxW'.1
      have h2 : QuadraticMap.polarBilin Q f (c₁ • e + c₂ • f) = 0 := hxW'.2
      simp only [map_add, map_smul, smul_eq_mul, hee, hff, hef, hfe, mul_zero, mul_one, zero_add, add_zero] at h1 h2
      rw [h1, h2]; simp
    have hHW'_sup : H ⊔ W' = ⊤ := by
      rw [eq_top_iff]; intro v _
      let c₁ := QuadraticMap.polarBilin Q f v
      let c₂ := QuadraticMap.polarBilin Q e v
      have hv : v - (c₁ • e + c₂ • f) ∈ W' := by
        constructor <;> change QuadraticMap.polarBilin Q _ _ = 0 <;>
          simp only [c₁, c₂, map_sub, map_add, map_smul, smul_eq_mul, hee, hff, hef, hfe,
            mul_zero, mul_one, zero_add, add_zero, sub_self]
      rw [show v = (c₁ • e + c₂ • f) + (v - (c₁ • e + c₂ • f)) by abel]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup
        (Submodule.smul_mem _ c₁ (Submodule.mem_span_singleton_self e))
        (Submodule.smul_mem _ c₂ (Submodule.mem_span_singleton_self f))) hv
    have hW'dim : Module.finrank K W' + 2 = Module.finrank K W := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq H W'
      rw [hHW'_sup, hHW'_disj.eq_bot, finrank_top, finrank_bot, add_zero] at h1
      have hHdim : Module.finrank K H = 2 := by
        have hli : LinearIndependent K ![e, f] := LinearIndependent.pair_iff.2 fun s t hst => by
          have h1 := congrArg (QuadraticMap.polarBilin Q e) hst
          have h2 := congrArg (QuadraticMap.polarBilin Q f) hst
          simp only [map_add, map_smul, map_zero, smul_eq_mul, hee, hff, hef, hfe,
            mul_zero, mul_one, zero_add, add_zero] at h1 h2
          exact ⟨h2, h1⟩
        have hsp : Submodule.span K (Set.range ![e, f]) = H := by
          have hr : Set.range ![e, f] = {e, f} := by
            ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
              Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
          rw [hr, Submodule.span_insert]
        rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
      omega
    have hW'nd : (QuadraticMap.polarBilin (Q.comp W'.subtype)).Nondegenerate := by
      have hsep : ∀ x : W', (∀ z : W', QuadraticMap.polarBilin Q x.1 z.1 = 0) → x = 0 := fun x hx => by
        apply Subtype.ext; apply hQ.1 x.1; intro v
        let c₁ := QuadraticMap.polarBilin Q f v
        let c₂ := QuadraticMap.polarBilin Q e v
        let v0 : W' := ⟨v - (c₁ • e + c₂ • f), by
          constructor <;> change QuadraticMap.polarBilin Q _ _ = 0 <;>
            simp only [c₁, c₂, map_sub, map_add, map_smul, smul_eq_mul, hee, hff, hef, hfe,
              mul_zero, mul_one, zero_add, add_zero, sub_self]⟩
        have hv : v = c₁ • e + c₂ • f + v0.1 := by simp [v0]
        have hxe : QuadraticMap.polarBilin Q x.1 e = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact x.2.1
        have hxf : QuadraticMap.polarBilin Q x.1 f = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact x.2.2
        rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxe, hxf,
          mul_zero, mul_zero, add_zero, zero_add]
        exact hx v0
      exact ⟨hsep, fun x hx => hsep x fun z => by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx z⟩
    have hU1_le_U : U₁ ≤ U.1 := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (bU i.succ).2)
    have hU1_le_W' : U₁ ≤ W' := fun u hu => by
      have hue : QuadraticMap.polarBilin Q e u = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQe, hU u (hU1_le_U hu),
          hU (e + u) (U.1.add_mem (bU ⟨0, by omega⟩).2 (hU1_le_U hu))]; ring
      have huf : QuadraticMap.polarBilin Q f u = 0 := by
        have huy : QuadraticMap.polarBilin Q y u = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hyU1 u hu
        dsimp only [f]; rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, huy, hue, mul_zero, sub_zero]
      exact ⟨hue, huf⟩
    have hcardW' : Nat.card W' = Fintype.card K ^ (Module.finrank K W - 2) := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := W'), Nat.card_eq_fintype_card,
        show Module.finrank K W' = Module.finrank K W - 2 by omega]
    cases r' with
    | zero =>
      -- Base `r = 1`: `(a, w') ↦ a • e + (-a⁻¹ * Q w') • f + w'`.
      let φ : Kˣ × W' → {w : W // w ≠ 0 ∧ Q w = 0} := fun ⟨a, w'⟩ =>
        ⟨(a : K) • e + (-(a : K)⁻¹ * Q w'.1) • f + w'.1, by
          have hpf : QuadraticMap.polarBilin Q f ((a : K) • e + (-(a : K)⁻¹ * Q w'.1) • f + w'.1) = a := by
            have hfw : QuadraticMap.polarBilin Q f w'.1 = 0 := w'.2.2
            simp only [map_add, map_smul, smul_eq_mul, hfe, hff, hfw, mul_one, mul_zero, add_zero]
          refine ⟨fun h0 => a.ne_zero (by rw [h0, map_zero] at hpf; exact hpf.symm), ?_⟩
          have hew : QuadraticMap.polarBilin Q e w'.1 = 0 := w'.2.1
          have hfw : QuadraticMap.polarBilin Q f w'.1 = 0 := w'.2.2
          rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, QuadraticMap.map_smul Q,
            hQe, hQf, smul_zero, smul_zero, add_zero, zero_add,
            ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hef, hew, hfw, mul_one, mul_zero, add_zero]
          field_simp [a.ne_zero]; ring⟩
      have hinj : Function.Injective φ := by
        rintro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ h
        have hval : (a₁ : K) • e + (-(a₁ : K)⁻¹ * Q w₁.1) • f + w₁.1 =
            (a₂ : K) • e + (-(a₂ : K)⁻¹ * Q w₂.1) • f + w₂.1 := congrArg Subtype.val h
        have ha : a₁ = a₂ := Units.ext (by
          have h1 := congrArg (QuadraticMap.polarBilin Q f) hval
          have hw1 : QuadraticMap.polarBilin Q f w₁.1 = 0 := w₁.2.2
          have hw2 : QuadraticMap.polarBilin Q f w₂.1 = 0 := w₂.2.2
          simp only [map_add, map_smul, smul_eq_mul, hfe, hff, hw1, hw2, mul_one, mul_zero, add_zero] at h1
          exact h1)
        subst ha
        have hbf : (-(a₁ : K)⁻¹ * Q w₁.1) = (-(a₁ : K)⁻¹ * Q w₂.1) := by
          have h1 := congrArg (QuadraticMap.polarBilin Q e) hval
          have hw1 : QuadraticMap.polarBilin Q e w₁.1 = 0 := w₁.2.1
          have hw2 : QuadraticMap.polarBilin Q e w₂.1 = 0 := w₂.2.1
          simp only [map_add, map_smul, smul_eq_mul, hee, hef, hw1, hw2, mul_one, mul_zero, zero_add, add_zero] at h1
          exact h1
        have hw : w₁ = w₂ := Subtype.ext (by rw [hbf] at hval; exact add_left_cancel hval)
        rw [hw]
      have hle := Nat.card_le_card_of_injective φ hinj
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units, hcardW'] at hle
      simpa [show Module.finrank K W - 1 - 1 = Module.finrank K W - 2 by omega] using hle
    | succ r'' =>
      -- Inductive step `r = r'' + 2`: combine `a ≠ 0` (`(q - 1) q^{m - 2}`) and `a = 0` (`q * |S_vec(W')|`).
      let U₁' : Submodule K W' := U₁.comap W'.subtype
      have hU1'dim : Module.finrank K U₁' = r'' + 1 := by
        have hmap : U₁'.map W'.subtype = U₁ := Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hU1_le_W')
        have heq := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W'.subtype Subtype.val_injective U₁')
        rw [hmap] at heq
        have hli : LinearIndependent K (fun i : Fin (r'' + 1) => (bU i.succ).1) :=
          (bU.linearIndependent.comp Fin.succ (Fin.succ_injective _)).map' U.1.subtype U.1.ker_subtype
        rw [heq, finrank_span_eq_card hli, Fintype.card_fin]
      have hIH := ih (by omega) (W := W') (Q.comp W'.subtype) hW'nd ⟨U₁', hU1'dim⟩
        (fun u hu => hU u.1 (hU1_le_U hu))
      have h2r : 2 * (r'' + 1) ≤ Module.finrank K W' := by
        let Q' := Q.comp W'.subtype
        let ev : W' →ₗ[K] (Fin (r'' + 1) → K) :=
          { toFun := fun x i => QuadraticMap.polarBilin Q' ((Module.finBasis K U₁').reindex (finCongr hU1'dim) i).1 x
            map_add' := fun _ _ => funext fun _ => map_add _ _ _
            map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
        have hev_surj : Function.Surjective ev := fun g => by
          let b1 := (Module.finBasis K U₁').reindex (finCongr hU1'dim)
          obtain ⟨C, hC⟩ := Submodule.exists_isCompl U₁'
          let gExt : W' →ₗ[K] K := ((b1.constr K g).comp (LinearMap.fst K U₁' C)).comp
            (Submodule.prodEquivOfIsCompl U₁' C hC).symm.toLinearMap
          obtain ⟨x, hx⟩ := bilin_surj_dual (QuadraticMap.polarBilin Q') hW'nd gExt
          refine ⟨x, funext fun i => ?_⟩
          have h1 := hx (b1 i).1
          have hpair : Submodule.prodEquivOfIsCompl U₁' C hC (b1 i, 0) = (b1 i).1 := by simp
          have h2 : gExt (b1 i).1 = g i := by
            change (b1.constr K g) ((Submodule.prodEquivOfIsCompl U₁' C hC).symm (b1 i).1).1 = g i
            rw [← hpair, LinearEquiv.symm_apply_apply]; simp
          change QuadraticMap.polarBilin Q' (b1 i).1 x = g i
          rw [show QuadraticMap.polarBilin Q' (b1 i).1 x = QuadraticMap.polarBilin Q' x (b1 i).1 from by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]]
          exact h1.trans h2
        have hU1_ker : U₁' ≤ LinearMap.ker ev := fun x hx => funext fun i => by
          let b1 := (Module.finBasis K U₁').reindex (finCongr hU1'dim)
          change QuadraticMap.polarBilin Q (b1 i).1.1 x.1 = 0
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
            hU (b1 i).1.1 (hU1_le_U (b1 i).2), hU x.1 (hU1_le_U hx),
            hU ((b1 i).1.1 + x.1) (U.1.add_mem (hU1_le_U (b1 i).2) (hU1_le_U hx))]
          ring
        have hrk := LinearMap.finrank_range_add_finrank_ker ev
        rw [LinearMap.range_eq_top.2 hev_surj, finrank_top, Module.finrank_fin_fun] at hrk
        have hle := Submodule.finrank_mono hU1_ker
        rw [hU1'dim] at hle; omega
      let S' := {w' : W' // w' ≠ 0 ∧ Q w'.1 = 0}
      let φ : (Kˣ × W') ⊕ (K × S') → {w : W // w ≠ 0 ∧ Q w = 0} := fun x =>
        match x with
        | Sum.inl ⟨a, w'⟩ =>
          ⟨(a : K) • e + (-(a : K)⁻¹ * Q w'.1) • f + w'.1, by
            have hpf : QuadraticMap.polarBilin Q f ((a : K) • e + (-(a : K)⁻¹ * Q w'.1) • f + w'.1) = a := by
              have hfw : QuadraticMap.polarBilin Q f w'.1 = 0 := w'.2.2
              simp only [map_add, map_smul, smul_eq_mul, hfe, hff, hfw, mul_one, mul_zero, add_zero]
            refine ⟨fun h0 => a.ne_zero (by rw [h0, map_zero] at hpf; exact hpf.symm), ?_⟩
            have hew : QuadraticMap.polarBilin Q e w'.1 = 0 := w'.2.1
            have hfw : QuadraticMap.polarBilin Q f w'.1 = 0 := w'.2.2
            rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, QuadraticMap.map_smul Q,
              hQe, hQf, smul_zero, smul_zero, add_zero, zero_add,
              ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hef, hew, hfw, mul_one, mul_zero, add_zero]
            field_simp [a.ne_zero]; ring⟩
        | Sum.inr ⟨b, w'⟩ =>
          ⟨b • f + w'.1.1, by
            refine ⟨fun h0 => w'.2.1 (Subtype.ext ?_), ?_⟩
            · have hb : b = 0 := by
                have h1 := congrArg (QuadraticMap.polarBilin Q e) h0
                have hew : QuadraticMap.polarBilin Q e w'.1.1 = 0 := w'.1.2.1
                simp only [map_add, map_smul, map_zero, smul_eq_mul, hef, hew, mul_one, add_zero] at h1
                exact h1
              simpa [hb] using h0
            · have hfw : QuadraticMap.polarBilin Q f w'.1.1 = 0 := w'.1.2.2
              rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQf, smul_zero, zero_add,
                w'.2.2, zero_add, ← QuadraticMap.polarBilin_apply_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
                hfw, mul_zero]⟩
      have hinj : Function.Injective φ := by
        rintro (⟨a₁, w₁⟩ | ⟨b₁, w₁⟩) (⟨a₂, w₂⟩ | ⟨b₂, w₂⟩) h
        · have hval : (a₁ : K) • e + (-(a₁ : K)⁻¹ * Q w₁.1) • f + w₁.1 =
              (a₂ : K) • e + (-(a₂ : K)⁻¹ * Q w₂.1) • f + w₂.1 := congrArg Subtype.val h
          have ha : a₁ = a₂ := Units.ext (by
            have h1 := congrArg (QuadraticMap.polarBilin Q f) hval
            have hw1 : QuadraticMap.polarBilin Q f w₁.1 = 0 := w₁.2.2
            have hw2 : QuadraticMap.polarBilin Q f w₂.1 = 0 := w₂.2.2
            simp only [map_add, map_smul, smul_eq_mul, hfe, hff, hw1, hw2, mul_one, mul_zero, add_zero] at h1
            exact h1)
          subst ha
          have hbf : (-(a₁ : K)⁻¹ * Q w₁.1) = (-(a₁ : K)⁻¹ * Q w₂.1) := by
            have h1 := congrArg (QuadraticMap.polarBilin Q e) hval
            have hw1 : QuadraticMap.polarBilin Q e w₁.1 = 0 := w₁.2.1
            have hw2 : QuadraticMap.polarBilin Q e w₂.1 = 0 := w₂.2.1
            simp only [map_add, map_smul, smul_eq_mul, hee, hef, hw1, hw2, mul_one, mul_zero, zero_add, add_zero] at h1
            exact h1
          have hw : w₁ = w₂ := Subtype.ext (by rw [hbf] at hval; exact add_left_cancel hval)
          rw [hw]
        · exfalso; apply a₁.ne_zero
          have hval : (a₁ : K) • e + (-(a₁ : K)⁻¹ * Q w₁.1) • f + w₁.1 = b₂ • f + w₂.1.1 := congrArg Subtype.val h
          have h1 := congrArg (QuadraticMap.polarBilin Q f) hval
          have hw1 : QuadraticMap.polarBilin Q f w₁.1 = 0 := w₁.2.2
          have hw2 : QuadraticMap.polarBilin Q f w₂.1.1 = 0 := w₂.1.2.2
          simp only [map_add, map_smul, smul_eq_mul, hfe, hff, hw1, hw2, mul_one, mul_zero, add_zero] at h1
          exact h1
        · exfalso; apply a₂.ne_zero
          have hval : b₁ • f + w₁.1.1 = (a₂ : K) • e + (-(a₂ : K)⁻¹ * Q w₂.1) • f + w₂.1 := congrArg Subtype.val h
          have h1 := congrArg (QuadraticMap.polarBilin Q f) hval
          have hw1 : QuadraticMap.polarBilin Q f w₁.1.1 = 0 := w₁.1.2.2
          have hw2 : QuadraticMap.polarBilin Q f w₂.1 = 0 := w₂.2.2
          simp only [map_add, map_smul, smul_eq_mul, hfe, hff, hw1, hw2, mul_one, mul_zero, add_zero] at h1
          exact h1.symm
        · have hval : b₁ • f + w₁.1.1 = b₂ • f + w₂.1.1 := congrArg Subtype.val h
          have hb : b₁ = b₂ := by
            have h1 := congrArg (QuadraticMap.polarBilin Q e) hval
            have hw1 : QuadraticMap.polarBilin Q e w₁.1.1 = 0 := w₁.1.2.1
            have hw2 : QuadraticMap.polarBilin Q e w₂.1.1 = 0 := w₂.1.2.1
            simp only [map_add, map_smul, smul_eq_mul, hef, hw1, hw2, mul_one, add_zero] at h1
            exact h1
          subst hb
          have hw : w₁ = w₂ := Subtype.ext (Subtype.ext (add_left_cancel hval))
          rw [hw]
      have hle := Nat.card_le_card_of_injective φ hinj
      rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ),
        Fintype.card_units, Nat.card_eq_fintype_card (α := K), hcardW'] at hle
      have hexp1 : Module.finrank K W' - (r'' + 1) - 1 + 1 = Module.finrank K W - (r'' + 2) - 1 := by omega
      have hexp2 : Module.finrank K W - 2 = (r'' + 1) + (Module.finrank K W - (r'' + 2) - 1) := by omega
      have htel : (Fintype.card K ^ (r'' + 2) - 1) * Fintype.card K ^ (Module.finrank K W - (r'' + 2) - 1) =
          (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W - 2) +
          Fintype.card K * ((Fintype.card K ^ (r'' + 1) - 1) * Fintype.card K ^ (Module.finrank K W' - (r'' + 1) - 1)) := by
        have h1 : Fintype.card K * ((Fintype.card K ^ (r'' + 1) - 1) * Fintype.card K ^ (Module.finrank K W' - (r'' + 1) - 1)) =
            (Fintype.card K ^ (r'' + 1) - 1) * Fintype.card K ^ (Module.finrank K W - (r'' + 2) - 1) := by
          rw [mul_left_comm, ← pow_succ', hexp1]
        rw [h1]; conv_rhs => rw [hexp2, pow_add, ← mul_assoc]
        rw [← add_mul]
        congr 1
        have hle1 : 1 ≤ Fintype.card K := by omega
        have hle2 : 1 ≤ Fintype.card K ^ (r'' + 1) := pow_pos Fintype.card_pos _
        have hle3 : 1 ≤ Fintype.card K ^ (r'' + 2) := pow_pos Fintype.card_pos _
        zify [hle1, hle2, hle3]; rw [pow_succ']; ring
      rw [htel]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hIH) _).trans hle

/-! ## 2. Ordered-Basis Lower Bounds on `|TS_k|` for `Sp`, `O`, and `SU` -/

/-- For a nondegenerate alternating form `B` on `K^d` (`1 ≤ k`, `2 * k ≤ d`):
`q^{k(2d - 3k + 1) / 2} ≤ |TSAlt B k|`. -/
theorem card_TSQuad_ge (hPrimLit : PrimitiveLiterature) {K : Type} [Field K] [Fintype K] {d k : ℕ}
    (Q : QuadraticForm K (Fin d → K)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hk1 : 1 ≤ k) (h2k : 2 * k ≤ d) (hne : (TSQuad Q k).Nonempty) :
    Fintype.card K ^ (k * (2 * d - 3 * k - 1) / 2) ≤ Nat.card (TSQuad Q k) := by
  classical
  let V := Fin d → K
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨U₀, hU₀⟩ := hne
  let Bases (j : ℕ) := {f : Fin j → V // LinearIndependent K f ∧ ∀ u ∈ Submodule.span K (Set.range f), Q u = 0}
  have hstep : ∀ j : ℕ, j < k →
      Nat.card (Bases j) * (Fintype.card K ^ j * ((Fintype.card K ^ (k - j) - 1) * Fintype.card K ^ (d - k - j - 1))) ≤
        Nat.card (Bases (j + 1)) := by
    intro j hj
    let _ : Fintype (Bases j) := Fintype.ofFinite _
    let _ : Fintype (Bases (j + 1)) := Fintype.ofFinite _
    have hfib : ∀ f : Bases j,
        Fintype.card K ^ j * ((Fintype.card K ^ (k - j) - 1) * Fintype.card K ^ (d - k - j - 1)) ≤
          Nat.card {v : V // v ∉ Submodule.span K (Set.range f.1) ∧ Q v = 0 ∧
            ∀ a : Fin j, QuadraticMap.polarBilin Q (f.1 a) v = 0} := fun f => by
      let U : Submodule K V := Submodule.span K (Set.range f.1)
      have hUdim : Module.finrank K U = j := by rw [finrank_span_eq_card f.2.1, Fintype.card_fin]
      let Uperp : Submodule K V :=
        { carrier := {v | ∀ a : Fin j, QuadraticMap.polarBilin Q (f.1 a) v = 0}
          add_mem' := fun hx hy a => by change QuadraticMap.polarBilin Q (f.1 a) (_ + _) = 0; rw [map_add, hx a, hy a, add_zero]
          zero_mem' := fun a => map_zero _
          smul_mem' := fun c _ hx a => by change QuadraticMap.polarBilin Q (f.1 a) (c • _) = 0; rw [map_smul, smul_eq_mul, hx a, mul_zero] }
      have hU_le : U ≤ Uperp := Submodule.span_le.2 (by
        rintro _ ⟨b, rfl⟩ a
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
          f.2.2 (f.1 a) (Submodule.subset_span ⟨a, rfl⟩), f.2.2 (f.1 b) (Submodule.subset_span ⟨b, rfl⟩),
          f.2.2 (f.1 a + f.1 b) (U.add_mem (Submodule.subset_span ⟨a, rfl⟩) (Submodule.subset_span ⟨b, rfl⟩))]
        ring)
      -- Use Witt to extend `U` to a `k`-space `U' ∈ TSQuad Q k` containing `U`!
      let bU0 : Module.Basis (Fin k) K U₀.1 := (Module.finBasis K U₀.1).reindex (finCongr U₀.2)
      let U0j : Submodule K V := Submodule.span K (Set.range fun i : Fin j => (bU0 ⟨i.1, by omega⟩).1)
      have hli0 : LinearIndependent K (fun i : Fin j => (bU0 ⟨i.1, by omega⟩).1) :=
        (bU0.linearIndependent.comp (fun i : Fin j => ⟨i.1, by omega⟩) (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))).map'
          U₀.1.subtype U₀.1.ker_subtype
      let b0j : Module.Basis (Fin j) K U0j := Module.Basis.span hli0
      let bUj : Module.Basis (Fin j) K U := Module.Basis.span f.2.1
      let eIso : U0j ≃ₗ[K] U := b0j.equiv bUj (Equiv.refl (Fin j))
      have heIso_Q : ∀ x : U0j, Q (eIso x).1 = Q x.1 := fun x => by
        have hxU0 : x.1 ∈ U₀.1 := (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (bU0 ⟨i.1, by omega⟩).2)) x.2
        rw [f.2.2 (eIso x).1 (eIso x).2, hU₀ x.1 hxU0]
      obtain ⟨gL, hgQ, hgu⟩ := hPrimLit.wittGeneral.2 K d Q hQ U0j U eIso heIso_Q
      let U' : Submodule K V := U₀.1.map gL.toLinearMap
      have hU'_ts : ∀ x ∈ U', Q x = 0 := by rintro _ ⟨x, hx, rfl⟩; change Q (gL x) = 0; rw [hgQ]; exact hU₀ x hx
      have hU_le_U' : U ≤ U' := fun u hu => by
        obtain ⟨x, hx⟩ := eIso.surjective ⟨u, hu⟩
        have hx0 : x.1 ∈ U₀.1 := (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (bU0 ⟨i.1, by omega⟩).2)) x.2
        exact ⟨x.1, hx0, (hgu x).trans (congrArg Subtype.val hx)⟩
      have hU'_le_Up : U' ≤ Uperp := fun w hw a => by
        have ha : f.1 a ∈ U' := hU_le_U' (Submodule.subset_span ⟨a, rfl⟩)
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hU'_ts _ ha, hU'_ts _ hw,
          hU'_ts _ (U'.add_mem ha hw)]; ring
      have hU'dim : Module.finrank K U' = k := by
        rw [LinearEquiv.finrank_map_eq, U₀.2]
      -- Pass to the nondegenerate complement `C_sub` of `U` inside `Uperp`!
      let U_in : Submodule K Uperp := U.comap Uperp.subtype
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl U_in
      let C_sub : Submodule K V := C.map Uperp.subtype
      have hdimUp : Module.finrank K Uperp = d - j := by
        let ev : V →ₗ[K] (Fin j → K) :=
          { toFun := fun v a => QuadraticMap.polarBilin Q (f.1 a) v
            map_add' := fun _ _ => funext fun _ => map_add _ _ _
            map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
        have hev_surj : Function.Surjective ev := fun g => by
          obtain ⟨Ucomp, hUcomp⟩ := Submodule.exists_isCompl U
          let gExt : V →ₗ[K] K := ((bUj.constr K g).comp (LinearMap.fst K U Ucomp)).comp
            (Submodule.prodEquivOfIsCompl U Ucomp hUcomp).symm.toLinearMap
          obtain ⟨x, hx⟩ := bilin_surj_dual (QuadraticMap.polarBilin Q) hQ gExt
          refine ⟨x, funext fun a => ?_⟩
          have h1 := hx (f.1 a)
          have hpair : Submodule.prodEquivOfIsCompl U Ucomp hUcomp (bUj a, 0) = f.1 a := by
            change (bUj a).1 + 0 = f.1 a; rw [add_zero]; exact congrArg Subtype.val (Module.Basis.span_apply f.2.1 a)
          have h2 : gExt (f.1 a) = g a := by
            change (bUj.constr K g) ((Submodule.prodEquivOfIsCompl U Ucomp hUcomp).symm (f.1 a)).1 = g a
            rw [← hpair, LinearEquiv.symm_apply_apply]; simp
          change QuadraticMap.polarBilin Q (f.1 a) x = g a
          rw [show QuadraticMap.polarBilin Q (f.1 a) x = QuadraticMap.polarBilin Q x (f.1 a) from by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]]
          exact h1.trans h2
        have hker : LinearMap.ker ev = Uperp := by ext v; simp [ev, Uperp, LinearMap.mem_ker, funext_iff]
        have hrk := LinearMap.finrank_range_add_finrank_ker ev
        rw [LinearMap.range_eq_top.2 hev_surj, finrank_top, hker, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
        omega
      have hUin_dim : Module.finrank K U_in = j := by
        have hmap : U_in.map Uperp.subtype = U := Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hU_le)
        rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Uperp.subtype Subtype.val_injective U_in), hmap, hUdim]
      have hCdim : Module.finrank K C = d - 2 * j := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq U_in C
        rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hUin_dim, hdimUp] at h1
        omega
      have hCsub_dim : Module.finrank K C_sub = d - 2 * j := by
        rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Uperp.subtype Subtype.val_injective C), hCdim]
      have hC_nd : (QuadraticMap.polarBilin (Q.comp C_sub.subtype)).Nondegenerate := by
        have hsep : ∀ x : C_sub, (∀ y : C_sub, QuadraticMap.polarBilin Q x.1 y.1 = 0) → x = 0 := fun x hx => by
          obtain ⟨xC, hxC, hxCeq⟩ := x.2
          have hxUp : ∀ w ∈ Uperp, QuadraticMap.polarBilin Q x.1 w = 0 := fun w hw => by
            obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.1 (show (⟨w, hw⟩ : Uperp) ∈ U_in ⊔ C by rw [hC.sup_eq_top]; trivial)
            have hw_eq : w = u.1 + c.1 := congrArg Subtype.val huc.symm
            have hxu : QuadraticMap.polarBilin Q x.1 u.1 = 0 := by
              have hu' : u.1 ∈ Submodule.span K (Set.range f.1) := hu
              rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu'
              obtain ⟨coeffs, hcoeffs⟩ := hu'
              rw [← hcoeffs, Finsupp.sum, map_sum]
              exact Finset.sum_eq_zero fun a _ => by
                rw [map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
                  ← QuadraticMap.polarBilin_apply_apply, ← hxCeq]
                change _ * QuadraticMap.polarBilin Q (f.1 a) xC.1 = 0
                rw [xC.2 a, mul_zero]
            rw [hw_eq, map_add, hxu, zero_add]; exact hx ⟨c.1, c, hc, rfl⟩
          let UpP : Submodule K V :=
            { carrier := {v | ∀ w ∈ Uperp, QuadraticMap.polarBilin Q v w = 0}
              add_mem' := fun ha hb w hw => by change QuadraticMap.polarBilin Q (_ + _) w = 0; simp [ha w hw, hb w hw]
              zero_mem' := fun _ _ => by simp
              smul_mem' := fun c _ ha w hw => by change QuadraticMap.polarBilin Q (c • _) w = 0; simp [ha w hw] }
          have hU_le_UpP : U ≤ UpP := fun u hu w hw => by
            rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
            obtain ⟨coeffs, rfl⟩ := hu
            simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
            exact Finset.sum_eq_zero fun a _ => by rw [hw a, mul_zero]
          have hdimUpP : Module.finrank K UpP ≤ j := by
            let ev2 : V →ₗ[K] (Fin (Module.finrank K Uperp) → K) :=
              { toFun := fun v i => QuadraticMap.polarBilin Q v ((Module.finBasis K Uperp) i).1
                map_add' := fun _ _ => funext fun _ => by simp
                map_smul' := fun _ _ => funext fun _ => by simp }
            have hev2_surj : Function.Surjective ev2 := fun g => by
              obtain ⟨Wcomp, hWcomp⟩ := Submodule.exists_isCompl Uperp
              let bUp := Module.finBasis K Uperp
              let gExt : V →ₗ[K] K := ((bUp.constr K g).comp (LinearMap.fst K Uperp Wcomp)).comp
                (Submodule.prodEquivOfIsCompl Uperp Wcomp hWcomp).symm.toLinearMap
              obtain ⟨v, hv⟩ := bilin_surj_dual (QuadraticMap.polarBilin Q) hQ gExt
              refine ⟨v, funext fun i => ?_⟩
              have h1 := hv (bUp i).1
              have hpair : Submodule.prodEquivOfIsCompl Uperp Wcomp hWcomp (bUp i, 0) = (bUp i).1 := by simp
              have h2 : gExt (bUp i).1 = g i := by
                change (bUp.constr K g) ((Submodule.prodEquivOfIsCompl Uperp Wcomp hWcomp).symm (bUp i).1).1 = g i
                rw [← hpair, LinearEquiv.symm_apply_apply]; simp
              exact h1.trans h2
            have hUpP_ker : UpP ≤ LinearMap.ker ev2 := fun v hv => funext fun i => hv _ ((Module.finBasis K Uperp) i).2
            have hrk := LinearMap.finrank_range_add_finrank_ker ev2
            rw [LinearMap.range_eq_top.2 hev2_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
            have hle := Submodule.finrank_mono hUpP_ker
            omega
          have hUpP_eq : U = UpP := Submodule.eq_of_le_of_finrank_eq hU_le_UpP
            (le_antisymm (Submodule.finrank_mono hU_le_UpP) (by omega))
          have hxU : xC ∈ U_in := by change xC.1 ∈ U; rw [hUpP_eq]; exact fun w hw => by rw [show xC.1 = x.1 from hxCeq]; exact hxUp w hw
          have hx0 : xC = 0 := (Submodule.disjoint_def.1 hC.disjoint) xC hxU hxC
          exact Subtype.ext (by rw [← hxCeq]; change xC.1 = 0; rw [hx0]; rfl)
        exact ⟨hsep, fun x hx => hsep x fun y => by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
      -- `C_sub ∩ U'` is a totally singular `(k - j)`-subspace of `C_sub`!
      let U'_in : Submodule K Uperp := U'.comap Uperp.subtype
      have hU'in_dim : Module.finrank K U'_in = k := by
        have hmap : U'_in.map Uperp.subtype = U' := Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hU'_le_Up)
        rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Uperp.subtype Subtype.val_injective U'_in), hmap, hU'dim]
      let W_ts : Submodule K C_sub := (U' ⊓ C_sub).comap C_sub.subtype
      have hW_ts_dim : Module.finrank K W_ts = k - j := by
        have hmap : W_ts.map C_sub.subtype = U' ⊓ C_sub := Submodule.map_comap_eq_self (by simp [Submodule.range_subtype])
        rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective C_sub.subtype Subtype.val_injective W_ts), hmap]
        have heq_inf : (U'_in ⊓ C).map Uperp.subtype = U' ⊓ C_sub := by
          ext v; simp only [Submodule.mem_map, Submodule.mem_inf, U'_in, C_sub, Submodule.mem_comap]
          constructor
          · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩; exact ⟨hw1, ⟨w, hw2, rfl⟩⟩
          · rintro ⟨hv1, ⟨w, hw2, rfl⟩⟩; exact ⟨w, ⟨hv1, hw2⟩, rfl⟩
        rw [← heq_inf, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Uperp.subtype Subtype.val_injective (U'_in ⊓ C))]
        have hUin_le : U_in ≤ U'_in := fun x hx => hU_le_U' hx
        have hsup_eq : U'_in ⊔ C = ⊤ :=
          top_unique (hC.sup_eq_top ▸ sup_le_sup_right hUin_le C)
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq U'_in C
        rw [hsup_eq, finrank_top, hU'in_dim, hCdim, hdimUp] at h1; omega
      have hC_S := card_S_vec_quad_of_witt (Q.comp C_sub.subtype) hC_nd (by omega : 1 ≤ k - j)
        ⟨W_ts, hW_ts_dim⟩ (fun c hc => hU'_ts c.1 hc.1)
      rw [hCsub_dim, show d - 2 * j - (k - j) - 1 = d - k - j - 1 by omega] at hC_S
      -- Every `(u, c) ∈ U × {c : C_sub // c ≠ 0 ∧ Q c = 0}` gives `u + c ∈ Uperp \ U` with `Q (u + c) = 0`!
      have hC_sub_le : C_sub ≤ Uperp := by rintro _ ⟨w, -, rfl⟩; exact w.2
      have hU_Csub_disj : Disjoint U C_sub := by
        rw [Submodule.disjoint_def]; intro x hxU hxC
        obtain ⟨w, hw, rfl⟩ := hxC
        have hw0 : w = 0 := (Submodule.disjoint_def.1 hC.disjoint) w hxU hw
        rw [hw0]; rfl
      let ψ_lift : U × {c : C_sub // c ≠ 0 ∧ Q c.1 = 0} →
          {v : V // v ∉ U ∧ Q v = 0 ∧ ∀ a : Fin j, QuadraticMap.polarBilin Q (f.1 a) v = 0} := fun ⟨u, c⟩ =>
        ⟨u.1 + c.1.1, by
          refine ⟨fun hmem => c.2.1 (Subtype.ext ?_), ?_, fun a => ?_⟩
          · have hcU : c.1.1 ∈ U := by
              have : c.1.1 = (u.1 + c.1.1) - u.1 := by abel
              rw [this]; exact U.sub_mem hmem u.2
            exact (Submodule.disjoint_def.1 hU_Csub_disj) c.1.1 hcU c.1.2
          · rw [QuadraticMap.map_add Q, f.2.2 u.1 u.2, c.2.2, zero_add, zero_add,
              ← QuadraticMap.polarBilin_apply_apply]
            have hu_mem := u.2
            rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu_mem
            obtain ⟨coeffs, hcoeffs⟩ := hu_mem
            rw [← hcoeffs, Finsupp.sum, map_sum, LinearMap.sum_apply]
            exact Finset.sum_eq_zero fun a _ => by
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hC_sub_le c.1.2 a, mul_zero]
          · rw [map_add, hU_le u.2 a, hC_sub_le c.1.2 a, add_zero]⟩
      have hinj_lift : Function.Injective ψ_lift := by
        rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h
        have hval : u₁.1 + c₁.1.1 = u₂.1 + c₂.1.1 := congrArg Subtype.val h
        have hdiff : c₁.1.1 - c₂.1.1 ∈ U := by
          have : c₁.1.1 - c₂.1.1 = u₂.1 - u₁.1 := by
            have := congrArg (· - u₁.1 - c₂.1.1) hval; simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
          rw [this]; exact U.sub_mem u₂.2 u₁.2
        have hc0 : c₁.1.1 - c₂.1.1 = 0 := (Submodule.disjoint_def.1 hU_Csub_disj) _ hdiff (C_sub.sub_mem c₁.1.2 c₂.1.2)
        have hc_eq : c₁ = c₂ := Subtype.ext (Subtype.ext (sub_eq_zero.1 hc0))
        subst hc_eq
        have hu_eq : u₁ = u₂ := Subtype.ext (add_right_cancel hval)
        rw [hu_eq]
      have hle_lift := Nat.card_le_card_of_injective ψ_lift hinj_lift
      rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card, hUdim] at hle_lift
      exact (Nat.mul_le_mul_left _ hC_S).trans hle_lift
    let emb : (Σ f : Bases j, {v : V // v ∉ Submodule.span K (Set.range f.1) ∧ Q v = 0 ∧
        ∀ a : Fin j, QuadraticMap.polarBilin Q (f.1 a) v = 0}) → Bases (j + 1) := fun ⟨f, v⟩ =>
      ⟨Fin.snoc f.1 v.1, linearIndependent_fin_snoc f.2.1 v.2.1, fun w hw => by
        rw [span_fin_snoc] at hw
        obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
        rw [QuadraticMap.map_add Q, f.2.2 u hu, QuadraticMap.map_smul Q, v.2.2.1, smul_zero, zero_add, zero_add,
          ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul]
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
        obtain ⟨coeffs, rfl⟩ := hu
        simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have h0 : ∑ a ∈ coeffs.support, coeffs a * QuadraticMap.polarBilin Q (f.1 a) v.1 = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [v.2.2.2 a, mul_zero]
        rw [h0, mul_zero]⟩
    have hinj : Function.Injective emb := by
      rintro ⟨f₁, v₁⟩ ⟨f₂, v₂⟩ h
      have hval := congrArg Subtype.val h
      have hf : f₁ = f₂ := Subtype.ext (funext fun i => by have := congrFun hval i.castSucc; simpa [emb] using this)
      subst hf
      have hv : v₁ = v₂ := Subtype.ext (by have := congrFun hval (Fin.last j); simpa [emb] using this)
      rw [hv]
    have hle := Nat.card_le_card_of_injective emb hinj
    rw [Nat.card_eq_fintype_card (α := Σ _ : Bases j, _), Fintype.card_sigma] at hle
    calc Nat.card (Bases j) * (Fintype.card K ^ j * ((Fintype.card K ^ (k - j) - 1) * Fintype.card K ^ (d - k - j - 1)))
        = ∑ _f : Bases j, (Fintype.card K ^ j * ((Fintype.card K ^ (k - j) - 1) * Fintype.card K ^ (d - k - j - 1))) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ∑ f : Bases j, Fintype.card {v : V // v ∉ Submodule.span K (Set.range f.1) ∧ Q v = 0 ∧
            ∀ a : Fin j, QuadraticMap.polarBilin Q (f.1 a) v = 0} :=
            Finset.sum_le_sum fun f _ => by
              rw [← Nat.card_eq_fintype_card (α := {v : V // v ∉ Submodule.span K (Set.range f.1) ∧ Q v = 0 ∧
                ∀ a : Fin j, QuadraticMap.polarBilin Q (f.1 a) v = 0})]; exact hfib f
      _ ≤ Nat.card (Bases (j + 1)) := hle
  have hprod_le : ∀ m : ℕ, m ≤ k →
      (∏ j : Fin m, (Fintype.card K ^ j.1 * ((Fintype.card K ^ (k - j.1) - 1) * Fintype.card K ^ (d - k - j.1 - 1)))) ≤
        Nat.card (Bases m) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Fin.prod_univ_zero]
      exact Nat.card_pos_iff.2 ⟨⟨Fin.elim0, linearIndependent_empty_type, fun u hu => by
        have h0 : u = 0 := by simpa using hu
        rw [h0, map_zero]⟩, inferInstance⟩
    | succ m' ih =>
      rw [Fin.prod_univ_castSucc]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (hstep m' (by omega))
  have hB_eq : Nat.card (Bases k) =
      Nat.card (TSQuad Q k) * ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) := by
    let toTS : Bases k → TSQuad Q k := fun f =>
      ⟨⟨Submodule.span K (Set.range f.1), by rw [finrank_span_eq_card f.2.1, Fintype.card_fin]⟩, f.2.2⟩
    let _ : Fintype (Bases k) := Fintype.ofFinite _
    let _ : Fintype (TSQuad Q k) := Fintype.ofFinite _
    have hbij : Bases k ≃ Σ U : TSQuad Q k, {f : Fin k → V // LinearIndependent K f ∧ Submodule.span K (Set.range f) = U.1.1} :=
      { toFun := fun f => ⟨toTS f, ⟨f.1, f.2.1, rfl⟩⟩
        invFun := fun ⟨U, f⟩ => ⟨f.1, f.2.1, fun u hu => U.2 u (f.2.2 ▸ hu)⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨⟨W, hW⟩, hU⟩, ⟨f, hli, hsp⟩⟩ => by dsimp only at hsp; subst hsp; rfl }
    rw [Nat.card_eq_fintype_card, Fintype.card_congr hbij, Fintype.card_sigma]
    calc ∑ U : TSQuad Q k, Fintype.card {f : Fin k → V // LinearIndependent K f ∧ Submodule.span K (Set.range f) = U.1.1}
        = ∑ _U : TSQuad Q k, ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) :=
            Finset.sum_congr rfl fun U _ => by rw [← Nat.card_eq_fintype_card, card_ordered_bases_eq_prod]
      _ = Nat.card (TSQuad Q k) * ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hprod_pos : 0 < ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) :=
    Finset.prod_pos fun j _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) j.2)
  have hterm : ∀ j : Fin k,
      Fintype.card K ^ (d - k - j.1 - 1) * (Fintype.card K ^ k - Fintype.card K ^ j.1) =
        Fintype.card K ^ j.1 * ((Fintype.card K ^ (k - j.1) - 1) * Fintype.card K ^ (d - k - j.1 - 1)) := fun j => by
    have hfac : Fintype.card K ^ k - Fintype.card K ^ j.1 =
        Fintype.card K ^ j.1 * (Fintype.card K ^ (k - j.1) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show j.1 + (k - j.1) = k by omega]
    rw [hfac]; ring
  have hsum_exp : ∑ j : Fin k, (d - k - j.1 - 1) = k * (2 * d - 3 * k - 1) / 2 := by
    have h2 : 2 * ∑ j : Fin k, (d - k - j.1 - 1) = k * (2 * d - 3 * k - 1) := by
      have hsum_id : 2 * ∑ j : Fin k, j.1 = k * (k - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun x => x), mul_comm]; exact Finset.sum_range_id_mul_two k
      have hsub : ∑ j : Fin k, (d - k - j.1 - 1) + ∑ j : Fin k, j.1 = k * (d - k - 1) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j : Fin k, (d - k - j.1 - 1 + j.1) = ∑ _j : Fin k, (d - k - 1) :=
              Finset.sum_congr rfl fun j _ => by omega
          _ = k * (d - k - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      zify [show k ≤ d by omega, show 1 ≤ d - k by omega, show 3 * k ≤ 2 * d by omega,
        show 1 ≤ 2 * d - 3 * k by omega, show 1 ≤ k by omega] at hsum_id hsub ⊢
      linarith
    omega
  have hmul : Fintype.card K ^ (k * (2 * d - 3 * k - 1) / 2) *
      ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) ≤
      Nat.card (TSQuad Q k) * ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) := by
    rw [← hB_eq, ← hsum_exp, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact (Finset.prod_le_prod fun j _ => (hterm j).le).trans (hprod_le k le_rfl)
  exact Nat.le_of_mul_le_mul_right hmul hprod_pos

theorem ts_bounds_of_large_orth (hPrimLit : PrimitiveLiterature) {p e d k n : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p e)]
    (he : 1 ≤ e) (hd5 : 5 ≤ d) (hk2 : 2 ≤ k) (h2k : 2 * k ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hOm : POmega (GaloisField p e) (Fin d → GaloisField p e) Q ≤ H)
    (hH_le : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    (Ω_sub : Set (SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k))
    (hΩ_sub : Ω_sub ⊆ TSQuad Q k) (hne : Ω_sub.Nonempty)
    {G : Subgroup (Perm (Fin n))}
    (h2 : 2 ≤ Module.finrank (GaloisField p e) (Fin d → GaloisField p e))
    (hM : MatchesSubspaceAction h2 H (hH_le.trans (PGammaO_le_PGammaL Q)) k Ω_sub G)
    (hbig : g4Cutoff n < Nat.card (PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)) :
    24 ≤ d ∧ 3 * k + 6 ≤ d ∧
      Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} ≤ n ∧
      Ω_sub = TSQuad Q k := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  have he_lt : e < p ^ e := by have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le he; omega
  obtain ⟨hinv, eΩ, _, _⟩ := hM
  have hn_eq : n = Nat.card {W : SubspaceK K V k // W ∈ Ω_sub} := by
    rw [← Nat.card_congr eΩ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨W₀, hW₀⟩ := hne
  -- First show `|TSQuad Q k| ≤ 4 * n` via Witt transitivity of `GOV` + `[GOV : OmegaV] ≤ 4`!
  have hTS_le_4n : Nat.card (TSQuad Q k) ≤ 4 * n := by
    have hidx4 : ((OmegaV K V Q).subgroupOf (GOV K V Q)).index ≤ 4 := by
      have htrans := hPrimLit.classicalPolarTrans.2 p e d Q he hd5 hQ
      by_cases hp2 : p = 2
      · rw [(htrans.2.2.2.2.1 hp2).1]; omega
      · have h1 := (htrans.2.2.2.2.2 hp2).1
        have h2' := (htrans.2.2.2.2.2 hp2).2.1
        have hcard1 : Nat.card (SOV K V Q) * 2 = Nat.card (GOV K V Q) := by
          have := Subgroup.card_mul_index ((SOV K V Q).subgroupOf (GOV K V Q))
          rw [h1] at this
          have hsub : Nat.card ((SOV K V Q).subgroupOf (GOV K V Q)) = Nat.card (SOV K V Q) :=
            Nat.card_congr (Equiv.mk (fun x => ⟨x.1.1, x.2⟩) (fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩) (fun _ => rfl) (fun _ => rfl))
          rwa [hsub] at this
        have hcard2 : Nat.card (OmegaV K V Q) * 2 = Nat.card (SOV K V Q) := by
          have := Subgroup.card_mul_index ((OmegaV K V Q).subgroupOf (SOV K V Q))
          rw [h2'] at this
          have hsub : Nat.card ((OmegaV K V Q).subgroupOf (SOV K V Q)) = Nat.card (OmegaV K V Q) :=
            Nat.card_congr (Equiv.mk (fun x => ⟨x.1.1, x.2⟩) (fun x => ⟨⟨x.1, PhaseC_HA.OmegaV_le_SOV Q x.2⟩, x.2⟩) (fun _ => rfl) (fun _ => rfl))
          rwa [hsub] at this
        have hcard3 := Subgroup.card_mul_index ((OmegaV K V Q).subgroupOf (GOV K V Q))
        have hsub3 : Nat.card ((OmegaV K V Q).subgroupOf (GOV K V Q)) = Nat.card (OmegaV K V Q) :=
          Nat.card_congr (Equiv.mk (fun x => ⟨x.1.1, x.2⟩) (fun x => ⟨⟨x.1, PhaseC_HA.OmegaV_le_GOV Q x.2⟩, x.2⟩) (fun _ => rfl) (fun _ => rfl))
        rw [hsub3] at hcard3
        have hpos : 0 < Nat.card (OmegaV K V Q) := Nat.card_pos
        have hmul4 : Nat.card (OmegaV K V Q) * ((OmegaV K V Q).subgroupOf (GOV K V Q)).index =
            Nat.card (OmegaV K V Q) * 4 := by linarith
        exact (Nat.eq_of_mul_eq_mul_left hpos hmul4).le
    -- Action of `GOV` on `SubspaceK K V k` via `subspaceActHom`:
    let actG : GOV K V Q →* Perm (SubspaceK K V k) :=
      (subspaceActHom K V h2 k).comp
        { toFun := fun g =>
            let hgGL : g.1 ∈ GammaL K V := GLV_le_GammaL K V ⟨Classical.choose g.2, (Classical.choose_spec g.2).1.symm⟩
            ⟨projHom K V ⟨g.1, hgGL⟩,
             ⟨g.1, hgGL, fun v hv => ⟨fun h0 => hv (g.1.injective (h0.trans (GammaL_map_zero K V hgGL).symm)), rfl⟩⟩⟩
          map_one' := Subtype.ext (by
            change projHom K V ⟨(1 : GOV K V Q).1, _⟩ = 1
            exact (projHom K V).map_one)
          map_mul' := fun a b => Subtype.ext (by
            change projHom K V ⟨(a * b).1, _⟩ = projHom K V ⟨a.1, _⟩ * projHom K V ⟨b.1, _⟩
            exact (projHom K V).map_mul ⟨a.1, _⟩ ⟨b.1, _⟩) }
    -- `actG` maps `W₀` onto all of `TSQuad Q k` (by Witt) and `OmegaV` preserves `Ω_sub`!
    have hsurj_TS : ∀ W : TSQuad Q k, ∃ g : GOV K V Q, actG g W₀ = W.1 := fun W => by
      let b0 := (Module.finBasis K W₀.1).reindex (finCongr W₀.2)
      let bW := (Module.finBasis K W.1.1).reindex (finCongr W.1.2)
      let eIso : W₀.1 ≃ₗ[K] W.1.1 := b0.equiv bW (Equiv.refl (Fin k))
      have heQ : ∀ x : W₀.1, Q (eIso x).1 = Q x.1 := fun x => by
        rw [W.2 (eIso x).1 (eIso x).2, hΩ_sub hW₀ x.1 x.2]
      obtain ⟨gL, hgQ, hgu⟩ := hPrimLit.wittGeneral.2 K d Q hQ W₀.1 W.1.1 eIso heQ
      refine ⟨⟨gL.toEquiv, gL, rfl, hgQ⟩, Subtype.ext ?_⟩
      have hGL_g : gL.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨gL, rfl⟩
      rw [show (actG ⟨gL.toEquiv, gL, rfl, hgQ⟩ W₀).1 = gammaMapSubspace ⟨gL.toEquiv, hGL_g⟩ W₀.1 from
        subspaceActHom_apply h2 k ⟨gL.toEquiv, hGL_g⟩ W₀]
      ext z; rw [mem_gammaMapSubspace]
      constructor
      · intro hz
        have h1 := hgu ⟨gL.toEquiv⁻¹ z, hz⟩
        have h2' : gL (gL.toEquiv⁻¹ z) = z := gL.toEquiv.apply_symm_apply z
        rw [← h2', h1]; exact (eIso ⟨gL.toEquiv⁻¹ z, hz⟩).2
      · intro hz
        obtain ⟨x, hx⟩ := eIso.surjective ⟨z, hz⟩
        have h1 : gL x.1 = z := (hgu x).trans (congrArg Subtype.val hx)
        have h2' : gL.toEquiv⁻¹ z = x.1 := by rw [← h1]; exact gL.symm_apply_apply x.1
        rw [h2']; exact x.2
    have hOm_inv : ∀ g : GOV K V Q, g.1 ∈ OmegaV K V Q → actG g W₀ ∈ Ω_sub := fun g hg => by
      have hgGL : g.1 ∈ GammaL K V := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hg)
      have hπ : projHom K V ⟨g.1, hgGL⟩ ∈ H :=
        hOm ⟨g.1, hg, fun v hv => ⟨fun h0 => hv (g.1.injective (h0.trans (GammaL_map_zero K V hgGL).symm)), rfl⟩⟩
      exact (hinv _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hπ)) W₀).1 hW₀
    -- Stabilizer of `W₀` in `GOV`:
    let StabG : Subgroup (GOV K V Q) :=
      { carrier := {g | actG g W₀ = W₀}
        mul_mem' := fun {a b} ha hb => by change actG (a * b) W₀ = W₀; rw [map_mul, Perm.mul_apply, hb, ha]
        one_mem' := by change actG 1 W₀ = W₀; rw [map_one]; rfl
        inv_mem' := fun {a} ha => by change actG a⁻¹ W₀ = W₀; rw [map_inv]; exact (actG a).injective (by rw [perm_apply_inv_self, ha]) }
    let OmG : Subgroup (GOV K V Q) := (OmegaV K V Q).subgroupOf (GOV K V Q)
    let StabOm : Subgroup (GOV K V Q) := StabG ⊓ OmG
    have hTS_card : Nat.card (TSQuad Q k) * Nat.card StabG = Nat.card (GOV K V Q) := by
      have hbij : (GOV K V Q ⧸ StabG) ≃ TSQuad Q k :=
        Equiv.ofBijective (Quotient.lift (fun g => ⟨actG g W₀, by
          -- Every `g ∈ GOV` sends `W₀ ∈ TSQuad Q k` into `TSQuad Q k`:
          intro u hu
          have hGL_g : g.1 ∈ GammaL K V := GLV_le_GammaL K V ⟨Classical.choose g.2, (Classical.choose_spec g.2).1.symm⟩
          rw [show (actG g W₀).1 = gammaMapSubspace ⟨g.1, hGL_g⟩ W₀.1 from
            subspaceActHom_apply h2 k ⟨g.1, hGL_g⟩ W₀, mem_gammaMapSubspace] at hu
          obtain ⟨L, hL, hLQ⟩ := g.2
          have h1 : Q (L (g.1⁻¹ u)) = Q (g.1⁻¹ u) := hLQ _
          have h2 : L (g.1⁻¹ u) = u := by
            have : L.toEquiv = g.1 := hL.symm; change L.toEquiv (g.1⁻¹ u) = u; rw [this]; exact g.1.apply_symm_apply u
          rw [← h2, h1]; exact hΩ_sub hW₀ _ hu⟩) fun a b hab => by
            apply Subtype.ext; change actG a W₀ = actG b W₀
            have hmem : a⁻¹ * b ∈ StabG := (QuotientGroup.leftRel_apply).1 hab
            have h1 : actG (a⁻¹ * b) W₀ = W₀ := hmem
            rw [map_mul, map_inv, Perm.mul_apply] at h1
            exact (actG a)⁻¹.injective (by rw [show (actG a)⁻¹ (actG a W₀) = W₀ from by simp, h1])
            ) ⟨fun x y hxy => Quotient.inductionOn₂' x y (fun a b hab => QuotientGroup.eq.2 (by
                change actG (a⁻¹ * b) W₀ = W₀
                have h1 : actG a W₀ = actG b W₀ := congrArg Subtype.val hab
                rw [map_mul, map_inv, Perm.mul_apply, ← h1]; simp)) hxy,
              fun W => by obtain ⟨g, hg⟩ := hsurj_TS W; exact ⟨QuotientGroup.mk g, Subtype.ext hg⟩⟩
      rw [← Nat.card_congr hbij, ← Subgroup.index_eq_card, mul_comm, Subgroup.card_mul_index]
    have hOm_card : Nat.card OmG ≤ n * Nat.card StabOm := by
      have hle_img : Nat.card (OmG ⧸ StabG.subgroupOf OmG) ≤ n := by
        rw [hn_eq]
        refine Nat.card_le_card_of_injective (Quotient.lift (fun g : OmG => ⟨actG g.1 W₀, hOm_inv g.1 g.2⟩)
          fun a b hab => Subtype.ext (by
            have hmem : a⁻¹ * b ∈ StabG.subgroupOf OmG := (QuotientGroup.leftRel_apply).1 hab
            have h1 : actG (a.1⁻¹ * b.1) W₀ = W₀ := hmem
            rw [map_mul, map_inv, Perm.mul_apply] at h1
            exact (actG a.1)⁻¹.injective (by rw [show (actG a.1)⁻¹ (actG a.1 W₀) = W₀ from by simp, h1])))
          fun x y hxy => Quotient.inductionOn₂' x y (fun a b hab => QuotientGroup.eq.2 (by
            change actG (a.1⁻¹ * b.1) W₀ = W₀
            have h1 : actG a.1 W₀ = actG b.1 W₀ := congrArg Subtype.val hab
            rw [map_mul, map_inv, Perm.mul_apply, ← h1]; simp)) hxy
      have hlag := Subgroup.card_mul_index (StabG.subgroupOf OmG)
      rw [Subgroup.index_eq_card] at hlag
      have hsub : Nat.card (StabG.subgroupOf OmG) = Nat.card StabOm :=
        Nat.card_congr (Equiv.mk (fun x => ⟨x.1.1, x.2, x.1.2⟩) (fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩) (fun _ => rfl) (fun _ => rfl))
      rw [← hlag, hsub, mul_comm]
      exact Nat.mul_le_mul_right _ hle_img
    have hStab_le : Nat.card StabOm ≤ Nat.card StabG :=
      Nat.card_le_card_of_injective (fun x : StabOm => (⟨x.1, x.2.1⟩ : StabG))
        (fun _ _ h => Subtype.ext (congrArg (Subtype.val : StabG → GOV K V Q) h))
    have hGOV_le : Nat.card (GOV K V Q) ≤ 4 * Nat.card OmG := by
      rw [← Subgroup.card_mul_index OmG, mul_comm]; exact Nat.mul_le_mul_right _ hidx4
    have hmul : Nat.card (TSQuad Q k) * Nat.card StabOm ≤ (4 * n) * Nat.card StabOm :=
      calc Nat.card (TSQuad Q k) * Nat.card StabOm
          ≤ Nat.card (TSQuad Q k) * Nat.card StabG := Nat.mul_le_mul_left _ hStab_le
        _ = Nat.card (GOV K V Q) := hTS_card
        _ ≤ 4 * Nat.card OmG := hGOV_le
        _ ≤ 4 * (n * Nat.card StabOm) := Nat.mul_le_mul_left 4 hOm_card
        _ = (4 * n) * Nat.card StabOm := by ring
    exact Nat.le_of_mul_le_mul_right hmul Nat.card_pos
  have hTS := card_TSQuad_ge hPrimLit Q hQ (by omega) h2k ⟨W₀, hΩ_sub hW₀⟩
  rw [hK] at hTS
  have hTS_6n : (p ^ e) ^ (k * (2 * d - 3 * k - 1) / 2) ≤ 6 * n :=
    hTS.trans (hTS_le_4n.trans (by omega))
  have hord := card_PGammaO_le he (by omega) Q hQ
  have hexp_lt : 16 * (k * (2 * d - 3 * k - 1) / 2) < d * (d + 1) / 2 + 1 := by
    by_contra hge; push Not at hge
    have hlo : (p ^ e) ^ (16 * (k * (2 * d - 3 * k - 1) / 2)) ≤ g4Cutoff n := by
      unfold g4Cutoff; rw [mul_comm 16, pow_mul]; exact Nat.pow_le_pow_left hTS_6n 16
    have hup : Nat.card (PGammaO K V Q) < (p ^ e) ^ (d * (d + 1) / 2 + 1) :=
      calc Nat.card (PGammaO K V Q) ≤ e * (p ^ e) ^ (d * (d + 1) / 2) := hord
        _ < p ^ e * (p ^ e) ^ (d * (d + 1) / 2) := Nat.mul_lt_mul_of_pos_right he_lt (pow_pos (by omega) _)
        _ = (p ^ e) ^ (d * (d + 1) / 2 + 1) := (pow_succ' _ _).symm
    exact absurd (lt_of_le_of_lt (hlo.trans' (Nat.pow_le_pow_right (by omega) hge)) hbig) (not_lt_of_ge hup.le)
  have hkd_ineq : 8 * k * (2 * d - 3 * k - 1) ≤ d * (d + 1) / 2 + 8 := by
    have h1 : 2 * (k * (2 * d - 3 * k - 1) / 2) + 1 ≥ k * (2 * d - 3 * k - 1) := by omega
    have h2 : 8 * (2 * (k * (2 * d - 3 * k - 1) / 2)) = 16 * (k * (2 * d - 3 * k - 1) / 2) := by ring
    have h3 : 8 * (k * (2 * d - 3 * k - 1)) = 8 * k * (2 * d - 3 * k - 1) := by ring
    omega
  obtain ⟨hd24, h3k6, h2d_ts⟩ := orth_ts_arith hd5 hk2 h2k hkd_ineq
  -- Now `2 * k + 3 ≤ d`, so `OmegaV` acts transitively on `TSQuad Q k`, hence `Ω_sub = TSQuad Q k`!
  have hΩ_eq : Ω_sub = TSQuad Q k := by
    apply Set.Subset.antisymm hΩ_sub
    intro W hW
    let b0 := (Module.finBasis K W₀.1).reindex (finCongr W₀.2)
    let bW := (Module.finBasis K W.1).reindex (finCongr W.2)
    let eIso : W₀.1 ≃ₗ[K] W.1 := b0.equiv bW (Equiv.refl (Fin k))
    have heQ : ∀ x : W₀.1, Q (eIso x).1 = Q x.1 := fun x => by rw [hW (eIso x).1 (eIso x).2, hΩ_sub hW₀ x.1 x.2]
    obtain ⟨gL, hgQ, hgu⟩ := hPrimLit.wittGeneral.2 K d Q hQ W₀.1 W.1 eIso heQ
    have hgGOV : gL.toEquiv ∈ GOV K V Q := ⟨gL, rfl, hgQ⟩
    -- Build `Uperp = W₀^⊥` and a nondegenerate complement `C` of `W₀` in `W₀^⊥` (`dim C = d - 2k ≥ 6`)!
    let W0p : Submodule K V :=
      { carrier := {v | ∀ u ∈ W₀.1, QuadraticMap.polarBilin Q u v = 0}
        add_mem' := fun hx hy u hu => by change QuadraticMap.polarBilin Q u (_ + _) = 0; rw [map_add, hx u hu, hy u hu, add_zero]
        zero_mem' := fun _ _ => map_zero _
        smul_mem' := fun c _ hx u hu => by change QuadraticMap.polarBilin Q u (c • _) = 0; rw [map_smul, smul_eq_mul, hx u hu, mul_zero] }
    have hW0_le : W₀.1 ≤ W0p := fun x hx u hu => by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        hΩ_sub hW₀ u hu, hΩ_sub hW₀ x hx, hΩ_sub hW₀ (u + x) (W₀.1.add_mem hu hx)]; ring
    have hdimW0p : d - k ≤ Module.finrank K W0p := by
      let ev : V →ₗ[K] (Fin k → K) :=
        { toFun := fun v i => QuadraticMap.polarBilin Q (b0 i).1 v
          map_add' := fun _ _ => funext fun _ => by simp
          map_smul' := fun _ _ => funext fun _ => by simp }
      have hker : LinearMap.ker ev = W0p := by
        ext v; simp only [LinearMap.mem_ker, ev, W0p, funext_iff]; constructor
        · intro hv u hu
          have := b0.sum_repr ⟨u, hu⟩
          have hu_eq : u = ∑ i : Fin k, (b0.repr ⟨u, hu⟩ i) • (b0 i).1 := by
            calc u = (∑ i, (b0.repr ⟨u, hu⟩ i) • b0 i).1 := congrArg Subtype.val this.symm
              _ = _ := by rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
          rw [hu_eq, map_sum, LinearMap.sum_apply]
          exact Finset.sum_eq_zero fun i _ => by
            have hvi : QuadraticMap.polarBilin Q (b0 i).1 v = 0 := hv i
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hvi, mul_zero]
        · intro hv i; exact hv (b0 i).1 (b0 i).2
      have hrk := LinearMap.finrank_range_add_finrank_ker ev
      have hrg : Module.finrank K (LinearMap.range ev) ≤ k := (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      rw [hker, Module.finrank_fin_fun] at hrk; omega
    -- Adjust `gL` by an element `h ∈ Stab_{GOV}(W₀)` fixing `W₀` pointwise so `gL * h ∈ OmegaV`!
    have hex_om : ∃ g ∈ OmegaV K V Q, ∀ x ∈ W₀.1, g x ∈ W.1 := by
      have htrans := hPrimLit.classicalPolarTrans.2 p e d Q he hd5 hQ
      by_cases hp2 : p = 2
      · by_cases hmem : gL.toEquiv ∈ OmegaV K V Q
        · exact ⟨gL.toEquiv, hmem, fun x hx => by
            have := hgu ⟨x, hx⟩; rw [show gL.toEquiv x = gL x from rfl, this]; exact (eIso ⟨x, hx⟩).2⟩
        · -- Find `v ∈ W0p` with `Q v ≠ 0` (impossible for `W0p` to be totally singular since `2(d - k) > d`)!
          have hex_v : ∃ v ∈ W0p, Q v ≠ 0 := by
            by_contra hall; push Not at hall
            have hB0 : ∀ x ∈ W0p, ∀ y ∈ W0p, QuadraticMap.polarBilin Q x y = 0 := fun x hx y hy => by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hall x hx, hall y hy,
                hall (x + y) (W0p.add_mem hx hy)]; ring
            let bP := Module.finBasis K W0p
            let ev : V →ₗ[K] (Fin (Module.finrank K W0p) → K) :=
              { toFun := fun x i => QuadraticMap.polarBilin Q (bP i).1 x
                map_add' := fun _ _ => funext fun _ => by simp
                map_smul' := fun _ _ => funext fun _ => by simp }
            have hev_surj : Function.Surjective ev := fun y => by
              obtain ⟨C, hC⟩ := Submodule.exists_isCompl W0p
              let ℓ : V →ₗ[K] K := ((bP.constr K y).comp (LinearMap.fst K W0p C)).comp
                (Submodule.prodEquivOfIsCompl W0p C hC).symm.toLinearMap
              obtain ⟨x, hx⟩ := bilin_surj_dual (QuadraticMap.polarBilin Q) hQ ℓ
              refine ⟨x, funext fun i => ?_⟩
              have hpair : Submodule.prodEquivOfIsCompl W0p C hC (bP i, 0) = (bP i).1 := by simp
              change QuadraticMap.polarBilin Q (bP i).1 x = y i
              rw [show QuadraticMap.polarBilin Q (bP i).1 x = QuadraticMap.polarBilin Q x (bP i).1 from by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm],
                hx (bP i).1]
              change (bP.constr K y) ((Submodule.prodEquivOfIsCompl W0p C hC).symm (bP i).1).1 = y i
              rw [← hpair, LinearEquiv.symm_apply_apply]; simp
            have hle_ker : W0p ≤ LinearMap.ker ev := fun x hx => funext fun i => hB0 (bP i).1 (bP i).2 x hx
            have hrk := LinearMap.finrank_range_add_finrank_ker ev
            rw [LinearMap.range_eq_top.2 hev_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
            have := Submodule.finrank_mono hle_ker; omega
          obtain ⟨v, hvW, hQv⟩ := hex_v
          obtain ⟨t, htGOV, htOm, htv⟩ := (htrans.2.2.2.2.1 hp2).2 v hQv
          have hidx2 := (htrans.2.2.2.2.1 hp2).1
          let N := (OmegaV K V Q).subgroupOf (GOV K V Q)
          have : N.Normal := Subgroup.normal_of_index_eq_two hidx2
          have hcardQ : Nat.card (GOV K V Q ⧸ N) = 2 := by rw [← Subgroup.index_eq_card, hidx2]
          have hg1 : QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ ≠ 1 := fun h =>
            hmem ((QuotientGroup.eq_one_iff (⟨gL.toEquiv, hgGOV⟩ : GOV K V Q)).1 h)
          have ht1 : QuotientGroup.mk (s := N) ⟨t, htGOV⟩ ≠ 1 := fun h =>
            htOm ((QuotientGroup.eq_one_iff (⟨t, htGOV⟩ : GOV K V Q)).1 h)
          let _ : Fintype (GOV K V Q ⧸ N) := Fintype.ofFinite _
          have hfc : Fintype.card (GOV K V Q ⧸ N) = 2 := by rw [← Nat.card_eq_fintype_card, hcardQ]
          have h2p : (QuotientGroup.mk (s := N) ⟨t, htGOV⟩) ^ 2 = 1 := by rw [← hfc]; exact pow_card_eq_one
          have heq : QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ = QuotientGroup.mk (s := N) ⟨t, htGOV⟩ := by
            by_contra hne
            have h3 : ({1, QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩,
                QuotientGroup.mk (s := N) ⟨t, htGOV⟩} : Finset (GOV K V Q ⧸ N)).card ≤ 2 := by
              rw [← hfc]; exact Finset.card_le_univ _
            rw [Finset.card_insert_of_notMem (by simp [hg1.symm, ht1.symm]),
              Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at h3; omega
          have hmul : gL.toEquiv * t ∈ OmegaV K V Q :=
            (QuotientGroup.eq_one_iff (⟨gL.toEquiv, hgGOV⟩ * ⟨t, htGOV⟩ : GOV K V Q)).1 (by
              change (QuotientGroup.mk' N) (⟨gL.toEquiv, hgGOV⟩ * ⟨t, htGOV⟩) = 1
              rw [(QuotientGroup.mk' N).map_mul]; change QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ *
                QuotientGroup.mk (s := N) ⟨t, htGOV⟩ = 1
              rw [heq, ← sq]; exact h2p)
          refine ⟨gL.toEquiv * t, hmul, fun x hx => ?_⟩
          have htx : t x = x := by rw [htv x, hvW x hx, zero_div, zero_smul, add_zero]
          rw [Perm.mul_apply, htx]; change gL x ∈ W.1; rw [hgu ⟨x, hx⟩]; exact (eIso ⟨x, hx⟩).2
      · -- Odd char: pick nondegenerate complement `C` of `W₀` in `W0p` (`dim C ≥ d - 2k ≥ 12`),
        -- find `v₁, v₂ ∈ C` with `Q v₁ = 1`, `Q v₂ = η` (non-square), and adjust `gL` into `SOV`, then `OmegaV`!
        have h2ne : (2 : K) ≠ 0 := by
          intro h20; have hdvd := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h20)
          rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
          · exact (Fact.out : p.Prime).ne_one h1
          · exact hp2 h2'
        let W0_in : Submodule K W0p := W₀.1.comap W0p.subtype
        obtain ⟨C, hC⟩ := Submodule.exists_isCompl W0_in
        have hW0in_dim : Module.finrank K W0_in = k := by
          have hmap : W0_in.map W0p.subtype = W₀.1 := Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW0_le)
          rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W0p.subtype Subtype.val_injective W0_in), hmap, W₀.2]
        have hCdim : d - 2 * k ≤ Module.finrank K C := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq W0_in C
          rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hW0in_dim] at h1; omega
        let CV : Submodule K V := C.map W0p.subtype
        have hCV_le : CV ≤ W0p := by rintro _ ⟨w, -, rfl⟩; exact w.2
        have hCV_dim : d - 2 * k ≤ Module.finrank K CV := by
          rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W0p.subtype Subtype.val_injective C)]
          exact hCdim
        -- `CV` is nondegenerate (same `dim W0p^⊥ = k` argument as above):
        have hC_nd : (QuadraticMap.polarBilin (Q.comp CV.subtype)).Nondegenerate := by
          have hsep : ∀ x : CV, (∀ y : CV, QuadraticMap.polarBilin Q x.1 y.1 = 0) → x = 0 := fun x hx => by
            obtain ⟨xC, hxC, hxCeq⟩ := x.2
            have hxUp : ∀ w ∈ W0p, QuadraticMap.polarBilin Q x.1 w = 0 := fun w hw => by
              obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.1 (show (⟨w, hw⟩ : W0p) ∈ W0_in ⊔ C by rw [hC.sup_eq_top]; trivial)
              have hw_eq : w = u.1 + c.1 := congrArg Subtype.val huc.symm
              have hxu : QuadraticMap.polarBilin Q x.1 u.1 = 0 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact (hCV_le x.2) u.1 hu
              rw [hw_eq, map_add, hxu, zero_add]; exact hx ⟨c.1, c, hc, rfl⟩
            let UpP : Submodule K V :=
              { carrier := {v | ∀ w ∈ W0p, QuadraticMap.polarBilin Q v w = 0}
                add_mem' := fun ha hb w hw => by change QuadraticMap.polarBilin Q (_ + _) w = 0; rw [map_add, LinearMap.add_apply, ha w hw, hb w hw, add_zero]
                zero_mem' := fun _ _ => by simp
                smul_mem' := fun c _ ha w hw => by change QuadraticMap.polarBilin Q (c • _) w = 0; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ha w hw, mul_zero] }
            have hW0_le_UpP : W₀.1 ≤ UpP := fun u hu w hw => hw u hu
            have hdimUpP : Module.finrank K UpP ≤ k := by
              let bP := Module.finBasis K W0p
              let ev2 : V →ₗ[K] (Fin (Module.finrank K W0p) → K) :=
                { toFun := fun v i => QuadraticMap.polarBilin Q v (bP i).1
                  map_add' := fun _ _ => funext fun _ => by simp
                  map_smul' := fun _ _ => funext fun _ => by simp }
              have hev2_surj : Function.Surjective ev2 := fun y => by
                obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl W0p
                let ℓ : V →ₗ[K] K := ((bP.constr K y).comp (LinearMap.fst K W0p Wc)).comp
                  (Submodule.prodEquivOfIsCompl W0p Wc hWc).symm.toLinearMap
                obtain ⟨v, hv⟩ := bilin_surj_dual (QuadraticMap.polarBilin Q) hQ ℓ
                refine ⟨v, funext fun i => ?_⟩
                have hpair : Submodule.prodEquivOfIsCompl W0p Wc hWc (bP i, 0) = (bP i).1 := by simp
                change QuadraticMap.polarBilin Q v (bP i).1 = y i
                rw [hv (bP i).1]
                change (bP.constr K y) ((Submodule.prodEquivOfIsCompl W0p Wc hWc).symm (bP i).1).1 = y i
                rw [← hpair, LinearEquiv.symm_apply_apply]; simp
              have hrk := LinearMap.finrank_range_add_finrank_ker ev2
              rw [LinearMap.range_eq_top.2 hev2_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
              have hle : UpP ≤ LinearMap.ker ev2 := fun v hv => funext fun i => hv _ (bP i).2
              have hfm := Submodule.finrank_mono hle
              omega
            have hUpP_eq : W₀.1 = UpP := Submodule.eq_of_le_of_finrank_eq hW0_le_UpP
              (le_antisymm (Submodule.finrank_mono hW0_le_UpP) (by change Module.finrank K UpP ≤ Module.finrank K W₀.1; rw [W₀.2]; exact hdimUpP))
            have hxC0 : xC = 0 := (Submodule.disjoint_def.1 hC.disjoint) xC
              (show xC.1 ∈ W₀.1 by rw [hUpP_eq]; exact fun w hw => by rw [show xC.1 = x.1 from hxCeq]; exact hxUp w hw) hxC
            exact Subtype.ext (by rw [← hxCeq]; change xC.1 = 0; rw [hxC0]; rfl)
          exact ⟨hsep, fun x hx => hsep x fun y => by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
        have hrc : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp2
        obtain ⟨η, hηnsq⟩ := FiniteField.exists_nonsquare (F := K) hrc
        have hη0 : η ≠ 0 := fun h0 => hηnsq (h0 ▸ ⟨0, by simp⟩)
        have hc1 := PhaseC_HA.card_quad_eq_c_ge (Q.comp CV.subtype) hC_nd (by change 3 ≤ Module.finrank K CV; omega) (1 : K)
        have hcη := PhaseC_HA.card_quad_eq_c_ge (Q.comp CV.subtype) hC_nd (by change 3 ≤ Module.finrank K CV; omega) η
        have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K CV - 2) :=
          Nat.mul_pos (by have := Fintype.one_lt_card (α := K); omega) (pow_pos Fintype.card_pos _)
        obtain ⟨⟨v₁, -, hv1Q⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hc1)
        obtain ⟨⟨v₂, -, hv2Q⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hcη)
        have hQv1 : Q v₁.1 = 1 := hv1Q
        have hQv2 : Q v₂.1 = η := hv2Q
        have hv1W0p : ∀ x ∈ W₀.1, QuadraticMap.polarBilin Q x v₁.1 = 0 := hCV_le v₁.2
        have hv2W0p : ∀ x ∈ W₀.1, QuadraticMap.polarBilin Q x v₂.1 = 0 := hCV_le v₂.2
        -- Reflection `r₁` in `v₁.1`: `r₁ ∈ GOV \ SOV` and `r₁` fixes `W₀` pointwise!
        let r₁L : V ≃ₗ[K] V :=
          { toFun := fun x => x - (QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) • v₁.1
            invFun := fun x => x - (QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) • v₁.1
            map_add' := fun x y => by simp [map_add, add_div, add_smul]; abel
            map_smul' := fun c x => by simp [map_smul, mul_div_assoc, smul_smul, smul_sub]
            left_inv := fun x => by
              dsimp only
              have hBv1 : QuadraticMap.polarBilin Q v₁.1 v₁.1 = 2 * Q v₁.1 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
              have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
              rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hBv1]
              have hsc : (QuadraticMap.polarBilin Q x v₁.1 - QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1 * (2 * Q v₁.1)) / Q v₁.1 =
                  -(QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) := by field_simp [hQ1]; ring
              rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]
            right_inv := fun x => by
              dsimp only
              have hBv1 : QuadraticMap.polarBilin Q v₁.1 v₁.1 = 2 * Q v₁.1 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
              have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
              rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hBv1]
              have hsc : (QuadraticMap.polarBilin Q x v₁.1 - QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1 * (2 * Q v₁.1)) / Q v₁.1 =
                  -(QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) := by field_simp [hQ1]; ring
              rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel] }
        have hr1_Q : ∀ x, Q (r₁L x) = Q x := fun x => by
          have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
          change Q (x - (QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) • v₁.1) = Q x
          rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul Q,
            ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, smul_eq_mul]
          field_simp [hQ1]; ring
        have hr1_GOV : r₁L.toEquiv ∈ GOV K V Q := ⟨r₁L, rfl, hr1_Q⟩
        have hr1_fix : ∀ x ∈ W₀.1, r₁L x = x := fun x hx => by
          change x - (QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) • v₁.1 = x
          rw [hv1W0p x hx, zero_div, zero_smul, sub_zero]
        have hr1_nSOV : r₁L.toEquiv ∉ SOV K V Q := by
          intro hSOV
          obtain ⟨L, hLdet, hL⟩ := hSOV.2
          have hLr : L = r₁L := linearToPerm_injective K V hL
          have hdet1 : LinearMap.det (r₁L : V →ₗ[K] V) = 1 := by
            rw [← hLr, ← LinearEquiv.coe_det]; exact congrArg Units.val hLdet
          have hv1_ne : v₁.1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hQv1, h0, map_zero])
          let v1P : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q v₁.1)
          have hBv1 : QuadraticMap.polarBilin Q v₁.1 v₁.1 ≠ 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, hQv1, mul_one]; exact h2ne
          have hcompl : IsCompl (K ∙ v₁.1) v1P := ⟨by
            rw [Submodule.disjoint_def]; intro x hx1 hx2; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx1
            have h0 : c * QuadraticMap.polarBilin Q v₁.1 v₁.1 = 0 := by
              have := hx2; change QuadraticMap.polarBilin Q v₁.1 (c • v₁.1) = 0 at this; rwa [map_smul, smul_eq_mul] at this
            rw [(mul_eq_zero.1 h0).resolve_right hBv1, zero_smul], by
            rw [codisjoint_iff, eq_top_iff]; intro x _
            let a := QuadraticMap.polarBilin Q v₁.1 x / QuadraticMap.polarBilin Q v₁.1 v₁.1
            have hx2 : x - a • v₁.1 ∈ v1P := by
              change QuadraticMap.polarBilin Q v₁.1 (x - a • v₁.1) = 0; rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hBv1, sub_self]
            rw [show x = a • v₁.1 + (x - a • v₁.1) by abel]
            exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hx2⟩
          let eSplit : (K × v1P) ≃ₗ[K] V :=
            ((LinearEquiv.toSpanNonzeroSingleton K V v₁.1 hv1_ne).prodCongr (LinearEquiv.refl K v1P)).trans
              (Submodule.prodEquivOfIsCompl (K ∙ v₁.1) v1P hcompl)
          have hr1_conj : eSplit.symm.toLinearMap.comp ((r₁L : V →ₗ[K] V).comp eSplit.toLinearMap) =
              LinearMap.prodMap ((-1 : K) • (LinearMap.id : K →ₗ[K] K)) (LinearMap.id : v1P →ₗ[K] v1P) := by
            apply LinearMap.ext; rintro ⟨c, w'⟩; apply eSplit.injective
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
              LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
            have hw1 : QuadraticMap.polarBilin Q w'.1 v₁.1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w'.2
            have hBv1' : QuadraticMap.polarBilin Q v₁.1 v₁.1 = 2 * Q v₁.1 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
            have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
            change (c • v₁.1 + w'.1) - (QuadraticMap.polarBilin Q (c • v₁.1 + w'.1) v₁.1 / Q v₁.1) • v₁.1 = ((-1 : K) • c) • v₁.1 + w'.1
            rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw1, add_zero, hBv1']
            have hsc : c * (2 * Q v₁.1) / Q v₁.1 = 2 * c := by field_simp [hQ1]
            rw [hsc, two_mul, add_smul, smul_eq_mul, neg_one_mul, neg_smul]; abel
          have hdet_eq : LinearMap.det (r₁L : V →ₗ[K] V) = -1 := by
            have h1' := LinearMap.det_conj (r₁L : V →ₗ[K] V) eSplit.symm
            rw [← h1', LinearEquiv.symm_symm, hr1_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
              Module.finrank_self, pow_one, mul_one, LinearMap.det_id, mul_one]
          rw [hdet_eq] at hdet1; exact h2ne (by linear_combination -hdet1)
        have hSO_idx2 := (htrans.2.2.2.2.2 hp2).1
        have hOm_idx2 := (htrans.2.2.2.2.2 hp2).2.1
        have hex_so : ∃ g1 ∈ SOV K V Q, ∀ x ∈ W₀.1, g1 x ∈ W.1 := by
          by_cases hgSO : gL.toEquiv ∈ SOV K V Q
          · exact ⟨gL.toEquiv, hgSO, fun x hx => by change gL x ∈ W.1; rw [hgu ⟨x, hx⟩]; exact (eIso ⟨x, hx⟩).2⟩
          · let N := (SOV K V Q).subgroupOf (GOV K V Q)
            have : N.Normal := Subgroup.normal_of_index_eq_two hSO_idx2
            have hcardQ : Nat.card (GOV K V Q ⧸ N) = 2 := by rw [← Subgroup.index_eq_card, hSO_idx2]
            have hg1 : QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ ≠ 1 := fun h =>
              hgSO ((QuotientGroup.eq_one_iff (⟨gL.toEquiv, hgGOV⟩ : GOV K V Q)).1 h)
            have hr1 : QuotientGroup.mk (s := N) ⟨r₁L.toEquiv, hr1_GOV⟩ ≠ 1 := fun h =>
              hr1_nSOV ((QuotientGroup.eq_one_iff (⟨r₁L.toEquiv, hr1_GOV⟩ : GOV K V Q)).1 h)
            let _ : Fintype (GOV K V Q ⧸ N) := Fintype.ofFinite _
            have hfc : Fintype.card (GOV K V Q ⧸ N) = 2 := by rw [← Nat.card_eq_fintype_card, hcardQ]
            have h2p : (QuotientGroup.mk (s := N) ⟨r₁L.toEquiv, hr1_GOV⟩) ^ 2 = 1 := by rw [← hfc]; exact pow_card_eq_one
            have heq : QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ = QuotientGroup.mk (s := N) ⟨r₁L.toEquiv, hr1_GOV⟩ := by
              by_contra hne
              have h3 : ({1, QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩,
                  QuotientGroup.mk (s := N) ⟨r₁L.toEquiv, hr1_GOV⟩} : Finset (GOV K V Q ⧸ N)).card ≤ 2 := by
                rw [← hfc]; exact Finset.card_le_univ _
              rw [Finset.card_insert_of_notMem (by simp [hg1.symm, hr1.symm]),
                Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at h3; omega
            have hmul : gL.toEquiv * r₁L.toEquiv ∈ SOV K V Q :=
              (QuotientGroup.eq_one_iff (⟨gL.toEquiv, hgGOV⟩ * ⟨r₁L.toEquiv, hr1_GOV⟩ : GOV K V Q)).1 (by
                change (QuotientGroup.mk' N) (⟨gL.toEquiv, hgGOV⟩ * ⟨r₁L.toEquiv, hr1_GOV⟩) = 1
                rw [(QuotientGroup.mk' N).map_mul]
                change QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ * QuotientGroup.mk (s := N) ⟨r₁L.toEquiv, hr1_GOV⟩ = 1
                rw [heq, ← sq]; exact h2p)
            exact ⟨gL.toEquiv * r₁L.toEquiv, hmul, fun x hx => by
              rw [Perm.mul_apply]; change gL (r₁L x) ∈ W.1; rw [hr1_fix x hx, hgu ⟨x, hx⟩]; exact (eIso ⟨x, hx⟩).2⟩
        obtain ⟨g1, hg1SOV, hg1W⟩ := hex_so
        by_cases hg1Om : g1 ∈ OmegaV K V Q
        · exact ⟨g1, hg1Om, hg1W⟩
        · obtain ⟨r12, hr12SOV, hr12_eq, hr12_om⟩ :=
            (htrans.2.2.2.2.2 hp2).2.2 v₁.1 v₂.1 (by rw [hQv1]; exact one_ne_zero) (by rw [hQv2]; exact hη0)
          have hr12_nOm : r12 ∉ OmegaV K V Q := by
            rw [hr12_om, hQv1, hQv2]; rintro ⟨a, ha⟩; apply hηnsq; refine ⟨a⁻¹, ?_⟩
            have ha0 : a ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha; exact (div_ne_zero one_ne_zero hη0) ha
            field_simp [hη0, ha0] at ha ⊢; linear_combination -ha
          let N := (OmegaV K V Q).subgroupOf (SOV K V Q)
          have : N.Normal := Subgroup.normal_of_index_eq_two hOm_idx2
          have hcardQ : Nat.card (SOV K V Q ⧸ N) = 2 := by rw [← Subgroup.index_eq_card, hOm_idx2]
          have hg1' : QuotientGroup.mk (s := N) ⟨g1, hg1SOV⟩ ≠ 1 := fun h =>
            hg1Om ((QuotientGroup.eq_one_iff (⟨g1, hg1SOV⟩ : SOV K V Q)).1 h)
          have hr12' : QuotientGroup.mk (s := N) ⟨r12, hr12SOV⟩ ≠ 1 := fun h =>
            hr12_nOm ((QuotientGroup.eq_one_iff (⟨r12, hr12SOV⟩ : SOV K V Q)).1 h)
          let _ : Fintype (SOV K V Q ⧸ N) := Fintype.ofFinite _
          have hfc : Fintype.card (SOV K V Q ⧸ N) = 2 := by rw [← Nat.card_eq_fintype_card, hcardQ]
          have h2p : (QuotientGroup.mk (s := N) ⟨r12, hr12SOV⟩) ^ 2 = 1 := by rw [← hfc]; exact pow_card_eq_one
          have heq : QuotientGroup.mk (s := N) ⟨g1, hg1SOV⟩ = QuotientGroup.mk (s := N) ⟨r12, hr12SOV⟩ := by
            by_contra hne
            have h3 : ({1, QuotientGroup.mk (s := N) ⟨g1, hg1SOV⟩,
                QuotientGroup.mk (s := N) ⟨r12, hr12SOV⟩} : Finset (SOV K V Q ⧸ N)).card ≤ 2 := by
              rw [← hfc]; exact Finset.card_le_univ _
            rw [Finset.card_insert_of_notMem (by simp [hg1'.symm, hr12'.symm]),
              Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at h3; omega
          have hmul : g1 * r12 ∈ OmegaV K V Q :=
            (QuotientGroup.eq_one_iff (⟨g1, hg1SOV⟩ * ⟨r12, hr12SOV⟩ : SOV K V Q)).1 (by
              change (QuotientGroup.mk' N) (⟨g1, hg1SOV⟩ * ⟨r12, hr12SOV⟩) = 1
              rw [(QuotientGroup.mk' N).map_mul]
              change QuotientGroup.mk (s := N) ⟨g1, hg1SOV⟩ * QuotientGroup.mk (s := N) ⟨r12, hr12SOV⟩ = 1
              rw [heq, ← sq]; exact h2p)
          exact ⟨g1 * r12, hmul, fun x hx => by
            rw [Perm.mul_apply, hr12_eq x, hv2W0p x hx, zero_div, zero_smul, sub_zero,
              hv1W0p x hx, zero_div, zero_smul, sub_zero]; exact hg1W x hx⟩
    obtain ⟨g, hgOm, hgW⟩ := hex_om
    have hgGL : g ∈ GammaL K V := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hgOm)
    let π := projHom K V ⟨g, hgGL⟩
    have hπH : π ∈ H := hOm ⟨g, hgOm, fun v hv => ⟨fun h0 => hv (g.injective (h0.trans (GammaL_map_zero K V hgGL).symm)), rfl⟩⟩
    have hact_mem : subspaceActHom K V h2 k ⟨π, (hH_le.trans (PGammaO_le_PGammaL Q)) hπH⟩ W₀ ∈ Ω_sub :=
      (hinv _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hπH)) W₀).1 hW₀
    have hsub_eq : subspaceActHom K V h2 k ⟨π, (hH_le.trans (PGammaO_le_PGammaL Q)) hπH⟩ W₀ = W := by
      apply Subtype.ext
      rw [subspaceActHom_apply h2 k ⟨g, hgGL⟩ W₀]
      apply Submodule.eq_of_le_of_finrank_eq
      · intro z hz; rw [mem_gammaMapSubspace] at hz
        have h1 := hgW (g⁻¹ z) hz; rwa [perm_apply_inv_self] at h1
      · rw [finrank_gammaMapSubspace, W₀.2, W.2]
    exact hsub_eq ▸ hact_mem
  -- Now `n = |TSQuad Q k|`, so `|S| ≤ |PG| ≤ q^d ≤ q^{k(2d-3k-1)/2} ≤ |TSQuad Q k| = n`!
  have hS_le : Nat.card {P : ℙ K V // Q P.rep = 0} ≤ n := by
    have hS_PG : Nat.card {P : ℙ K V // Q P.rep = 0} ≤ Nat.card (ℙ K V) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hPG : Nat.card (ℙ K V) ≤ (p ^ e) ^ d := by rw [← hK]; exact card_PG_le_pow
    have hn_TS : Nat.card (TSQuad Q k) = n := by rw [hn_eq, hΩ_eq]
    have hexp : d ≤ k * (2 * d - 3 * k - 1) / 2 := by omega
    rw [← hn_TS]
    exact hS_PG.trans (hPG.trans ((Nat.pow_le_pow_right (by omega) hexp).trans hTS))
  exact ⟨hd24, h3k6, hS_le, hΩ_eq⟩

end G4TSBoundsOrth

end GaloisGroups.E2E.Primitive

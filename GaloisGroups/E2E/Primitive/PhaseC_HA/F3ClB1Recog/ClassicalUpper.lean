import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.OrbitGeom

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical

noncomputable section

/-! ### 1. Unified isometry upper bound `≤ |L|^{d(d+1)/2}` and similitude bounds -/

private def perpSub {L W : Type*} [Field L] [AddCommGroup W] [Module L W]
    (B : W → W → L)
    (haddR : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmulR : ∀ x (c : L) y, B x (c • y) = c * B x y)
    (U : Submodule L W) : Submodule L W where
  carrier := {v | ∀ u ∈ U, B u v = 0}
  add_mem' := fun hx hy u hu => by rw [haddR, hx u hu, hy u hu, add_zero]
  zero_mem' := fun u _ => by have h := hsmulR u 0 0; simpa using h
  smul_mem' := fun c _ hx u hu => by rw [hsmulR, hx u hu, mul_zero]

private theorem perp_finrank_add_eq_any {L W : Type*} [Field L] [Fintype L]
    [AddCommGroup W] [Module L W] [Finite W]
    (B : W → W → L)
    (haddL : ∀ x y z, B (x + y) z = B x z + B y z)
    (haddR : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmulR : ∀ x (c : L) y, B x (c • y) = c * B x y)
    (hsmulL_zero : ∀ (c : L) x y, B x y = 0 → B (c • x) y = 0)
    (hsym0 : ∀ x y, B x y = 0 ↔ B y x = 0)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0)
    (U : Submodule L W) :
    Module.finrank L (perpSub B haddR hsmulR U) + Module.finrank L U = Module.finrank L W := by
  let _ : Module.Finite L W := Module.Finite.of_finite
  have h0R : ∀ x : W, B x 0 = 0 := fun x => by have h := hsmulR x 0 0; simpa using h
  have h0L : ∀ y : W, B 0 y = 0 := fun y => (hsym0 0 y).2 (h0R y)
  have hsumL_zero : ∀ {m : ℕ} (s : Finset (Fin m)) (f : Fin m → W) (y : W),
      (∀ i ∈ s, B (f i) y = 0) → B (∑ i ∈ s, f i) y = 0 := by
    intro m s f y hf
    induction s using Finset.induction_on with
    | empty => simp [h0L]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, haddL, hf a (Finset.mem_insert_self a s),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), add_zero]
  have hspan_zero : ∀ (M : Submodule L W) (v : W),
      (∀ i, B ((Module.finBasis L M) i).1 v = 0) → ∀ u ∈ M, B u v = 0 := by
    intro M v hv u hu
    have hrepr := (Module.finBasis L M).sum_repr ⟨u, hu⟩
    have hu_eq : u = ∑ i, ((Module.finBasis L M).repr ⟨u, hu⟩ i) • ((Module.finBasis L M) i).1 := by
      calc u = M.subtype (∑ i, ((Module.finBasis L M).repr ⟨u, hu⟩ i) • (Module.finBasis L M) i) :=
            congrArg Subtype.val hrepr.symm
        _ = _ := by rw [map_sum]; rfl
    rw [hu_eq]
    exact hsumL_zero Finset.univ _ v fun i _ => hsmulL_zero _ _ _ (hv i)
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  let b := Module.finBasis L U; let b' := Module.finBasis L U'
  let E : W →ₗ[L] (Fin (Module.finrank L U) ⊕ Fin (Module.finrank L U') → L) :=
    { toFun := fun v x => Sum.elim (fun i => B (b i).1 v) (fun j => B (b' j).1 v) x
      map_add' := fun u v => funext fun x => by cases x <;> simp [haddR]
      map_smul' := fun c u => funext fun x => by cases x <;> simp [hsmulR] }
  have hkerE : LinearMap.ker E = ⊥ := by
    rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
    have hv1 : ∀ u ∈ U, B u v = 0 := hspan_zero U v fun i => by
      have := congrFun hv (Sum.inl i); simpa [E] using this
    have hv2 : ∀ u' ∈ U', B u' v = 0 := hspan_zero U' v fun j => by
      have := congrFun hv (Sum.inr j); simpa [E] using this
    refine hnd v fun x => (hsym0 v x).2 ?_
    obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 (show x ∈ U ⊔ U' by rw [hU'.sup_eq_top]; trivial)
    rw [haddL, hv1 u hu, hv2 u' hu', add_zero]
  have hU_add : Module.finrank L U + Module.finrank L U' = Module.finrank L W := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U U'
    rw [hU'.sup_eq_top, hU'.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  have hE_surj : Function.Surjective E := by
    rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker E
    rw [hkerE, finrank_bot, add_zero] at hrn
    have hcod : Module.finrank L (Fin (Module.finrank L U) ⊕ Fin (Module.finrank L U') → L) =
        Module.finrank L W := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hU_add]
    omega
  let evalU : W →ₗ[L] (Fin (Module.finrank L U) → L) :=
    { toFun := fun v i => B (b i).1 v
      map_add' := fun u v => funext fun i => haddR _ u v
      map_smul' := fun c u => funext fun i => hsmulR _ c u }
  have hkerU : LinearMap.ker evalU = perpSub B haddR hsmulR U := by
    ext v; constructor
    · intro hv; exact hspan_zero U v fun i => congrFun hv i
    · intro hv; funext i; exact hv (b i).1 (b i).2
  have hsurjU : Function.Surjective evalU := fun g => by
    obtain ⟨v, hv⟩ := hE_surj (Sum.elim g 0)
    refine ⟨v, funext fun i => ?_⟩
    have := congrFun hv (Sum.inl i); simpa [E, evalU] using this
  have hrn := LinearMap.finrank_range_add_finrank_ker evalU
  rw [hkerU, LinearMap.range_eq_top.2 hsurjU, finrank_top, Module.finrank_fin_fun] at hrn
  omega

/-- Unified upper bound for isometry groups of any nondegenerate bilinear/Hermitian form `B` on a
`d`-dimensional space `W` over a finite field `L`: `|Isom(W, B)| ≤ |L|^{d(d+1)/2}`. -/
theorem card_isom_le_pow_tri {L W : Type*} [Field L] [Fintype L]
    [AddCommGroup W] [Module L W] [Finite W]
    (B : W → W → L)
    (haddL : ∀ x y z, B (x + y) z = B x z + B y z)
    (haddR : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmulR : ∀ x (c : L) y, B x (c • y) = c * B x y)
    (hsmulL_zero : ∀ (c : L) x y, B x y = 0 → B (c • x) y = 0)
    (hsym0 : ∀ x y, B x y = 0 ↔ B y x = 0)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0) :
    Nat.card {g : W ≃ₗ[L] W // ∀ x y, B (g x) (g y) = B x y} ≤
      (Fintype.card L) ^ (Module.finrank L W * (Module.finrank L W + 1) / 2) := by
  let _ : Module.Finite L W := Module.Finite.of_finite
  set d := Module.finrank L W
  let b := Module.finBasis L W
  have hstep : ∀ k : ℕ, (hk : k ≤ d) →
      Nat.card {f : Fin k → W // LinearIndependent L f ∧
        ∀ i j : Fin k, B (f i) (f j) = B (b ⟨i.1, by omega⟩) (b ⟨j.1, by omega⟩)} ≤
        (Fintype.card L) ^ (k * d - k * (k - 1) / 2) := by
    intro k hk
    induction k with
    | zero =>
      simp only [zero_mul, Nat.sub_zero, pow_zero]
      have hsub : Subsingleton {f : Fin 0 → W // LinearIndependent L f ∧
          ∀ i j : Fin 0, B (f i) (f j) = B (b ⟨i.1, by omega⟩) (b ⟨j.1, by omega⟩)} :=
        ⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩
      have := Nat.card_le_card_of_injective (fun _ : {f : Fin 0 → W // LinearIndependent L f ∧
          ∀ i j : Fin 0, B (f i) (f j) = B (b ⟨i.1, by omega⟩) (b ⟨j.1, by omega⟩)} => ())
        (fun a b _ => hsub.elim a b)
      exact this.trans (by simp)
    | succ k ih =>
      let Sk := {f : Fin k → W // LinearIndependent L f ∧
        ∀ i j : Fin k, B (f i) (f j) = B (b ⟨i.1, by omega⟩) (b ⟨j.1, by omega⟩)}
      let Sk1 := {f : Fin (k + 1) → W // LinearIndependent L f ∧
        ∀ i j : Fin (k + 1), B (f i) (f j) = B (b ⟨i.1, by omega⟩) (b ⟨j.1, by omega⟩)}
      let proj : Sk1 → Sk := fun f =>
        ⟨fun i => f.1 i.castSucc, f.2.1.comp Fin.castSucc (Fin.castSucc_injective k),
          fun i j => f.2.2 i.castSucc j.castSucc⟩
      have hfib : ∀ g : Sk, Nat.card {f : Sk1 // proj f = g} ≤ (Fintype.card L) ^ (d - k) := by
        intro g
        let U : Submodule L W := Submodule.span L (Set.range g.1)
        have hUdim : Module.finrank L U = k := by
          rw [finrank_span_eq_card g.2.1, Fintype.card_fin]
        let ψ : W →ₗ[L] (Fin k → L) :=
          { toFun := fun v j => B (g.1 j) v
            map_add' := fun u v => funext fun j => haddR _ u v
            map_smul' := fun c u => funext fun j => hsmulR _ c u }
        have hker_le : LinearMap.ker ψ ≤ perpSub B haddR hsmulR U := by
          intro v hv u hu
          refine Submodule.span_induction (p := fun u _ => B u v = 0) ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨j, rfl⟩; exact congrFun hv j
          · exact (hsym0 0 v).2 (by have h := hsmulR v 0 0; simpa using h)
          · intro x y _ _ hx hy; rw [haddL, hx, hy, add_zero]
          · intro c x _ hx; exact hsmulL_zero c x v hx
        have hker_dim : Module.finrank L (LinearMap.ker ψ) ≤ d - k := by
          have h1 := Submodule.finrank_mono hker_le
          have h2 := perp_finrank_add_eq_any B haddL haddR hsmulR hsmulL_zero hsym0 hnd U
          have hdW : Module.finrank L W = d := rfl
          rw [hUdim, hdW] at h2
          omega
        by_cases hempty : IsEmpty {f : Sk1 // proj f = g}
        · rw [Nat.card_eq_zero.2 (Or.inl hempty)]; exact Nat.zero_le _
        · rw [not_isEmpty_iff] at hempty
          obtain ⟨f₀⟩ := hempty
          let φ : {f : Sk1 // proj f = g} → LinearMap.ker ψ := fun f =>
            ⟨f.1.1 (Fin.last k) - f₀.1.1 (Fin.last k), by
              funext j
              change B (g.1 j) (f.1.1 (Fin.last k) - f₀.1.1 (Fin.last k)) = 0
              have hsub : ∀ x y z, B x (y - z) = B x y - B x z := fun x y z => by
                have := haddR x (y - z) z; rw [sub_add_cancel] at this; linear_combination this.symm
              rw [hsub]
              have h1 : f.1.1 j.castSucc = g.1 j := congrFun (congrArg Subtype.val f.2) j
              have h2 : f₀.1.1 j.castSucc = g.1 j := congrFun (congrArg Subtype.val f₀.2) j
              have hB1 : B (g.1 j) (f.1.1 (Fin.last k)) = B (b ⟨j.castSucc.1, by omega⟩) (b ⟨(Fin.last k).1, by omega⟩) := by
                rw [← h1]; exact f.1.2.2 j.castSucc (Fin.last k)
              have hB2 : B (g.1 j) (f₀.1.1 (Fin.last k)) = B (b ⟨j.castSucc.1, by omega⟩) (b ⟨(Fin.last k).1, by omega⟩) := by
                rw [← h2]; exact f₀.1.2.2 j.castSucc (Fin.last k)
              rw [hB1, hB2, sub_self]⟩
          have hinj : Function.Injective φ := fun f₁ f₂ h => by
            have hlast : f₁.1.1 (Fin.last k) = f₂.1.1 (Fin.last k) :=
              sub_left_inj.1 (congrArg Subtype.val h)
            apply Subtype.ext; apply Subtype.ext; funext i
            refine Fin.lastCases hlast (fun j => ?_) i
            have h1 : f₁.1.1 j.castSucc = g.1 j := congrFun (congrArg Subtype.val f₁.2) j
            have h2 : f₂.1.1 j.castSucc = g.1 j := congrFun (congrArg Subtype.val f₂.2) j
            exact h1.trans h2.symm
          calc Nat.card {f : Sk1 // proj f = g} ≤ Nat.card (LinearMap.ker ψ) :=
                Nat.card_le_card_of_injective φ hinj
            _ = (Fintype.card L) ^ (Module.finrank L (LinearMap.ker ψ)) := by
                rw [Module.natCard_eq_pow_finrank (K := L), Nat.card_eq_fintype_card]
            _ ≤ (Fintype.card L) ^ (d - k) := Nat.pow_le_pow_right Fintype.card_pos hker_dim
      have hsum_card : Nat.card Sk1 ≤ Nat.card Sk * (Fintype.card L) ^ (d - k) := by
        let _ : Fintype Sk := Fintype.ofFinite Sk
        have heq : Nat.card Sk1 = ∑ g : Sk, Nat.card {f : Sk1 // proj f = g} := by
          rw [← Nat.card_sigma]
          exact Nat.card_congr
            { toFun := fun f => ⟨proj f, ⟨f, rfl⟩⟩
              invFun := fun p => p.2.1
              left_inv := fun _ => rfl
              right_inv := fun ⟨g, ⟨f, hf⟩⟩ => by subst hf; rfl }
        rw [heq]
        calc ∑ g : Sk, Nat.card {f : Sk1 // proj f = g}
            ≤ ∑ _g : Sk, (Fintype.card L) ^ (d - k) := Finset.sum_le_sum fun g _ => hfib g
          _ = Nat.card Sk * (Fintype.card L) ^ (d - k) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      have hexp : (k * d - k * (k - 1) / 2) + (d - k) = (k + 1) * d - (k + 1) * k / 2 := by
        have h1 : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
          have hev : Even (k * (k - 1)) := Nat.even_mul_pred_self k
          obtain ⟨r, hr⟩ := hev
          have hmul : (k + 1) * k = 2 * (r + k) := by
            cases k with
            | zero => simp at hr ⊢; omega
            | succ m =>
              have : (m + 1) * m = 2 * r := by simpa [two_mul] using hr
              linarith
          have hdiv1 : k * (k - 1) / 2 = r := by omega
          have hdiv2 : (k + 1) * k / 2 = r + k := by omega
          omega
        have h2 : k * (k - 1) / 2 ≤ k * d := by
          have : k * (k - 1) / 2 ≤ k * k :=
            (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
          have : k * k ≤ k * d := Nat.mul_le_mul_left k (by omega)
          omega
        have hmul_kd : (k + 1) * d = k * d + d := by ring
        omega
      calc Nat.card Sk1 ≤ Nat.card Sk * (Fintype.card L) ^ (d - k) := hsum_card
        _ ≤ (Fintype.card L) ^ (k * d - k * (k - 1) / 2) * (Fintype.card L) ^ (d - k) :=
            Nat.mul_le_mul_right _ (ih (by omega))
        _ = (Fintype.card L) ^ ((k + 1) * d - (k + 1) * k / 2) := by rw [← pow_add, hexp]
  let Sd := {f : Fin d → W // LinearIndependent L f ∧
    ∀ i j : Fin d, B (f i) (f j) = B (b ⟨i.1, i.2⟩) (b ⟨j.1, j.2⟩)}
  let emb : {g : W ≃ₗ[L] W // ∀ x y, B (g x) (g y) = B x y} → Sd := fun g =>
    ⟨fun i => g.1 (b i), b.linearIndependent.map' g.1.toLinearMap g.1.ker, fun i j => g.2 (b i) (b j)⟩
  have hinj : Function.Injective emb := fun g₁ g₂ h => by
    apply Subtype.ext; apply LinearEquiv.toLinearMap_injective
    exact b.ext fun i => congrFun (congrArg Subtype.val h) i
  have htri : d * d - d * (d - 1) / 2 = d * (d + 1) / 2 := by
    have hev : Even (d * (d - 1)) := Nat.even_mul_pred_self d
    obtain ⟨t, ht⟩ := hev
    have h1 : d * (d - 1) / 2 = t := by omega
    have h2 : d * (d + 1) = 2 * (t + d) := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · rw [hd0] at ht ⊢; simp at ht ⊢; omega
      · obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        rw [hm] at ht ⊢
        have : (m + 1) * m = 2 * t := by simpa [two_mul] using ht
        linarith
    have h3 : d * d = 2 * t + d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · rw [hd0] at ht ⊢; simp at ht ⊢; omega
      · obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        rw [hm] at ht ⊢
        have : (m + 1) * m = 2 * t := by simpa [two_mul] using ht
        linarith
    have h4 : d * (d + 1) / 2 = t + d := by omega
    omega
  calc Nat.card {g : W ≃ₗ[L] W // ∀ x y, B (g x) (g y) = B x y} ≤ Nat.card Sd :=
        Nat.card_le_card_of_injective emb hinj
    _ ≤ (Fintype.card L) ^ (d * d - d * (d - 1) / 2) := hstep d le_rfl
    _ = (Fintype.card L) ^ (d * (d + 1) / 2) := by rw [htri]

theorem card_GammaOV_any_le {L W : Type*} [Field L] [Fintype L]
    [AddCommGroup W] [Module L W] [Finite W]
    (Q : QuadraticForm L W) (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Nat.card (GammaOV L W Q) ≤
      Nat.card (L ≃+* L) * (Fintype.card L - 1) *
        (Fintype.card L) ^ (Module.finrank L W * (Module.finrank L W + 1) / 2) := by
  let _ : Finite (L ≃+* L) := Finite.of_injective _ DFunLike.coe_injective
  let φ : GammaOV L W Q → (L ≃+* L) × Lˣ := fun g =>
    (Classical.choose g.2.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2.2))
        (Classical.choose_spec (Classical.choose_spec g.2.2)).1)
  have h1 := card_le_mul_of_witness (GammaOV L W Q) (GOV L W Q) (GOV_le_GammaOV Q) φ (fun g₁ g₂ h => by
    have h1 := Classical.choose_spec (Classical.choose_spec g₁.2.2)
    have h2 := Classical.choose_spec (Classical.choose_spec g₂.2.2)
    have hσ : Classical.choose g₁.2.2 = Classical.choose g₂.2.2 := congrArg Prod.fst h
    have hc : Classical.choose (Classical.choose_spec g₁.2.2) =
        Classical.choose (Classical.choose_spec g₂.2.2) := congrArg Units.val (congrArg Prod.snd h)
    obtain ⟨hc1, hs1, hq1⟩ := h1; obtain ⟨hc2, hs2, hq2⟩ := h2
    obtain ⟨_, ha1, _⟩ := g₁.2.1; obtain ⟨_, ha2, _⟩ := g₂.2.1
    have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
      g₁.1.injective (by simp [ha1])
    have hg1_inv_smul : ∀ (a : L) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2.2).symm a • (g₁.1)⁻¹ x :=
      fun a x => g₁.1.injective (by
        rw [hs1, RingEquiv.apply_symm_apply, perm_apply_inv_self, perm_apply_inv_self])
    have hg1_inv_Q : ∀ x, Q ((g₁.1)⁻¹ x) =
        (Classical.choose g₁.2.2).symm (Classical.choose (Classical.choose_spec g₁.2.2))⁻¹ *
          (Classical.choose g₁.2.2).symm (Q x) := fun x => by
      have hq' := hq1 ((g₁.1)⁻¹ x); simp only [perm_apply_inv_self] at hq'
      rw [hq', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1,
        map_one, one_mul]
    let eL : W ≃ₗ[L] W :=
      { toEquiv := (g₁⁻¹ * g₂).1
        map_add' := fun x y => by
          change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
          rw [ha2, hg1_inv_add]
        map_smul' := fun a x => by
          change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
          rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
    refine ⟨eL, rfl, fun x => ?_⟩
    change Q ((g₁.1)⁻¹ (g₂.1 x)) = Q x
    rw [hg1_inv_Q, hq2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have hGOV : Nat.card (GOV L W Q) ≤ (Fintype.card L) ^ (Module.finrank L W * (Module.finrank L W + 1) / 2) := by
    let _ : Finite (W ≃ₗ[L] W) := Finite.of_injective _ DFunLike.coe_injective
    have hinj : Nat.card (GOV L W Q) ≤
        Nat.card {eL : W ≃ₗ[L] W // ∀ x y, QuadraticMap.polarBilin Q (eL x) (eL y) = QuadraticMap.polarBilin Q x y} :=
      Nat.card_le_card_of_injective
        (fun g => ⟨Classical.choose g.2, fun x y => by
          have hq := (Classical.choose_spec g.2).2
          simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hq]⟩)
        fun g₁ g₂ h => Subtype.ext (by
          have h1 := (Classical.choose_spec g₁.2).1
          have h2 := (Classical.choose_spec g₂.2).1
          have hL : Classical.choose g₁.2 = Classical.choose g₂.2 := Subtype.mk.inj h
          rw [h1, h2, hL])
    exact hinj.trans (card_isom_le_pow_tri (fun x y => QuadraticMap.polarBilin Q x y)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ h => by simp [h])
      (fun _ _ => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply])
      (fun v hv => hQnd.1 v hv))
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Lˣ), Fintype.card_units] at h1
  exact h1.trans (Nat.mul_le_mul_left _ hGOV)

theorem card_GammaUV_any_le {L W : Type*} [Field L] [Fintype L]
    [AddCommGroup W] [Module L W] [Finite W]
    {σ : L ≃+* L} {B : W → W → L} (hB : IsHermitianForm σ B) :
    Nat.card (GammaUV L W B) ≤
      Nat.card (L ≃+* L) * (Fintype.card L - 1) *
        (Fintype.card L) ^ (Module.finrank L W * (Module.finrank L W + 1) / 2) := by
  let _ : Finite (L ≃+* L) := Finite.of_injective _ DFunLike.coe_injective
  let φ : GammaUV L W B → (L ≃+* L) × Lˣ := fun g =>
    (Classical.choose g.2.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2.2))
        (Classical.choose_spec (Classical.choose_spec g.2.2)).1)
  have h1 := card_le_mul_of_witness (GammaUV L W B) (GUV L W B) (GUV_le_GammaUV B) φ (fun g₁ g₂ h => by
    have h1 := Classical.choose_spec (Classical.choose_spec g₁.2.2)
    have h2 := Classical.choose_spec (Classical.choose_spec g₂.2.2)
    have hσ : Classical.choose g₁.2.2 = Classical.choose g₂.2.2 := congrArg Prod.fst h
    have hc : Classical.choose (Classical.choose_spec g₁.2.2) =
        Classical.choose (Classical.choose_spec g₂.2.2) := congrArg Units.val (congrArg Prod.snd h)
    obtain ⟨hc1, hs1, hb1⟩ := h1; obtain ⟨hc2, hs2, hb2⟩ := h2
    obtain ⟨_, ha1, _⟩ := g₁.2.1; obtain ⟨_, ha2, _⟩ := g₂.2.1
    have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
      g₁.1.injective (by simp [ha1])
    have hg1_inv_smul : ∀ (a : L) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2.2).symm a • (g₁.1)⁻¹ x :=
      fun a x => g₁.1.injective (by
        rw [hs1, RingEquiv.apply_symm_apply, perm_apply_inv_self, perm_apply_inv_self])
    have hg1_inv_B : ∀ x y, B ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y) =
        (Classical.choose g₁.2.2).symm (Classical.choose (Classical.choose_spec g₁.2.2))⁻¹ *
          (Classical.choose g₁.2.2).symm (B x y) := fun x y => by
      have hb' := hb1 ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y); simp only [perm_apply_inv_self] at hb'
      rw [hb', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1,
        map_one, one_mul]
    let eL : W ≃ₗ[L] W :=
      { toEquiv := (g₁⁻¹ * g₂).1
        map_add' := fun x y => by
          change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
          rw [ha2, hg1_inv_add]
        map_smul' := fun a x => by
          change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
          rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
    refine ⟨eL, rfl, fun x y => ?_⟩
    change B ((g₁.1)⁻¹ (g₂.1 x)) ((g₁.1)⁻¹ (g₂.1 y)) = B x y
    rw [hg1_inv_B, hb2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have hGUV : Nat.card (GUV L W B) ≤ (Fintype.card L) ^ (Module.finrank L W * (Module.finrank L W + 1) / 2) := by
    let _ : Finite (W ≃ₗ[L] W) := Finite.of_injective _ DFunLike.coe_injective
    have hinj : Nat.card (GUV L W B) ≤
        Nat.card {eL : W ≃ₗ[L] W // ∀ x y, B (eL x) (eL y) = B x y} :=
      Nat.card_le_card_of_injective
        (fun g => ⟨Classical.choose g.2, (Classical.choose_spec g.2).2⟩)
        fun g₁ g₂ h => Subtype.ext (by
          have h1 := (Classical.choose_spec g₁.2).1
          have h2 := (Classical.choose_spec g₂.2).1
          have hL := Subtype.mk.inj h
          rw [h1, h2, hL])
    exact hinj.trans (card_isom_le_pow_tri B
      (fun x y z => hermitian_add_left hB x y z) (fun x y z => hB.1 x y z)
      (fun x c y => hB.2.1 c x y) (fun c x y h => by rw [hermitian_smul_left hB, h, mul_zero])
      (fun x y => by rw [hB.2.2.1 x y, map_eq_zero]) (fun v hv => hB.2.2.2 v hv))
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Lˣ), Fintype.card_units] at h1
  exact h1.trans (Nat.mul_le_mul_left _ hGUV)

theorem card_GammaSp_any_le {L W : Type*} [Field L] [Fintype L]
    [AddCommGroup W] [Module L W] [Finite W]
    (B : LinearMap.BilinForm L W) (hBa : B.IsAlt) (hBnd : B.Nondegenerate) :
    Nat.card (GammaSp L W B) ≤
      Nat.card (L ≃+* L) * (Fintype.card L - 1) *
        (Fintype.card L) ^ (Module.finrank L W * (Module.finrank L W + 1) / 2) := by
  let _ : Finite (L ≃+* L) := Finite.of_injective _ DFunLike.coe_injective
  let φ : GammaSp L W B → (L ≃+* L) × Lˣ := fun g =>
    (Classical.choose g.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2))
        (Classical.choose_spec (Classical.choose_spec g.2)).1)
  have h1 := card_le_mul_of_witness (GammaSp L W B) (Sp L W B) (Sp_le_GammaSp B) φ (fun g₁ g₂ h => by
    have h1 := Classical.choose_spec (Classical.choose_spec g₁.2)
    have h2 := Classical.choose_spec (Classical.choose_spec g₂.2)
    have hσ : Classical.choose g₁.2 = Classical.choose g₂.2 := congrArg Prod.fst h
    have hc : Classical.choose (Classical.choose_spec g₁.2) =
        Classical.choose (Classical.choose_spec g₂.2) := congrArg Units.val (congrArg Prod.snd h)
    obtain ⟨hc1, ha1, hs1, hb1⟩ := h1; obtain ⟨hc2, ha2, hs2, hb2⟩ := h2
    have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
      g₁.1.injective (by simp [ha1])
    have hg1_inv_smul : ∀ (a : L) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2).symm a • (g₁.1)⁻¹ x :=
      fun a x => g₁.1.injective (by
        rw [hs1, RingEquiv.apply_symm_apply, perm_apply_inv_self, perm_apply_inv_self])
    have hg1_inv_B : ∀ x y, B ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y) =
        (Classical.choose g₁.2).symm (Classical.choose (Classical.choose_spec g₁.2))⁻¹ *
          (Classical.choose g₁.2).symm (B x y) := fun x y => by
      have hb' := hb1 ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y); simp only [perm_apply_inv_self] at hb'
      rw [hb', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1,
        map_one, one_mul]
    let eL : W ≃ₗ[L] W :=
      { toEquiv := (g₁⁻¹ * g₂).1
        map_add' := fun x y => by
          change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
          rw [ha2, hg1_inv_add]
        map_smul' := fun a x => by
          change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
          rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
    refine ⟨eL, fun x y => ?_, rfl⟩
    change B ((g₁.1)⁻¹ (g₂.1 x)) ((g₁.1)⁻¹ (g₂.1 y)) = B x y
    rw [hg1_inv_B, hb2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have hSp : Nat.card (Sp L W B) ≤ (Fintype.card L) ^ (Module.finrank L W * (Module.finrank L W + 1) / 2) := by
    let _ : Finite (W ≃ₗ[L] W) := Finite.of_injective _ DFunLike.coe_injective
    have hinj : Nat.card (Sp L W B) ≤
        Nat.card {eL : W ≃ₗ[L] W // ∀ x y, B (eL x) (eL y) = B x y} :=
      Nat.card_le_card_of_injective
        (fun g => ⟨Classical.choose g.2, (Classical.choose_spec g.2).1⟩)
        fun g₁ g₂ h => Subtype.ext (by
          have h1 := (Classical.choose_spec g₁.2).2
          have h2 := (Classical.choose_spec g₂.2).2
          have hL := Subtype.mk.inj h
          rw [← h1, ← h2, hL])
    exact hinj.trans (card_isom_le_pow_tri (fun x y => B x y)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ h => by simp [h])
      (fun x y => by rw [← hBa.neg_eq x y, neg_eq_zero]) (fun v hv => hBnd.1 v hv))
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Lˣ), Fintype.card_units] at h1
  exact h1.trans (Nat.mul_le_mul_left _ hSp)

theorem card_GammaSp_le_mul_Sp {p e a0 : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin a0 → GaloisField p e)) :
    Nat.card (GammaSp (GaloisField p e) (Fin a0 → GaloisField p e) B) ≤
      e * (p ^ e - 1) * Nat.card (Sp (GaloisField p e) (Fin a0 → GaloisField p e) B) := by
  let K := GaloisField p e; let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  let φ : GammaSp K V B → (K ≃+* K) × Kˣ := fun g =>
    (Classical.choose g.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2))
        (Classical.choose_spec (Classical.choose_spec g.2)).1)
  have h1 := card_le_mul_of_witness (GammaSp K V B) (Sp K V B) (Sp_le_GammaSp B) φ (fun g₁ g₂ h => by
    have h1 := Classical.choose_spec (Classical.choose_spec g₁.2)
    have h2 := Classical.choose_spec (Classical.choose_spec g₂.2)
    have hσ : Classical.choose g₁.2 = Classical.choose g₂.2 := congrArg Prod.fst h
    have hc : Classical.choose (Classical.choose_spec g₁.2) =
        Classical.choose (Classical.choose_spec g₂.2) := congrArg Units.val (congrArg Prod.snd h)
    obtain ⟨hc1, ha1, hs1, hb1⟩ := h1; obtain ⟨hc2, ha2, hs2, hb2⟩ := h2
    have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
      g₁.1.injective (by simp [ha1])
    have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2).symm a • (g₁.1)⁻¹ x :=
      fun a x => g₁.1.injective (by
        rw [hs1, RingEquiv.apply_symm_apply, perm_apply_inv_self, perm_apply_inv_self])
    have hg1_inv_B : ∀ x y, B ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y) =
        (Classical.choose g₁.2).symm (Classical.choose (Classical.choose_spec g₁.2))⁻¹ *
          (Classical.choose g₁.2).symm (B x y) := fun x y => by
      have hb' := hb1 ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y); simp only [perm_apply_inv_self] at hb'
      rw [hb', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1,
        map_one, one_mul]
    let eL : V ≃ₗ[K] V :=
      { toEquiv := (g₁⁻¹ * g₂).1
        map_add' := fun x y => by
          change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
          rw [ha2, hg1_inv_add]
        map_smul' := fun a x => by
          change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
          rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
    refine ⟨eL, fun x y => ?_, rfl⟩
    change B ((g₁.1)⁻¹ (g₂.1 x)) ((g₁.1)⁻¹ (g₂.1 y)) = B x y
    rw [hg1_inv_B, hb2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  rw [Nat.card_prod, card_ringAut_galoisField p (by omega : e ≠ 0), card_units_galoisField_eq p e he] at h1
  exact h1

theorem normal_GammaSp_Sp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) :
    ((Sp K V B).subgroupOf (GammaSp K V B)).Normal := by
  refine ⟨fun ⟨x, hx⟩ hxSp ⟨g, hg⟩ => ?_⟩
  change g * x * g⁻¹ ∈ Sp K V B
  obtain ⟨L, hBL, rfl⟩ := hxSp
  obtain ⟨σ, c, hc, ha, hs, hb⟩ := hg
  have hg_inv_add : ∀ u v, g⁻¹ (u + v) = g⁻¹ u + g⁻¹ v := fun u v => g.injective (by simp [ha])
  have hg_inv_smul : ∀ (a : K) u, g⁻¹ (a • u) = σ.symm a • g⁻¹ u := fun a u => g.injective (by
    rw [hs, RingEquiv.apply_symm_apply, perm_apply_inv_self, perm_apply_inv_self])
  have hg_inv_B : ∀ u v, B (g⁻¹ u) (g⁻¹ v) = σ.symm c⁻¹ * σ.symm (B u v) := fun u v => by
    have h := hb (g⁻¹ u) (g⁻¹ v); simp only [perm_apply_inv_self] at h
    rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
      map_one, one_mul]
  let L' : V ≃ₗ[K] V :=
    { toEquiv := g * L.toEquiv * g⁻¹
      map_add' := fun u v => by
        change g (L (g⁻¹ (u + v))) = g (L (g⁻¹ u)) + g (L (g⁻¹ v))
        rw [hg_inv_add, map_add, ha]
      map_smul' := fun a u => by
        change g (L (g⁻¹ (a • u))) = a • g (L (g⁻¹ u))
        rw [hg_inv_smul, map_smul, hs, RingEquiv.apply_symm_apply] }
  refine ⟨L', fun u v => ?_, rfl⟩
  change B (g (L (g⁻¹ u))) (g (L (g⁻¹ v))) = B u v
  rw [hb, hBL, hg_inv_B, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
    ← mul_assoc, mul_inv_cancel₀ hc, one_mul]


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

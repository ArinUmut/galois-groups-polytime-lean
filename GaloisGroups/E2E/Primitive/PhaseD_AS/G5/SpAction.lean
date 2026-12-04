import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Action
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.ArtinSchreier

/-!
# Family `G5` Symplectic Order Bounds, Transvections, and Witt Transitivity
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G5.SpAction`)

Proves `card_Sp_le`, `card_gammaSpOmegaF_le`, `five_le_of_n_pow_eight_lt`,
`sympTransv_on_OmegaEpsF`, `exists_hyperbolic_in_nondeg`, `spOmegaF_transitive`,
`gammaSp_shift_eq`, `witt_on_OmegaEpsF`, `spOmegaF_trans_isoEdge`, `spOmegaF_trans_para4`,
and `exists_orth_complement_pair`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E

/-! ## 4. Order bound on `gammaSpOmegaF` and `5 ≤ m` from `n^8 < |G|` -/

/-- Order bound `|Sp_{2m}(K)| ≤ |K|^{m(2m+1)}` by counting sequential basis images. -/
theorem card_Sp_le {K : Type*} [Field K] [Fintype K] (m : ℕ) :
    Nat.card (Sp K (Fin (2 * m) → K) (stdSympEven K m)) ≤
      (Fintype.card K) ^ (m * (2 * m + 1)) := by
  classical
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  let q := Fintype.card K
  let ev : Fin (2 * m) → V := fun i => Pi.single i (1 : K)
  -- For `k ≤ 2m`, count partial maps `f : Fin k → V` that are linearly independent and preserve `B` on `ev`.
  let PartialOk (k : ℕ) (hk : k ≤ 2 * m) :=
    {f : Fin k → V // LinearIndependent K f ∧
      ∀ i j : Fin k, B (f i) (f j) = B (ev ⟨i.1, by omega⟩) (ev ⟨j.1, by omega⟩)}
  have hpartial : ∀ k (hk : k ≤ 2 * m),
      Fintype.card (PartialOk k hk) ≤ ∏ j ∈ Finset.range k, q ^ (2 * m - j) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Finset.prod_range_zero]
      have hsub : Subsingleton (PartialOk 0 hk) :=
        ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
      exact Fintype.card_le_one_iff_subsingleton.2 hsub
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ]
      let proj : PartialOk (k + 1) hk → PartialOk k (by omega) := fun f =>
        ⟨fun i => f.1 i.castSucc,
         f.2.1.comp _ (Fin.castSucc_injective _),
         fun i j => f.2.2 i.castSucc j.castSucc⟩
      have hfib : ∀ p : PartialOk k (by omega),
          (Finset.univ.filter fun f : PartialOk (k + 1) hk => proj f = p).card ≤ q ^ (2 * m - k) := by
        intro p
        let U : Submodule K V := Submodule.span K (Set.range p.1)
        have hUr : Module.finrank K U = k := by
          rw [finrank_span_eq_card p.2.1, Fintype.card_fin]
        have hOrth : Module.finrank K (B.orthogonal U) = 2 * m - k := by
          rw [LinearMap.BilinForm.finrank_orthogonal hB_nd, Module.finrank_fin_fun, hUr]
        have hcard_orth : Fintype.card (B.orthogonal U) = q ^ (2 * m - k) := by
          rw [← hOrth]
          exact Module.card_eq_pow_finrank (K := K) (V := B.orthogonal U)
        by_cases hne : (Finset.univ.filter fun f : PartialOk (k + 1) hk => proj f = p).Nonempty
        · obtain ⟨f₀, hf₀⟩ := hne
          have hf₀_p : proj f₀ = p := (Finset.mem_filter.1 hf₀).2
          have hmem_orth : ∀ f : PartialOk (k + 1) hk, proj f = p →
              f.1 (Fin.last k) - f₀.1 (Fin.last k) ∈ B.orthogonal U := by
            intro f hf
            refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun u hu => ?_
            refine Submodule.span_induction (p := fun u _ => B u (f.1 (Fin.last k) - f₀.1 (Fin.last k)) = 0)
              ?_ (by simp) (fun x y _ _ hx hy => by rw [LinearMap.BilinForm.add_left, hx, hy, add_zero])
              (fun a x _ hx => by rw [LinearMap.BilinForm.smul_left, hx, mul_zero]) hu
            rintro _ ⟨i, rfl⟩
            have hi1 : f.1 i.castSucc = p.1 i := congrFun (congrArg Subtype.val hf) i
            have hi0 : f₀.1 i.castSucc = p.1 i := congrFun (congrArg Subtype.val hf₀_p) i
            rw [map_sub, ← hi1, f.2.2 i.castSucc (Fin.last k), hi1, ← hi0,
              f₀.2.2 i.castSucc (Fin.last k), sub_self]
          calc (Finset.univ.filter fun f : PartialOk (k + 1) hk => proj f = p).card
                ≤ Fintype.card (B.orthogonal U) := by
                  refine Finset.card_le_card_of_injOn
                    (fun f => if h : proj f = p then ⟨f.1 (Fin.last k) - f₀.1 (Fin.last k), hmem_orth f h⟩
                      else 0)
                    (fun _ _ => Finset.mem_univ _) ?_
                  intro f₁ hf₁ f₂ hf₂ heq
                  have h1 : proj f₁ = p := (Finset.mem_filter.1 hf₁).2
                  have h2 : proj f₂ = p := (Finset.mem_filter.1 hf₂).2
                  simp only [dif_pos h1, dif_pos h2, Subtype.mk.injEq, sub_left_inj] at heq
                  apply Subtype.ext; funext j
                  refine Fin.lastCases heq (fun i => ?_) j
                  exact (congrFun (congrArg Subtype.val h1) i).trans
                    (congrFun (congrArg Subtype.val h2) i).symm
            _ = q ^ (2 * m - k) := hcard_orth
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _
      calc Fintype.card (PartialOk (k + 1) hk)
            = ∑ p : PartialOk k (by omega),
                (Finset.univ.filter fun f : PartialOk (k + 1) hk => proj f = p).card := by
              rw [← Finset.card_univ, ← Finset.card_biUnion (fun a _ b _ hab =>
                Finset.disjoint_filter.2 fun _ _ ha hb => hab (ha.symm.trans hb))]
              congr 1; ext f; simp
        _ ≤ ∑ _p : PartialOk k (by omega), q ^ (2 * m - k) := Finset.sum_le_sum fun p _ => hfib p
        _ = Fintype.card (PartialOk k (by omega)) * q ^ (2 * m - k) := by simp
        _ ≤ (∏ j ∈ Finset.range k, q ^ (2 * m - j)) * q ^ (2 * m - k) :=
            Nat.mul_le_mul_right _ (ih (by omega))
  -- Embed `Sp K V B` injectively into `PartialOk (2 * m) le_rfl`.
  have hcard_emb : Nat.card (Sp K V B) ≤ Fintype.card (PartialOk (2 * m) le_rfl) := by
    let emb : Sp K V B → PartialOk (2 * m) le_rfl := fun g =>
      ⟨fun i => (g : Perm V) (ev i),
       by
         obtain ⟨L, _, hL_eq⟩ := g.2
         have hL : ∀ x, L x = (g : Perm V) x := fun x => Equiv.congr_fun hL_eq x
         rw [Fintype.linearIndependent_iff]; intro c hc
         have hsum : L (∑ i, c i • ev i) = 0 := by
           rw [map_sum]; simp only [map_smul]; simp only [hL]; exact hc
         have h0 : ∑ i, c i • ev i = 0 := L.injective (hsum.trans (map_zero L).symm)
         intro i
         have hi : (∑ x : Fin (2 * m), c x • ev x) i = 0 := congrFun h0 i
         change (∑ x : Fin (2 * m), c x • Pi.single x (1 : K)) i = 0 at hi
         rw [Finset.sum_apply] at hi
         simpa only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
           Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hi,
       fun i j => by
         obtain ⟨L, hL_iso, hL_eq⟩ := g.2
         have hL : ∀ x, L x = (g : Perm V) x := fun x => Equiv.congr_fun hL_eq x
         dsimp only
         rw [← hL, ← hL]
         exact hL_iso (ev i) (ev j)⟩
    have hemb_inj : Function.Injective emb := by
      intro g₁ g₂ h
      apply Subtype.ext; apply Equiv.ext; intro x
      obtain ⟨L₁, _, hL₁_eq⟩ := g₁.2
      obtain ⟨L₂, _, hL₂_eq⟩ := g₂.2
      have hL₁ : ∀ v, L₁ v = (g₁ : Perm V) v := fun v => Equiv.congr_fun hL₁_eq v
      have hL₂ : ∀ v, L₂ v = (g₂ : Perm V) v := fun v => Equiv.congr_fun hL₂_eq v
      have hx : x = ∑ i : Fin (2 * m), x i • ev i := by
        ext j
        change x j = (∑ i : Fin (2 * m), x i • Pi.single i (1 : K)) j
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← hL₁, ← hL₂, hx, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, hL₁, hL₂]
      exact congrArg (x i • ·) (congrFun (congrArg Subtype.val h) i)
    exact (Nat.card_le_card_of_injective emb hemb_inj).trans (le_of_eq (Nat.card_eq_fintype_card))
  have hprod_eq : ∏ j ∈ Finset.range (2 * m), q ^ (2 * m - j) = q ^ (m * (2 * m + 1)) := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum : ∀ r : ℕ, ∑ j ∈ Finset.range r, (r - j) = r * (r + 1) / 2 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih]
        obtain ⟨k1, hk1⟩ := (Nat.even_mul_succ_self r).two_dvd
        obtain ⟨k2, hk2⟩ := (Nat.even_mul_succ_self (r + 1)).two_dvd
        rw [hk1, hk2, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
        linarith
    rw [hsum (2 * m)]
    have : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  exact hcard_emb.trans ((hpartial (2 * m) le_rfl).trans (le_of_eq hprod_eq))

/-- Order bound `|gammaSpOmegaF K m ε| ≤ |K|^{m(2m+1) + 1}` in characteristic 2. -/
theorem card_gammaSpOmegaF_le {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (m : ℕ) (ε : ℤ) :
    Nat.card (gammaSpOmegaF K m ε) ≤ (Fintype.card K) ^ (m * (2 * m + 1) + 1) := by
  classical
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  -- Every element of `gammaSpOmegaF K m ε` can be normalized to `c = 1` via `d = c^{1/2}` and
  -- factored as `(L, σ) ∈ Sp K V B × (K ≃+* K)` with `g x = L (σ ∘ x)`.
  have hfactor : ∀ π : gammaSpOmegaF K m ε,
      ∃ p : (K ≃+* K) × Sp K V B,
        ∀ (Q : OmegaEpsF K m ε) (x : V),
          (π.1 Q).1.1 x = p.1 (Q.1.1 (fun j => p.1.symm (((p.2 : Perm V)⁻¹ x) j))) := by
    intro π
    obtain ⟨g, σ, c, hc, ha, hs, hb, hact⟩ := π.2
    let d : K := (frob2Equiv K).symm c
    have hd2 : d ^ 2 = c := by rw [← frob2Equiv_apply, RingEquiv.apply_symm_apply]
    have hd : d ≠ 0 := fun h0 => hc (by rw [← hd2, h0]; simp)
    let g' : Perm V :=
      { toFun := fun x => d⁻¹ • g x
        invFun := fun y => g⁻¹ (d • y)
        left_inv := fun x => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hd, one_smul, perm_inv_apply_self]
        right_inv := fun y => by dsimp only; rw [perm_apply_inv_self, smul_smul, inv_mul_cancel₀ hd, one_smul] }
    let σv : Perm V :=
      { toFun := fun x j => σ (x j)
        invFun := fun y j => σ.symm (y j)
        left_inv := fun x => funext fun j => σ.symm_apply_apply _
        right_inv := fun y => funext fun j => σ.apply_symm_apply _ }
    let L : V ≃ₗ[K] V :=
      { toFun := fun x => g' (σv⁻¹ x)
        invFun := fun y => σv (g'⁻¹ y)
        map_add' := fun x y => by
          have hσ_add : σv⁻¹ (x + y) = σv⁻¹ x + σv⁻¹ y := funext fun j => map_add σ.symm _ _
          simp only [g', Equiv.coe_fn_mk, hσ_add, ha, smul_add]
        map_smul' := fun a x => by
          have hσ_sm : σv⁻¹ (a • x) = σ.symm a • σv⁻¹ x := funext fun j => map_mul σ.symm _ _
          simp only [g', Equiv.coe_fn_mk, hσ_sm, hs, RingEquiv.apply_symm_apply, RingHom.id_apply,
            smul_comm d⁻¹ a]
        left_inv := fun x => by simp
        right_inv := fun y => by simp }
    have hL_sp : L.toEquiv ∈ Sp K V B := by
      refine ⟨L, fun x y => ?_, rfl⟩
      change B (d⁻¹ • g (σv⁻¹ x)) (d⁻¹ • g (σv⁻¹ y)) = B x y
      rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hb]
      have hBσ : σ (B (σv⁻¹ x) (σv⁻¹ y)) = B x y := by
        simp only [B, stdSympEven, LinearMap.mk₂_apply, map_sum, map_sub, map_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hσinv : ∀ (v : V) (k : Fin (2 * m)), σ (σv⁻¹ v k) = v k := fun v k => by
          change σ (σ.symm (v k)) = v k; exact σ.apply_symm_apply _
        rw [hσinv, hσinv, hσinv, hσinv]
      rw [hBσ, ← mul_assoc, ← mul_assoc, ← sq, inv_pow, hd2, inv_mul_cancel₀ hc, one_mul]
    refine ⟨(σ, ⟨L.toEquiv, hL_sp⟩), fun Q x => ?_⟩
    rw [hact Q x]
    have hginv : g⁻¹ x = σ.symm d⁻¹ • (fun j => σ.symm ((L.toEquiv⁻¹ x) j)) := by
      have h1 : L.toEquiv⁻¹ x = σv (g⁻¹ (d • x)) := rfl
      have h2 : (fun j => σ.symm ((L.toEquiv⁻¹ x) j)) = g⁻¹ (d • x) := by
        ext j; change σ.symm (σ ((g⁻¹ (d • x)) j)) = _; exact σ.symm_apply_apply _
      rw [h2]
      apply g.injective
      rw [hs, RingEquiv.apply_symm_apply, perm_apply_inv_self, perm_apply_inv_self,
        smul_smul, inv_mul_cancel₀ hd, one_smul]
    rw [hginv, QuadraticMap.map_smul, smul_eq_mul, map_mul, map_mul, RingEquiv.apply_symm_apply,
      ← mul_assoc, ← sq, inv_pow, hd2, mul_inv_cancel₀ hc, one_mul]
  let fMap : gammaSpOmegaF K m ε → (K ≃+* K) × Sp K V B := fun π => (hfactor π).choose
  have hfMap_inj : Function.Injective fMap := by
    intro π₁ π₂ heq
    apply Subtype.ext; apply Equiv.ext; intro Q
    apply Subtype.ext; apply Subtype.ext; ext x
    have h1 := (hfactor π₁).choose_spec Q x
    have h2 := (hfactor π₂).choose_spec Q x
    rw [h1, h2]
    change (fMap π₁).1 (Q.1.1 fun j => (fMap π₁).1.symm (((fMap π₁).2.1⁻¹ x) j)) =
      (fMap π₂).1 (Q.1.1 fun j => (fMap π₂).1.symm (((fMap π₂).2.1⁻¹ x) j))
    rw [heq]
  -- Bound `|K ≃+* K| ≤ |K|` via a cyclic generator of `Kˣ`.
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hinjAut : Function.Injective (fun σ : K ≃+* K => σ (u : K)) := by
    intro σ₁ σ₂ h
    dsimp only at h
    ext a
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hu (Units.mk0 a ha))
      have ha_eq : a = (u : K) ^ k := by
        have := congrArg (fun z : Kˣ => (z : K)) hk
        simpa using this.symm
      rw [ha_eq, map_zpow₀, map_zpow₀, h]
  haveI : Finite (K ≃+* K) := Finite.of_injective _ hinjAut
  haveI : Fintype (K ≃+* K) := Fintype.ofFinite (K ≃+* K)
  have hAut_le : Nat.card (K ≃+* K) ≤ Fintype.card K := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ hinjAut
  calc Nat.card (gammaSpOmegaF K m ε)
        ≤ Nat.card ((K ≃+* K) × Sp K V B) := Nat.card_le_card_of_injective fMap hfMap_inj
    _ = Nat.card (K ≃+* K) * Nat.card (Sp K V B) := Nat.card_prod _ _
    _ ≤ Fintype.card K * (Fintype.card K) ^ (m * (2 * m + 1)) :=
        Nat.mul_le_mul hAut_le (card_Sp_le m)
    _ = (Fintype.card K) ^ (m * (2 * m + 1) + 1) := by rw [pow_succ']

/-- In `G5`, if `n^8 < |G|` (where `n = |OmegaEpsF (GaloisField 2 f) m ε|`, `2 ≤ f`, `3 ≤ m`),
then `5 ≤ m`. -/
theorem five_le_of_n_pow_eight_lt {n f m : ℕ} {ε : ℤ}
    (hf : 2 ≤ f) (hm : 3 ≤ m) (hε : ε = 1 ∨ ε = -1)
    {G : Subgroup (Perm (Fin n))} (e : Fin n ≃ OmegaEpsF (GaloisField 2 f) m ε)
    (hG_le : G.map (Equiv.permCongrHom e).toMonoidHom ≤ gammaSpOmegaF (GaloisField 2 f) m ε)
    (hbig : n ^ 8 < Nat.card G) : 5 ≤ m := by
  let K := GaloisField 2 f
  have hcardK : Fintype.card K = 2 ^ f := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 f (by omega))
  let q := Fintype.card K
  have hq4 : 4 ≤ q := by
    dsimp [q]; rw [hcardK]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have hn_card : n = Fintype.card (OmegaEpsF K m ε) := by
    have := Fintype.card_congr e; simpa using this
  have h2n := card_OmegaEpsF_mul_two (by omega : 1 ≤ f) (by omega : 1 ≤ m) hcardK hε
  rw [← hn_card] at h2n
  have hn_ge : q ^ (2 * m - 1) ≤ n := by
    have hqm : q ≤ q ^ m := Nat.le_self_pow (by omega) q
    have hqm1 : 2 * q ^ m ≤ q * (q ^ m - 1) := by
      have : q ^ m ≤ (q - 2) * q ^ m := by
        calc q ^ m = 1 * q ^ m := (one_mul _).symm
          _ ≤ (q - 2) * q ^ m := Nat.mul_le_mul_right _ (by omega)
      zify [hq4, (by omega : 1 ≤ q ^ m)]
      nlinarith
    have h2n_ge : q ^ m * (q ^ m - 1) ≤ 2 * n := by
      rcases hε with rfl | rfl <;> zify [(by omega : 1 ≤ q ^ m)] at h2n ⊢ <;> nlinarith
    have hmul_le : 2 * (q * q ^ (2 * m - 1)) ≤ 2 * (q * n) := by
      calc 2 * (q * q ^ (2 * m - 1))
            = 2 * q ^ (2 * m) := by rw [← pow_succ']; congr 2; omega
        _ = q ^ m * (2 * q ^ m) := by rw [two_mul m, pow_add]; ring
        _ ≤ q ^ m * (q * (q ^ m - 1)) := Nat.mul_le_mul_left _ hqm1
        _ = q * (q ^ m * (q ^ m - 1)) := by ring
        _ ≤ q * (2 * n) := Nat.mul_le_mul_left _ h2n_ge
        _ = 2 * (q * n) := by ring
    have hqn : q * q ^ (2 * m - 1) ≤ q * n := Nat.le_of_mul_le_mul_left hmul_le (by norm_num)
    exact Nat.le_of_mul_le_mul_left hqn (by omega)
  have hG_le_gamma : Nat.card G ≤ q ^ (m * (2 * m + 1) + 1) := by
    have h1 : Nat.card G = Nat.card (G.map (Equiv.permCongrHom e).toMonoidHom) :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : G => (⟨Equiv.permCongrHom e x.1, ⟨x.1, x.2, rfl⟩⟩ :
          G.map (Equiv.permCongrHom e).toMonoidHom))
        ⟨fun a b h => Subtype.ext ((Equiv.permCongrHom e).injective (congrArg Subtype.val h)),
         fun ⟨_, g, hg, rfl⟩ => ⟨⟨g, hg⟩, rfl⟩⟩)
    rw [h1]
    exact (Subgroup.card_le_of_le hG_le).trans (card_gammaSpOmegaF_le m ε)
  have hlt : q ^ (8 * (2 * m - 1)) < q ^ (m * (2 * m + 1) + 1) := by
    calc q ^ (8 * (2 * m - 1))
          = (q ^ (2 * m - 1)) ^ 8 := by rw [mul_comm, pow_mul]
      _ ≤ n ^ 8 := Nat.pow_le_pow_left hn_ge 8
      _ < Nat.card G := hbig
      _ ≤ q ^ (m * (2 * m + 1) + 1) := hG_le_gamma
  have hexp := (Nat.pow_lt_pow_iff_right (by omega : 1 < q)).1 hlt
  by_contra hnot
  have hcases : m = 3 ∨ m = 4 := by omega
  rcases hcases with rfl | rfl <;> omega

/-! ## 5. Symplectic transvections on `OmegaEpsF`, hyperbolic planes, and `spOmegaF` transitivity -/

/-- The symplectic transvection `t_u(x) = x + B(u, x) • u` lies in `Sp K V B`, is an involution in
char 2, induces an element of `spOmegaF K m ε`, and maps any `P` with `P u = 0` to `quadShift P u`. -/
theorem sympTransv_on_OmegaEpsF {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} {ε : ℤ} (u : Fin (2 * m) → K) :
    ∃ π ∈ spOmegaF K m ε,
      ∀ (P : OmegaEpsF K m ε) (x : Fin (2 * m) → K),
        (π P).1.1 x = P.1.1 (x + stdSympEven K m u x • u) ∧
        (P.1.1 u = 0 → (π P).1 = quadShift P.1 u) := by
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  let tL : V ≃ₗ[K] V :=
    { toFun := fun x => x + B u x • u
      invFun := fun x => x + B u x • u
      map_add' := fun x y => by simp only [map_add, add_smul]; abel
      map_smul' := fun c x => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      left_inv := fun x => by
        change x + B u x • u + B u (x + B u x • u) • u = x
        rw [map_add, LinearMap.BilinForm.smul_right, hB_alt u, mul_zero, add_zero, add_assoc]
        ext i; change x i + ((B u x • u) i + (B u x • u) i) = x i
        rw [CharTwo.add_self_eq_zero, add_zero]
      right_inv := fun x => by
        change x + B u x • u + B u (x + B u x • u) • u = x
        rw [map_add, LinearMap.BilinForm.smul_right, hB_alt u, mul_zero, add_zero, add_assoc]
        ext i; change x i + ((B u x • u) i + (B u x • u) i) = x i
        rw [CharTwo.add_self_eq_zero, add_zero] }
  have ht_inv : tL.toEquiv⁻¹ = tL.toEquiv := by
    ext x; rfl
  have ht_iso : ∀ x y, B (tL x) (tL y) = B x y := fun x y => by
    change B (x + B u x • u) (y + B u y • u) = B x y
    rw [LinearMap.BilinForm.add_left, map_add, map_add,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hB_alt u, mul_zero, mul_zero,
      add_zero]
    have hswap : B x u = B u x := stdSympEven_symm_char2 m x u
    rw [hswap]
    have hmul : B u y * B u x + B u x * B u y = 0 := by
      rw [mul_comm (B u y)]; exact CharTwo.add_self_eq_zero _
    linear_combination hmul
  have ht_sp : tL.toEquiv ∈ Sp K V B := ⟨tL, ht_iso, rfl⟩
  let actQ : QFormsOverF B → QFormsOverF B :=
    gammaSpActOnQ m (g := tL.toEquiv) (σ := RingEquiv.refl K) (c := 1) one_ne_zero
      (fun x y => tL.map_add x y) (fun a x => tL.map_smul a x)
      (fun x y => by simp only [RingEquiv.refl_apply, one_mul]; exact ht_iso x y)
  have hactQ_apply : ∀ Q x, (actQ Q).1 x = Q.1 (x + B u x • u) := fun Q x => by
    change 1 * (Q.1 (tL.toEquiv⁻¹ x)) = _; rw [one_mul, ht_inv]; rfl
  have hactQ_zc : ∀ Q, zeroCountF (actQ Q).1 = zeroCountF Q.1 := fun Q => by
    have hfun : (actQ Q).1 = fun x => Q.1 (tL.toEquiv x) := funext fun x => hactQ_apply Q x
    change zeroCountF (fun x => (actQ Q).1 x) = _
    rw [hfun]; exact zeroCountF_comp Q.1 tL.toEquiv
  let π : Perm (OmegaEpsF K m ε) :=
    { toFun := fun P => ⟨actQ P.1, by rw [hactQ_zc]; exact P.2⟩
      invFun := fun P => ⟨actQ P.1, by rw [hactQ_zc]; exact P.2⟩
      left_inv := fun P => by
        apply Subtype.ext; apply Subtype.ext; ext x
        rw [hactQ_apply, hactQ_apply]
        exact congrArg P.1.1 (tL.left_inv x)
      right_inv := fun P => by
        apply Subtype.ext; apply Subtype.ext; ext x
        rw [hactQ_apply, hactQ_apply]
        exact congrArg P.1.1 (tL.right_inv x) }
  refine ⟨π, ⟨tL.toEquiv, ht_sp, fun P x => by rw [ht_inv]; exact hactQ_apply P.1 x⟩, fun P x => ⟨hactQ_apply P.1 x, fun hPu => ?_⟩⟩
  apply Subtype.ext; ext y
  change (actQ P.1).1 y = (quadShift P.1 u).1 y
  rw [hactQ_apply, quadShift_apply]
  have hpol := congrArg (fun b : LinearMap.BilinForm K V => b y (B u y • u)) P.1.2
  rw [QuadraticMap.polarBilin_apply_apply] at hpol
  have hadd : P.1.1 (y + B u y • u) = P.1.1 y + P.1.1 (B u y • u) + B y (B u y • u) := by
    rw [QuadraticMap.map_add P.1.1, hpol]
  rw [hadd, QuadraticMap.map_smul, smul_eq_mul, hPu, mul_zero, add_zero,
    LinearMap.BilinForm.smul_right, stdSympEven_symm_char2 m y u, sq]

/-- Every nondegenerate symplectic subspace `W` of dimension `≥ 4` over a char-2 finite field
contains a `Q`-hyperbolic pair `(e, f)` (`Q e = Q f = 0`, `B e f = 1`). -/
theorem exists_hyperbolic_in_nondeg {K : Type*} [Field K] [Finite K] [CharP K 2] {m : ℕ}
    (Q : QFormsOverF (stdSympEven K m)) {W : Submodule K (Fin (2 * m) → K)}
    (hW_nd : W ⊓ (stdSympEven K m).orthogonal W = ⊥) (hW_dim : 4 ≤ Module.finrank K W) :
    ∃ e ∈ W, ∃ f ∈ W, Q.1 e = 0 ∧ Q.1 f = 0 ∧ stdSympEven K m e f = 1 := by
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  have hW_ne : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hW_dim; omega
  obtain ⟨a₁, ha₁W, ha₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let L₁ : W →ₗ[K] K := (B a₁).comp W.subtype
  have hker_dim : 3 ≤ Module.finrank K (LinearMap.ker L₁) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L₁
    have hr_le : Module.finrank K (LinearMap.range L₁) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range L₁)
      simpa using this
    omega
  have hex_a₂ : ∃ a₂ ∈ W, B a₁ a₂ = 0 ∧ a₂ ∉ Submodule.span K {a₁} := by
    let U₁ : Submodule K V := (LinearMap.ker L₁).map W.subtype
    have hU₁_dim : 3 ≤ Module.finrank K U₁ := by
      have heq : Module.finrank K (LinearMap.ker L₁) = Module.finrank K U₁ :=
        LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype W.injective_subtype (LinearMap.ker L₁))
      omega
    have hspan_dim : Module.finrank K (Submodule.span K ({a₁} : Set V)) ≤ 1 :=
      (finrank_span_singleton (K := K) ha₁0).le
    have hnot_le : ¬ U₁ ≤ Submodule.span K ({a₁} : Set V) := fun hle => by
      have := Submodule.finrank_mono hle; omega
    obtain ⟨a₂, ha₂U, ha₂not⟩ := IsConcreteLE.not_le_iff_exists.1 hnot_le
    obtain ⟨⟨x, hxW⟩, hxker, rfl⟩ := Submodule.mem_map.1 ha₂U
    exact ⟨x, hxW, hxker, ha₂not⟩
  obtain ⟨a₂, ha₂W, hBa12, ha₂_notin⟩ := hex_a₂
  -- Find nonzero singular `e ∈ span {a₁, a₂} ⊆ W`.
  have hex_e : ∃ e ∈ W, e ≠ 0 ∧ Q.1 e = 0 := by
    by_cases hQ1 : Q.1 a₁ = 0
    · exact ⟨a₁, ha₁W, ha₁0, hQ1⟩
    · let c : K := (frob2Equiv K).symm (Q.1 a₂ / Q.1 a₁)
      have hc2 : c ^ 2 = Q.1 a₂ / Q.1 a₁ := by rw [← frob2Equiv_apply, RingEquiv.apply_symm_apply]
      refine ⟨c • a₁ + a₂, W.add_mem (W.smul_mem c ha₁W) ha₂W, fun h0 => ha₂_notin ?_, ?_⟩
      · have : a₂ = c • a₁ := by
          have := congrArg (c • a₁ + ·) h0
          rw [add_zero, ← add_assoc] at this
          have hz : c • a₁ + c • a₁ = 0 := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            exact CharTwo.add_self_eq_zero _
          rw [hz, zero_add] at this
          exact this
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · have hpol := congrArg (fun b : LinearMap.BilinForm K V => b (c • a₁) a₂) Q.2
        rw [QuadraticMap.polarBilin_apply_apply] at hpol
        have hadd : Q.1 (c • a₁ + a₂) = Q.1 (c • a₁) + Q.1 a₂ + B (c • a₁) a₂ := by
          rw [QuadraticMap.map_add Q.1, hpol]
        rw [hadd, QuadraticMap.map_smul, smul_eq_mul, LinearMap.BilinForm.smul_left, hBa12,
          mul_zero, add_zero, ← sq, hc2, div_mul_cancel₀ _ hQ1]
        exact CharTwo.add_self_eq_zero _
  obtain ⟨e, heW, he0, hQe⟩ := hex_e
  have hex_f0 : ∃ f₀ ∈ W, B e f₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have he_orth : e ∈ B.orthogonal W :=
      LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy => by
        rw [stdSympEven_symm_char2 m y e, hall y hy]
    have hmem : e ∈ W ⊓ B.orthogonal W := ⟨heW, he_orth⟩
    rw [hW_nd] at hmem
    exact he0 hmem
  obtain ⟨f₀, hf₀W, hBef₀⟩ := hex_f0
  let f₁ : V := (B e f₀)⁻¹ • f₀
  have hf₁W : f₁ ∈ W := W.smul_mem _ hf₀W
  have hBef₁ : B e f₁ = 1 := by
    rw [LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hBef₀]
  let f : V := f₁ + Q.1 f₁ • e
  refine ⟨e, heW, f, W.add_mem hf₁W (W.smul_mem _ heW), hQe, ?_, ?_⟩
  · have hpol := congrArg (fun b : LinearMap.BilinForm K V => b f₁ (Q.1 f₁ • e)) Q.2
    rw [QuadraticMap.polarBilin_apply_apply] at hpol
    have hadd : Q.1 (f₁ + Q.1 f₁ • e) = Q.1 f₁ + Q.1 (Q.1 f₁ • e) + B f₁ (Q.1 f₁ • e) := by
      rw [QuadraticMap.map_add Q.1, hpol]
    have hQe_sm : Q.1 (Q.1 f₁ • e) = 0 := by
      rw [QuadraticMap.map_smul, smul_eq_mul, hQe, mul_zero]
    have hB_fe : B f₁ (Q.1 f₁ • e) = Q.1 f₁ := by
      rw [LinearMap.BilinForm.smul_right, stdSympEven_symm_char2 m f₁ e, hBef₁, mul_one]
    change Q.1 (f₁ + Q.1 f₁ • e) = 0
    rw [hadd, hQe_sm, add_zero, hB_fe]
    exact CharTwo.add_self_eq_zero _
  · have hBee : B e (Q.1 f₁ • e) = 0 := by
      rw [LinearMap.BilinForm.smul_right, hB_alt e, mul_zero]
    change B e (f₁ + Q.1 f₁ • e) = 1
    rw [map_add, hBee, add_zero, hBef₁]

/-- Transitivity of `spOmegaF K m ε` on `OmegaEpsF K m ε` (`1 ≤ f`, `3 ≤ m`, `ε ∈ {1, -1}`),
proved directly via 2 symplectic transvections `t_{y+w₁} * t_{w₁}` and Artin–Schreier. -/
theorem spOmegaF_transitive {f m : ℕ} (hf : 1 ≤ f) (hm : 3 ≤ m)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    MulAction.IsPretransitive (spOmegaF K m ε) (OmegaEpsF K m ε) := by
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  refine ⟨fun P₁ P₂ => ?_⟩
  obtain ⟨y, hy, -⟩ := exists_unique_quadShift P₁.1 P₂.1
  by_cases hy0 : y = 0
  · subst hy0
    have heq : P₁ = P₂ := Subtype.ext (by rw [hy, quadShift_zero])
    exact ⟨1, by simp [heq]⟩
  · have htr : trAS f (P₁.1.1 y) = 0 :=
      (quadShift_mem_OmegaEpsF_iff hf (by omega) hcard hε P₁ y).1 (by rw [← hy]; exact P₂.2)
    obtain ⟨t, ht⟩ := (trAS_eq_zero_iff f hf hcard (P₁.1.1 y)).1 htr
    -- Pick `z` with `B y z = 1`, let `W = {y, z}^⊥` (`finrank W = 2m - 2 ≥ 4`).
    have hex_z : ∃ z : V, B y z = 1 := by
      by_contra hall; push Not at hall
      have hy_zero : y = 0 := hB_nd.1 y fun w => by
        by_contra hne
        exact hall ((B y w)⁻¹ • w) (by rw [LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hne])
      exact hy0 hy_zero
    obtain ⟨z, hByz⟩ := hex_z
    let H : Submodule K V := Submodule.span K {y, z}
    have hH_nd : H ⊓ B.orthogonal H = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨hvH, hvO⟩
      change v ∈ Submodule.span K {y, z} at hvH
      rw [Submodule.mem_span_pair] at hvH
      obtain ⟨a, b, rfl⟩ := hvH
      have h1 : B y (a • y + b • z) = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.1 hvO) y (Submodule.subset_span (by simp))
      have h2 : B z (a • y + b • z) = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.1 hvO) z (Submodule.subset_span (by simp))
      rw [map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right, hB_alt y,
        mul_zero, zero_add, hByz, mul_one] at h1
      rw [map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right, hB_alt z,
        mul_zero, add_zero, stdSympEven_symm_char2 m z y, hByz, mul_one] at h2
      rw [h1, h2, zero_smul, zero_smul, add_zero]; rfl
    let W : Submodule K V := B.orthogonal H
    have hW_nd : W ⊓ B.orthogonal W = ⊥ := by
      rw [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_alt.isRefl, inf_comm]; exact hH_nd
    have hW_dim : 4 ≤ Module.finrank K W := by
      have hH_le : Module.finrank K H ≤ 2 := by
        have h := finrank_span_le_card (R := K) ({y, z} : Set V)
        exact h.trans (by simp [Set.toFinset_insert]; exact Finset.card_insert_le _ _)
      have hW_eq : Module.finrank K W = 2 * m - Module.finrank K H := by
        dsimp only [W]
        rw [LinearMap.BilinForm.finrank_orthogonal hB_nd, Module.finrank_fin_fun K]
      omega
    obtain ⟨e, heW, f0, hf0W, hQe, hQf0, hBef0⟩ := exists_hyperbolic_in_nondeg P₁.1 hW_nd hW_dim
    have hBy_e : B y e = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 heW) y (Submodule.subset_span (by simp))
    have hBz_e : B z e = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 heW) z (Submodule.subset_span (by simp))
    have hBy_f0 : B y f0 = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hf0W) y (Submodule.subset_span (by simp))
    have hBz_f0 : B z f0 = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hf0W) z (Submodule.subset_span (by simp))
    let a : K := P₁.1.1 (t • z)
    let w₁ : V := t • z + (e + a • f0)
    have hQw₁ : P₁.1.1 w₁ = 0 := by
      have hpol1 := congrArg (fun b : LinearMap.BilinForm K V => b (t • z) (e + a • f0)) P₁.1.2
      have hpol2 := congrArg (fun b : LinearMap.BilinForm K V => b e (a • f0)) P₁.1.2
      rw [QuadraticMap.polarBilin_apply_apply] at hpol1 hpol2
      have hadd1 : P₁.1.1 w₁ = P₁.1.1 (t • z) + P₁.1.1 (e + a • f0) + B (t • z) (e + a • f0) := by
        rw [QuadraticMap.map_add P₁.1.1, hpol1]
      have hadd2 : P₁.1.1 (e + a • f0) = P₁.1.1 e + P₁.1.1 (a • f0) + B e (a • f0) := by
        rw [QuadraticMap.map_add P₁.1.1, hpol2]
      have hB1 : B (t • z) (e + a • f0) = 0 := by
        rw [map_add, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left,
          LinearMap.BilinForm.smul_right, hBz_e, hBz_f0]; ring
      have hQaf0 : P₁.1.1 (a • f0) = 0 := by
        rw [QuadraticMap.map_smul, smul_eq_mul, hQf0, mul_zero]
      have hBeaf0 : B e (a • f0) = a := by
        rw [LinearMap.BilinForm.smul_right, hBef0, mul_one]
      rw [hadd1, hadd2, hB1, hQe, hQaf0, hBeaf0, zero_add, zero_add, add_zero]
      exact CharTwo.add_self_eq_zero a
    have hBy_w₁ : B y w₁ = t := by
      dsimp only [w₁]
      rw [map_add, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
        hByz, hBy_e, hBy_f0]; ring
    obtain ⟨π₁, hπ₁_mem, hπ₁_spec⟩ := sympTransv_on_OmegaEpsF (ε := ε) w₁
    obtain ⟨π₂, hπ₂_mem, hπ₂_spec⟩ := sympTransv_on_OmegaEpsF (ε := ε) (y + w₁)
    let P' : OmegaEpsF K m ε := π₁ P₁
    have hP'_eq : P'.1 = quadShift P₁.1 w₁ := (hπ₁_spec P₁ 0).2 hQw₁
    have hP'_yw₁ : P'.1.1 (y + w₁) = 0 := by
      rw [hP'_eq, quadShift_apply]
      have hpol := congrArg (fun b : LinearMap.BilinForm K V => b y w₁) P₁.1.2
      rw [QuadraticMap.polarBilin_apply_apply] at hpol
      have hadd : P₁.1.1 (y + w₁) = P₁.1.1 y + P₁.1.1 w₁ + B y w₁ := by
        rw [QuadraticMap.map_add P₁.1.1, hpol]
      have hBw : B w₁ (y + w₁) = B y w₁ := by
        rw [map_add, hB_alt w₁, add_zero, stdSympEven_symm_char2 m w₁ y]
      rw [hadd, hBw]
      exact g5_two_step_connectivity (P₁.1.1 y) (P₁.1.1 w₁) (B y w₁) t hQw₁ hBy_w₁ ht
    refine ⟨⟨π₂ * π₁, (spOmegaF K m ε).mul_mem hπ₂_mem hπ₁_mem⟩, ?_⟩
    apply Subtype.ext
    change (π₂ P').1 = P₂.1
    rw [(hπ₂_spec P' 0).2 hP'_yw₁, hP'_eq, quadShift_add, hy]
    congr 1
    ext i; change w₁ i + (y i + w₁ i) = y i
    rw [add_comm (y i) (w₁ i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-! ## 1. `gammaSpOmegaF` action on shifts and Witt transitivity on edges and parallelograms -/

/-- Under `π ∈ gammaSpOmegaF` witnessed by `(g, σ, c)`, differences `quadShift P u` transform
by `d • g u` where `d^2 = c⁻¹`, preserving `P u = 0`, `B u v = 0`, and linear independence. -/
theorem gammaSp_shift_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} {ε : ℤ} {π : Perm (OmegaEpsF K m ε)}
    {g : Perm (Fin (2 * m) → K)} {σ : K ≃+* K} {c : K} (hc : c ≠ 0)
    (ha : ∀ x y, g (x + y) = g x + g y) (hs : ∀ (a : K) x, g (a • x) = σ a • g x)
    (hb : ∀ x y, stdSympEven K m (g x) (g y) = c * σ (stdSympEven K m x y))
    (hact : ∀ (Q : OmegaEpsF K m ε) x, (π Q).1.1 x = c * σ (Q.1.1 (g⁻¹ x))) :
    let d : K := (frob2Equiv K).symm c⁻¹
    d ≠ 0 ∧ d ^ 2 = c⁻¹ ∧
    (∀ (P P' : OmegaEpsF K m ε) (u : Fin (2 * m) → K),
      P'.1 = quadShift P.1 u → (π P').1 = quadShift (π P).1 (d • g u)) ∧
    (∀ (P : OmegaEpsF K m ε) (u : Fin (2 * m) → K),
      (π P).1.1 (d • g u) = σ (P.1.1 u)) ∧
    (∀ u v : Fin (2 * m) → K,
      stdSympEven K m (d • g u) (d • g v) = σ (stdSympEven K m u v)) ∧
    (∀ u v : Fin (2 * m) → K,
      (∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0) →
      ∀ a b : K, a • (d • g u) + b • (d • g v) = 0 → a = 0 ∧ b = 0) := by
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  let d : K := (frob2Equiv K).symm c⁻¹
  have hd2 : d ^ 2 = c⁻¹ := by rw [← frob2Equiv_apply, RingEquiv.apply_symm_apply]
  have hd : d ≠ 0 := fun h0 => inv_ne_zero hc (by rw [← hd2, h0]; simp)
  have hginv_smul : ∀ (a : K) (x : V), g⁻¹ (a • x) = σ.symm a • g⁻¹ x := fun a x =>
    g.injective (by simp [hs, RingEquiv.apply_symm_apply])
  have hbinv : ∀ u x : V, B (g u) x = c * σ (B u (g⁻¹ x)) := fun u x => by
    have := hb u (g⁻¹ x); rwa [perm_apply_inv_self] at this
  refine ⟨hd, hd2, ?_, ?_, ?_, ?_⟩
  · intro P P' u hu
    apply Subtype.ext; ext x
    rw [hact P' x, hu, quadShift_apply, quadShift_apply, hact P x, map_add, mul_add]
    congr 1
    rw [LinearMap.BilinForm.smul_left, hbinv u x, mul_pow, mul_pow, hd2, map_pow]
    field_simp [hc]; rfl
  · intro P u
    rw [hact P (d • g u), hginv_smul, perm_inv_apply_self, QuadraticMap.map_smul, smul_eq_mul,
      map_mul, map_mul, RingEquiv.apply_symm_apply, ← mul_assoc, ← sq, hd2, mul_inv_cancel₀ hc, one_mul]
  · intro u v
    rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hb,
      ← mul_assoc, ← mul_assoc, ← sq, hd2, inv_mul_cancel₀ hc, one_mul]
  · intro u v hind a b hab
    have h0 : g (σ.symm (a * d) • u + σ.symm (b * d) • v) = 0 := by
      rw [ha, hs, hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
        mul_smul, mul_smul, hab]
    have hg0 : g 0 = 0 := by
      have := hs 0 0; simpa using this
    have hlin := g.injective (h0.trans hg0.symm)
    obtain ⟨h1, h2⟩ := hind _ _ hlin
    have ha' : a * d = 0 := by
      have := congrArg σ h1; rwa [RingEquiv.apply_symm_apply, map_zero] at this
    have hb' : b * d = 0 := by
      have := congrArg σ h2; rwa [RingEquiv.apply_symm_apply, map_zero] at this
    exact ⟨(mul_eq_zero.1 ha').resolve_right hd, (mul_eq_zero.1 hb').resolve_right hd⟩

/-- Extend a subspace `P`-isometry to an element of `spOmegaF K m ε` stabilizing `P`, using
`WittGeneral`. -/
theorem witt_on_OmegaEpsF {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} {ε : ℤ} (hWitt : WittGeneral) (P : OmegaEpsF K m ε)
    (U W : Submodule K (Fin (2 * m) → K)) (ψ : U ≃ₗ[K] W)
    (hψ : ∀ u : U, P.1.1 (ψ u) = P.1.1 u) :
    ∃ (π : Perm (OmegaEpsF K m ε)) (g : (Fin (2 * m) → K) ≃ₗ[K] (Fin (2 * m) → K)),
      π ∈ spOmegaF K m ε ∧ π P = P ∧
      (∀ u : U, g u = ψ u) ∧
      (∀ (Q : OmegaEpsF K m ε) x, (π Q).1.1 x = Q.1.1 (g.symm x)) := by
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hpol_nd : (QuadraticMap.polarBilin P.1.1).Nondegenerate := by
    rw [P.1.2]; exact stdSympEven_nondeg K m
  obtain ⟨g, hgQ, hgU⟩ := hWitt.2 K (2 * m) P.1.1 hpol_nd U W ψ hψ
  have hgB : ∀ x y : V, B (g x) (g y) = B x y := fun x y => by
    have h1 := congrArg (fun b : LinearMap.BilinForm K V => b (g x) (g y)) P.1.2
    have h2 := congrArg (fun b : LinearMap.BilinForm K V => b x y) P.1.2
    rw [QuadraticMap.polarBilin_apply_apply] at h1 h2
    rw [← h1, ← h2]
    change P.1.1 (g x + g y) - P.1.1 (g x) - P.1.1 (g y) = P.1.1 (x + y) - P.1.1 x - P.1.1 y
    rw [← map_add, hgQ, hgQ, hgQ]
  have hg_sp : g.toEquiv ∈ Sp K V B := ⟨g, hgB, rfl⟩
  let actQ : QFormsOverF B → QFormsOverF B :=
    gammaSpActOnQ m (g := g.toEquiv) (σ := RingEquiv.refl K) (c := 1) one_ne_zero
      (fun x y => g.map_add x y) (fun a x => g.map_smul a x)
      (fun x y => by simp only [RingEquiv.refl_apply, one_mul]; exact hgB x y)
  let actQinv : QFormsOverF B → QFormsOverF B :=
    gammaSpActOnQ m (g := g.symm.toEquiv) (σ := RingEquiv.refl K) (c := 1) one_ne_zero
      (fun x y => g.symm.map_add x y) (fun a x => g.symm.map_smul a x)
      (fun x y => by
        simp only [RingEquiv.refl_apply, one_mul]
        have := hgB (g.symm x) (g.symm y); simp only [LinearEquiv.apply_symm_apply] at this; exact this.symm)
  have hact_app : ∀ Q x, (actQ Q).1 x = Q.1 (g.symm x) := fun Q x => by
    change 1 * Q.1 (g.symm x) = _; rw [one_mul]
  have hact_inv : ∀ Q x, (actQinv Q).1 x = Q.1 (g x) := fun Q x => by
    change 1 * Q.1 (g x) = _; rw [one_mul]
  have hzc : ∀ Q, zeroCountF (actQ Q).1 = zeroCountF Q.1 := fun Q => by
    have hfun : (actQ Q).1 = fun x => Q.1 (g.symm.toEquiv x) := funext fun x => hact_app Q x
    change zeroCountF (fun x => (actQ Q).1 x) = _
    rw [hfun]; exact zeroCountF_comp Q.1 g.symm.toEquiv
  have hzcinv : ∀ Q, zeroCountF (actQinv Q).1 = zeroCountF Q.1 := fun Q => by
    have hfun : (actQinv Q).1 = fun x => Q.1 (g.toEquiv x) := funext fun x => hact_inv Q x
    change zeroCountF (fun x => (actQinv Q).1 x) = _
    rw [hfun]; exact zeroCountF_comp Q.1 g.toEquiv
  let π : Perm (OmegaEpsF K m ε) :=
    { toFun := fun Q => ⟨actQ Q.1, by rw [hzc]; exact Q.2⟩
      invFun := fun Q => ⟨actQinv Q.1, by rw [hzcinv]; exact Q.2⟩
      left_inv := fun Q => by
        apply Subtype.ext; apply Subtype.ext; ext x
        rw [hact_inv, hact_app, LinearEquiv.symm_apply_apply]
      right_inv := fun Q => by
        apply Subtype.ext; apply Subtype.ext; ext x
        rw [hact_app, hact_inv, LinearEquiv.apply_symm_apply] }
  refine ⟨π, g, ⟨g.toEquiv, hg_sp, fun Q x => hact_app Q.1 x⟩, ?_, hgU, fun Q x => hact_app Q.1 x⟩
  apply Subtype.ext; apply Subtype.ext; ext x
  change (actQ P.1).1 x = P.1.1 x
  rw [hact_app]
  have hgx := hgQ (g.symm x); rw [LinearEquiv.apply_symm_apply] at hgx; exact hgx.symm

/-- Transitivity of `spOmegaF` on singular edges `(P₁, quadShift P₁ u)` (`u ≠ 0`, `P₁ u = 0`). -/
theorem spOmegaF_trans_isoEdge {f m : ℕ} (hf : 1 ≤ f) (hm : 3 ≤ m)
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hWitt : WittGeneral)
    {P₁ P₂ Q₁ Q₂ : OmegaEpsF K m ε} {u v : Fin (2 * m) → K}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hPu : P₁.1.1 u = 0) (hQv : Q₁.1.1 v = 0)
    (hP₂ : P₂.1 = quadShift P₁.1 u) (hQ₂ : Q₂.1 = quadShift Q₁.1 v) :
    ∃ π ∈ spOmegaF K m ε, π P₁ = Q₁ ∧ π P₂ = Q₂ := by
  let V := Fin (2 * m) → K
  haveI := spOmegaF_transitive hf hm hcard hε (K := K)
  obtain ⟨⟨π₁, hπ₁_mem⟩, hπ₁_eq⟩ := MulAction.exists_smul_eq (spOmegaF K m ε) P₁ Q₁
  change π₁ P₁ = Q₁ at hπ₁_eq
  have hπ₁_in : π₁ ∈ spOmegaF K m ε := hπ₁_mem
  obtain ⟨g₁, hg₁_sp, hg₁_act⟩ := hπ₁_in
  obtain ⟨L₁, hL₁_iso, hL₁_eq⟩ := hg₁_sp
  have hL₁ : ∀ x, L₁ x = g₁ x := fun x => Equiv.congr_fun hL₁_eq x
  have hsh1 := gammaSp_shift_eq (π := π₁) (g := g₁) (σ := RingEquiv.refl K) (c := 1) one_ne_zero
    (fun x y => by rw [← hL₁, ← hL₁, ← hL₁, map_add])
    (fun a x => by rw [← hL₁, ← hL₁, map_smul]; rfl)
    (fun x y => by simp only [RingEquiv.refl_apply, one_mul]; rw [← hL₁, ← hL₁]; exact hL₁_iso x y)
    (fun Q x => by simp only [RingEquiv.refl_apply, one_mul]; exact hg₁_act Q x)
  have hd1 : (frob2Equiv K).symm (1 : K)⁻¹ = 1 := by
    apply (frob2Equiv K).injective; simp
  let u' : V := g₁ u
  have hu'0 : u' ≠ 0 := fun h0 => hu0 (g₁.injective (by
    change g₁ u = g₁ 0; rw [show g₁ u = 0 from h0, ← hL₁, map_zero]))
  have hπ₁P₂ : (π₁ P₂).1 = quadShift Q₁.1 u' := by
    have h := hsh1.2.2.1 P₁ P₂ u hP₂
    rwa [hπ₁_eq, hd1, one_smul] at h
  have hQu' : Q₁.1.1 u' = 0 := by
    have h := hsh1.2.2.2.1 P₁ u
    rw [hπ₁_eq, hd1, one_smul, RingEquiv.refl_apply, hPu] at h
    exact h
  -- Build 1D linear equiv `K ∙ u' ≃ₗ[K] K ∙ v`.
  let U : Submodule K V := Submodule.span K {u'}
  let W : Submodule K V := Submodule.span K {v}
  let ψ : U ≃ₗ[K] W :=
    ((LinearEquiv.toSpanNonzeroSingleton K V u' hu'0).symm).trans
      (LinearEquiv.toSpanNonzeroSingleton K V v hv0)
  have hψ_u' : (ψ ⟨u', Submodule.mem_span_singleton_self u'⟩ : V) = v := by
    have h1 : (LinearEquiv.toSpanNonzeroSingleton K V u' hu'0) (1 : K) =
        ⟨u', Submodule.mem_span_singleton_self u'⟩ := by
      apply Subtype.ext; simp
    change (LinearEquiv.toSpanNonzeroSingleton K V v hv0
      ((LinearEquiv.toSpanNonzeroSingleton K V u' hu'0).symm ⟨u', _⟩) : V) = v
    rw [← h1, LinearEquiv.symm_apply_apply]; simp
  have hψ_Q : ∀ x : U, Q₁.1.1 (ψ x) = Q₁.1.1 x := by
    intro x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 x.2
    have hx : x = c • ⟨u', Submodule.mem_span_singleton_self u'⟩ := Subtype.ext hc.symm
    rw [hx, map_smul]
    change Q₁.1.1 (c • (ψ ⟨u', _⟩ : V)) = Q₁.1.1 (c • u')
    rw [hψ_u', QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, hQv, hQu',
      mul_zero]
  obtain ⟨π₂, g₂, hπ₂_mem, hπ₂_fix, hg₂_U, hg₂_act⟩ := witt_on_OmegaEpsF hWitt Q₁ U W ψ hψ_Q
  have hg₂_u' : g₂ u' = v := by
    have := hg₂_U ⟨u', Submodule.mem_span_singleton_self u'⟩
    rw [hψ_u'] at this; exact this
  have hsh2 := gammaSp_shift_eq (π := π₂) (g := g₂.toEquiv) (σ := RingEquiv.refl K) (c := 1) one_ne_zero
    (fun x y => g₂.map_add x y) (fun a x => g₂.map_smul a x)
    (fun x y => by
      simp only [RingEquiv.refl_apply, one_mul]
      have h1 := congrArg (fun b : LinearMap.BilinForm K V => b (g₂ x) (g₂ y)) Q₁.1.2
      have h2 := congrArg (fun b : LinearMap.BilinForm K V => b x y) Q₁.1.2
      rw [QuadraticMap.polarBilin_apply_apply] at h1 h2
      have hg₂_Q : ∀ z, Q₁.1.1 (g₂ z) = Q₁.1.1 z := fun z => by
        have := congrArg (fun P => P.1.1 (g₂ z)) hπ₂_fix
        rw [hg₂_act Q₁ (g₂ z), LinearEquiv.symm_apply_apply] at this; exact this.symm
      change stdSympEven K m (g₂ x) (g₂ y) = stdSympEven K m x y
      rw [← h1, ← h2]
      change Q₁.1.1 (g₂ x + g₂ y) - Q₁.1.1 (g₂ x) - Q₁.1.1 (g₂ y) = Q₁.1.1 (x + y) - Q₁.1.1 x - Q₁.1.1 y
      rw [← map_add, hg₂_Q, hg₂_Q, hg₂_Q])
    (fun Q x => by simp only [RingEquiv.refl_apply, one_mul]; exact hg₂_act Q x)
  refine ⟨π₂ * π₁, (spOmegaF K m ε).mul_mem hπ₂_mem hπ₁_mem, ?_, ?_⟩
  · rw [Perm.mul_apply, hπ₁_eq, hπ₂_fix]
  · apply Subtype.ext
    rw [Perm.mul_apply]
    have h := hsh2.2.2.1 Q₁ (π₁ P₂) u' hπ₁P₂
    rw [hπ₂_fix, hd1, one_smul] at h
    change (π₂ (π₁ P₂)).1 = Q₂.1
    rw [h, hQ₂]
    congr 1

/-- Transitivity of `spOmegaF` on `b = 0` totally singular 4-tuples `(P, P+u, P+v, P+u+v)`. -/
theorem spOmegaF_trans_para4 {f m : ℕ} (hf : 1 ≤ f) (hm : 3 ≤ m)
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hWitt : WittGeneral)
    {P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ : OmegaEpsF K m ε}
    {u₁ v₁ u₂ v₂ : Fin (2 * m) → K}
    (hind₁ : ∀ a b : K, a • u₁ + b • v₁ = 0 → a = 0 ∧ b = 0)
    (hind₂ : ∀ a b : K, a • u₂ + b • v₂ = 0 → a = 0 ∧ b = 0)
    (hPu₁ : P₁.1.1 u₁ = 0) (hPv₁ : P₁.1.1 v₁ = 0) (hB₁ : stdSympEven K m u₁ v₁ = 0)
    (hQu₂ : Q₁.1.1 u₂ = 0) (hQv₂ : Q₁.1.1 v₂ = 0) (hB₂ : stdSympEven K m u₂ v₂ = 0)
    (hP₂ : P₂.1 = quadShift P₁.1 u₁) (hP₃ : P₃.1 = quadShift P₁.1 v₁)
    (hP₄ : P₄.1 = quadShift P₁.1 (u₁ + v₁))
    (hQ₂ : Q₂.1 = quadShift Q₁.1 u₂) (hQ₃ : Q₃.1 = quadShift Q₁.1 v₂)
    (hQ₄ : Q₄.1 = quadShift Q₁.1 (u₂ + v₂)) :
    ∃ π ∈ spOmegaF K m ε, π P₁ = Q₁ ∧ π P₂ = Q₂ ∧ π P₃ = Q₃ ∧ π P₄ = Q₄ := by
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  haveI := spOmegaF_transitive hf hm hcard hε (K := K)
  obtain ⟨⟨π₁, hπ₁_mem⟩, hπ₁_eq⟩ := MulAction.exists_smul_eq (spOmegaF K m ε) P₁ Q₁
  change π₁ P₁ = Q₁ at hπ₁_eq
  have hπ₁_in : π₁ ∈ spOmegaF K m ε := hπ₁_mem
  obtain ⟨g₁, hg₁_sp, hg₁_act⟩ := hπ₁_in
  obtain ⟨L₁, hL₁_iso, hL₁_eq⟩ := hg₁_sp
  have hL₁ : ∀ x, L₁ x = g₁ x := fun x => Equiv.congr_fun hL₁_eq x
  have hsh1 := gammaSp_shift_eq (π := π₁) (g := g₁) (σ := RingEquiv.refl K) (c := 1) one_ne_zero
    (fun x y => by rw [← hL₁, ← hL₁, ← hL₁, map_add])
    (fun a x => by rw [← hL₁, ← hL₁, map_smul]; rfl)
    (fun x y => by simp only [RingEquiv.refl_apply, one_mul]; rw [← hL₁, ← hL₁]; exact hL₁_iso x y)
    (fun Q x => by simp only [RingEquiv.refl_apply, one_mul]; exact hg₁_act Q x)
  have hd1 : (frob2Equiv K).symm (1 : K)⁻¹ = 1 := by apply (frob2Equiv K).injective; simp
  let u' : V := g₁ u₁
  let v' : V := g₁ v₁
  have hind' : ∀ a b : K, a • u' + b • v' = 0 → a = 0 ∧ b = 0 := by
    have := hsh1.2.2.2.2.2 u₁ v₁ hind₁
    simpa only [hd1, one_smul] using this
  have hQu' : Q₁.1.1 u' = 0 := by
    have h := hsh1.2.2.2.1 P₁ u₁; rwa [hπ₁_eq, hd1, one_smul, RingEquiv.refl_apply, hPu₁] at h
  have hQv' : Q₁.1.1 v' = 0 := by
    have h := hsh1.2.2.2.1 P₁ v₁; rwa [hπ₁_eq, hd1, one_smul, RingEquiv.refl_apply, hPv₁] at h
  have hB' : B u' v' = 0 := by
    have h := hsh1.2.2.2.2.1 u₁ v₁
    simpa only [hd1, one_smul, RingEquiv.refl_apply, hB₁] using h
  have hπ₁P₂ : (π₁ P₂).1 = quadShift Q₁.1 u' := by
    have h := hsh1.2.2.1 P₁ P₂ u₁ hP₂; rwa [hπ₁_eq, hd1, one_smul] at h
  have hπ₁P₃ : (π₁ P₃).1 = quadShift Q₁.1 v' := by
    have h := hsh1.2.2.1 P₁ P₃ v₁ hP₃; rwa [hπ₁_eq, hd1, one_smul] at h
  have hπ₁P₄ : (π₁ P₄).1 = quadShift Q₁.1 (u' + v') := by
    have h := hsh1.2.2.1 P₁ P₄ (u₁ + v₁) hP₄
    rw [hπ₁_eq, hd1, one_smul, ← hL₁, map_add, hL₁, hL₁] at h; exact h
  -- Build 2D linear equiv `span {u', v'} ≃ₗ[K] span {u₂, v₂}` via `Fin 2 → K`.
  let U : Submodule K V := Submodule.span K {u', v'}
  let W : Submodule K V := Submodule.span K {u₂, v₂}
  have hli1 : LinearIndependent K ![u', v'] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    obtain ⟨h0, h1⟩ := hind' (c 0) (c 1) hc
    intro i; fin_cases i <;> assumption
  have hli2 : LinearIndependent K ![u₂, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    obtain ⟨h0, h1⟩ := hind₂ (c 0) (c 1) hc
    intro i; fin_cases i <;> assumption
  have hrange1 : Set.range ![u', v'] = ({u', v'} : Set V) := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro (rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
  have hrange2 : Set.range ![u₂, v₂] = ({u₂, v₂} : Set V) := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro (rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
  let eU : (Fin 2 → K) ≃ₗ[K] U :=
    (LinearEquiv.ofInjective (Fintype.linearCombination K ![u', v']) fun c₁ c₂ h => by
      have h0 : Fintype.linearCombination K ![u', v'] (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
      exact sub_eq_zero.1 (funext ((Fintype.linearIndependent_iff.1 hli1) (c₁ - c₂)
        (by simpa [Fintype.linearCombination_apply] using h0)))).trans
      (LinearEquiv.ofEq _ _ (by rw [Fintype.range_linearCombination, hrange1]))
  let eW : (Fin 2 → K) ≃ₗ[K] W :=
    (LinearEquiv.ofInjective (Fintype.linearCombination K ![u₂, v₂]) fun c₁ c₂ h => by
      have h0 : Fintype.linearCombination K ![u₂, v₂] (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
      exact sub_eq_zero.1 (funext ((Fintype.linearIndependent_iff.1 hli2) (c₁ - c₂)
        (by simpa [Fintype.linearCombination_apply] using h0)))).trans
      (LinearEquiv.ofEq _ _ (by rw [Fintype.range_linearCombination, hrange2]))
  let ψ : U ≃ₗ[K] W := eU.symm.trans eW
  have hQ_zero_span : ∀ (a b : K) (x y : V), Q₁.1.1 x = 0 → Q₁.1.1 y = 0 → B x y = 0 →
      Q₁.1.1 (a • x + b • y) = 0 := fun a b x y hx hy hxy => by
    have hpol := congrArg (fun bb : LinearMap.BilinForm K V => bb (a • x) (b • y)) Q₁.1.2
    rw [QuadraticMap.polarBilin_apply_apply] at hpol
    have hadd : Q₁.1.1 (a • x + b • y) = Q₁.1.1 (a • x) + Q₁.1.1 (b • y) + B (a • x) (b • y) := by
      rw [QuadraticMap.map_add Q₁.1.1, hpol]
    rw [hadd, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, hx, hy,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hxy]; ring
  have hψ_Q : ∀ x : U, Q₁.1.1 (ψ x) = Q₁.1.1 x := by
    intro x
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 x.2
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 (ψ x).2
    rw [← hab, ← hcd, hQ_zero_span a b u' v' hQu' hQv' hB', hQ_zero_span c d u₂ v₂ hQu₂ hQv₂ hB₂]
  obtain ⟨π₂, g₂, hπ₂_mem, hπ₂_fix, hg₂_U, hg₂_act⟩ := witt_on_OmegaEpsF hWitt Q₁ U W ψ hψ_Q
  have heU_0 : (eU ![1, 0] : V) = u' := by
    change Fintype.linearCombination K ![u', v'] ![1, 0] = u'
    simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
  have heU_1 : (eU ![0, 1] : V) = v' := by
    change Fintype.linearCombination K ![u', v'] ![0, 1] = v'
    simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
  have heW_0 : (eW ![1, 0] : V) = u₂ := by
    change Fintype.linearCombination K ![u₂, v₂] ![1, 0] = u₂
    simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
  have heW_1 : (eW ![0, 1] : V) = v₂ := by
    change Fintype.linearCombination K ![u₂, v₂] ![0, 1] = v₂
    simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
  have hg₂_u' : g₂ u' = u₂ := by
    have h := hg₂_U (eU ![1, 0])
    rw [heU_0] at h
    have hψ0 : ψ (eU ![1, 0]) = eW ![1, 0] := by simp [ψ]
    rw [hψ0, heW_0] at h; exact h
  have hg₂_v' : g₂ v' = v₂ := by
    have h := hg₂_U (eU ![0, 1])
    rw [heU_1] at h
    have hψ1 : ψ (eU ![0, 1]) = eW ![0, 1] := by simp [ψ]
    rw [hψ1, heW_1] at h; exact h
  have hsh2 := gammaSp_shift_eq (π := π₂) (g := g₂.toEquiv) (σ := RingEquiv.refl K) (c := 1) one_ne_zero
    (fun x y => g₂.map_add x y) (fun a x => g₂.map_smul a x)
    (fun x y => by
      simp only [RingEquiv.refl_apply, one_mul]
      have h1 := congrArg (fun bb : LinearMap.BilinForm K V => bb (g₂ x) (g₂ y)) Q₁.1.2
      have h2 := congrArg (fun bb : LinearMap.BilinForm K V => bb x y) Q₁.1.2
      rw [QuadraticMap.polarBilin_apply_apply] at h1 h2
      have hg₂_Q : ∀ z, Q₁.1.1 (g₂ z) = Q₁.1.1 z := fun z => by
        have := congrArg (fun P => P.1.1 (g₂ z)) hπ₂_fix
        rw [hg₂_act Q₁ (g₂ z), LinearEquiv.symm_apply_apply] at this; exact this.symm
      change stdSympEven K m (g₂ x) (g₂ y) = stdSympEven K m x y
      rw [← h1, ← h2]
      change Q₁.1.1 (g₂ x + g₂ y) - Q₁.1.1 (g₂ x) - Q₁.1.1 (g₂ y) = Q₁.1.1 (x + y) - Q₁.1.1 x - Q₁.1.1 y
      rw [← map_add, hg₂_Q, hg₂_Q, hg₂_Q])
    (fun Q x => by simp only [RingEquiv.refl_apply, one_mul]; exact hg₂_act Q x)
  refine ⟨π₂ * π₁, (spOmegaF K m ε).mul_mem hπ₂_mem hπ₁_mem, ?_, ?_, ?_, ?_⟩
  · rw [Perm.mul_apply, hπ₁_eq, hπ₂_fix]
  · apply Subtype.ext; rw [Perm.mul_apply]
    have h := hsh2.2.2.1 Q₁ (π₁ P₂) u' hπ₁P₂
    rw [hπ₂_fix, hd1, one_smul] at h; change (π₂ (π₁ P₂)).1 = Q₂.1; rw [h, hQ₂]; congr 1
  · apply Subtype.ext; rw [Perm.mul_apply]
    have h := hsh2.2.2.1 Q₁ (π₁ P₃) v' hπ₁P₃
    rw [hπ₂_fix, hd1, one_smul] at h; change (π₂ (π₁ P₃)).1 = Q₃.1; rw [h, hQ₃]; congr 1
  · apply Subtype.ext; rw [Perm.mul_apply]
    have h := hsh2.2.2.1 Q₁ (π₁ P₄) (u' + v') hπ₁P₄
    rw [hπ₂_fix, hd1, one_smul] at h
    change (π₂ (π₁ P₄)).1 = Q₄.1
    rw [h, hQ₄, show g₂.toEquiv (u' + v') = u₂ + v₂ by change g₂ (u' + v') = _; rw [map_add, hg₂_u', hg₂_v']]

/-! ## 2. Artin–Schreier 2-step connectivity, incidence injectivity, and separation witnesses -/

/-- Helper: given linearly independent `u, y` with `B u y = 0` (`m ≥ 5`), construct a nondegenerate
4D subspace `H₄ = span {u, u', y, z}` with `B u u' = 1`, `B y z = 1`, cross-terms `0`, and its
orthogonal complement `W` of dimension `≥ 6`. -/
theorem exists_orth_complement_pair {K : Type*} [Field K] [CharP K 2] {m : ℕ} (hm : 5 ≤ m)
    {u y : Fin (2 * m) → K} (huy : stdSympEven K m u y = 0)
    (hind : ∀ a b : K, a • u + b • y = 0 → a = 0 ∧ b = 0) :
    ∃ (z : Fin (2 * m) → K) (W : Submodule K (Fin (2 * m) → K)),
      stdSympEven K m u z = 0 ∧ stdSympEven K m y z = 1 ∧
      W ⊓ (stdSympEven K m).orthogonal W = ⊥ ∧ 4 ≤ Module.finrank K W ∧
      ∀ w ∈ W, stdSympEven K m u w = 0 ∧ stdSympEven K m y w = 0 ∧ stdSympEven K m z w = 0 := by
  classical
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  have hswap : ∀ x w : V, B x w = B w x := stdSympEven_symm_char2 m
  have huy' : B u y = 0 := huy
  have hy_notin : y ∉ Submodule.span K ({u} : Set V) := fun h => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have h0 : c • u + (1 : K) • y = 0 := by
      rw [hc, one_smul]; ext i; exact CharTwo.add_self_eq_zero (y i)
    exact one_ne_zero (hind c 1 h0).2
  have hex_z : ∃ z : V, B u z = 0 ∧ B y z = 1 := by
    have hnot : y ∉ B.orthogonal (B.orthogonal (Submodule.span K ({u} : Set V))) := by
      rwa [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_alt.isRefl]
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hnot
    push Not at hnot
    obtain ⟨z₀, hz₀_orth, hBzy⟩ := hnot
    have hBuz₀ : B u z₀ = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hz₀_orth) u (Submodule.subset_span rfl)
    have hByz₀ : B y z₀ ≠ 0 := by rwa [hswap]
    refine ⟨(B y z₀)⁻¹ • z₀, by rw [LinearMap.BilinForm.smul_right, hBuz₀, mul_zero],
      by rw [LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hByz₀]⟩
  obtain ⟨z, hBuz, hByz⟩ := hex_z
  -- Find `u' ∈ {y, z}^⊥` with `B u u' = 1`.
  let Hyz : Submodule K V := Submodule.span K {y, z}
  have hHyz_nd : Hyz ⊓ B.orthogonal Hyz = ⊥ := by
    rw [eq_bot_iff]; rintro v ⟨hvH, hvO⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hvH
    have h1 : B y (a • y + b • z) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hvO) y (Submodule.subset_span (by simp))
    have h2 : B z (a • y + b • z) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hvO) z (Submodule.subset_span (by simp))
    rw [map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right, hB_alt y,
      mul_zero, zero_add, hByz, mul_one] at h1
    rw [map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right, hB_alt z,
      mul_zero, add_zero, hswap z y, hByz, mul_one] at h2
    rw [h1, h2, zero_smul, zero_smul, add_zero]; rfl
  have hu_orth : u ∈ B.orthogonal Hyz := by
    refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun x hx => ?_
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left,
      hswap y u, hswap z u, huy, hBuz]; ring
  have hu0 : u ≠ 0 := fun h0 => one_ne_zero (hind 1 0 (by simp [h0])).1
  have hex_u' : ∃ u' ∈ B.orthogonal Hyz, B u u' = 1 := by
    by_contra hall; push Not at hall
    have hu_in_orth2 : u ∈ B.orthogonal (B.orthogonal Hyz) := by
      refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun w hw => ?_
      by_contra hne
      have hBuw : B u w ≠ 0 := by rwa [hswap]
      exact hall ((B u w)⁻¹ • w) ((B.orthogonal Hyz).smul_mem _ hw)
        (by rw [LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hBuw])
    rw [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_alt.isRefl] at hu_in_orth2
    have hmem : u ∈ Hyz ⊓ B.orthogonal Hyz := ⟨hu_in_orth2, hu_orth⟩
    rw [hHyz_nd] at hmem
    exact hu0 hmem
  obtain ⟨u', hu'_orth, hBuu'⟩ := hex_u'
  have hByu' : B y u' = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hu'_orth) y (Submodule.subset_span (by simp))
  have hBzu' : B z u' = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hu'_orth) z (Submodule.subset_span (by simp))
  let H4 : Submodule K V := Submodule.span K {u, u', y, z}
  have hH4_nd : H4 ⊓ B.orthogonal H4 = ⊥ := by
    rw [eq_bot_iff]; rintro v ⟨hvH, hvO⟩
    have hv_comb : ∃ a b c d : K, v = a • u + b • u' + c • y + d • z := by
      have hpair : H4 = Submodule.span K {u, u'} ⊔ Submodule.span K {y, z} := by
        simp only [H4, ← Submodule.span_union]; congr 1
        ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hpair] at hvH
      obtain ⟨v1, hv1, v2, hv2, rfl⟩ := Submodule.mem_sup.1 hvH
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv1
      obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hv2
      exact ⟨a, b, c, d, by abel⟩
    obtain ⟨a, b, c, d, rfl⟩ := hv_comb
    have h1 : B u (a • u + b • u' + c • y + d • z) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hvO) u (Submodule.subset_span (by simp))
    have h2 : B u' (a • u + b • u' + c • y + d • z) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hvO) u' (Submodule.subset_span (by simp))
    have h3 : B y (a • u + b • u' + c • y + d • z) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hvO) y (Submodule.subset_span (by simp))
    have h4 : B z (a • u + b • u' + c • y + d • z) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hvO) z (Submodule.subset_span (by simp))
    simp only [map_add, LinearMap.BilinForm.smul_right, hB_alt u, hB_alt u', hB_alt y, hB_alt z,
      huy', hBuz, hBuu', hByu', hBzu', hByz, hswap u' u, hswap u' y, hswap u' z, hswap y u,
      hswap z u, hswap z y, mul_zero, mul_one, add_zero, zero_add] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, zero_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]; rfl
  let W : Submodule K V := B.orthogonal H4
  have hW_nd : W ⊓ B.orthogonal W = ⊥ := by
    rw [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_alt.isRefl, inf_comm]; exact hH4_nd
  have hW_dim : 4 ≤ Module.finrank K W := by
    have hH4_le : Module.finrank K H4 ≤ 4 := by
      have h := finrank_span_le_card (R := K) ({u, u', y, z} : Set V)
      refine h.trans ?_
      simp only [Set.toFinset_insert, Set.toFinset_singleton]
      have h1 := Finset.card_insert_le u ({u', y, z} : Finset V)
      have h2 := Finset.card_insert_le u' ({y, z} : Finset V)
      have h3 := Finset.card_insert_le y ({z} : Finset V)
      simp only [Finset.card_singleton] at h3
      omega
    have hW_eq : Module.finrank K W = 2 * m - Module.finrank K H4 := by
      dsimp only [W]
      rw [LinearMap.BilinForm.finrank_orthogonal hB_nd, Module.finrank_fin_fun K]
    omega
  refine ⟨z, W, hBuz, hByz, hW_nd, hW_dim, fun w hw => ⟨?_, ?_, ?_⟩⟩
  · exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hw) u (Submodule.subset_span (by simp))
  · exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hw) y (Submodule.subset_span (by simp))
  · exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hw) z (Submodule.subset_span (by simp))


end GaloisGroups.E2E.Primitive

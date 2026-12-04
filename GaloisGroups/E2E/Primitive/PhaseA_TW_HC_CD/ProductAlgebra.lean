import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebraBase

/-!
# Product-Action Algebra: Lemma A.6 (`CD`), Holomorph Bounds, and CD-2 Unlinked Socle

Re-exports `ProductAlgebraBase` in `GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD` and provides:
- Lemma A.6 (`cartPrime_of_cd`)
- Holomorph power bounds (`card_holomorph_pow_le`)
- CD-2 automatic unlinked socle certification (`cd_unlinked_socle_of_prim_cd2`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

open Equiv MulAction Finset BigOperators SimpleGraph
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.CartProdCore
open scoped Pointwise Polynomial commutatorElement

noncomputable section

/-! ## Section 4: `cartPrime_of_cd` (Lemma A.6) -/

section LemmaA6

/-- Embedding `T^k →* Perm (DiagSpace T k)` onto `sdSocle T k`. -/
def sdSocleEmb (T : Type*) [Group T] (k : ℕ) : (Fin k → T) →* Perm (DiagSpace T k) where
  toFun s := sdPerm s (MulEquiv.refl T) 1
  map_one' := Equiv.ext fun q => Quotient.inductionOn q fun _ => congrArg Quotient.mk'' (by ext i; simp)
  map_mul' _ _ := by rw [sdPerm_mul]; congr 1

theorem sdSocleEmb_injective {T : Type*} [Group T] (hSimple : IsSimpleGroup T)
    (hNonab : ∃ x y : T, x * y ≠ y * x) {k : ℕ} (hk : 2 ≤ k) : Function.Injective (sdSocleEmb T k) :=
  (injective_iff_map_eq_one _).2 fun t ht => by
    have h1 := congrArg (· (⟦1⟧ : DiagSpace T k)) ht
    simp only [sdSocleEmb, MonoidHom.coe_mk, OneHom.coe_mk, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply, Pi.one_apply, mul_one] at h1
    obtain ⟨d₀, hd₀⟩ := (diagSpace_mk_eq_mk_iff t 1).1 h1
    have htconst : ∀ i, t i = d₀⁻¹ := fun i => eq_inv_of_mul_eq_one_left (hd₀ i).symm
    have hcent : d₀⁻¹ ∈ Subgroup.center T := Subgroup.mem_center_iff.2 fun c => by
      let i₀ : Fin k := ⟨0, by omega⟩; let u₀ : Fin k := ⟨1, by omega⟩
      have hx := congrArg (· (⟦coordElem i₀ c⟧ : DiagSpace T k)) ht
      simp only [sdSocleEmb, MonoidHom.coe_mk, OneHom.coe_mk, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply] at hx
      obtain ⟨d, hd⟩ := (diagSpace_mk_eq_mk_iff _ _).1 hx
      have hdu := hd u₀; simp only [coordElem_apply_ne (by simp [i₀, u₀, Fin.ext_iff] : u₀ ≠ i₀), htconst u₀] at hdu
      have hd_eq : d = d₀ := by simpa [mul_assoc, coordElem_apply_ne (by simp [i₀, u₀, Fin.ext_iff] : u₀ ≠ i₀)] using congrArg (d₀ * ·) hdu.symm
      have hdi := hd i₀; simp only [coordElem_apply_self, htconst i₀, hd_eq] at hdi
      simpa [mul_assoc] using (congrArg (· * d₀⁻¹) hdi.symm).symm
    rw [center_eq_bot_of_nonabelian_simple hSimple hNonab, Subgroup.mem_bot] at hcent
    funext i; simp [htconst i, hcent]

theorem sdSocle_conj_sdPerm {T : Type*} [Group T] {k : ℕ} (s : Fin k → T) (α : T ≃* T) (τ : Perm (Fin k)) (t : Fin k → T) :
    sdPerm s α τ * sdSocleEmb T k t * (sdPerm s α τ)⁻¹ = sdSocleEmb T k (fun i => s i * α (t (τ⁻¹ i)) * (s i)⁻¹) := by
  change sdPerm s α τ * sdPerm t (MulEquiv.refl T) 1 * (sdPerm s α τ)⁻¹ = sdPerm (fun i => s i * α (t (τ⁻¹ i)) * (s i)⁻¹) (MulEquiv.refl T) 1
  rw [sdPerm_inv, sdPerm_mul, sdPerm_mul]; ext q; induction q using Quotient.inductionOn with
  | h x => simp only [sdPerm_mk, MulEquiv.trans_apply, MulEquiv.refl_apply, mul_one, mul_inv_cancel, map_inv, MulEquiv.apply_symm_apply]; congr 1; funext i; simp [mul_assoc]

/-- Every subgroup `M ≤ (Fin k → T)` containing `diagSub T k` (`T` nonabelian simple) is the
block-diagonal subgroup of its equality relation `E_M i₁ i₂ ↔ ∀ t ∈ M, t i₁ = t i₂`. -/
theorem subgroup_ge_diagSub_eq_blockDiag {T : Type*} [Group T] [IsSimpleGroup T]
    (hNonab : ∃ x y : T, x * y ≠ y * x) {k : ℕ} (M : Subgroup (Fin k → T)) (hdiag : diagSub T k ≤ M) :
    ∀ f : Fin k → T, f ∈ M ↔ ∀ i₁ i₂ : Fin k, (∀ t ∈ M, t i₁ = t i₂) → f i₁ = f i₂ := by
  classical
  let s : Setoid (Fin k) := ⟨fun i₁ i₂ => ∀ t ∈ M, t i₁ = t i₂,
    ⟨fun _ _ _ => rfl, fun h t ht => (h t ht).symm, fun h₁ h₂ t ht => (h₁ t ht).trans (h₂ t ht)⟩⟩
  let res : (Fin k → T) →* (Quotient s → T) := ⟨⟨fun f q => f q.out, rfl⟩, fun _ _ => rfl⟩
  have htop : M.map res = ⊤ := subdirect_eq_top_of_not_linked hNonab (M.map res)
    (fun q a => ⟨res (fun _ => a), ⟨fun _ => a, hdiag ⟨a, rfl⟩, rfl⟩, rfl⟩)
    (fun q₁ q₂ hne ⟨φ, hφ⟩ => by
      have hφ_id : ∀ a : T, φ a = a := fun a => (hφ (res (fun _ => a)) ⟨fun _ => a, hdiag ⟨a, rfl⟩, rfl⟩).symm
      apply hne; rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound fun t ht => by simpa [res, hφ_id] using (hφ (res t) ⟨t, ht, rfl⟩).symm)
  refine fun f => ⟨fun hf _ _ hE => hE f hf, fun hf => ?_⟩
  obtain ⟨m, hm, hmf⟩ := (htop.symm ▸ Subgroup.mem_top (res f) : res f ∈ M.map res)
  have heq : m = f := funext fun i =>
    let hi : s.r (Quotient.mk s i).out i := Quotient.exact (Quotient.out_eq (Quotient.mk s i))
    (hi m hm).symm.trans ((congrFun hmf (Quotient.mk s i)).trans (hf _ _ hi))
  rwa [← heq]

/-- `sdSocle T k` is minimal normal in `H` whenever `sdSocle T k ≤ H ≤ sdTop T k` and `H` acts
transitively on `Fin k` (`2 ≤ k`, `T` nonabelian simple). -/
theorem isMinimalNormal_sdSocle {T : Type*} [Group T] (hSimple : IsSimpleGroup T)
    (hNonab : ∃ x y : T, x * y ≠ y * x) {k : ℕ} (hk : 2 ≤ k) {H : Subgroup (Perm (DiagSpace T k))}
    (hSoc : sdSocle T k ≤ H) (hTop : H ≤ sdTop T k)
    (htrans : ∀ i j : Fin k, ∃ (s : Fin k → T) (α : T ≃* T) (τ : Perm (Fin k)), sdPerm s α τ ∈ H ∧ τ i = j) :
    IsMinimalNormal ((sdSocle T k).subgroupOf H) := by
  classical
  have hinj := sdSocleEmb_injective hSimple hNonab hk
  have hnorm : ((sdSocle T k).subgroupOf H).Normal := ⟨fun ⟨g, _⟩ ⟨t, hgt⟩ ⟨h, hhH⟩ => by
    obtain ⟨s, α, τ, hht⟩ := hTop hhH; rw [Subgroup.mem_subgroupOf]
    change h * g * h⁻¹ ∈ sdSocle T k; change g = sdSocleEmb T k t at hgt
    rw [hht, hgt]; exact ⟨_, sdSocle_conj_sdPerm s α τ t⟩⟩
  refine ⟨hnorm, fun hbot => ?_, fun N hN hNle => ?_⟩
  · obtain ⟨a, ha⟩ := exists_ne (1 : T)
    have hm : (⟨sdSocleEmb T k (coordElem ⟨0, by omega⟩ a), hSoc ⟨_, rfl⟩⟩ : H) ∈ (⊥ : Subgroup H) :=
      hbot ▸ (⟨_, rfl⟩ : (⟨sdSocleEmb T k (coordElem ⟨0, by omega⟩ a), hSoc ⟨_, rfl⟩⟩ : H) ∈ (sdSocle T k).subgroupOf H)
    rw [Subgroup.mem_bot] at hm
    have h1 : sdSocleEmb T k (coordElem ⟨0, by omega⟩ a) = sdSocleEmb T k 1 := (congrArg Subtype.val hm).trans (map_one (sdSocleEmb T k)).symm
    exact ha (by simpa [coordElem] using congrFun (hinj h1) ⟨0, by omega⟩)
  · by_cases hNb : N = ⊥; · exact Or.inl hNb
    right; apply le_antisymm hNle
    let M : Subgroup (Fin k → T) := (N.map H.subtype).comap (sdSocleEmb T k)
    have hM_norm : M.Normal := ⟨fun x ⟨n, hnN, hneq⟩ g =>
      ⟨⟨_, hSoc ⟨g, rfl⟩⟩ * n * ⟨_, hSoc ⟨g, rfl⟩⟩⁻¹, hN.conj_mem n hnN ⟨_, hSoc ⟨g, rfl⟩⟩, by
        change sdSocleEmb T k g * n.1 * (sdSocleEmb T k g)⁻¹ = sdSocleEmb T k (g * x * g⁻¹)
        rw [show n.1 = sdSocleEmb T k x from hneq, ← map_inv, ← map_mul, ← map_mul]⟩⟩
    have hM_ne : M ≠ ⊥ := fun hbot => hNb <| eq_bot_iff.2 fun n hn => by
      obtain ⟨t, ht⟩ := hNle hn
      have ht1 : t = 1 := Subgroup.mem_bot.1 (hbot ▸ (⟨n, hn, ht⟩ : t ∈ M))
      exact Subgroup.mem_bot.2 (Subtype.ext (by rw [show n.1 = sdSocleEmb T k t from ht, ht1, map_one]; rfl))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, M.comap (MonoidHom.mulSingle (fun _ : Fin k => T) i₀) = ⊤ := by
      by_contra hall; push Not at hall; apply hM_ne; rw [normal_pi_nonabelian_simple hSimple hNonab M hM_norm]
      rw [eq_bot_iff]; intro u hu; rw [Subgroup.mem_bot]; funext i; have := comap_single_normal hM_norm i
      exact Subgroup.mem_bot.1 ((hSimple.eq_bot_or_eq_top_of_normal _).resolve_right (hall i) ▸ hu i (Set.mem_univ i))
    have hpi_le : Subgroup.pi Set.univ (fun _ : Fin k => (⊤ : Subgroup T)) ≤ M :=
      Subgroup.pi_le_iff.2 fun j _ ⟨y, _, hy⟩ => by
        subst hy; obtain ⟨s, α, τ, hgH, hτ⟩ := htrans i₀ j
        obtain ⟨n, hnN, hneq⟩ := (hi₀.symm ▸ Subgroup.mem_top (α.symm ((s j)⁻¹ * y * s j)) : _ ∈ M.comap (MonoidHom.mulSingle _ i₀))
        refine ⟨⟨_, hgH⟩ * n * ⟨_, hgH⟩⁻¹, hN.conj_mem n hnN ⟨_, hgH⟩, ?_⟩
        change sdPerm s α τ * n.1 * (sdPerm s α τ)⁻¹ = sdSocleEmb T k (Pi.mulSingle j y)
        rw [show n.1 = sdSocleEmb T k (Pi.mulSingle i₀ _) from hneq, sdSocle_conj_sdPerm]; congr 1; funext u
        by_cases hu : u = j
        · subst hu; have hinv : τ⁻¹ u = i₀ := by rw [← hτ]; exact τ.left_inv i₀
          rw [hinv]; simp [mul_assoc]
        · have hinv : τ⁻¹ u ≠ i₀ := fun e => hu (by rw [← hτ, ← e, perm_inv_apply_self])
          rw [Pi.mulSingle_eq_of_ne hu, Pi.mulSingle_eq_of_ne hinv]; simp
    intro n ⟨t, ht⟩; obtain ⟨n₀, hn₀, hneq⟩ := hpi_le (fun i _ => Subgroup.mem_top (t i))
    rwa [← Subtype.ext ((show n₀.1 = sdSocleEmb T k t from hneq).trans (show n.1 = sdSocleEmb T k t from ht).symm)]

private theorem sum_inv_class_card_eq_card_quot {k : ℕ} (s : Setoid (Fin k)) [DecidableRel s.r] :
    ∑ i : Fin k, (1 : ℚ) / ((Finset.univ.filter (s.r i)).card : ℚ) = (Nat.card (Quotient s) : ℚ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk s) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hfib : ∀ i ∈ Finset.univ.filter (fun x => Quotient.mk s x = q),
      Finset.univ.filter (s.r i) = Finset.univ.filter (fun x => Quotient.mk s x = q) := fun i hi => by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← (Finset.mem_filter.1 hi).2]
    exact ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  have ha_mem : a ∈ Finset.univ.filter (fun x => Quotient.mk s x = Quotient.mk s a) := Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩
  have hpos : ((Finset.univ.filter (fun x => Quotient.mk s x = Quotient.mk s a)).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨a, ha_mem⟩).ne'
  rw [Finset.sum_congr rfl fun i hi => by rw [hfib i hi], Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hpos, Nat.cast_one]

private theorem sd_cartPrime_of_trans_top (hBPS : BaddeleyPraegerSchneider2004)
    {T : Type} [Group T] [Fintype T] [DecidableEq T] (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x)
    {k : ℕ} (hk : 2 ≤ k) {H : Subgroup (Perm (DiagSpace T k))} (hprim : IsPreprimitive H (DiagSpace T k))
    (hSoc : sdSocle T k ≤ H) (hTop : H ≤ sdTop T k)
    (hPtrans : ∀ i j : Fin k, ∃ (s : Fin k → T) (α : T ≃* T) (τ : Perm (Fin k)), sdPerm s α τ ∈ H ∧ τ i = j)
    {x₀ y₀ : DiagSpace T k} (hne : x₀ ≠ y₀) : IsPrimeGraph (symOrbGraph H x₀ y₀ hne) := by
  classical
  have hntT : Nontrivial T := let ⟨x, y, hxy⟩ := hNonab; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
  have hconn := symOrbGraph_connected_of_isPreprimitive hprim hne; have hntD : Nontrivial (DiagSpace T k) := ⟨⟨x₀, y₀, hne⟩⟩
  by_contra hnot
  obtain ⟨m, Δ, _, _, hm2, hcardΔ, e₀, hHle⟩ := productGroup_of_not_isPrimeGraph hprim hconn hntD hnot (fun h hh => symOrbGraph_aut hne hh)
  set H' := H.map (permCongrHom e₀).toMonoidHom
  let φ : H ≃* H' := Subgroup.equivMapOfInjective H (permCongrHom e₀).toMonoidHom (permCongrHom e₀).injective
  have hM_eq := subgroupOf_map_equiv_image hSoc e₀
  have hM_trans : IsPretransitive ((((sdSocle T k).subgroupOf H).map φ.toMonoidHom).map H'.subtype) (Fin m → Δ) := by
    rw [hM_eq]; refine ⟨fun u v => ?_⟩
    obtain ⟨x, hx⟩ := Quotient.exists_rep (e₀.symm u); obtain ⟨y, hy⟩ := Quotient.exists_rep (e₀.symm v)
    refine ⟨⟨permCongrHom e₀ (sdSocleEmb T k fun i => y i * (x i)⁻¹), ⟨_, ⟨_, rfl⟩, rfl⟩⟩, ?_⟩
    change e₀ (sdSocleEmb T k (fun i => y i * (x i)⁻¹) (e₀.symm u)) = v
    rw [← hx]; apply e₀.symm.injective; rw [e₀.symm_apply_apply, ← hy]
    change (⟦fun i => (y i * (x i)⁻¹) * x i⟧ : DiagSpace T k) = ⟦y⟧; congr 1; funext i; group
  have hM_base : (sdSocle T k).map (permCongrHom e₀).toMonoidHom ≤ baseGroup (⊤ : Subgroup (Perm Δ)) m :=
    hM_eq ▸ hBPS Δ ⊤ m H' hcardΔ hm2 hHle _ (isMinimalNormal_map_mulEquiv φ (isMinimalNormal_sdSocle hSimple hNonab hk hSoc hTop hPtrans)) hM_trans
  choose φS hφS using coordAct_of_le_base e₀ (sdSocleEmb T k) hM_base (fun t => ⟨t, rfl⟩)
  have hmk_emb : ∀ t : Fin k → T, sdSocleEmb T k t (⟦1⟧ : DiagSpace T k) = ⟦t⟧ := fun t => congrArg Quotient.mk'' (funext fun i => mul_one (t i))
  let Mj := coordStab e₀ (sdSocleEmb T k) (⟦1⟧ : DiagSpace T k) φS hφS
  have hMj_idx : ∀ j, (Mj j).index = Fintype.card Δ := fun j =>
    coordStab_index e₀ (sdSocleEmb T k) (⟦1⟧ : DiagSpace T k) (fun q => let ⟨t, ht⟩ := Quotient.exists_rep q; ⟨t, (hmk_emb t).trans ht⟩) φS hφS j
  have hdiag_le : ∀ j, diagSub T k ≤ Mj j := fun j => by
    rintro _ ⟨d, rfl⟩; change e₀ (sdSocleEmb T k (fun _ => d) ⟦1⟧) j = e₀ (⟦1⟧ : DiagSpace T k) j
    rw [hmk_emb]; exact congrArg (fun q => e₀ q j) ((diagSpace_mk_eq_mk_iff _ _).2 ⟨d⁻¹, fun _ => by simp⟩)
  let sE : Fin m → Setoid (Fin k) := fun j =>
    ⟨fun i₁ i₂ => ∀ t ∈ Mj j, t i₁ = t i₂, ⟨fun _ _ _ => rfl, fun h t ht => (h t ht).symm, fun h₁ h₂ t ht => (h₁ t ht).trans (h₂ t ht)⟩⟩
  let B : Fin m → Fin k → ℕ := fun j i => (Finset.univ.filter ((sE j).r i)).card
  have hcard_Mj : ∀ j, Nat.card (Mj j) = Nat.card T ^ Nat.card (Quotient (sE j)) := fun j => by
    let eqv : Mj j ≃ (Quotient (sE j) → T) :=
      ⟨fun t q => t.1 q.out, fun g => ⟨fun i => g (Quotient.mk (sE j) i),
          (subgroup_ge_diagSub_eq_blockDiag hNonab (Mj j) (hdiag_le j) _).2 fun _ _ hE => congrArg g (Quotient.sound hE)⟩,
       fun t => Subtype.ext (funext fun i => Quotient.exact (Quotient.out_eq (Quotient.mk (sE j) i)) t.1 t.2),
       fun g => funext fun q => by dsimp only; rw [Quotient.out_eq q]⟩
    rw [Nat.card_congr eqv, Nat.card_fun]
  have hq_le_k : ∀ j, Nat.card (Quotient (sE j)) ≤ k := fun j => by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := sE j))
  have hcard_T_ge2 : 2 ≤ Nat.card T := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial.2 hntT
  have hidx_pow : ∀ j, Fintype.card Δ = Nat.card T ^ (k - Nat.card (Quotient (sE j))) := fun j => by
    have hmul := Subgroup.index_mul_card (Mj j)
    rw [hMj_idx j, hcard_Mj j, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin,
      show Nat.card T ^ k = Nat.card T ^ (k - Nat.card (Quotient (sE j))) * Nat.card T ^ Nat.card (Quotient (sE j)) by
        rw [← pow_add, Nat.sub_add_cancel (hq_le_k j)]] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) hmul
  have hrow_sum : ∀ j, ∑ i : Fin k, (1 - 1 / (B j i : ℚ)) = ((k - Nat.card (Quotient (sE j)) : ℕ) : ℚ) := fun j => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_inv_class_card_eq_card_quot (sE j), Nat.cast_sub (hq_le_k j)]
  have hpart : ∀ j, (1 : ℚ) ≤ ∑ i : Fin k, (1 - 1 / (B j i : ℚ)) := fun j => by
    rw [hrow_sum j]; exact_mod_cast (by by_contra h0; have h1 := hidx_pow j; rw [show k - Nat.card (Quotient (sE j)) = 0 by omega, pow_zero] at h1; omega : 1 ≤ k - Nat.card (Quotient (sE j)))
  have htot : ∑ j : Fin m, ∑ i : Fin k, (1 - 1 / (B j i : ℚ)) = (k : ℚ) - 1 := by
    have hpow_sum : ∀ s : Finset (Fin m), Nat.card T ^ (∑ j ∈ s, (k - Nat.card (Quotient (sE j)))) =
        ∏ j ∈ s, Nat.card T ^ (k - Nat.card (Quotient (sE j))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, pow_add, Finset.prod_insert ha, ih]
    have hnat : ∑ j : Fin m, (k - Nat.card (Quotient (sE j))) = k - 1 :=
      Nat.pow_right_injective (by omega : 1 < Nat.card T) (by
        calc Nat.card T ^ (∑ j : Fin m, (k - Nat.card (Quotient (sE j))))
            = ∏ j : Fin m, Nat.card T ^ (k - Nat.card (Quotient (sE j))) := hpow_sum Finset.univ
          _ = ∏ _j : Fin m, Fintype.card Δ := Finset.prod_congr rfl fun j _ => (hidx_pow j).symm
          _ = Fintype.card Δ ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = Nat.card (DiagSpace T k) := by rw [Nat.card_congr e₀, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
          _ = Nat.card T ^ (k - 1) := card_diagSpace T k (by omega))
    calc ∑ j : Fin m, ∑ i : Fin k, (1 - 1 / (B j i : ℚ))
        = ((∑ j : Fin m, (k - Nat.card (Quotient (sE j))) : ℕ) : ℚ) := by rw [Finset.sum_congr rfl fun j _ => hrow_sum j]; push_cast; rfl
      _ = (k : ℚ) - 1 := by rw [hnat, Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : ∀ j i, 1 ≤ B j i := fun j i => Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, fun _ _ => rfl⟩⟩
  have hfull : ∀ j i, B j i = k → ∀ i' : Fin k, B j i' = k := fun j i hBi i' => by
    have hall : Finset.univ.filter ((sE j).r i) = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hBi)
    have hii' : (sE j).r i i' := (Finset.mem_filter.1 (hall.symm ▸ Finset.mem_univ i')).2
    have heq : Finset.univ.filter ((sE j).r i') = Finset.univ.filter ((sE j).r i) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (sE j).trans hii' h, fun h => (sE j).trans ((sE j).symm hii') h⟩
    change (Finset.univ.filter ((sE j).r i')).card = k; rw [heq]; exact hBi
  have hsym : ∀ i₁ i₂ : Fin k, ∑ j : Fin m, (1 - 1 / (B j i₁ : ℚ)) = ∑ j : Fin m, (1 - 1 / (B j i₂ : ℚ)) := fun i₁ i₂ => by
    obtain ⟨s, α, τ, hgH, hτ⟩ := hPtrans i₁ i₂
    have hg'H : sdPerm 1 α τ ∈ H := by
      rw [show sdPerm 1 α τ = sdSocleEmb T k s⁻¹ * sdPerm s α τ by
        change _ = sdPerm s⁻¹ (MulEquiv.refl T) 1 * sdPerm s α τ; rw [sdPerm_mul]; congr 1; funext u; simp]
      exact H.mul_mem (hSoc ⟨s⁻¹, rfl⟩) hgH
    obtain ⟨ρ, σ, -, hform⟩ := hHle ⟨sdPerm 1 α τ, hg'H, rfl⟩
    have hfix : ((permCongrHom e₀).toMonoidHom (sdPerm 1 α τ)) (e₀ (⟦1⟧ : DiagSpace T k)) = e₀ (⟦1⟧ : DiagSpace T k) := by
      rw [MulEquiv.coe_toMonoidHom]; change (Equiv.permCongr e₀ (sdPerm 1 α τ)) (e₀ ⟦1⟧) = e₀ ⟦1⟧
      rw [Equiv.permCongr_apply, e₀.symm_apply_apply]; exact congrArg e₀ (congrArg Quotient.mk'' (funext fun _ => by simp))
    have hσ0 : ∀ j, σ j (e₀ (⟦1⟧ : DiagSpace T k) j) = e₀ (⟦1⟧ : DiagSpace T k) (ρ j) := fun j => by
      have := hform (e₀ (⟦1⟧ : DiagSpace T k)) j; rw [hfix] at this; exact this.symm
    have hM_map : ∀ j (t : Fin k → T), t ∈ Mj j ↔ (fun u => α (t (τ⁻¹ u))) ∈ Mj (ρ j) := fun j t => by
      have h1 := hform (e₀ (⟦t⟧ : DiagSpace T k)) j
      have heval : ((permCongrHom e₀).toMonoidHom (sdPerm 1 α τ)) (e₀ (⟦t⟧ : DiagSpace T k)) = e₀ (⟦fun u => α (t (τ⁻¹ u))⟧ : DiagSpace T k) := by
        rw [MulEquiv.coe_toMonoidHom]; change (Equiv.permCongr e₀ (sdPerm 1 α τ)) (e₀ ⟦t⟧) = e₀ _
        rw [Equiv.permCongr_apply, e₀.symm_apply_apply]; exact congrArg e₀ (congrArg Quotient.mk'' (funext fun _ => by simp))
      rw [heval] at h1
      change e₀ (sdSocleEmb T k t ⟦1⟧) j = e₀ (⟦1⟧ : DiagSpace T k) j ↔
        e₀ (sdSocleEmb T k (fun u => α (t (τ⁻¹ u))) ⟦1⟧) (ρ j) = e₀ (⟦1⟧ : DiagSpace T k) (ρ j)
      rw [hmk_emb, hmk_emb, h1, ← hσ0 j]; exact (σ j).injective.eq_iff.symm
    have hB_eq : ∀ j : Fin m, B (ρ j) i₂ = B j i₁ := fun j => by
      have hbij : (Finset.univ.filter ((sE j).r i₁)).map τ.toEmbedding = Finset.univ.filter ((sE (ρ j)).r i₂) := by
        ext u; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
        refine ⟨fun ⟨v, hv, hvu⟩ t' ht' => ?_, fun hu => ⟨τ⁻¹ u, fun t ht => ?_, perm_inv_apply_self τ u⟩⟩
        · subst hvu; have htM : (fun w => α.symm (t' (τ w))) ∈ Mj j := (hM_map j _).2 (by convert ht' using 1; funext w; simp)
          simpa [hτ] using congrArg α (hv _ htM)
        · have heq := hu _ ((hM_map j t).1 ht)
          rw [show τ⁻¹ i₂ = i₁ by rw [← hτ]; exact τ.left_inv i₁] at heq; exact α.injective heq
      change (Finset.univ.filter ((sE (ρ j)).r i₂)).card = (Finset.univ.filter ((sE j).r i₁)).card; rw [← hbij, Finset.card_map]
    exact (Finset.sum_congr rfl fun j _ => by rw [hB_eq j]).trans (Fintype.sum_equiv ρ _ _ fun _ => rfl)
  have hm1 := sd_no_product_decomp (by omega : 1 ≤ m) hk B hpos hfull hpart htot hsym; omega

private theorem sd_cartPrime_k2 (hBPS : BaddeleyPraegerSchneider2004)
    {T : Type} [Group T] [Fintype T] [DecidableEq T] (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x)
    {H : Subgroup (Perm (DiagSpace T 2))} (hprim : IsPreprimitive H (DiagSpace T 2))
    (hSoc : sdSocle T 2 ≤ H)
    (hτ1 : ∀ g ∈ H, ∃ (s : Fin 2 → T) (α : T ≃* T), g = sdPerm s α 1)
    {x₀ y₀ : DiagSpace T 2} (hne : x₀ ≠ y₀) : IsPrimeGraph (symOrbGraph H x₀ y₀ hne) := by
  have hconn := symOrbGraph_connected_of_isPreprimitive hprim hne; have hntD : Nontrivial (DiagSpace T 2) := ⟨⟨x₀, y₀, hne⟩⟩
  let e₂ : DiagSpace T 2 ≃ T := (diagSpaceEquiv T 2 (by omega)).trans
    ⟨fun v => v 0, fun t _ => t, fun v => funext fun u => by fin_cases u; rfl, fun _ => rfl⟩
  have he₂ : ∀ (s : Fin 2 → T) (α : T ≃* T) (u : T), e₂ (sdPerm s α 1 (e₂.symm u)) = (s 1 * (s 0)⁻¹) * (s 0 * α u * (s 0)⁻¹) := fun s α u => by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (e₂.symm u)
    have hu : u = x 1 * (x 0)⁻¹ := (e₂.apply_symm_apply u).symm.trans (by rw [← hx]; rfl)
    rw [← hx, sdPerm_mk, hu]; change (s 1 * α (x 1)) * (s 0 * α (x 0))⁻¹ = _; simp only [map_mul, map_inv]; group
  let H₂ := H.map (permCongrHom e₂).toMonoidHom
  have hHol₂ : H₂ ≤ holomorphPerm T := by
    rintro _ ⟨g, hgH, rfl⟩; obtain ⟨s, α, rfl⟩ := hτ1 g hgH
    exact ⟨s 1 * (s 0)⁻¹, α.trans (innAutHom T (s 0)), fun u => by change e₂ (sdPerm s α 1 (e₂.symm u)) = _; exact he₂ s α u⟩
  have hL₂ : (leftMulHom T).range ≤ H₂ := by
    rintro _ ⟨t, rfl⟩; refine ⟨sdPerm (fun i => if i = 1 then t else 1) (MulEquiv.refl T) 1, hSoc ⟨_, rfl⟩, Equiv.ext fun u => ?_⟩
    change e₂ (sdPerm (fun i => if i = 1 then t else 1) (MulEquiv.refl T) 1 (e₂.symm u)) = t * u; rw [he₂]; simp
  have hR₂ : (rightMulHom T).range ≤ H₂ := by
    rintro _ ⟨t, rfl⟩; refine ⟨sdPerm (fun i => if i = 0 then t else 1) (MulEquiv.refl T) 1, hSoc ⟨_, rfl⟩, Equiv.ext fun u => ?_⟩
    change e₂ (sdPerm (fun i => if i = 0 then t else 1) (MulEquiv.refl T) 1 (e₂.symm u)) = u * t⁻¹; rw [he₂]; simp [mul_assoc]
  have hne₂ : e₂ x₀ ≠ e₂ y₀ := e₂.injective.ne hne
  have hprime₂ := cartPrime_of_holomorph_comp hBPS hSimple hNonab (isPreprimitive_map_permCongr e₂ hprim) hL₂ hR₂ hHol₂ hne₂
  let iso : symOrbGraph H x₀ y₀ hne ≃g symOrbGraph H₂ (e₂ x₀) (e₂ y₀) hne₂ :=
    ⟨e₂, fun {u v} => ⟨fun h => by
      rcases h with ⟨_, ⟨h, hh, rfl⟩, h0, h1⟩ | ⟨_, ⟨h, hh, rfl⟩, h0, h1⟩
      · exact Or.inl ⟨h, hh, e₂.injective (by simpa [permCongrHom, Equiv.permCongr_apply] using h0), e₂.injective (by simpa [permCongrHom, Equiv.permCongr_apply] using h1)⟩
      · exact Or.inr ⟨h, hh, e₂.injective (by simpa [permCongrHom, Equiv.permCongr_apply] using h0), e₂.injective (by simpa [permCongrHom, Equiv.permCongr_apply] using h1)⟩,
     fun h => by
      rcases h with ⟨h, hh, h0, h1⟩ | ⟨h, hh, h0, h1⟩
      · exact Or.inl ⟨permCongrHom e₂ h, ⟨h, hh, rfl⟩, by simp [permCongrHom, Equiv.permCongr_apply, h0], by simp [permCongrHom, Equiv.permCongr_apply, h1]⟩
      · exact Or.inr ⟨permCongrHom e₂ h, ⟨h, hh, rfl⟩, by simp [permCongrHom, Equiv.permCongr_apply, h0], by simp [permCongrHom, Equiv.permCongr_apply, h1]⟩⟩⟩
  exact ⟨hconn, hntD, fun β γ G₁ G₂ hβ hγ => ⟨fun eProd => (hprime₂.2.2 β γ G₁ G₂ hβ hγ).false (iso.symm.trans eProd)⟩⟩

/-- **Lemma A.6 (component form)**: for finite nonabelian simple `T`, `k ≥ 2`, and primitive
`sdSocle T k ≤ H ≤ sdTop T k`, every nontrivial symmetrized orbital graph of `H` on `DiagSpace T k`
is connected and Cartesian-prime. -/
theorem cartPrime_of_sd_comp (hBPS : BaddeleyPraegerSchneider2004)
    {T : Type} [Group T] [Fintype T] [DecidableEq T] (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x)
    {k : ℕ} (hk : 2 ≤ k) {H : Subgroup (Perm (DiagSpace T k))} (hprim : IsPreprimitive H (DiagSpace T k))
    (hSoc : sdSocle T k ≤ H) (hTop : H ≤ sdTop T k) {x₀ y₀ : DiagSpace T k} (hne : x₀ ≠ y₀) :
    IsPrimeGraph (symOrbGraph H x₀ y₀ hne) := by
  by_cases hPtrans : ∀ i j : Fin k, ∃ (s : Fin k → T) (α : T ≃* T) (τ : Perm (Fin k)), sdPerm s α τ ∈ H ∧ τ i = j
  · exact sd_cartPrime_of_trans_top hBPS hSimple hNonab hk hprim hSoc hTop hPtrans hne
  · have hk2 : k = 2 := by
      by_contra hne2; have hk3 : 3 ≤ k := by omega
      have hPprim := sd_prim_top_of_prim hk3 hTop hprim; apply hPtrans; intro i j
      obtain ⟨⟨τ, ⟨g, hgH, hπg⟩⟩, hτij⟩ := hPprim.toIsPretransitive.exists_smul_eq i j
      obtain ⟨s, α, τ', hge⟩ := g.2
      have hτeq : τ' = τ := by rw [← hπg, show g = ⟨sdPerm s α τ', ⟨s, α, τ', rfl⟩⟩ from Subtype.ext hge, sdTopProj_apply]
      exact ⟨s, α, τ, by rwa [← hτeq, ← hge], hτij⟩
    subst hk2
    refine sd_cartPrime_k2 hBPS hSimple hNonab hprim hSoc (fun g hg => ?_) hne
    obtain ⟨s, α, τ, rfl⟩ := hTop hg; by_cases hτ : τ = 1; · exact ⟨s, α, by rw [hτ]⟩
    exfalso; apply hPtrans; intro i j; by_cases hij : i = j
    · subst hij; exact ⟨1, MulEquiv.refl T, 1, by
        rw [show sdPerm (1 : Fin 2 → T) (MulEquiv.refl T) 1 = 1 from Equiv.ext fun q =>
          Quotient.inductionOn q fun _ => congrArg Quotient.mk'' (by ext u; simp)]; exact H.one_mem, rfl⟩
    · refine ⟨s, α, τ, hg, ?_⟩
      have hne0 : τ 0 ≠ 0 := fun h0 => hτ (Equiv.ext fun u => by
        fin_cases u; · exact h0
        · have h10 : τ 1 ≠ 0 := fun h => absurd (τ.injective (h.trans h0.symm)) (by decide)
          have hlt := (τ 1).2; have hne : (τ 1).1 ≠ 0 := fun h => h10 (Fin.ext h); exact Fin.ext (by change (τ 1).1 = 1; omega))
      have h0 : τ 0 = 1 := Fin.ext (by have := (τ 0).2; have : (τ 0).1 ≠ 0 := fun h => hne0 (Fin.ext h); change (τ 0).1 = 1; omega)
      have h1 : τ 1 = 0 := Fin.ext (by
        have h11 : τ 1 ≠ 1 := fun h => absurd (τ.injective (h.trans h0.symm)) (by decide)
        have := (τ 1).2; have : (τ 1).1 ≠ 1 := fun h => h11 (Fin.ext h); change (τ 1).1 = 0; omega)
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h0 | exact h1

/-- **Lemma A.6**: For primitive `GalLab f ℓ` of O'Nan–Scott type `CD`, every nontrivial
symmetrized component orbital graph on `DiagSpace T k` is connected and Cartesian-prime. -/
theorem cartPrime_of_cd (hPrimLit : PrimitiveLiterature) {f : ℤ[X]} {ℓ : Labelling f}
    (hprim : IsPrimitiveGal f) (hCD : IsCDType (GalLab f ℓ)) :
    ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T) (k l : ℕ),
      IsSimpleGroup T ∧ (∃ x y : T, x * y ≠ y * x) ∧ 2 ≤ k ∧ 2 ≤ l ∧
      ∃ ι : Fin f.natDegree ≃ (Fin l → DiagSpace T k),
        let G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
        baseGroup (sdSocle T k) l ≤ G' ∧ G' ≤ productGroup (sdTop T k) l ∧
        (∀ i j : Fin l, ∃ g ∈ G', ∃ τ : Perm (Fin l), ∃ σ : Fin l → Perm (DiagSpace T k),
          (∀ z c, g z (τ c) = σ c (z c)) ∧ τ i = j) ∧
        ∀ c : Fin l, IsPreprimitive (prodCompGroup G' c) (DiagSpace T k) ∧
          sdSocle T k ≤ prodCompGroup G' c ∧ prodCompGroup G' c ≤ sdTop T k ∧
          ∀ (x₀ y₀ : DiagSpace T k) (hne : x₀ ≠ y₀), IsPrimeGraph (symOrbGraph (prodCompGroup G' c) x₀ y₀ hne) := by
  obtain ⟨T, hGrp, hFin, hDec, k, l, hSimple, hNonab, hk2, hl2, ι, hBase, hTop, hTrans⟩ := hCD
  let _ := hGrp; let _ := hFin; let _ := hDec
  have hntT : Nontrivial T := let ⟨x, y, hxy⟩ := hNonab; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
  have hntD : Nontrivial (DiagSpace T k) := (Finite.one_lt_card_iff_nontrivial).1 (by
    rw [card_diagSpace T k (by omega)]
    exact one_lt_pow₀ (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial.2 hntT) (by omega))
  set G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
  refine ⟨T, hGrp, hFin, hDec, k, l, hSimple, hNonab, hk2, hl2, ι, hBase, hTop, hTrans, fun c => ?_⟩
  have hHc_prim := prodCompGroup_isPreprimitive_of_global (isPreprimitive_map_permCongr ι ((isPrimitiveGal_iff ℓ).1 hprim))
    (hTop.trans (productGroup_mono le_top l)) c
  have hHc_soc := le_prodCompGroup_of_baseGroup_le hBase c; have hHc_top := prodCompGroup_le_of_le_productGroup hTop c
  exact ⟨hHc_prim, hHc_soc, hHc_top, fun _ _ hne => cartPrime_of_sd_comp hPrimLit.bpsSocleInBase hSimple hNonab hk2 hHc_prim hHc_soc hHc_top hne⟩

end LemmaA6

/-! ## Section 5: Holomorph Power Bounds and CD-2 Unlinked Socle Certification -/

section BoundsAndCD2

theorem card_holomorphPerm_lt_cube (hKohl : KohlOutBound) {T : Type} [Group T] [Finite T]
    (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x) : Nat.card (holomorphPerm T) < Nat.card T ^ 3 := by
  obtain ⟨h60, hOut⟩ := card_out_mul_two_lt_card_T hKohl hSimple hNonab
  have : Finite (MulAut T) := Finite.of_injective (fun α : MulAut T => (α : T → T)) DFunLike.coe_injective
  have hle := Nat.card_le_card_of_surjective (fun p : T × MulAut T => (⟨⟨fun x => p.1 * p.2 x, fun x => p.2.symm (p.1⁻¹ * x),
      fun _ => by simp, fun _ => by simp⟩, ⟨p.1, p.2, fun _ => rfl⟩⟩ : holomorphPerm T))
    (fun ⟨_, s, α, hα⟩ => ⟨(s, α), Subtype.ext (Equiv.ext fun x => (hα x).symm)⟩)
  rw [Nat.card_prod] at hle
  have hInn_le : Nat.card (innAut T) ≤ Nat.card T :=
    Nat.card_le_card_of_surjective (fun t : T => (⟨innAutHom T t, ⟨t, rfl⟩⟩ : innAut T)) (fun ⟨_, t, rfl⟩ => ⟨t, rfl⟩)
  have h1 : Nat.card (MulAut T) < Nat.card T ^ 2 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (innAut T)]
    calc Nat.card (MulAut T ⧸ innAut T) * Nat.card (innAut T)
        ≤ Nat.card (MulAut T ⧸ innAut T) * Nat.card T := Nat.mul_le_mul_left _ hInn_le
      _ < Nat.card T * Nat.card T := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = Nat.card T ^ 2 := by ring
  have h2 : Nat.card T * Nat.card (MulAut T) < Nat.card T ^ 3 := (Nat.mul_lt_mul_of_pos_left h1 (by omega)).trans_eq (by ring)
  omega

theorem card_holomorph_pow_le_of_le_holomorph (hKohl : KohlOutBound) {T : Type} [Group T] [Finite T]
    (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x) {l : ℕ} (hl : 1 ≤ l)
    {H₁ : Subgroup (Perm T)} (hH₁ : H₁ ≤ holomorphPerm T) :
    Nat.card H₁ < Nat.card T ^ 3 ∧ Nat.card H₁ ^ l < (Nat.card T ^ l) ^ 3 ∧ 4 ^ l < Nat.card T ^ l := by
  obtain ⟨h60, -⟩ := card_out_mul_two_lt_card_T hKohl hSimple hNonab
  have h1 := (Subgroup.card_le_of_le hH₁).trans_lt (card_holomorphPerm_lt_cube hKohl hSimple hNonab)
  exact ⟨h1, (Nat.pow_lt_pow_left h1 (by omega)).trans_eq (by rw [← pow_mul, ← pow_mul, mul_comm]), Nat.pow_lt_pow_left (by omega) (by omega)⟩

/-- Order and exponent bounds for `TW` and `HC`: `|H_1| < m^3`, `|H_1|^l < n^3`, and `4^l < n`. -/
theorem card_holomorph_pow_le (hKohl : KohlOutBound) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} (htwhc : IsTWType G ∨ IsHCType G) :
    ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T) (l : ℕ), 2 ≤ l ∧ Fintype.card Ω = Nat.card T ^ l ∧
      ∃ ι : Ω ≃ (Fin l → T),
        let G' := G.map (permCongrHom ι).toMonoidHom
        G' ≤ productGroup (holomorphPerm T) l ∧
        ∀ c : Fin l, Nat.card (prodCompGroup G' c) < Nat.card T ^ 3 ∧
          Nat.card (prodCompGroup G' c) ^ l < Fintype.card Ω ^ 3 ∧ 4 ^ l < Fintype.card Ω := by
  have hcore : ∀ (T : Type) [Group T] [Fintype T] [DecidableEq T] (l : ℕ),
      IsSimpleGroup T → (∃ x y : T, x * y ≠ y * x) → 2 ≤ l → ∀ ι : Ω ≃ (Fin l → T),
      G.map (permCongrHom ι).toMonoidHom ≤ productGroup (holomorphPerm T) l →
      Fintype.card Ω = Nat.card T ^ l ∧
      ∀ c : Fin l, Nat.card (prodCompGroup (G.map (permCongrHom ι).toMonoidHom) c) < Nat.card T ^ 3 ∧
        Nat.card (prodCompGroup (G.map (permCongrHom ι).toMonoidHom) c) ^ l < Fintype.card Ω ^ 3 ∧ 4 ^ l < Fintype.card Ω :=
    fun T _ _ _ l hS hN hl ι hTop => by
      have hntT : Nontrivial T := let ⟨x, y, hxy⟩ := hN; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
      have hcardΩ : Fintype.card Ω = Nat.card T ^ l := by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr ι, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin l), Fintype.card_fin]
      exact ⟨hcardΩ, fun c => by simpa only [← hcardΩ] using card_holomorph_pow_le_of_le_holomorph hKohl hS hN (by omega : 1 ≤ l) (prodCompGroup_le_of_le_productGroup hTop c)⟩
  rcases htwhc with ⟨T, hGrp, hFin, hDec, r, hS, hN, hr2, ι, -, hTop, -⟩ | ⟨T, hGrp, hFin, hDec, r, hS, hN, hr2, ι, -, hTop, -⟩
  · let _ := hGrp; let _ := hFin; let _ := hDec; have ⟨hc, hb⟩ := hcore T r hS hN hr2 ι hTop; exact ⟨T, hGrp, hFin, hDec, r, hr2, hc, ι, hTop, hb⟩
  · let _ := hGrp; let _ := hFin; let _ := hDec; have ⟨hc, hb⟩ := hcore T r hS hN hr2 ι hTop; exact ⟨T, hGrp, hFin, hDec, r, hr2, hc, ι, hTop, hb⟩

private theorem sdTop_centralizer_sdSocle {T : Type*} [Group T] (hSimple : IsSimpleGroup T)
    (hNonab : ∃ x y : T, x * y ≠ y * x) {k : ℕ} (hk : 3 ≤ k) {g : Perm (DiagSpace T k)}
    (hg : g ∈ sdTop T k) (hcomm : ∀ s ∈ sdSocle T k, g * s = s * g) : g = 1 := by
  have hntT : Nontrivial T := let ⟨x, y, hxy⟩ := hNonab; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
  obtain ⟨s, α, τ, rfl⟩ := hg
  have hconj : ∀ t : Fin k → T, (fun i => s i * α (t (τ⁻¹ i)) * (s i)⁻¹) = t := fun t => by
    have hc : sdPerm s α τ * sdSocleEmb T k t = sdSocleEmb T k t * sdPerm s α τ := hcomm _ ⟨t, rfl⟩
    exact sdSocleEmb_injective hSimple hNonab (by omega) ((sdSocle_conj_sdPerm s α τ t).symm.trans (by rw [hc]; group))
  have hτ : τ = 1 := Equiv.ext fun i => by
    by_contra hne; obtain ⟨a, ha⟩ := exists_ne (1 : T)
    have h := congrFun (hconj (coordElem (τ⁻¹ i) a)) (τ⁻¹ i)
    have hτi : τ⁻¹ (τ⁻¹ i) ≠ τ⁻¹ i := fun e => hne (by
      have h1 := congrArg τ e; rw [perm_inv_apply_self, perm_inv_apply_self] at h1
      have h2 := congrArg τ h1; rw [perm_inv_apply_self] at h2; exact h2.symm)
    simp only [coordElem_apply_ne hτi, coordElem_apply_self, map_one, mul_one, mul_inv_cancel] at h; exact ha h.symm
  subst hτ
  have hαs : ∀ (i : Fin k) (a : T), s i * α a * (s i)⁻¹ = a := fun i a => by simpa [coordElem] using congrFun (hconj (coordElem i a)) i
  have hs_const : ∀ i j : Fin k, s i = s j := fun i j => by
    have hZ : (s j)⁻¹ * s i ∈ Subgroup.center T := Subgroup.mem_center_iff.2 fun a => by
      have hi := hαs i (α.symm a); have hj := hαs j (α.symm a); rw [MulEquiv.apply_symm_apply] at hi hj
      simpa [mul_assoc] using (congrArg (fun x => (s j)⁻¹ * x * s i) (hi.trans hj.symm)).symm
    rw [center_eq_bot_of_nonabelian_simple hSimple hNonab, Subgroup.mem_bot] at hZ; exact (eq_of_inv_mul_eq_one hZ).symm
  let i₀ : Fin k := ⟨0, by omega⟩
  have hα_eq : α = innAutHom T (s i₀)⁻¹ := MulEquiv.ext fun a => by simpa [innAutHom, mul_assoc] using congrArg (fun x => (s i₀)⁻¹ * x * s i₀) (hαs i₀ a)
  rw [hα_eq, show innAutHom T (s i₀)⁻¹ = 1 * innAutHom T (s i₀)⁻¹ by rw [one_mul], sdPerm_comp_innAut]
  ext q; induction q using Quotient.inductionOn with
  | h x => simp only [sdPerm_mk, Perm.one_apply]; congr 1; funext i; change s i * (s i₀)⁻¹ * x i = x i; rw [hs_const i i₀, mul_inv_cancel, one_mul]

private theorem sd_threshold_of_le_sdTop (hKohl : KohlOutBound) {T : Type} [Group T] [Finite T]
    (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x) {k : ℕ} (hk : 2 ≤ k)
    {H : Subgroup (Perm (DiagSpace T k))} (hTop : H ≤ sdTop T k) (hord : Nat.card (DiagSpace T k) ^ 4 < Nat.card H) :
    3 ≤ k ∧ 2 * Nat.card T < k ∧ 121 ≤ k := by
  obtain ⟨h60, hOut⟩ := card_out_mul_two_lt_card_T hKohl hSimple hNonab
  have hH_le := (Subgroup.card_le_of_le hTop).trans (card_sdTop_le T k)
  have hord' : Nat.card T ^ (4 * (k - 1)) < Nat.card H := by rwa [card_diagSpace T k (by omega), ← pow_mul, mul_comm (k - 1) 4] at hord
  have hlt_top : Nat.card H < Nat.card T ^ (k + 1) * Nat.factorial k :=
    hH_le.trans_lt (Nat.mul_lt_mul_of_pos_right (by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))) (Nat.factorial_pos k))
  have hk3 : 3 ≤ k := by
    by_contra h2; have hk2 : k = 2 := (by omega); subst hk2
    have hbound : Nat.card T ^ 2 * Nat.card (MulAut T ⧸ innAut T) * Nat.factorial 2 < Nat.card T ^ 3 := by
      rw [show Nat.factorial 2 = 2 by decide, mul_assoc, mul_comm (Nat.card (MulAut T ⧸ innAut T)) 2, pow_succ]
      exact Nat.mul_lt_mul_of_pos_left hOut (pow_pos (by omega : 0 < Nat.card T) 2)
    have ht34 : Nat.card T ^ 3 ≤ Nat.card T ^ (4 * (2 - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2tk : 2 * Nat.card T < k := by by_contra hle; push Not at hle; have := sd_k_le_two_T_order hk3 h60 hle; omega
  exact ⟨hk3, h2tk, by omega⟩

private theorem isSolvable_sdTop_quot_core (hKohl : KohlOutBound) {T : Type} [Group T] [Finite T]
    (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x) (k : ℕ) :
    letI : ((sdNormalCore T k).subgroupOf (sdTop T k)).Normal := sdNormalCore_normal_of_le_sdTop le_rfl
    Group.IsSolvable (sdTop T k ⧸ (sdNormalCore T k).subgroupOf (sdTop T k)) := by
  have : ((sdNormalCore T k).subgroupOf (sdTop T k)).Normal := sdNormalCore_normal_of_le_sdTop le_rfl
  have : Group.IsSolvable (MulAut T ⧸ innAut T) := (hKohl T hSimple hNonab).2.1
  let Q := sdTop T k ⧸ (sdNormalCore T k).subgroupOf (sdTop T k)
  let f : MulAut T × Perm (Fin k) →* Q :=
    { toFun := fun p => QuotientGroup.mk ⟨sdPerm 1 p.1 p.2, ⟨1, p.1, p.2, rfl⟩⟩
      map_one' := (QuotientGroup.eq_one_iff _).2 ⟨1, 1, (alternatingGroup _).one_mem, rfl⟩
      map_mul' := fun p₁ p₂ => by
        rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext
        change sdPerm 1 (p₁.1 * p₂.1) (p₁.2 * p₂.2) = sdPerm 1 p₁.1 p₁.2 * sdPerm 1 p₂.1 p₂.2
        rw [sdPerm_mul]; congr 1; funext i; simp }
  let K : Subgroup (MulAut T × Perm (Fin k)) := (innAut T).prod (alternatingGroup (Fin k))
  have : K.Normal := Subgroup.prod_normal (innAut T) (alternatingGroup (Fin k))
  have hK_le : K ≤ f.ker := fun ⟨α, τ⟩ ⟨⟨d, hd⟩, hτ⟩ => (QuotientGroup.eq_one_iff _).2 <| by
    change sdPerm 1 α τ ∈ sdNormalCore T k; change innAutHom T d = α at hd
    refine ⟨fun _ => d, τ, hτ, ?_⟩
    rw [← hd, show innAutHom T d = 1 * innAutHom T d by rw [one_mul], sdPerm_comp_innAut]; congr 1; funext _; simp
  have hsurj : Function.Surjective (QuotientGroup.lift K f hK_le) := fun q => by
    obtain ⟨⟨_, t, α, τ, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨QuotientGroup.mk (α, τ), ?_⟩
    change QuotientGroup.mk (⟨sdPerm 1 α τ, ⟨1, α, τ, rfl⟩⟩ : sdTop T k) = QuotientGroup.mk (⟨sdPerm t α τ, ⟨t, α, τ, rfl⟩⟩ : sdTop T k)
    rw [QuotientGroup.eq]; change (sdPerm 1 α τ)⁻¹ * sdPerm t α τ ∈ sdNormalCore T k
    rw [sdPerm_inv, sdPerm_mul]; simp only [inv_mul_cancel, inv_inv, MulEquiv.self_trans_symm]
    exact ⟨_, 1, (alternatingGroup _).one_mem, rfl⟩
  let g : (MulAut T × Perm (Fin k)) →* (MulAut T ⧸ innAut T) × ℤˣ := (QuotientGroup.mk' (innAut T)).prodMap Equiv.Perm.sign
  have hker : g.ker = K := by ext ⟨α, τ⟩; simp [g, K, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_prod, Equiv.Perm.mem_alternatingGroup]
  let eK : (MulAut T × Perm (Fin k)) ⧸ K ≃* (MulAut T × Perm (Fin k)) ⧸ g.ker := QuotientGroup.quotientMulEquivOfEq hker.symm
  have : Group.IsSolvable ((MulAut T × Perm (Fin k)) ⧸ K) :=
    isSolvable_of_inj ((QuotientGroup.kerLift g).comp eK.toMonoidHom) ((QuotientGroup.kerLift_injective g).comp eK.injective)
  exact Group.isSolvable_of_surjective hsurj

private theorem cd_base_inter_normal {T : Type} [Group T] {k l : ℕ}
    {G' : Subgroup (Perm (Fin l → DiagSpace T k))} (hTop : G' ≤ productGroup (sdTop T k) l)
    {N₀ : Subgroup G'} (hN₀_norm : N₀.Normal) {K : Subgroup (Perm (DiagSpace T k))}
    (hK : ∀ s α π₀, ∀ y ∈ K, sdPerm s α π₀ * y * (sdPerm s α π₀)⁻¹ ∈ K) :
    ((N₀.map G'.subtype ⊓ baseGroup K l).subgroupOf G').Normal :=
  ⟨fun n ⟨⟨n₀, hn₀, hneq⟩, hnK⟩ g =>
    ⟨⟨g * n₀ * g⁻¹, hN₀_norm.conj_mem n₀ hn₀ g, by rw [show n₀ = n from Subtype.ext hneq]⟩, by
      obtain ⟨σ, hσ, hσeq⟩ := mem_baseGroup.1 hnK; obtain ⟨τ, ρ, hρ, hf⟩ := hTop g.2
      refine mem_baseGroup.2 ⟨_, fun j => ?_, (baseHom_conj_productForm hf).symm.trans (by rw [hσeq]; rfl)⟩
      obtain ⟨s, α, π₀, hρj⟩ := hρ (τ⁻¹ j)
      rw [hρj]; exact hK s α π₀ _ (hσ _)⟩⟩

private theorem cd_minimalNormal_proj_socle
    {T : Type} [Group T] [Fintype T] [DecidableEq T] (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x)
    {k l : ℕ} (hk3 : 3 ≤ k) (hntD : Nontrivial (DiagSpace T k))
    {G' : Subgroup (Perm (Fin l → DiagSpace T k))} (hTop : G' ≤ productGroup (sdTop T k) l)
    (hCore : ∀ c : Fin l, sdNormalCore T k ≤ prodCompGroup G' c)
    {N₀ : Subgroup G'} (hN₀_min : IsMinimalNormal N₀) (hN₀_trans : IsPretransitive (N₀.map G'.subtype) (Fin l → DiagSpace T k))
    (hN₀_baseTop : N₀.map G'.subtype ≤ baseGroup (sdTop T k) l) :
    ∀ c : Fin l, ∀ s ∈ sdSocle T k, ∃ σ : Fin l → Perm (DiagSpace T k),
      (∀ j, σ j ∈ sdTop T k) ∧ baseHom (DiagSpace T k) l σ ∈ N₀.map G'.subtype ∧ σ c = s := fun c => by
  classical
  let toTop : N₀ →* (Fin l → sdTop T k) := (baseGroupEquivPi (sdTop T k)).toMonoidHom.comp
    (MonoidHom.codRestrict (G'.subtype.comp N₀.subtype) (baseGroup (sdTop T k) l) fun x => hN₀_baseTop ⟨x.1, x.2, rfl⟩)
  have htoTop_eval : ∀ x : N₀, baseHom (DiagSpace T k) l (fun j => (toTop x j).1) = x.1.1 := fun x =>
    congrArg Subtype.val ((baseGroupEquivPi (sdTop T k)).symm_apply_apply ⟨x.1.1, hN₀_baseTop ⟨x.1, x.2, rfl⟩⟩)
  let πc : Subgroup (Perm (DiagSpace T k)) := ((sdTop T k).subtype.comp ((Pi.evalMonoidHom (fun _ : Fin l => sdTop T k) c).comp toTop)).range
  have hπc_le_H : πc ≤ prodCompGroup G' c := by rintro _ ⟨x, rfl⟩; exact ⟨x.1.1, x.1.2, 1, fun j => (toTop x j).1, fun _ _ => by rw [← htoTop_eval x]; rfl, rfl, rfl⟩
  have hπc_norm : ∀ h ∈ prodCompGroup G' c, ∀ y ∈ πc, h * y * h⁻¹ ∈ πc := by
    rintro h ⟨g, hgG, τ, ρ, hf, hτc, rfl⟩ _ ⟨x, rfl⟩
    have hinv : τ⁻¹ c = c := by rw [Perm.inv_eq_iff_eq]; exact hτc.symm
    let gx : G' := ⟨g, hgG⟩ * x.1 * ⟨g, hgG⟩⁻¹
    have hconj : gx ∈ N₀ := hN₀_min.1.conj_mem x.1 x.2 ⟨g, hgG⟩
    refine ⟨⟨gx, hconj⟩, ?_⟩
    have hbe : baseHom (DiagSpace T k) l (fun j => ρ (τ⁻¹ j) * (toTop x (τ⁻¹ j)).1 * (ρ (τ⁻¹ j))⁻¹) = gx.1 := by
      rw [← baseHom_conj_productForm (σ := fun j => (toTop x j).1) hf, htoTop_eval x]; rfl
    have hev : (toTop ⟨gx, hconj⟩ c).1 = ρ (τ⁻¹ c) * (toTop x (τ⁻¹ c)).1 * (ρ (τ⁻¹ c))⁻¹ :=
      baseGroupEquivPi_eval (sdTop T k) ⟨gx.1, hN₀_baseTop ⟨gx, hconj, rfl⟩⟩ _ hbe c
    rw [hinv] at hev; exact hev
  have hπc_ne : πc ≠ ⊥ := fun hbot => by
    obtain ⟨u, v, huv⟩ := exists_pair_ne (DiagSpace T k)
    obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, hguv⟩ := hN₀_trans.exists_smul_eq (fun _ : Fin l => u) (fun _ : Fin l => v)
    have h1 : (toTop ⟨x, hx⟩ c).1 = 1 := Subgroup.mem_bot.1 (hbot ▸ (⟨⟨x, hx⟩, rfl⟩ : _ ∈ πc))
    have h2 := congrFun hguv c; change x.1 (fun _ => u) c = v at h2; rw [← htoTop_eval ⟨x, hx⟩, baseHom_apply, h1] at h2; exact huv h2
  have hHc_top := prodCompGroup_le_of_le_productGroup hTop c; have hHc_soc := (sdSocle_le_sdNormalCore T k).trans (hCore c)
  have hMinS := isMinimalNormal_sdSocle hSimple hNonab (by omega) hHc_soc hHc_top fun i j =>
    let ⟨τ, hτA, hτij⟩ := exists_threeCycle_map hk3 i j; ⟨1, MulEquiv.refl T, τ, hCore c ⟨1, τ, hτA, rfl⟩, hτij⟩
  let J : Subgroup (prodCompGroup G' c) := (πc ⊓ sdSocle T k).subgroupOf (prodCompGroup G' c)
  have hJ_norm : J.Normal := ⟨fun ⟨n, _⟩ ⟨hnπ, ⟨t, hnt⟩⟩ ⟨h, hhH⟩ =>
    ⟨hπc_norm h hhH n hnπ, by obtain ⟨s, α, τ, hheq⟩ := hHc_top hhH; change h * n * h⁻¹ ∈ sdSocle T k; rw [hheq, show n = sdSocleEmb T k t from hnt]; exact ⟨_, sdSocle_conj_sdPerm s α τ t⟩⟩⟩
  rcases hMinS.2.2 J hJ_norm (fun _ hx => hx.2) with hbot | htop
  · exfalso; apply hπc_ne; rw [eq_bot_iff]; intro y hy; rw [Subgroup.mem_bot]
    refine sdTop_centralizer_sdSocle hSimple hNonab hk3 (hHc_top (hπc_le_H hy)) fun s hs => ?_
    have hcomm_S : y * s * y⁻¹ * s⁻¹ ∈ sdSocle T k := by
      obtain ⟨t₀, α₀, τ₀, hytop⟩ := hHc_top (hπc_le_H hy); obtain ⟨t, rfl⟩ := hs
      exact (sdSocle T k).mul_mem (by rw [hytop]; exact ⟨_, sdSocle_conj_sdPerm t₀ α₀ τ₀ t⟩) ((sdSocle T k).inv_mem ⟨t, rfl⟩)
    have hcomm_π : y * s * y⁻¹ * s⁻¹ ∈ πc := by rw [show y * s * y⁻¹ * s⁻¹ = y * (s * y⁻¹ * s⁻¹) by group]; exact πc.mul_mem hy (hπc_norm s (hHc_soc hs) y⁻¹ (πc.inv_mem hy))
    have hmemJ : (⟨y * s * y⁻¹ * s⁻¹, hπc_le_H hcomm_π⟩ : prodCompGroup G' c) ∈ J := ⟨hcomm_π, hcomm_S⟩
    rw [hbot, Subgroup.mem_bot] at hmemJ
    have hcomm1 : y * s * y⁻¹ * s⁻¹ = 1 := congrArg Subtype.val hmemJ
    calc y * s = (y * s * y⁻¹ * s⁻¹) * s * y := by group
      _ = s * y := by rw [hcomm1, one_mul]
  · intro s hs; obtain ⟨x, hx⟩ := (htop.symm ▸ hs : (⟨s, hHc_soc hs⟩ : prodCompGroup G' c) ∈ J).1
    exact ⟨fun j => (toTop x j).1, fun j => (toTop x j).2, by rw [htoTop_eval x]; exact ⟨x.1, x.2, rfl⟩, hx⟩

private theorem cd_minimalNormal_le_baseCore (hKohl : KohlOutBound)
    {T : Type} [Group T] [Fintype T] [DecidableEq T] (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x)
    {k l : ℕ} (hk3 : 3 ≤ k) (_hntD : Nontrivial (DiagSpace T k))
    {G' : Subgroup (Perm (Fin l → DiagSpace T k))} (hTop : G' ≤ productGroup (sdTop T k) l) (c₀ : Fin l)
    {N₀ : Subgroup G'} (hN₀_min : IsMinimalNormal N₀)
    (hN₀_baseTop : N₀.map G'.subtype ≤ baseGroup (sdTop T k) l)
    (hN₀_proj_soc : ∀ c : Fin l, ∀ s ∈ sdSocle T k, ∃ σ : Fin l → Perm (DiagSpace T k),
      (∀ j, σ j ∈ sdTop T k) ∧ baseHom (DiagSpace T k) l σ ∈ N₀.map G'.subtype ∧ σ c = s) :
    N₀.map G'.subtype ≤ baseGroup (sdNormalCore T k) l := by
  classical
  let toTop : N₀ →* (Fin l → sdTop T k) := (baseGroupEquivPi (sdTop T k)).toMonoidHom.comp
    (MonoidHom.codRestrict (G'.subtype.comp N₀.subtype) (baseGroup (sdTop T k) l) fun x => hN₀_baseTop ⟨x.1, x.2, rfl⟩)
  have htoTop_eval : ∀ x : N₀, baseHom (DiagSpace T k) l (fun j => (toTop x j).1) = x.1.1 := fun x =>
    congrArg Subtype.val ((baseGroupEquivPi (sdTop T k)).symm_apply_apply ⟨x.1.1, hN₀_baseTop ⟨x.1, x.2, rfl⟩⟩)
  let N' : Subgroup G' := (N₀.map G'.subtype ⊓ baseGroup (sdNormalCore T k) l).subgroupOf G'
  have hN'_norm : N'.Normal := cd_base_inter_normal hTop hN₀_min.1 (fun s α π₀ _ hy => sdPerm_conj_sdNormalCore s α π₀ hy)
  rcases hN₀_min.2.2 N' hN'_norm (fun _ ⟨⟨_, hy, hyx⟩, _⟩ => by rwa [← Subtype.ext hyx]) with hbot | htop
  · exfalso
    have : ((sdNormalCore T k).subgroupOf (sdTop T k)).Normal := sdNormalCore_normal_of_le_sdTop le_rfl
    have := isSolvable_sdTop_quot_core hKohl hSimple hNonab k
    have := isSolvable_pi_fin (A := sdTop T k ⧸ (sdNormalCore T k).subgroupOf (sdTop T k)) l
    let ψ : N₀ →* (Fin l → sdTop T k ⧸ (sdNormalCore T k).subgroupOf (sdTop T k)) :=
      ⟨⟨fun x j => QuotientGroup.mk (toTop x j), funext fun _ => by simp⟩, fun _ _ => funext fun _ => by simp⟩
    have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_one ψ).2 fun x hx => by
      have hxN' : x.1 ∈ N' := ⟨⟨x.1, x.2, rfl⟩, mem_baseGroup.2 ⟨fun j => (toTop x j).1, fun j => (QuotientGroup.eq_one_iff (toTop x j)).1 (congrFun hx j), htoTop_eval x⟩⟩
      rw [hbot, Subgroup.mem_bot] at hxN'; exact Subtype.ext hxN'
    have : Group.IsSolvable N₀ := isSolvable_of_inj ψ hψ_inj
    let proj₀ : N₀ →* Perm (DiagSpace T k) := (sdTop T k).subtype.comp ((Pi.evalMonoidHom (fun _ : Fin l => sdTop T k) c₀).comp toTop)
    have : Group.IsSolvable proj₀.range := Group.isSolvable_of_surjective proj₀.rangeRestrict_surjective
    have hmem_proj : ∀ s ∈ sdSocle T k, s ∈ proj₀.range := fun s hs => by
      obtain ⟨σ, _, ⟨x, hxN, hxeq⟩, hσc⟩ := hN₀_proj_soc c₀ s hs
      refine ⟨⟨x, hxN⟩, ?_⟩
      change ((baseGroupEquivPi (sdTop T k) ⟨x.1, hN₀_baseTop ⟨x, hxN, rfl⟩⟩) c₀).1 = s
      rw [baseGroupEquivPi_eval (sdTop T k) _ σ hxeq.symm c₀, hσc]
    let embT : T →* proj₀.range := ⟨⟨fun a => ⟨sdSocleEmb T k (coordElem ⟨0, by omega⟩ a), hmem_proj _ ⟨_, rfl⟩⟩,
      Subtype.ext (by change sdSocleEmb T k (coordElem ⟨0, by omega⟩ 1) = 1; rw [coordElem_one]; exact map_one (sdSocleEmb T k))⟩,
      fun _ _ => Subtype.ext (by simp [← coordElem_mul, map_mul])⟩
    obtain ⟨n, hn⟩ := isSolvable_of_inj embT fun a b h => by
      simpa [coordElem] using congrFun (sdSocleEmb_injective hSimple hNonab (by omega) (congrArg Subtype.val h)) ⟨0, by omega⟩
    have hder : ∀ m, Subgroup.derivedSeries T m = ⊤ := fun m => by
      induction m with | zero => exact Subgroup.derivedSeries_zero T | succ m ih => rw [Subgroup.derivedSeries_succ, ih, commutator_top_eq_top hNonab]
    obtain ⟨a, ha⟩ := exists_ne (1 : T); exact ha (Subgroup.mem_bot.1 ((hder n ▸ hn) ▸ Subgroup.mem_top a))
  · rintro _ ⟨x, hxN, rfl⟩; exact (htop.symm ▸ hxN).2

private theorem cd_phiA_surj
    {T : Type} [Group T] [Fintype T] [DecidableEq T] [Nontrivial T] {k l : ℕ} (hk5 : 5 ≤ k) (hntD : Nontrivial (DiagSpace T k))
    {G' : Subgroup (Perm (Fin l → DiagSpace T k))} (hTop : G' ≤ productGroup (sdTop T k) l)
    (htop_tr : ∀ i j : Fin l, ∃ g ∈ G', ∃ τ : Perm (Fin l), ∃ σ : Fin l → Perm (DiagSpace T k), (∀ z u, g z (τ u) = σ u (z u)) ∧ τ i = j)
    (hCore : ∀ c : Fin l, sdNormalCore T k ≤ prodCompGroup G' c)
    {N₀ : Subgroup G'} (hN₀_min : IsMinimalNormal N₀) (hN₀_baseTop : N₀.map G'.subtype ≤ baseGroup (sdTop T k) l)
    (φA : N₀ →* (Fin l → alternatingGroup (Fin k))) (hφA_inj : Function.Injective φA)
    (hφA_val : ∀ (x : N₀) j, (φA x j).1 = sdTopProj T k (by omega) ((baseGroupEquivPi (sdTop T k) ⟨x.1.1, hN₀_baseTop ⟨x.1, x.2, rfl⟩⟩) j)) :
    ∀ j : Fin l, ∀ a : alternatingGroup (Fin k), ∃ m ∈ φA.range, m j = a := by
  classical
  have hk3 : 3 ≤ k := by omega
  have : IsSimpleGroup (alternatingGroup (Fin k)) := alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
  let toTop : N₀ →* (Fin l → sdTop T k) := (baseGroupEquivPi (sdTop T k)).toMonoidHom.comp
    (MonoidHom.codRestrict (G'.subtype.comp N₀.subtype) (baseGroup (sdTop T k) l) fun x => hN₀_baseTop ⟨x.1, x.2, rfl⟩)
  have htoTop_eval : ∀ x : N₀, baseHom (DiagSpace T k) l (fun j => (toTop x j).1) = x.1.1 := fun x =>
    congrArg Subtype.val ((baseGroupEquivPi (sdTop T k)).symm_apply_apply ⟨x.1.1, hN₀_baseTop ⟨x.1, x.2, rfl⟩⟩)
  have hconj_top : ∀ {g : G'} {τ : Perm (Fin l)} {ρ : Fin l → Perm (DiagSpace T k)}, (∀ z i, g.1 z (τ i) = ρ i (z i)) →
      ∀ (x : N₀) (j : Fin l), (toTop ⟨g * x.1 * g⁻¹, hN₀_min.1.conj_mem x.1 x.2 g⟩ j).1 = ρ (τ⁻¹ j) * (toTop x (τ⁻¹ j)).1 * (ρ (τ⁻¹ j))⁻¹ :=
    fun {g τ ρ} hf x j => by
      have hbe : baseHom (DiagSpace T k) l (fun u => ρ (τ⁻¹ u) * (toTop x (τ⁻¹ u)).1 * (ρ (τ⁻¹ u))⁻¹) = (g * x.1 * g⁻¹).1 := by
        rw [← baseHom_conj_productForm (σ := fun u => (toTop x u).1) hf, htoTop_eval x]; rfl
      exact baseGroupEquivPi_eval (sdTop T k)
        ⟨(g * x.1 * g⁻¹).1, hN₀_baseTop ⟨g * x.1 * g⁻¹, hN₀_min.1.conj_mem x.1 x.2 g, rfl⟩⟩ _ hbe j
  let evA (j : Fin l) : (Fin l → alternatingGroup (Fin k)) →* alternatingGroup (Fin k) :=
    Pi.evalMonoidHom (fun _ : Fin l => alternatingGroup (Fin k)) j
  have hnormA : ∀ j, (φA.range.map (evA j)).Normal := fun j => ⟨fun a ha b => by
    rcases ha with ⟨_, ⟨x, rfl⟩, rfl⟩; obtain ⟨g, hgG, τ, σ, hf, hτj, hσj⟩ := hCore j ⟨1, b.1, b.2, rfl⟩
    have hinv : τ⁻¹ j = j := by rw [Perm.inv_eq_iff_eq]; exact hτj.symm
    have hconj := hN₀_min.1.conj_mem x.1 x.2 ⟨g, hgG⟩
    have heq : toTop ⟨_, hconj⟩ j = ⟨σ j, hσj ▸ sdNormalCore_le_sdTop T k ⟨1, b.1, b.2, rfl⟩⟩ * toTop x j * ⟨σ j, hσj ▸ sdNormalCore_le_sdTop T k ⟨1, b.1, b.2, rfl⟩⟩⁻¹ := by
      apply Subtype.ext; have h1 := hconj_top (g := ⟨g, hgG⟩) hf x j; rw [hinv] at h1; exact h1
    refine ⟨φA ⟨_, hconj⟩, ⟨_, rfl⟩, Subtype.ext ?_⟩
    change (φA ⟨_, hconj⟩ j).1 = b.1 * (φA x j).1 * b.1⁻¹
    rw [hφA_val ⟨_, hconj⟩ j, hφA_val x j]
    change sdTopProj T k hk3 (toTop ⟨_, hconj⟩ j) = b.1 * sdTopProj T k hk3 (toTop x j) * b.1⁻¹
    rw [heq, map_mul, map_mul, map_inv, show sdTopProj T k hk3 ⟨σ j, _⟩ = b.1 by
      rw [show (⟨σ j, _⟩ : sdTop T k) = ⟨sdPerm 1 (MulEquiv.refl T) b.1, ⟨1, MulEquiv.refl T, b.1, rfl⟩⟩ from Subtype.ext hσj, sdTopProj_apply]]⟩
  obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀, φA.range.map (evA j₀) ≠ ⊥ := by
    by_contra hall; push Not at hall; apply hN₀_min.2.1; rw [eq_bot_iff]; intro x hx
    have h1 : φA ⟨x, hx⟩ = 1 := funext fun j =>
      Subgroup.mem_bot.1 ((hall j) ▸ (⟨φA ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩ : φA ⟨x, hx⟩ j ∈ φA.range.map (evA j)))
    exact Subgroup.mem_bot.2 (congrArg Subtype.val (hφA_inj (h1.trans (map_one φA).symm)))
  have hj₀_top := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (φA.range.map (evA j₀))).resolve_left hj₀_ne
  intro j a
  have hj_top : φA.range.map (evA j) = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (φA.range.map (evA j))).resolve_left fun hbot => by
      obtain ⟨b, hb⟩ := exists_ne (1 : alternatingGroup (Fin k))
      obtain ⟨_, ⟨x, rfl⟩, hx0⟩ := hj₀_top.symm ▸ Subgroup.mem_top b
      obtain ⟨g, hgG, τ, σ, hf, hτ⟩ := htop_tr j₀ j
      obtain ⟨τ', σ', hσ', hf'⟩ := hTop hgG; obtain ⟨rfl, rfl⟩ := productForm_unique hf hf'
      have hinv : τ⁻¹ j = j₀ := by rw [← hτ]; exact τ.left_inv j₀
      have hconj := hN₀_min.1.conj_mem x.1 x.2 ⟨g, hgG⟩
      have heq : toTop ⟨_, hconj⟩ j = ⟨σ j₀, hσ' j₀⟩ * toTop x j₀ * ⟨σ j₀, hσ' j₀⟩⁻¹ := by
        apply Subtype.ext; have h1 := hconj_top (g := ⟨g, hgG⟩) hf x j; rw [hinv] at h1; exact h1
      have hm : φA ⟨_, hconj⟩ j ∈ (⊥ : Subgroup (alternatingGroup (Fin k))) :=
        hbot ▸ (⟨φA ⟨_, hconj⟩, ⟨_, rfl⟩, rfl⟩ : φA ⟨_, hconj⟩ j ∈ φA.range.map (evA j))
      rw [Subgroup.mem_bot] at hm
      have h1' : sdTopProj T k hk3 (toTop ⟨_, hconj⟩ j) = 1 :=
        (hφA_val ⟨_, hconj⟩ j).symm.trans (congrArg Subtype.val hm)
      rw [heq, map_mul, map_mul, map_inv] at h1'
      have h0' := congrArg (fun p => (sdTopProj T k hk3 ⟨σ j₀, hσ' j₀⟩)⁻¹ * p * sdTopProj T k hk3 ⟨σ j₀, hσ' j₀⟩) h1'
      simp only [mul_assoc, inv_mul_cancel_left, mul_one, inv_mul_cancel] at h0'
      have hxb : (φA x j₀).1 = b.1 := congrArg Subtype.val hx0
      rw [hφA_val x j₀] at hxb; exact hb (Subtype.ext (hxb.symm.trans h0'))
  exact Subgroup.mem_map.1 (hj_top.symm ▸ Subgroup.mem_top a)

private theorem cd_minimalNormal_le_baseSocle
    {T : Type} [Group T] [Fintype T] [DecidableEq T] (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x)
    {k l : ℕ} (hk121 : 121 ≤ k) (h2tk : 2 * Nat.card T < k) (hntD : Nontrivial (DiagSpace T k))
    {G' : Subgroup (Perm (Fin l → DiagSpace T k))} (hTop : G' ≤ productGroup (sdTop T k) l) (c₀ : Fin l)
    (htop_tr : ∀ i j : Fin l, ∃ g ∈ G', ∃ τ : Perm (Fin l), ∃ σ : Fin l → Perm (DiagSpace T k), (∀ z u, g z (τ u) = σ u (z u)) ∧ τ i = j)
    (hCore : ∀ c : Fin l, sdNormalCore T k ≤ prodCompGroup G' c)
    {N₀ : Subgroup G'} (hN₀_min : IsMinimalNormal N₀)
    (hN₀_baseTop : N₀.map G'.subtype ≤ baseGroup (sdTop T k) l)
    (hN₀_proj_soc : ∀ c : Fin l, ∀ s ∈ sdSocle T k, ∃ σ : Fin l → Perm (DiagSpace T k),
      (∀ j, σ j ∈ sdTop T k) ∧ baseHom (DiagSpace T k) l σ ∈ N₀.map G'.subtype ∧ σ c = s)
    (hN₀_baseCore : N₀.map G'.subtype ≤ baseGroup (sdNormalCore T k) l) :
    N₀.map G'.subtype ≤ baseGroup (sdSocle T k) l := by
  classical
  have : Nontrivial T := let ⟨x, y, hxy⟩ := hNonab; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
  have hk3 : 3 ≤ k := by omega
  let toTop : N₀ →* (Fin l → sdTop T k) := (baseGroupEquivPi (sdTop T k)).toMonoidHom.comp
    (MonoidHom.codRestrict (G'.subtype.comp N₀.subtype) (baseGroup (sdTop T k) l) fun x => hN₀_baseTop ⟨x.1, x.2, rfl⟩)
  have htoTop_eval : ∀ x : N₀, baseHom (DiagSpace T k) l (fun j => (toTop x j).1) = x.1.1 := fun x =>
    congrArg Subtype.val ((baseGroupEquivPi (sdTop T k)).symm_apply_apply ⟨x.1.1, hN₀_baseTop ⟨x.1, x.2, rfl⟩⟩)
  let K₀ : Subgroup G' := (N₀.map G'.subtype ⊓ baseGroup (sdSocle T k) l).subgroupOf G'
  have hK₀_norm : K₀.Normal := cd_base_inter_normal hTop hN₀_min.1 (fun s α π₀ _ ⟨t, ht⟩ => ht ▸ ⟨_, sdSocle_conj_sdPerm s α π₀ t⟩)
  rcases hN₀_min.2.2 K₀ hK₀_norm (fun _ ⟨⟨_, hy, hyx⟩, _⟩ => by rwa [← Subtype.ext hyx]) with hbot | htop
  · exfalso
    have htoCore : ∀ (x : N₀) j, (toTop x j).1 ∈ sdNormalCore T k := fun x j => by
      obtain ⟨σ, hσ, hσeq⟩ := mem_baseGroup.1 (hN₀_baseCore ⟨x.1, x.2, rfl⟩)
      change ((baseGroupEquivPi (sdTop T k)) ⟨x.1.1, hN₀_baseTop ⟨x.1, x.2, rfl⟩⟩ j).1 ∈ sdNormalCore T k
      rw [baseGroupEquivPi_eval (sdTop T k) ⟨x.1.1, hN₀_baseTop ⟨x.1, x.2, rfl⟩⟩ σ hσeq j]; exact hσ j
    let φA : N₀ →* (Fin l → alternatingGroup (Fin k)) :=
      ⟨⟨fun x j => ⟨sdTopProj T k hk3 (toTop x j), by
          obtain ⟨t, τ, hτA, hge⟩ := htoCore x j
          rwa [show toTop x j = ⟨sdPerm t (MulEquiv.refl T) τ, ⟨t, MulEquiv.refl T, τ, rfl⟩⟩ from Subtype.ext hge, sdTopProj_apply]⟩,
        funext fun _ => Subtype.ext (by simp)⟩, fun _ _ => funext fun _ => Subtype.ext (by simp)⟩
    have hφA_inj : Function.Injective φA := (injective_iff_map_eq_one φA).2 fun x hx => by
      have hxK : x.1 ∈ K₀ := ⟨⟨x.1, x.2, rfl⟩, mem_baseGroup.2 ⟨fun j => (toTop x j).1, fun j => by
        obtain ⟨t, τ, -, hge⟩ := htoCore x j
        have hτ1 : τ = 1 := by
          have h1 : sdTopProj T k hk3 (toTop x j) = 1 := congrArg Subtype.val (congrFun hx j)
          rwa [show toTop x j = ⟨sdPerm t (MulEquiv.refl T) τ, ⟨t, MulEquiv.refl T, τ, rfl⟩⟩ from Subtype.ext hge, sdTopProj_apply] at h1
        exact ⟨t, hτ1 ▸ hge⟩, htoTop_eval x⟩⟩
      rw [hbot, Subgroup.mem_bot] at hxK; exact Subtype.ext hxK
    have : IsSimpleGroup (alternatingGroup (Fin k)) := alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    have hA_nonab := alternatingGroup_nonabelian (k := k) (by omega)
    have hφA_surj := cd_phiA_surj (by omega) hntD hTop htop_tr hCore hN₀_min hN₀_baseTop φA hφA_inj (fun _ _ => rfl)
    obtain ⟨rep, φL, _, hrep_rep, hmem_str⟩ := subdirect_structure hA_nonab φA.range hφA_surj
    let S := {j : Fin l // rep j = j}
    let eSA : (S → alternatingGroup (Fin k)) ≃* N₀ :=
      (subdirectEquivReps φA.range rep φL hrep_rep hφA_surj hmem_str).symm.trans
        (MulEquiv.ofBijective φA.rangeRestrict ⟨fun _ _ h => hφA_inj (congrArg Subtype.val h), φA.rangeRestrict_surjective⟩).symm
    let ψ₀ : (S → alternatingGroup (Fin k)) →* Perm (DiagSpace T k) :=
      ((sdTop T k).subtype.comp ((Pi.evalMonoidHom (fun _ : Fin l => sdTop T k) c₀).comp toTop)).comp eSA.toMonoidHom
    let U : Subgroup (S → alternatingGroup (Fin k)) := (sdSocle T k).comap ψ₀
    have hU_norm : U.Normal := ⟨fun u hu g => by
      change ψ₀ (g * u * g⁻¹) ∈ sdSocle T k; rw [map_mul, map_mul, map_inv]
      obtain ⟨s, ρ, -, hge⟩ := htoCore (eSA g) c₀; obtain ⟨t, htu⟩ := hu
      rw [show ψ₀ g = sdPerm s (MulEquiv.refl T) ρ from hge, show ψ₀ u = sdSocleEmb T k t from htu]; exact ⟨_, sdSocle_conj_sdPerm s (MulEquiv.refl T) ρ t⟩⟩
    obtain ⟨s₀, hs₀U, hs₀K⟩ : ∃ s₀ : S, U.comap (MonoidHom.mulSingle (fun _ : S => alternatingGroup (Fin k)) s₀) = ⊤ ∧
        ψ₀.ker.comap (MonoidHom.mulSingle (fun _ : S => alternatingGroup (Fin k)) s₀) = ⊥ := by
      by_contra hall; push Not at hall
      have hU_le_ker : U ≤ ψ₀.ker := by
        rw [normal_pi_nonabelian_simple inferInstance hA_nonab U hU_norm, normal_pi_nonabelian_simple inferInstance hA_nonab ψ₀.ker ψ₀.normal_ker]
        intro u hu s _
        have := comap_single_normal hU_norm s; have := comap_single_normal ψ₀.normal_ker s
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (U.comap (MonoidHom.mulSingle (fun _ : S => alternatingGroup (Fin k)) s)) with hUb | hUt
        · have hus : u s ∈ U.comap (MonoidHom.mulSingle (fun _ : S => alternatingGroup (Fin k)) s) := hu s (Set.mem_univ s)
          rw [hUb, Subgroup.mem_bot] at hus
          change u s ∈ ψ₀.ker.comap (MonoidHom.mulSingle (fun _ : S => alternatingGroup (Fin k)) s)
          rw [hus]; exact Subgroup.one_mem _
        · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (ψ₀.ker.comap (MonoidHom.mulSingle (fun _ : S => alternatingGroup (Fin k)) s)) with hKb | hKt
          · exact absurd hKb (hall s hUt)
          · change u s ∈ ψ₀.ker.comap (MonoidHom.mulSingle (fun _ : S => alternatingGroup (Fin k)) s); rw [hKt]; exact Subgroup.mem_top _
      obtain ⟨a, ha⟩ := exists_ne (1 : T)
      obtain ⟨σ, _, ⟨x, hxN, hxeq⟩, hσc⟩ := hN₀_proj_soc c₀ (sdSocleEmb T k (coordElem ⟨0, by omega⟩ a)) ⟨_, rfl⟩
      have hx : (toTop ⟨x, hxN⟩ c₀).1 = sdSocleEmb T k (coordElem ⟨0, by omega⟩ a) := by
        change ((baseGroupEquivPi (sdTop T k) ⟨x.1, hN₀_baseTop ⟨x, hxN, rfl⟩⟩) c₀).1 = _
        rw [baseGroupEquivPi_eval (sdTop T k) _ σ hxeq.symm c₀, hσc]
      have huKer : ψ₀ (eSA.symm ⟨x, hxN⟩) = 1 := hU_le_ker (by change ψ₀ (eSA.symm ⟨x, hxN⟩) ∈ sdSocle T k; simp [ψ₀, hx]; exact ⟨_, rfl⟩)
      simp only [ψ₀, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at huKer
      exact ha (by simpa [coordElem] using congrFun (sdSocleEmb_injective hSimple hNonab (by omega) ((hx.symm.trans huKer).trans (map_one (sdSocleEmb T k)).symm)) ⟨0, by omega⟩)
    let fSoc : (Fin k → T) →* sdSocle T k :=
      ⟨⟨fun t => ⟨sdSocleEmb T k t, ⟨t, rfl⟩⟩, Subtype.ext (map_one _)⟩, fun _ _ => Subtype.ext (map_mul _ _ _)⟩
    let eSoc : (Fin k → T) ≃* sdSocle T k := MulEquiv.ofBijective fSoc
      ⟨fun _ _ h => sdSocleEmb_injective hSimple hNonab (by omega) (congrArg Subtype.val h),
       fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht.symm⟩⟩
    let fATk : alternatingGroup (Fin k) →* (Fin k → T) :=
      ⟨⟨fun a => eSoc.symm ⟨ψ₀ (Pi.mulSingle s₀ a),
          show a ∈ U.comap (MonoidHom.mulSingle (fun _ : S => alternatingGroup (Fin k)) s₀) by rw [hs₀U]; exact Subgroup.mem_top a⟩, by simp⟩,
       fun a b => by dsimp only; rw [← map_mul]; congr 1; apply Subtype.ext; change ψ₀ (Pi.mulSingle s₀ (a * b)) = ψ₀ (Pi.mulSingle s₀ a) * ψ₀ (Pi.mulSingle s₀ b); rw [← map_mul, Pi.mulSingle_mul]⟩
    have hfATk_inj : Function.Injective fATk := (injective_iff_map_eq_one fATk).2 fun a ha =>
      Subgroup.mem_bot.1 (hs₀K ▸ (by simpa [fATk] using congrArg (fun x => (eSoc x).1) ha : ψ₀ (Pi.mulSingle s₀ a) = 1))
    obtain ⟨a₀, ha₀⟩ := exists_ne (1 : alternatingGroup (Fin k))
    obtain ⟨j, hj⟩ : ∃ j, fATk a₀ j ≠ 1 := by by_contra hall; push Not at hall; exact ha₀ (hfATk_inj ((funext hall).trans (map_one fATk).symm))
    have hkerAT : ((Pi.evalMonoidHom (fun _ : Fin k => T) j).comp fATk).ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right fun htop =>
        hj (show a₀ ∈ ((Pi.evalMonoidHom (fun _ : Fin k => T) j).comp fATk).ker by rw [htop]; exact Subgroup.mem_top a₀)
    have hleAT := Nat.card_le_card_of_injective _ ((MonoidHom.ker_eq_bot_iff _).1 hkerAT)
    have hcardA := card_alternatingGroup_mul_two (k := k) (by omega)
    have hfact_gt : 2 * k < Nat.factorial k := by
      have hgen : ∀ n : ℕ, 5 ≤ n → 2 * n < Nat.factorial n := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => norm_num | succ m hm ih => rw [Nat.factorial_succ]; nlinarith [Nat.mul_lt_mul_of_pos_left ih (by omega : 0 < m + 1)]
      exact hgen k (by omega)
    omega
  · rintro _ ⟨x, hxN, rfl⟩; exact (htop.symm ▸ hxN).2

private theorem cd_unlinked_socle_from_minNormal
    {T : Type} [Group T] [Fintype T] [DecidableEq T] (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x)
    {k l : ℕ} (hk3 : 3 ≤ k) (hl : 2 ≤ l) (hntD : Nontrivial (DiagSpace T k))
    {G' : Subgroup (Perm (Fin l → DiagSpace T k))} (hTop : G' ≤ productGroup (sdTop T k) l) (c₀ : Fin l)
    (htop_tr : ∀ i j : Fin l, ∃ g ∈ G', ∃ τ : Perm (Fin l), ∃ σ : Fin l → Perm (DiagSpace T k), (∀ z u, g z (τ u) = σ u (z u)) ∧ τ i = j)
    (hCore : ∀ c : Fin l, sdNormalCore T k ≤ prodCompGroup G' c)
    {N₀ : Subgroup G'} (hN₀_min : IsMinimalNormal N₀) (hN₀_trans : IsPretransitive (N₀.map G'.subtype) (Fin l → DiagSpace T k))
    (hN₀_proj_soc : ∀ c : Fin l, ∀ s ∈ sdSocle T k, ∃ σ : Fin l → Perm (DiagSpace T k),
      (∀ j, σ j ∈ sdTop T k) ∧ baseHom (DiagSpace T k) l σ ∈ N₀.map G'.subtype ∧ σ c = s)
    (hN₀_baseSoc : N₀.map G'.subtype ≤ baseGroup (sdSocle T k) l) :
    baseGroup (sdSocle T k) l ≤ G' := by
  classical
  have hntT : Nontrivial T := let ⟨x, y, hxy⟩ := hNonab; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
  have hcardT2 : 2 ≤ Nat.card T := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial.2 hntT
  let embAll : (Fin l × Fin k → T) →* Perm (Fin l → DiagSpace T k) :=
    (baseHom (DiagSpace T k) l).comp ⟨⟨fun f c => sdSocleEmb T k (fun i => f (c, i)), funext fun _ => map_one _⟩,
      fun _ _ => funext fun _ => map_mul _ _ _⟩
  have hembAll_inj : Function.Injective embAll := fun _ _ h => funext fun ⟨c, i⟩ =>
    congrFun (sdSocleEmb_injective hSimple hNonab (by omega) (congrFun (baseHom_injective h) c)) i
  let M : Subgroup (Fin l × Fin k → T) := (N₀.map G'.subtype).comap embAll
  have hM_card : Nat.card T ^ ((k - 1) * l) ≤ Nat.card M := by
    have hbij : Function.Bijective (fun m : M => (⟨embAll m.1, m.2⟩ : N₀.map G'.subtype)) :=
      ⟨fun _ _ h => Subtype.ext (hembAll_inj (congrArg Subtype.val h)), fun ⟨_, hg⟩ => by
        obtain ⟨σ, hσ, rfl⟩ := mem_baseGroup.1 (hN₀_baseSoc hg); choose t ht using hσ
        have heq : embAll (fun p => t p.1 p.2) = baseHom (DiagSpace T k) l σ := by
          change baseHom (DiagSpace T k) l _ = baseHom (DiagSpace T k) l σ; congr 1; funext c; exact (ht c).symm
        exact ⟨⟨fun p => t p.1 p.2, by change embAll _ ∈ N₀.map G'.subtype; rwa [heq]⟩, Subtype.ext heq⟩⟩
    rw [Nat.card_congr (Equiv.ofBijective _ hbij)]
    have hle := Nat.card_le_card_of_surjective (fun g : N₀.map G'.subtype => g.1 (fun _ => ⟦1⟧))
      fun y => let ⟨g, hg⟩ := hN₀_trans.exists_smul_eq (fun _ => ⟦1⟧) y; ⟨g, hg⟩
    rwa [Nat.card_fun, card_diagSpace T k (by omega), Nat.card_eq_fintype_card (α := Fin l), Fintype.card_fin, ← pow_mul] at hle
  have hM_surj : ∀ p : Fin l × Fin k, ∀ a : T, ∃ m ∈ M, m p = a := fun ⟨c, i⟩ a => by
    obtain ⟨σ₀, -, hσ₀N, hσ₀c⟩ := hN₀_proj_soc c (sdSocleEmb T k (coordElem i a)) ⟨_, rfl⟩
    obtain ⟨σ, hσ, hσeq⟩ := mem_baseGroup.1 (hN₀_baseSoc hσ₀N); choose t ht using hσ
    have hσ_eq : σ = σ₀ := baseHom_injective hσeq
    have heq : embAll (fun p => t p.1 p.2) = baseHom (DiagSpace T k) l σ₀ := by
      rw [← hσeq]; change baseHom (DiagSpace T k) l _ = baseHom (DiagSpace T k) l σ; congr 1; funext j; exact (ht j).symm
    have htc : sdSocleEmb T k (t c) = sdSocleEmb T k (coordElem i a) := by
      change sdPerm (t c) (MulEquiv.refl T) 1 = _; rw [← ht c, hσ_eq, hσ₀c]
    exact ⟨fun p => t p.1 p.2, by change embAll _ ∈ N₀.map G'.subtype; rwa [heq],
      by simpa [coordElem] using congrFun (sdSocleEmb_injective hSimple hNonab (by omega) htc) i⟩
  obtain ⟨rep, φL, hrep_eq, hrep_rep, hmem_str⟩ := subdirect_structure hNonab M hM_surj
  have hG'_link : ∀ g ∈ G', ∃ π : Perm (Fin l × Fin k), (∀ p q, Linked M p q ↔ Linked M (π p) (π q)) ∧
      ∀ (τ : Perm (Fin l)) (σ : Fin l → Perm (DiagSpace T k)), (∀ z u, g z (τ u) = σ u (z u)) →
        ∀ c (s : Fin k → T) (α : T ≃* T) (ρ : Perm (Fin k)), σ c = sdPerm s α ρ → ∀ i, π (c, i) = (τ c, ρ i) := by
    intro g hgG; obtain ⟨τ, σ, hσ, hf⟩ := hTop hgG; choose s α ρ hσ_eq using hσ
    let π : Perm (Fin l × Fin k) := ⟨fun p => (τ p.1, ρ p.1 p.2), fun p => (τ⁻¹ p.1, (ρ (τ⁻¹ p.1))⁻¹ p.2), fun ⟨_, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩
    have hfwd : ∀ p q, Linked M p q → Linked M (π p) (π q) := fun ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ ⟨ψ, hψ⟩ => by
      let φ₁ : T ≃* T := (α c₁).trans (innAutHom T (s c₁ (ρ c₁ i₁)))
      let φ₂ : T ≃* T := (α c₂).trans (innAutHom T (s c₂ (ρ c₂ i₂)))
      refine ⟨(φ₁.symm.trans ψ).trans φ₂, fun m ⟨n, hnN, hneq⟩ => ?_⟩
      let m' : Fin l × Fin k → T := fun p => (α p.1).symm ((s p.1 (ρ p.1 p.2))⁻¹ * m (π p) * s p.1 (ρ p.1 p.2))
      have hm' : m' ∈ M := by
        have hconjN : g⁻¹ * n.1 * g ∈ N₀.map G'.subtype := by simpa using (⟨⟨g, hgG⟩⁻¹ * n * (⟨g, hgG⟩⁻¹)⁻¹, hN₀_min.1.conj_mem n hnN ⟨g, hgG⟩⁻¹, rfl⟩ : _ ∈ N₀.map G'.subtype)
        have heq : embAll m' = g⁻¹ * n.1 * g := by
          have h1 := baseHom_conj_productForm (σ := fun u => sdSocleEmb T k (fun i => m (u, i))) (productForm_inv hf)
          have hneq' : n.1 = baseHom (DiagSpace T k) l (fun u => sdSocleEmb T k (fun i => m (u, i))) := hneq
          rw [← hneq', inv_inv] at h1; rw [h1]; change baseHom (DiagSpace T k) l _ = baseHom (DiagSpace T k) l _; congr 1; funext c
          have hinv_eq : (σ c)⁻¹ * sdSocleEmb T k (fun i => m (τ c, i)) * ((σ c)⁻¹)⁻¹ =
              (sdPerm (s c) (α c) (ρ c))⁻¹ * sdSocleEmb T k (fun i => m (τ c, i)) * ((sdPerm (s c) (α c) (ρ c))⁻¹)⁻¹ := by rw [hσ_eq c]
          rw [inv_inv, show τ⁻¹ (τ c) = c from τ.symm_apply_apply c]
          refine Eq.trans ?_ (hinv_eq.trans (by rw [sdPerm_inv, sdSocle_conj_sdPerm])).symm
          change sdSocleEmb T k (fun i => m' (c, i)) = sdSocleEmb T k _
          congr 1; funext i; simp only [m', π, Equiv.coe_fn_mk, inv_inv, map_mul, map_inv, mul_assoc]
        change embAll m' ∈ N₀.map G'.subtype; rwa [heq]
      have hL : φ₂ (m' (c₂, i₂)) = m (π (c₂, i₂)) := by
        simp only [φ₂, m', MulEquiv.trans_apply, innAutHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulEquiv.apply_symm_apply]; group
      have hR : m' (c₁, i₁) = φ₁.symm (m (π (c₁, i₁))) := φ₁.injective (by
        rw [MulEquiv.apply_symm_apply]; simp only [φ₁, m', MulEquiv.trans_apply, innAutHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulEquiv.apply_symm_apply]; group)
      have h2 := congrArg φ₂ (hψ m' hm'); rw [hL, hR] at h2; exact h2
    refine ⟨π, fun p q => ⟨hfwd p q, fun h => ?_⟩, fun τ' σ' hf' c s' α' ρ' hσ' i => ?_⟩
    · have hiter : ∀ n x y, Linked M x y → Linked M ((π ^ n) x) ((π ^ n) y) := fun n => by
        induction n with | zero => intro x y hpq; simpa using hpq | succ n ih => intro x y hpq; simpa [pow_succ', Perm.mul_apply] using hfwd _ _ (ih x y hpq)
      have hfix : ∀ x, (π ^ (orderOf π - 1)) (π x) = x := fun x => by
        change ((π ^ (orderOf π - 1)) * π) x = x; rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos π), pow_orderOf_eq_one, Perm.one_apply]
      simpa only [hfix] using hiter (orderOf π - 1) (π p) (π q) h
    · obtain ⟨rfl, rfl⟩ := productForm_unique hf hf'; simp [π, sdPerm_eq_sdPerm_perm_eq hk3 ((hσ_eq c).symm.trans hσ')]
  let p₀ : Fin l × Fin k := (c₀, ⟨0, by omega⟩); let b := (Finset.univ.filter (Linked M p₀)).card
  have hclass_eq : ∀ p : Fin l × Fin k, (Finset.univ.filter (Linked M p)).card = b := fun ⟨c, i⟩ => by
    obtain ⟨g₁, hg₁, τ₁, σ₁, hf₁, hτ₁⟩ := htop_tr c₀ c; obtain ⟨π₁, hπ₁_l, hπ₁_s⟩ := hG'_link g₁ hg₁
    obtain ⟨τ₁', σ₁', hσ₁', hf₁'⟩ := hTop hg₁; obtain ⟨rfl, rfl⟩ := productForm_unique hf₁ hf₁'
    obtain ⟨s₁, α₁, ρ₁, hσ₁_eq⟩ := hσ₁' c₀; obtain ⟨ρ₂, hρ₂A, hρ₂_map⟩ := exists_threeCycle_map hk3 (ρ₁ ⟨0, by omega⟩) i
    obtain ⟨g₂, hg₂, τ₂, σ₂, hf₂, hτ₂, hσ₂⟩ := hCore c ⟨1, ρ₂, hρ₂A, rfl⟩
    obtain ⟨π₂, hπ₂_l, hπ₂_s⟩ := hG'_link g₂ hg₂; let π := π₂ * π₁
    have hπp : π p₀ = (c, i) := by
      have hp₁ := hπ₁_s τ₁ σ₁ hf₁ c₀ s₁ α₁ ρ₁ hσ₁_eq ⟨0, by omega⟩; rw [hτ₁] at hp₁
      have hp₂ := hπ₂_s τ₂ σ₂ hf₂ c 1 (MulEquiv.refl T) ρ₂ hσ₂ (ρ₁ ⟨0, by omega⟩); rw [hτ₂, hρ₂_map] at hp₂
      change π₂ (π₁ (c₀, ⟨0, by omega⟩)) = (c, i); rw [hp₁, hp₂]
    have hbij : (Finset.univ.filter (Linked M p₀)).map π.toEmbedding = Finset.univ.filter (Linked M (c, i)) := by
      ext q; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨x, hx, hxq⟩ => hxq ▸ hπp ▸ (hπ₂_l _ _).1 ((hπ₁_l p₀ x).1 hx),
        fun hq => ⟨π⁻¹ q, ((hπ₁_l p₀ (π⁻¹ q)).trans (hπ₂_l _ _)).2 (by
          change Linked M (π p₀) (π (π⁻¹ q)); rw [hπp, perm_inv_apply_self]; exact hq), perm_inv_apply_self π q⟩⟩
    rw [← hbij, Finset.card_map]
  let q := Fintype.card {p : Fin l × Fin k // rep p = p}
  have hM_eq_pow : Nat.card M = Nat.card T ^ q := by
    rw [Nat.card_congr (subdirectEquivReps M rep φL hrep_rep hM_surj hmem_str).toEquiv, Nat.card_fun,
      Nat.card_eq_fintype_card (α := {p : Fin l × Fin k // rep p = p})]
  have hbq : b * q = k * l := by
    have hsum : ∑ r : {p : Fin l × Fin k // rep p = p}, (Finset.univ.filter (fun p => rep p = r.1)).card = (Finset.univ : Finset (Fin l × Fin k)).card := by
      rw [← Finset.card_biUnion fun r₁ _ r₂ _ hne => Finset.disjoint_left.2 fun p h1 h2 => hne (Subtype.ext ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))]
      congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]; exact ⟨⟨rep p, hrep_rep p⟩, rfl⟩
    have heach : ∀ r : {p : Fin l × Fin k // rep p = p}, (Finset.univ.filter (fun p => rep p = r.1)).card = b := fun r => by
      rw [show Finset.univ.filter (fun p => rep p = r.1) = Finset.univ.filter (Linked M r.1) by ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hrep_eq, r.2, eq_comm], hclass_eq r.1]
    rw [Finset.sum_congr rfl (fun r _ => heach r), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm l k] at hsum
    exact hsum
  have hb_pos : 1 ≤ b := Finset.card_pos.2 ⟨p₀, Finset.mem_filter.2 ⟨Finset.mem_univ p₀, linked_refl M p₀⟩⟩
  have hq_ge : (k - 1) * l ≤ q := (Nat.pow_le_pow_iff_right (by omega : 1 < Nat.card T)).1 (hM_eq_pow ▸ hM_card)
  have hb1 : b = 1 := by
    by_contra hne; have hlt := cd_unlinked_socle hk3 (by omega : 1 ≤ l) (by omega : 2 ≤ b) ⟨q, hbq.symm⟩
    have hq_eq : k * l / b = q := by rw [← hbq, Nat.mul_div_cancel_left q (by omega)]
    omega
  have hM_top : M = ⊤ := Subgroup.eq_top_of_card_eq M (by
    rw [hM_eq_pow, show q = k * l by rw [hb1, one_mul] at hbq; exact hbq, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Fin l × Fin k), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm l k])
  intro g hg; obtain ⟨σ, hσ, rfl⟩ := mem_baseGroup.1 hg; choose t ht using hσ
  obtain ⟨x, -, hx⟩ := (hM_top.symm ▸ Subgroup.mem_top (fun p : Fin l × Fin k => t p.1 p.2) : _ ∈ M)
  rw [show baseHom (DiagSpace T k) l σ = embAll (fun p => t p.1 p.2) by
    change baseHom (DiagSpace T k) l σ = baseHom (DiagSpace T k) l _; congr 1; funext c; exact ht c, ← hx]
  exact x.2

/-- Soundness-grade CD-2 unlinked socle certification: for primitive `G' ≤ productGroup (sdTop T k) l`
with `|DiagSpace T k|^4 < |H_1|`, proves `121 ≤ k`, `2 * |T| < k`, `baseGroup (sdSocle T k) l ≤ G'`,
and `sdNormalCore T k ≤ prodCompGroup G' c` for every `c`. -/
theorem cd_unlinked_socle_of_le_prod_sdTop (hPrimLit : PrimitiveLiterature)
    {T : Type} [Group T] [Fintype T] [DecidableEq T] (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x)
    {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) {G' : Subgroup (Perm (Fin l → DiagSpace T k))}
    (hprim : IsPreprimitive G' (Fin l → DiagSpace T k)) (hTop : G' ≤ productGroup (sdTop T k) l)
    (c₀ : Fin l) (hord : Nat.card (DiagSpace T k) ^ 4 < Nat.card (prodCompGroup G' c₀)) :
    121 ≤ k ∧ 2 * Nat.card T < k ∧ baseGroup (sdSocle T k) l ≤ G' ∧ ∀ c : Fin l, sdNormalCore T k ≤ prodCompGroup G' c := by
  classical
  have hntT : Nontrivial T := let ⟨x, y, hxy⟩ := hNonab; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
  have hcardT2 : 2 ≤ Nat.card T := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial.2 hntT
  have hntD : Nontrivial (DiagSpace T k) := (Finite.one_lt_card_iff_nontrivial).1 (by
    rw [card_diagSpace T k (by omega)]; exact one_lt_pow₀ (by omega) (by omega))
  have hH₀_prim := prodCompGroup_isPreprimitive_of_global hprim (hTop.trans (productGroup_mono le_top l)) c₀
  have hH₀_top := prodCompGroup_le_of_le_productGroup hTop c₀
  obtain ⟨hk3, h2tk, hk121⟩ := sd_threshold_of_le_sdTop hPrimLit.kohl hSimple hNonab hk hH₀_top hord
  have hCore₀ := sd_auto_normal_of_primitive hPrimLit hSimple hNonab h2tk hH₀_top hH₀_prim hord
  have htop_tr := top_transitive_of_isPreprimitive (G := G') (fun g hg => mem_wreathProd.1 ((hTop.trans (productGroup_mono le_top l)) hg))
  have hCore : ∀ c : Fin l, sdNormalCore T k ≤ prodCompGroup G' c := fun c x hx => by
    obtain ⟨g, hgG, τ, σ, hf, hτ⟩ := htop_tr c₀ c
    obtain ⟨τ', σ', hσ', hf'⟩ := hTop hgG; obtain ⟨rfl, rfl⟩ := productForm_unique hf hf'
    obtain ⟨s₁, α₁, ρ₁, h1⟩ := (sdTop T k).inv_mem (hσ' c₀)
    obtain ⟨g₁, hg₁, τ₁, σ₁, hf₁, hτ₁, hσ₁⟩ := hCore₀ (show (σ c₀)⁻¹ * x * σ c₀ ∈ sdNormalCore T k by
      rw [show (σ c₀)⁻¹ * x * σ c₀ = sdPerm s₁ α₁ ρ₁ * x * (sdPerm s₁ α₁ ρ₁)⁻¹ by simp [← h1]]
      exact sdPerm_conj_sdNormalCore s₁ α₁ ρ₁ hx)
    have hinv : τ⁻¹ c = c₀ := by rw [← hτ]; exact τ.left_inv c₀
    exact ⟨g * g₁ * g⁻¹, G'.mul_mem (G'.mul_mem hgG hg₁) (G'.inv_mem hgG), τ * τ₁ * τ⁻¹, _,
      productForm_mul (productForm_mul hf hf₁) (productForm_inv hf), by simp [Perm.mul_apply, hinv, hτ₁, hτ], by simp [hinv, hτ₁, hσ₁, mul_assoc]⟩
  have hG'_nt : Nontrivial G' := by
    obtain ⟨a, ha⟩ := exists_ne (1 : T)
    obtain ⟨g, hgG, τ, σ, hf, _, hσc⟩ := hCore c₀ (sdSocle_le_sdNormalCore T k ⟨coordElem ⟨0, by omega⟩ a, rfl⟩)
    refine ⟨⟨⟨g, hgG⟩, 1, fun h => ?_⟩⟩
    have hg1 : g = 1 := congrArg Subtype.val h; rw [hg1] at hf
    have ⟨_, hσ1⟩ := productForm_unique hf (τ₂ := 1) (σ₂ := 1) (fun _ _ => rfl)
    exact ha (by simpa [coordElem] using congrFun (sdSocleEmb_injective hSimple hNonab hk ((hσc.symm.trans (congrFun hσ1 c₀)).trans (map_one (sdSocleEmb T k)).symm)) ⟨0, by omega⟩)
  obtain ⟨N₀, hN₀_min⟩ := exists_minimalNormal_of_nontrivial (G := G')
  have hN₀_trans := isPretransitive_of_minimalNormal hprim hN₀_min
  have hN₀_baseTop : N₀.map G'.subtype ≤ baseGroup (sdTop T k) l :=
    hPrimLit.bpsSocleInBase (DiagSpace T k) (sdTop T k) l G' (Fintype.one_lt_card_iff_nontrivial.2 hntD) hl hTop N₀ hN₀_min hN₀_trans
  have hN₀_proj_soc := cd_minimalNormal_proj_socle hSimple hNonab hk3 hntD hTop hCore hN₀_min hN₀_trans hN₀_baseTop
  have hN₀_baseCore := cd_minimalNormal_le_baseCore hPrimLit.kohl hSimple hNonab hk3 hntD hTop c₀ hN₀_min hN₀_baseTop hN₀_proj_soc
  have hN₀_baseSoc := cd_minimalNormal_le_baseSocle hSimple hNonab hk121 h2tk hntD hTop c₀ htop_tr hCore hN₀_min hN₀_baseTop hN₀_proj_soc hN₀_baseCore
  exact ⟨hk121, h2tk, cd_unlinked_socle_from_minNormal hSimple hNonab hk3 hl hntD hTop c₀ htop_tr hCore hN₀_min hN₀_trans hN₀_proj_soc hN₀_baseSoc, hCore⟩

/-- **CD-2 automatic unlinked socle certification (`cd_unlinked_socle_of_prim_cd2`)**:
for primitive `GalLab f ℓ` embedded in `productGroup (sdTop T k) l` (`2 ≤ k, 2 ≤ l`) with
`|DiagSpace T k|^4 < |H_1|`, proves `121 ≤ k`, `2 * |T| < k`, and
`baseGroup (sdSocle T k) l ≤ G'`. -/
theorem cd_unlinked_socle_of_prim_cd2 (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {ℓ : Labelling f} (hprim : IsPrimitiveGal f) (_hCD : IsCDType (GalLab f ℓ))
    {T : Type} [Group T] [Fintype T] [DecidableEq T] {k l : ℕ}
    (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (ι : Fin f.natDegree ≃ (Fin l → DiagSpace T k))
    (hTop : (GalLab f ℓ).map (permCongrHom ι).toMonoidHom ≤ productGroup (sdTop T k) l) (c₀ : Fin l)
    (hord : Nat.card (DiagSpace T k) ^ 4 < Nat.card (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c₀)) :
    121 ≤ k ∧ 2 * Nat.card T < k ∧ baseGroup (sdSocle T k) l ≤ (GalLab f ℓ).map (permCongrHom ι).toMonoidHom :=
  let hres := cd_unlinked_socle_of_le_prod_sdTop hPrimLit hSimple hNonab hk hl
    (isPreprimitive_map_permCongr ι ((isPrimitiveGal_iff ℓ).1 hprim)) hTop c₀ hord
  ⟨hres.1, hres.2.1, hres.2.2.1⟩

end BoundsAndCD2

end

end GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

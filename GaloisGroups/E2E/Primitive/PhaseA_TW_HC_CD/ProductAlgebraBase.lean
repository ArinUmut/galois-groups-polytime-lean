import Mathlib
import GaloisGroups.E2E.Primitive.CartProdCore
import GaloisGroups.E2E.Primitive.PhaseA_SD.DiagonalCore
import GaloisGroups.E2E.Primitive.LiteratureExt

/-!
# Algebraic Foundations for Product-Action Types (`TW`, `HC`, `CD`, and `PA`)

Tier 0 algebraic core for `PhaseA_TW_HC_CD` and `PhaseB_PA_Cameron_F1`:
1. Computable `wrOfProductForm` and wreath/product bridges (`productGroup_iff_le_vecHom_range`,
   `baseGroup_le_iff_wrBase`).
2. Component stabilizers and primitivity (`coord_prim_of_global_prim`).
3. Lemma A.5 (`cartPrime_of_tw_hc`) and Lemma A.6 (`cartPrime_of_cd`).
4. Holomorph power bounds (`card_holomorph_pow_le`) and CD-2 automatic unlinked socle
   certification (`cd_unlinked_socle_of_prim_cd2`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

open Equiv MulAction Finset BigOperators SimpleGraph
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.CartProdCore
open scoped Pointwise Polynomial commutatorElement

/-! ## Section 1: Computable `wrOfProductForm` and Wreath/Product Bridges -/

section ComputableWreath

/-- Convert product-form data `(τ, σ)` (`g z (τ l) = σ l (z l)`) into `Wr m l`. -/
def wrOfProductForm {m l : ℕ} (τ : Perm (Fin l)) (σ : Fin l → Perm (Fin m)) : Wr m l :=
  ⟨fun c => σ (τ⁻¹ c), τ⟩

end ComputableWreath

noncomputable section

theorem perm_inv_apply_self {α : Type*} (τ : Perm α) (x : α) : τ (τ⁻¹ x) = x :=
  τ.apply_symm_apply x

theorem isSolvable_of_inj {A B : Type*} [Group A] [Group B] [Group.IsSolvable B]
    (f : A →* B) (hf : Function.Injective f) : Group.IsSolvable A := by
  let e : A ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

theorem isSolvable_pi_fin {A : Type*} [Group A] [Group.IsSolvable A] :
    ∀ n : ℕ, Group.IsSolvable (Fin n → A)
  | 0 => inferInstance
  | n + 1 => by
    have := isSolvable_pi_fin (A := A) n
    let e : (Fin (n + 1) → A) ≃* A × (Fin n → A) :=
      { toFun := fun f => (f 0, fun i => f i.succ), invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun f => funext fun i => by cases i using Fin.cases <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl, map_mul' := fun _ _ => rfl }
    exact isSolvable_of_inj e.toMonoidHom e.injective

section WreathBridges

/-- The base subgroup `H^l ≤ Wr m l` embedded via `SemidirectProduct.inl`. -/
def wrBase {m l : ℕ} (H : Subgroup (Perm (Fin m))) : Subgroup (Wr m l) :=
  (Subgroup.pi Set.univ fun _ : Fin l => H).map SemidirectProduct.inl

/-- The wreath subgroup `H ≀ S_l ≤ Wr m l`. -/
def wrProd {m l : ℕ} (H : Subgroup (Perm (Fin m))) : Subgroup (Wr m l) where
  carrier := {w | ∀ c : Fin l, w.left c ∈ H}
  one_mem' _ := H.one_mem
  mul_mem' {a b} ha hb c := by rw [Wr.mul_left_apply]; exact H.mul_mem (ha c) (hb _)
  inv_mem' {a} ha c := by rw [Wr.inv_left_apply]; exact H.inv_mem (ha _)

theorem mem_wrBase {m l : ℕ} {H : Subgroup (Perm (Fin m))} {w : Wr m l} :
    w ∈ wrBase H ↔ w.right = 1 ∧ ∀ c : Fin l, w.left c ∈ H :=
  ⟨fun ⟨_, hn, h⟩ => h ▸ ⟨rfl, fun c => hn c (Set.mem_univ c)⟩,
   fun ⟨hr, hl⟩ => ⟨w.left, fun c _ => hl c, (Wr.eq_inl_of_right_eq_one hr).symm⟩⟩

theorem vecHom_wrOfProductForm {m l : ℕ} (τ : Perm (Fin l)) (σ : Fin l → Perm (Fin m))
    (z : Fin l → Fin m) (c : Fin l) : vecHom m l (wrOfProductForm τ σ) z (τ c) = σ c (z c) := by
  simp [vecHom_apply, vecAct, wrOfProductForm]

theorem mem_productGroup_iff_wr {m l : ℕ} {H : Subgroup (Perm (Fin m))} {g : Perm (Fin l → Fin m)} :
    g ∈ productGroup H l ↔ ∃ w ∈ wrProd H, vecHom m l w = g := by
  constructor
  · rintro ⟨τ, σ, hσ, hform⟩
    refine ⟨wrOfProductForm τ σ, fun c => hσ (τ⁻¹ c), Equiv.ext fun z => funext fun c => ?_⟩
    have h := hform z (τ⁻¹ c); rw [perm_inv_apply_self] at h
    simpa [vecHom_apply, vecAct, wrOfProductForm] using h.symm
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.right, fun c => w.left (w.right c), fun c => hw _, fun z c => by simp [vecHom_apply, vecAct]⟩

theorem productGroup_top_eq_vecHom_range (m l : ℕ) :
    productGroup (⊤ : Subgroup (Perm (Fin m))) l = (vecHom m l).range := by
  ext g; rw [mem_productGroup_iff_wr]
  exact ⟨fun ⟨w, _, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, fun _ => Subgroup.mem_top _, h⟩⟩

theorem productGroup_iff_le_vecHom_range {m l : ℕ} {G : Subgroup (Perm (Fin l → Fin m))} :
    G ≤ productGroup (⊤ : Subgroup (Perm (Fin m))) l ↔ G ≤ (vecHom m l).range := by
  rw [productGroup_top_eq_vecHom_range]

theorem map_vecHom_wrBase {m l : ℕ} (H : Subgroup (Perm (Fin m))) :
    (wrBase H).map (vecHom m l) = baseGroup H l := by
  ext g; rw [Subgroup.mem_map, mem_baseGroup]
  exact ⟨fun ⟨w, hw, h⟩ => let ⟨hr, hl⟩ := mem_wrBase.1 hw; ⟨w.left, hl, h ▸ Equiv.ext fun z => funext fun c => by simp [vecHom_apply, vecAct, hr]⟩,
    fun ⟨σ, hσ, h⟩ => ⟨SemidirectProduct.inl σ, mem_wrBase.2 ⟨rfl, hσ⟩, h ▸ Equiv.ext fun z => funext fun c => by simp [vecHom_apply, vecAct]⟩⟩

theorem baseGroup_le_iff_wrBase {m l : ℕ} {H : Subgroup (Perm (Fin m))} {G : Subgroup (Perm (Fin l → Fin m))} :
    baseGroup H l ≤ G ↔ (wrBase H).map (vecHom m l) ≤ G := by rw [map_vecHom_wrBase]

theorem baseGroup_le_map_vecHom_iff_wrBase {m l : ℕ} (hm : 2 ≤ m) {H : Subgroup (Perm (Fin m))} {W : Subgroup (Wr m l)} :
    baseGroup H l ≤ W.map (vecHom m l) ↔ wrBase H ≤ W := by
  rw [baseGroup_le_iff_wrBase]
  exact ⟨fun h w hw => by obtain ⟨w', hw', he⟩ := h ⟨w, hw, rfl⟩; rwa [← vecHom_injective hm he], fun h => Subgroup.map_mono h⟩

end WreathBridges

/-! ## Section 2: Shared Permutation-Group Helpers and `coord_prim_of_global_prim` -/

section SharedHelpers

theorem isPreprimitive_map_permCongr {α β : Type*} {G : Subgroup (Perm α)} (e : α ≃ β)
    (hprim : IsPreprimitive G α) : IsPreprimitive (G.map (permCongrHom e).toMonoidHom) β := by
  let φ : G ≃* G.map (permCongrHom e).toMonoidHom :=
    Subgroup.equivMapOfInjective G (permCongrHom e).toMonoidHom (permCongrHom e).injective
  let f : α →ₑ[φ] β := ⟨e, fun g x => by change e (g.1 x) = (permCongrHom e g.1) (e x); simp [permCongrHom, Equiv.permCongr_apply]⟩
  exact (MulAction.isPreprimitive_congr φ.surjective (f := f) e.bijective).1 hprim

theorem isMinimalNormal_map_mulEquiv {G H : Type*} [Group G] [Group H] (φ : G ≃* H)
    {M : Subgroup G} (hM : IsMinimalNormal M) : IsMinimalNormal (M.map φ.toMonoidHom) := by
  refine ⟨⟨fun y ⟨n, hn, hy⟩ g => let ⟨g₀, hg₀⟩ := φ.surjective g;
      ⟨g₀ * n * g₀⁻¹, hM.1.conj_mem n hn g₀, by rw [← hy, ← hg₀]; simp⟩⟩,
   fun hbot => hM.2.1 (eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 <|
      φ.injective ((Subgroup.mem_bot.1 (hbot ▸ (⟨x, hx, rfl⟩ : φ x ∈ M.map φ.toMonoidHom))).trans (map_one φ).symm)),
   fun N hN hNle => ?_⟩
  let N₀ := N.comap φ.toMonoidHom
  rcases hM.2.2 N₀ ⟨fun n hn g => by simpa [N₀] using hN.conj_mem (φ n) hn (φ g)⟩
      (fun x hx => by obtain ⟨y, hy, hyx⟩ := hNle hx; rwa [← φ.injective hyx]) with hbot | htop
  · left; rw [eq_bot_iff]; intro y hy; obtain ⟨x, rfl⟩ := φ.surjective y
    have hx : x ∈ N₀ := hy; rw [hbot, Subgroup.mem_bot] at hx; rw [hx, map_one]; exact Subgroup.mem_bot.2 rfl
  · right; exact le_antisymm hNle fun y ⟨x, hx, hxy⟩ => hxy ▸ (htop.symm ▸ hx : x ∈ N₀)

theorem isPretransitive_of_minimalNormal {Ω : Type*} {G : Subgroup (Perm Ω)}
    (hprim : IsPreprimitive G Ω) {M : Subgroup G} (hM : IsMinimalNormal M) :
    IsPretransitive (M.map G.subtype) Ω := by
  have := hM.1
  have htr : IsPretransitive M Ω := IsQuasiPreprimitive.isPretransitive_of_normal fun hfix => hM.2.1 <|
    eq_bot_iff.2 fun a ha => Subgroup.mem_bot.2 <| Subtype.ext <| Equiv.ext fun x =>
      mem_fixedPoints.mp (hfix ▸ Set.mem_univ x) ⟨a, ha⟩
  exact ⟨fun x y => let ⟨⟨g, hg⟩, hxy⟩ := htr.exists_smul_eq x y; ⟨⟨g.1, ⟨g, hg, rfl⟩⟩, hxy⟩⟩

theorem exists_minimalNormal_of_nontrivial {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, IsMinimalNormal M := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hex : ∃ m, ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = m :=
    ⟨Nat.card G, ⊤, inferInstance, top_ne_bot, Subgroup.card_top⟩
  obtain ⟨M, hMn, hMne, hMcard⟩ := Nat.find_spec hex
  refine ⟨M, hMn, hMne, fun N hNn hNle => ?_⟩
  by_cases hNb : N = ⊥; · exact Or.inl hNb
  · right
    have hge : Nat.card M ≤ Nat.card N := hMcard ▸ Nat.find_min' hex ⟨N, hNn, hNb, rfl⟩
    exact Subgroup.eq_of_le_of_card_ge hNle (by simpa [Nat.card_eq_fintype_card] using hge)

private theorem isBlock_of_equiv_inv {Ω : Type*} {G : Subgroup (Perm Ω)}
    (R : Ω → Ω → Prop) (hR : Equivalence R) (hinv : ∀ g ∈ G, ∀ x y, R x y ↔ R (g x) (g y)) (x₀ : Ω) :
    IsBlock G {z | R x₀ z} := by
  rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
  rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ⟨z, hz₁, hz₂⟩; rw [Set.mem_smul_set_iff_inv_smul_mem] at hz₁ hz₂
  have hstep : ∀ {a b : Perm Ω} (ha : a ∈ G) (hb : b ∈ G), R (a x₀) (b x₀) →
      ∀ w, (⟨a, ha⟩ : G)⁻¹ • w ∈ {z | R x₀ z} → (⟨b, hb⟩ : G)⁻¹ • w ∈ {z | R x₀ z} :=
    fun {a b} ha hb hab w hw => by
      have h := (hinv b hb x₀ (b⁻¹ w)).2; rw [perm_inv_apply_self] at h
      exact h (hR.trans (hR.symm hab) (by simpa using (hinv a ha x₀ (a⁻¹ w)).1 hw))
  have h12 : R (g₁ x₀) (g₂ x₀) := hR.trans (by simpa using (hinv g₁ hg₁ x₀ (g₁⁻¹ z)).1 hz₁)
    (hR.symm (by simpa using (hinv g₂ hg₂ x₀ (g₂⁻¹ z)).1 hz₂))
  ext w; simp only [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨hstep hg₁ hg₂ h12 w, hstep hg₂ hg₁ (hR.symm h12) w⟩

theorem baseHom_injective {Δ : Type*} [Nonempty Δ] {l : ℕ} : Function.Injective (baseHom Δ l) :=
  fun _ _ h => funext fun j => Equiv.ext fun x => congrFun (congrArg (fun p : Perm (Fin l → Δ) => p (fun _ => x)) h) j

/-- Canonical isomorphism `baseGroup H l ≃* (Fin l → H)` for nonempty `Δ`. -/
def baseGroupEquivPi {Δ : Type*} [Nonempty Δ] {l : ℕ} (H : Subgroup (Perm Δ)) :
    baseGroup H l ≃* (Fin l → H) := by
  let f : (Fin l → H) →* baseGroup H l :=
    { toFun := fun σ => ⟨baseHom Δ l (fun j => (σ j).1), mem_baseGroup.2 ⟨_, fun j => (σ j).2, rfl⟩⟩
      map_one' := Subtype.ext (map_one (baseHom Δ l)), map_mul' := fun _ _ => Subtype.ext (map_mul (baseHom Δ l) _ _) }
  exact (MulEquiv.ofBijective f ⟨fun _ _ h => funext fun j => Subtype.ext (congrFun (baseHom_injective (congrArg Subtype.val h)) j),
    fun ⟨_, hg⟩ => let ⟨σ, hσ, h⟩ := mem_baseGroup.1 hg; ⟨fun j => ⟨σ j, hσ j⟩, Subtype.ext h⟩⟩).symm

theorem baseGroupEquivPi_eval {Δ : Type*} [Nonempty Δ] {l : ℕ} (H : Subgroup (Perm Δ))
    (g : baseGroup H l) (σ : Fin l → Perm Δ) (hσ : baseHom Δ l σ = g.1) (j : Fin l) :
    ((baseGroupEquivPi H g) j : Perm Δ) = σ j :=
  congrFun (baseHom_injective ((congrArg Subtype.val ((baseGroupEquivPi H).symm_apply_apply g)).trans hσ.symm)) j

theorem exists_threeCycle_map {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) : ∃ τ ∈ alternatingGroup (Fin k), τ i = j := by
  by_cases hij : i = j; · exact ⟨1, (alternatingGroup _).one_mem, hij⟩
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({i, j} : Finset (Fin k))) (t := Finset.univ)
    (by have := Finset.card_le_two (a := i) (b := j); rw [Finset.card_univ, Fintype.card_fin]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨List.formPerm [i, j, u], (isThreeCycle_formPerm hij (Ne.symm hu.1) (Ne.symm hu.2)).mem_alternatingGroup, by
    dsimp only [List.formPerm]; simp [Equiv.swap_apply_def, hij, Ne.symm hu.1]⟩

theorem alternatingGroup_nonabelian {k : ℕ} (hk : 4 ≤ k) :
    ∃ a b : alternatingGroup (Fin k), a * b ≠ b * a := by
  let c1 : Perm (Fin k) := List.formPerm [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  let c2 : Perm (Fin k) := List.formPerm [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]
  refine ⟨⟨c1, (isThreeCycle_formPerm (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).mem_alternatingGroup⟩,
    ⟨c2, (isThreeCycle_formPerm (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).mem_alternatingGroup⟩, fun h => ?_⟩
  have hv := congrArg (fun x : alternatingGroup (Fin k) => (x.1 ⟨0, by omega⟩).1) h
  simp [c1, c2, List.formPerm, Equiv.swap_apply_def] at hv

theorem card_alternatingGroup_mul_two {k : ℕ} (hk : 2 ≤ k) :
    2 * Nat.card (alternatingGroup (Fin k)) = Nat.factorial k := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Perm (Fin k) →* ℤˣ) := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])⟩
  have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup (Equiv.Perm.sign : Perm (Fin k) →* ℤˣ).ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv, Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_fin, show Nat.card ℤˣ = 2 by rw [Nat.card_eq_fintype_card]; decide] at hq
  exact hq.symm

/-- Uniqueness of product-form decomposition `(τ, σ)` on `Fin l → Δ` when `Nontrivial Δ`. -/
theorem productForm_unique {Δ : Type*} [Nontrivial Δ] {l : ℕ} {g : Perm (Fin l → Δ)}
    {τ₁ τ₂ : Perm (Fin l)} {σ₁ σ₂ : Fin l → Perm Δ}
    (h₁ : ∀ z i, g z (τ₁ i) = σ₁ i (z i)) (h₂ : ∀ z i, g z (τ₂ i) = σ₂ i (z i)) :
    τ₁ = τ₂ ∧ σ₁ = σ₂ := by
  classical
  have hτ : τ₁ = τ₂ := Equiv.ext fun i => by
    by_contra hne; obtain ⟨a, b, hab⟩ := exists_pair_ne Δ
    let z₀ : Fin l → Δ := fun _ => a; let z₁ := Function.update z₀ i b
    have hneq : g z₀ (τ₁ i) ≠ g z₁ (τ₁ i) := by rw [h₁, h₁]; simpa [z₀, z₁] using (σ₁ i).injective.ne hab
    have hτ2 : τ₂ (τ₂⁻¹ (τ₁ i)) = τ₁ i := perm_inv_apply_self τ₂ (τ₁ i)
    have hji : τ₂⁻¹ (τ₁ i) ≠ i := fun e => hne (by rw [← hτ2, e])
    have hu : z₁ (τ₂⁻¹ (τ₁ i)) = a := by change Function.update z₀ i b (τ₂⁻¹ (τ₁ i)) = a; rw [Function.update_of_ne hji]
    exact hneq (by rw [← hτ2, h₂ z₀, h₂ z₁, hu])
  subst hτ; exact ⟨rfl, funext fun i => Equiv.ext fun x => (h₁ (fun _ => x) i).symm.trans (h₂ (fun _ => x) i)⟩

/-- Conjugation of `baseElt σ` by a product-form permutation `(τ, ρ)`. -/
theorem baseHom_conj_productForm {Δ : Type*} {l : ℕ} {g : Perm (Fin l → Δ)}
    {τ : Perm (Fin l)} {ρ σ : Fin l → Perm Δ} (hf : ∀ z i, g z (τ i) = ρ i (z i)) :
    g * baseHom Δ l σ * g⁻¹ = baseHom Δ l (fun j => ρ (τ⁻¹ j) * σ (τ⁻¹ j) * (ρ (τ⁻¹ j))⁻¹) := by
  ext z j
  have h1 := productForm_mul (productForm_mul hf (fun z' i => (rfl : baseHom Δ l σ z' ((1 : Perm (Fin l)) i) = σ i (z' i))))
    (productForm_inv hf) z j
  rw [show (τ * 1 * τ⁻¹) j = j by simp] at h1; simpa [Perm.mul_apply] using h1

def subdirectEquivReps {ι A : Type*} [Group A] (M : Subgroup (ι → A))
    (rep : ι → ι) (φL : ι → A ≃* A) (hrep_rep : ∀ i, rep (rep i) = rep i)
    (hsurj : ∀ i a, ∃ m ∈ M, m i = a)
    (hmem_str : ∀ m : ι → A, m ∈ M ↔ ∀ i, m i = φL i (m (rep i))) :
    M ≃* ({i : ι // rep i = i} → A) := by
  have hφ_id : ∀ (i : ι), rep i = i → ∀ a : A, φL i a = a := fun i hi a => by
    obtain ⟨m, hm, hmi⟩ := hsurj i a
    have h1 := (hmem_str m).1 hm i; rw [hi, hmi] at h1; exact h1.symm
  let f : M →* ({i : ι // rep i = i} → A) := { toFun := fun m s => m.1 s.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact MulEquiv.ofBijective f
    ⟨fun m₁ m₂ h => Subtype.ext (funext fun j => by
      have hj : m₁.1 (rep j) = m₂.1 (rep j) := congrFun h ⟨rep j, hrep_rep j⟩
      rw [(hmem_str m₁.1).1 m₁.2 j, (hmem_str m₂.1).1 m₂.2 j, hj]),
     fun g => ⟨⟨fun j => φL j (g ⟨rep j, hrep_rep j⟩),
      (hmem_str _).2 fun j => by simp [hrep_rep j, hφ_id (rep j) (hrep_rep j)]⟩,
      funext fun ⟨j, hj⟩ => by simp [f, hj, hφ_id j hj]⟩⟩

theorem center_eq_bot_of_nonabelian_simple {T : Type*} [Group T]
    (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x) : Subgroup.center T = ⊥ :=
  (hSimple.eq_bot_or_eq_top_of_normal _).resolve_right fun h =>
    let ⟨x, y, hxy⟩ := hNonab; hxy ((Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top x) y).symm)

theorem comap_single_normal {ι A : Type*} [DecidableEq ι] [Group A]
    {U : Subgroup (ι → A)} (hU : U.Normal) (i : ι) :
    (U.comap (MonoidHom.mulSingle (fun _ : ι => A) i)).Normal :=
  ⟨fun x hx g => by
    have hc := hU.conj_mem _ hx (Pi.mulSingle (M := fun _ : ι => A) i g)
    have heq : Pi.mulSingle (M := fun _ : ι => A) i g * Pi.mulSingle (M := fun _ : ι => A) i x *
        (Pi.mulSingle (M := fun _ : ι => A) i g)⁻¹ = Pi.mulSingle (M := fun _ : ι => A) i (g * x * g⁻¹) := by
      funext j; by_cases hj : j = i; · subst hj; simp
      · simp [Pi.mulSingle_eq_of_ne hj]
    change Pi.mulSingle (M := fun _ : ι => A) i (g * x * g⁻¹) ∈ U; rwa [← heq]⟩

theorem normal_pi_nonabelian_simple {ι A : Type*} [Fintype ι] [DecidableEq ι] [Group A]
    (hSimple : IsSimpleGroup A) (hNonab : ∃ x y : A, x * y ≠ y * x)
    (U : Subgroup (ι → A)) (hU : U.Normal) :
    U = Subgroup.pi Set.univ fun i : ι => U.comap (MonoidHom.mulSingle (fun _ : ι => A) i) := by
  refine le_antisymm (fun u hu i _ => ?_) (Subgroup.pi_le_iff.2 fun i _ ⟨a, ha, h⟩ => h ▸ ha)
  have := comap_single_normal hU i
  rcases hSimple.eq_bot_or_eq_top_of_normal (U.comap (MonoidHom.mulSingle (fun _ : ι => A) i)) with hbot | htop
  · have hu1 : u i = 1 := by
      have hZ : u i ∈ Subgroup.center A := Subgroup.mem_center_iff.2 fun g => by
        have hmem : g * u i * g⁻¹ * (u i)⁻¹ ∈ U.comap (MonoidHom.mulSingle (fun _ : ι => A) i) := by
          have hc := U.mul_mem (hU.conj_mem u hu (Pi.mulSingle (M := fun _ : ι => A) i g)) (U.inv_mem hu)
          have heq : Pi.mulSingle (M := fun _ : ι => A) i g * u * (Pi.mulSingle (M := fun _ : ι => A) i g)⁻¹ * u⁻¹ =
              Pi.mulSingle (M := fun _ : ι => A) i (g * u i * g⁻¹ * (u i)⁻¹) := by
            funext j; by_cases hj : j = i; · subst hj; simp
            · simp [Pi.mulSingle_eq_of_ne hj]
          rwa [heq] at hc
        rw [hbot, Subgroup.mem_bot] at hmem; simpa [mul_assoc] using congrArg (· * u i * g) hmem
      rwa [center_eq_bot_of_nonabelian_simple hSimple hNonab, Subgroup.mem_bot] at hZ
    show Pi.mulSingle (M := fun _ : ι => A) i (u i) ∈ U; rw [hu1, Pi.mulSingle_one]; exact U.one_mem
  · change u i ∈ U.comap (MonoidHom.mulSingle (fun _ : ι => A) i); rw [htop]; exact Subgroup.mem_top _

/-- Coordinate-`c` component group `H_c = π_c(Stab_G(c)) ≤ Perm Δ` for `G ≤ Perm (Fin l → Δ)`. -/
def prodCompGroup {Δ : Type*} {l : ℕ} (G : Subgroup (Perm (Fin l → Δ))) (c : Fin l) :
    Subgroup (Perm Δ) where
  carrier := {h : Perm Δ | ∃ g ∈ G, ∃ (τ : Perm (Fin l)) (σ : Fin l → Perm Δ),
    (∀ z i, g z (τ i) = σ i (z i)) ∧ τ c = c ∧ σ c = h}
  one_mem' := ⟨1, G.one_mem, 1, 1, fun _ _ => rfl, rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, hg₁, τ₁, σ₁, hf₁, ht₁, rfl⟩ ⟨g₂, hg₂, τ₂, σ₂, hf₂, ht₂, rfl⟩
    exact ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, τ₁ * τ₂, fun i => σ₁ (τ₂ i) * σ₂ i,
      productForm_mul hf₁ hf₂, by simp [Perm.mul_apply, ht₁, ht₂], by simp [ht₂]⟩
  inv_mem' := by
    rintro _ ⟨g, hg, τ, σ, hf, ht, rfl⟩
    have hti : τ⁻¹ c = c := by rw [Perm.inv_eq_iff_eq]; exact ht.symm
    exact ⟨g⁻¹, G.inv_mem hg, τ⁻¹, fun i => (σ (τ⁻¹ i))⁻¹, productForm_inv hf, hti, by simp [hti]⟩

/-- Coordinate-`c` component group `H_c ≤ Perm (Fin cand.m)` for `G ≤ cand.wrToPerm.range`. -/
def coordCompGroup {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n))) (c : Fin cand.l) :
    Subgroup (Perm (Fin cand.m)) :=
  ((G.comap cand.wrToPerm).subgroupOf (Wr.stabCoord c)).map (Wr.compAt c)

theorem coordCompGroup_eq_prodCompGroup {n : ℕ} (cand : CartProdCand n)
    {G : Subgroup (Perm (Fin n))} (hle : G ≤ cand.wrToPerm.range) (c : Fin cand.l) :
    coordCompGroup cand G c = prodCompGroup (G.map (permCongrHom cand.coordVecEquiv).toMonoidHom) c := by
  have hnt : Nontrivial (Fin cand.m) := ⟨⟨⟨0, by have := cand.hm; omega⟩,
    ⟨1, by have := cand.hm; omega⟩, fun h => by have := congrArg Fin.val h; simp at this⟩⟩
  ext h; constructor
  · rintro ⟨⟨w, hwc⟩, hwG, rfl⟩
    refine ⟨vecHom cand.m cand.l w, ⟨cand.wrToPerm w, hwG, Equiv.ext fun z => by
        simp [CartProdCand.wrToPerm, permCongrHom, Equiv.permCongr_apply]⟩,
      w.right, fun i => w.left (w.right i), fun z i => by simp [vecHom_apply, vecAct], hwc,
      by simp [Wr.compAt, show w.right c = c from hwc]⟩
  · rintro ⟨_, ⟨g, hgG, rfl⟩, τ, σ, hform, hτc, rfl⟩; obtain ⟨w, rfl⟩ := hle hgG
    obtain ⟨rfl, rfl⟩ := productForm_unique (fun z i => by
      simp [CartProdCand.wrToPerm, permCongrHom, Equiv.permCongr_apply, vecHom_apply, vecAct] :
      ∀ z i, (permCongrHom cand.coordVecEquiv (cand.wrToPerm w)) z (w.right i) = w.left (w.right i) (z i)) hform
    exact ⟨⟨w, hτc⟩, hgG, by simp [Wr.compAt, hτc]⟩

theorem prodCompGroup_le_of_le_productGroup {Δ : Type*} [Nontrivial Δ] {l : ℕ}
    {H : Subgroup (Perm Δ)} {G : Subgroup (Perm (Fin l → Δ))} (hle : G ≤ productGroup H l) (c : Fin l) :
    prodCompGroup G c ≤ H := by
  rintro _ ⟨g, hgG, τ, σ, hform, _, rfl⟩
  obtain ⟨τ', σ', hσ', hform'⟩ := hle hgG; obtain ⟨rfl, rfl⟩ := productForm_unique hform hform'; exact hσ' c

theorem le_prodCompGroup_of_baseGroup_le {Δ : Type*} {l : ℕ} [DecidableEq (Fin l)]
    {M : Subgroup (Perm Δ)} {G : Subgroup (Perm (Fin l → Δ))} (hbase : baseGroup M l ≤ G) (c : Fin l) :
    M ≤ prodCompGroup G c := fun h hh =>
  ⟨baseHom Δ l (Function.update 1 c h), hbase (mem_baseGroup.2 ⟨_, fun i => by
    by_cases hi : i = c; · subst hi; simpa using hh
    · simp [Function.update_of_ne hi], rfl⟩), 1, Function.update 1 c h, fun _ _ => rfl, rfl, by simp⟩

/-- A primitive product-action group `G ≤ Sym(Δ) ≀ S_l` (`Nontrivial Δ`) induces a primitive
component group `prodCompGroup G c` on `Δ` at every coordinate `c : Fin l`. -/
theorem prodCompGroup_isPreprimitive_of_global {Δ : Type*} [Nontrivial Δ] {l : ℕ}
    {G : Subgroup (Perm (Fin l → Δ))} (hprim : IsPreprimitive G (Fin l → Δ))
    (hle : G ≤ wreathProd Δ l) (c : Fin l) : IsPreprimitive (prodCompGroup G c) Δ := by
  classical
  have hprod : ∀ g ∈ G, ∃ (τ : Perm (Fin l)) (σ : Fin l → Perm Δ), ∀ z k, g z (τ k) = σ k (z k) :=
    fun g hg => mem_wreathProd.1 (hle hg)
  have htop := top_transitive_of_isPreprimitive (G := G) hprod
  have hex_tr : ∀ i : Fin l, ∃ g ∈ G, ∃ τ : Perm (Fin l), ∃ σ : Fin l → Perm Δ,
      (∀ z k, g z (τ k) = σ k (z k)) ∧ τ c = i ∧ (i = c → σ c = 1) := fun i => by
    by_cases hi : i = c
    · subst hi; exact ⟨1, G.one_mem, 1, 1, fun _ _ => rfl, rfl, fun _ => rfl⟩
    · obtain ⟨g, hg, τ, σ, hf, hτ⟩ := htop c i; exact ⟨g, hg, τ, σ, hf, hτ, fun h => absurd h hi⟩
  choose gT hgT τT σT hfT hτT hσc using hex_tr
  have htr_comp : ∀ g ∈ G, ∀ (τ : Perm (Fin l)) (σ : Fin l → Perm Δ),
      (∀ z k, g z (τ k) = σ k (z k)) → ∀ i : Fin l, (σT (τ i) c)⁻¹ * (σ i * σT i c) ∈ prodCompGroup G c :=
    fun g hg τ σ hf i => by
      have h1 : (τ * τT i) c = τ i := by simp [Perm.mul_apply, hτT i]
      have h2 : (τT (τ i))⁻¹ (τ i) = c := by rw [Perm.inv_eq_iff_eq]; exact (hτT (τ i)).symm
      exact ⟨(gT (τ i))⁻¹ * (g * gT i), G.mul_mem (G.inv_mem (hgT _)) (G.mul_mem hg (hgT i)),
        (τT (τ i))⁻¹ * (τ * τT i), _, productForm_mul (productForm_inv (hfT _)) (productForm_mul hf (hfT i)),
        by simp [Perm.mul_apply, h1, h2], by simp [h1, h2, hτT i]⟩
  have htrans : IsPretransitive (prodCompGroup G c) Δ := ⟨fun x₀ y₀ => by
    let O : Set Δ := {y | ∃ h ∈ prodCompGroup G c, h x₀ = y}; by_contra hnot
    let S : Set (Fin l → Δ) := {z | ∀ i, (σT i c)⁻¹ (z i) ∈ O}
    have hS_inv : ∀ g ∈ G, ∀ z ∈ S, g z ∈ S := fun g hg z hz j => by
      obtain ⟨τ, σ, hf⟩ := hprod g hg; have hτi : τ (τ⁻¹ j) = j := perm_inv_apply_self τ j
      obtain ⟨h₀, hh₀, hh₀x⟩ := hz (τ⁻¹ j); have hcomp := htr_comp g hg τ σ hf (τ⁻¹ j); rw [hτi] at hcomp
      have hgz : g z j = σ (τ⁻¹ j) (z (τ⁻¹ j)) := by simpa [hτi] using hf z (τ⁻¹ j)
      exact ⟨((σT j c)⁻¹ * (σ (τ⁻¹ j) * σT (τ⁻¹ j) c)) * h₀, (prodCompGroup G c).mul_mem hcomp hh₀, by simp [Perm.mul_apply, hgz, hh₀x]⟩
    let z₀ : Fin l → Δ := fun i => σT i c x₀
    obtain ⟨⟨g, hgG⟩, hgz⟩ := hprim.toIsPretransitive.exists_smul_eq z₀ (Function.update z₀ c y₀)
    have hgz' : g z₀ = Function.update z₀ c y₀ := hgz
    have hcS := (hgz' ▸ hS_inv g hgG z₀ fun i => ⟨1, (prodCompGroup G c).one_mem, by simp [z₀]⟩) c
    simp only [Function.update_self, hσc c rfl, _root_.inv_one, Perm.one_apply] at hcS
    obtain ⟨h, hh, hxy⟩ := hcS; exact hnot ⟨⟨h, hh⟩, hxy⟩⟩
  refine { toIsPretransitive := htrans, isTrivialBlock_of_isBlock := fun {B} hB => ?_ }
  by_contra hnt
  obtain ⟨x₀, hx₀, x₁, hx₁, hxne⟩ := Set.not_subsingleton_iff.1 (fun h => hnt (Or.inl h))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Δ, y₀ ∉ B := by by_contra h; push Not at h; exact hnt (Or.inr (Set.eq_univ_iff_forall.2 h))
  let Ec : Δ → Δ → Prop := fun u v => ∃ h : prodCompGroup G c, u ∈ h • B ∧ v ∈ h • B
  have hEc_eq : Equivalence Ec :=
    ⟨fun u => let ⟨h, hh⟩ := htrans.exists_smul_eq x₀ u; ⟨h, hh ▸ Set.smul_mem_smul_set hx₀, hh ▸ Set.smul_mem_smul_set hx₀⟩,
     fun ⟨h, hu, hv⟩ => ⟨h, hv, hu⟩,
     fun ⟨h₁, hu, hv₁⟩ ⟨h₂, hv₂, hw⟩ => ⟨h₁, hu, (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hB) ⟨_, hv₁, hv₂⟩ ▸ hw⟩⟩
  have hEc_inv : ∀ h ∈ prodCompGroup G c, ∀ u v, Ec u v ↔ Ec (h u) (h v) := fun h hh u v =>
    ⟨fun ⟨k, hu, hv⟩ => ⟨⟨h, hh⟩ * k, by rw [mul_smul]; exact Set.smul_mem_smul_set hu, by rw [mul_smul]; exact Set.smul_mem_smul_set hv⟩,
     fun ⟨k, hu, hv⟩ => ⟨⟨h, hh⟩⁻¹ * k,
        by rw [mul_smul]; simpa [Subgroup.smul_def] using Set.smul_mem_smul_set (a := (⟨h, hh⟩ : prodCompGroup G c)⁻¹) hu,
        by rw [mul_smul]; simpa [Subgroup.smul_def] using Set.smul_mem_smul_set (a := (⟨h, hh⟩ : prodCompGroup G c)⁻¹) hv⟩⟩
  let R : (Fin l → Δ) → (Fin l → Δ) → Prop := fun z₁ z₂ => ∀ i, Ec ((σT i c)⁻¹ (z₁ i)) ((σT i c)⁻¹ (z₂ i))
  have hR_inv : ∀ g ∈ G, ∀ z₁ z₂, R z₁ z₂ ↔ R (g z₁) (g z₂) := fun g hg z₁ z₂ => by
    obtain ⟨τ, σ, hf⟩ := hprod g hg
    have hs : ∀ i u v, Ec ((σT i c)⁻¹ u) ((σT i c)⁻¹ v) ↔ Ec ((σT (τ i) c)⁻¹ (σ i u)) ((σT (τ i) c)⁻¹ (σ i v)) :=
      fun i u v => by simpa [Perm.mul_apply] using hEc_inv _ (htr_comp g hg τ σ hf i) ((σT i c)⁻¹ u) ((σT i c)⁻¹ v)
    refine ⟨fun h j => ?_, fun h i => (hs i _ _).2 (by simpa [hf] using h (τ i))⟩
    have h1 := (hs (τ⁻¹ j) _ _).1 (h (τ⁻¹ j)); have hτj := perm_inv_apply_self τ j
    have hz1 : g z₁ j = σ (τ⁻¹ j) (z₁ (τ⁻¹ j)) := by simpa [hτj] using hf z₁ (τ⁻¹ j)
    have hz2 : g z₂ j = σ (τ⁻¹ j) (z₂ (τ⁻¹ j)) := by simpa [hτj] using hf z₂ (τ⁻¹ j)
    rw [hτj] at h1; rwa [hz1, hz2]
  let z₀ : Fin l → Δ := fun i => σT i c x₀
  have hBglob : IsBlock G {z | R z₀ z} :=
    isBlock_of_equiv_inv R ⟨fun _ _ => hEc_eq.refl _, fun h i => hEc_eq.symm (h i), fun h1 h2 i => hEc_eq.trans (h1 i) (h2 i)⟩ hR_inv z₀
  have hz₁_mem : Function.update z₀ c x₁ ∈ {z | R z₀ z} := fun i => by
    by_cases hi : i = c
    · subst hi; simp only [z₀, Function.update_self, hσc i rfl, _root_.inv_one, Perm.one_apply]; exact ⟨1, by simpa using hx₀, by simpa using hx₁⟩
    · simp only [Function.update_of_ne hi]; exact hEc_eq.refl _
  rcases hprim.isTrivialBlock_of_isBlock hBglob with hsub | huniv
  · have := congrFun (hsub (fun _ => hEc_eq.refl _) hz₁_mem) c
    simp only [z₀, Function.update_self, hσc c rfl, Perm.one_apply] at this; exact hxne this
  · have hc := (huniv ▸ Set.mem_univ (Function.update z₀ c y₀) : Function.update z₀ c y₀ ∈ {z | R z₀ z}) c
    simp only [z₀, Function.update_self, hσc c rfl, _root_.inv_one, Perm.one_apply] at hc
    obtain ⟨h, hx0h, hy0h⟩ := hc
    have hyB : y₀ ∈ (1 : prodCompGroup G c) • B :=
      ((MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hB) ⟨x₀, hx0h, show x₀ ∈ (1 : prodCompGroup G c) • B by simpa using hx₀⟩) ▸ hy0h
    rw [one_smul] at hyB; exact hy₀ hyB

/-- Primitive `G ≤ cand.wrToPerm.range` induces primitive component stabilizers
`coordCompGroup cand G c` on `Fin cand.m`. -/
theorem coord_prim_of_global_prim {n : ℕ} (cand : CartProdCand n) {G : Subgroup (Perm (Fin n))}
    (hprim : IsPreprimitive G (Fin n)) (hle : G ≤ cand.wrToPerm.range) (c : Fin cand.l) :
    IsPreprimitive (coordCompGroup cand G c) (Fin cand.m) := by
  have hnt : Nontrivial (Fin cand.m) := ⟨⟨⟨0, by have := cand.hm; omega⟩,
    ⟨1, by have := cand.hm; omega⟩, fun h => by have := congrArg Fin.val h; simp at this⟩⟩
  rw [coordCompGroup_eq_prodCompGroup cand hle c]
  refine prodCompGroup_isPreprimitive_of_global (isPreprimitive_map_permCongr _ hprim) ?_ c
  rintro _ ⟨g, hgG, rfl⟩; obtain ⟨w, rfl⟩ := hle hgG
  exact mem_wreathProd.2 ⟨w.right, fun i => w.left (w.right i), fun z i => by
    simp [CartProdCand.wrToPerm, permCongrHom, Equiv.permCongr_apply, vecHom_apply, vecAct]⟩

end SharedHelpers

/-! ## Section 3: Symmetrized Orbital Graphs, Prime Factorizations, and Lemma A.5 -/

section LemmaA5

/-- Nontrivial symmetrized orbital graph of `(x₀, y₀)` (`x₀ ≠ y₀`) under `H ≤ Perm V`. -/
def symOrbGraph {V : Type*} (H : Subgroup (Perm V)) (x₀ y₀ : V) (hne : x₀ ≠ y₀) : SimpleGraph V where
  Adj u v := (∃ h ∈ H, h x₀ = u ∧ h y₀ = v) ∨ (∃ h ∈ H, h x₀ = v ∧ h y₀ = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h, _, h0, h1⟩ | ⟨h, _, h0, h1⟩ <;> exact hne (h.injective (h0.trans h1.symm))⟩

theorem symOrbGraph_aut {V : Type*} {H : Subgroup (Perm V)} {x₀ y₀ : V} (hne : x₀ ≠ y₀)
    {g : Perm V} (hg : g ∈ H) (u v : V) :
    (symOrbGraph H x₀ y₀ hne).Adj (g u) (g v) ↔ (symOrbGraph H x₀ y₀ hne).Adj u v := by
  constructor
  · rintro (⟨h, hh, h0, h1⟩ | ⟨h, hh, h0, h1⟩)
    · exact Or.inl ⟨g⁻¹ * h, H.mul_mem (H.inv_mem hg) hh, by simp [Perm.mul_apply, h0], by simp [Perm.mul_apply, h1]⟩
    · exact Or.inr ⟨g⁻¹ * h, H.mul_mem (H.inv_mem hg) hh, by simp [Perm.mul_apply, h0], by simp [Perm.mul_apply, h1]⟩
  · rintro (⟨h, hh, h0, h1⟩ | ⟨h, hh, h0, h1⟩)
    · exact Or.inl ⟨g * h, H.mul_mem hg hh, by simp [Perm.mul_apply, h0], by simp [Perm.mul_apply, h1]⟩
    · exact Or.inr ⟨g * h, H.mul_mem hg hh, by simp [Perm.mul_apply, h0], by simp [Perm.mul_apply, h1]⟩

/-- Every nontrivial symmetrized orbital graph of a primitive group is connected. -/
theorem symOrbGraph_connected_of_isPreprimitive {V : Type*} {H : Subgroup (Perm V)}
    (hprim : IsPreprimitive H V) {x₀ y₀ : V} (hne : x₀ ≠ y₀) : (symOrbGraph H x₀ y₀ hne).Connected := by
  let F := symOrbGraph H x₀ y₀ hne
  have hrmap : ∀ {g : Perm V}, g ∈ H → ∀ {u v : V}, F.Reachable u v → F.Reachable (g u) (g v) :=
    fun {g} hg {_ _} ⟨w⟩ => let φ : F →g F := ⟨g, fun {a b} hab => (symOrbGraph_aut hne hg a b).2 hab⟩; ⟨w.map φ⟩
  have hB : IsBlock H {v | F.Reachable x₀ v} := isBlock_of_equiv_inv F.Reachable
    ⟨Reachable.refl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun g hg u v => ⟨hrmap hg, fun h => by simpa using hrmap (H.inv_mem hg) h⟩) x₀
  have hadj : F.Adj x₀ y₀ := Or.inl ⟨1, H.one_mem, rfl, rfl⟩
  have huniv : {v | F.Reachable x₀ v} = Set.univ := (hprim.isTrivialBlock_of_isBlock hB).resolve_left fun hsub =>
    hne (hsub (Reachable.refl x₀) hadj.reachable)
  have hreach : ∀ u : V, F.Reachable x₀ u := fun u => by change u ∈ {v | F.Reachable x₀ v}; rw [huniv]; exact Set.mem_univ u
  have : Nonempty V := ⟨x₀⟩; exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

private theorem boxProd_connected_factors {β γ : Type*} {G₁ : SimpleGraph β} {G₂ : SimpleGraph γ}
    (hconn : (G₁ □ G₂).Connected) : G₁.Connected ∧ G₂.Connected := by
  obtain ⟨⟨b₀, c₀⟩⟩ := hconn.nonempty; have : Nonempty β := ⟨b₀⟩; have : Nonempty γ := ⟨c₀⟩
  refine ⟨⟨fun a b => ?_⟩, ⟨fun a b => ?_⟩⟩
  · obtain ⟨p⟩ := hconn.preconnected (a, c₀) (b, c₀)
    suffices ∀ {x y : β × γ}, (G₁ □ G₂).Walk x y → G₁.Reachable x.1 y.1 from this p
    intro _ _ q
    induction q with
    | nil => exact Reachable.refl _
    | @cons _ _ _ h _ ih => rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1.reachable.trans ih; exact h2 ▸ ih
  · obtain ⟨p⟩ := hconn.preconnected (b₀, a) (b₀, b)
    suffices ∀ {x y : β × γ}, (G₁ □ G₂).Walk x y → G₂.Reachable x.2 y.2 from this p
    intro _ _ q
    induction q with
    | nil => exact Reachable.refl _
    | @cons _ _ _ h _ ih => rcases h with ⟨_, h1⟩ | ⟨h2, _⟩; exact h1 ▸ ih; exact h2.reachable.trans ih

private theorem piBox_combine_iso {s₁ s₂ : ℕ} {W₁ : Fin s₁ → Type} {W₂ : Fin s₂ → Type}
    [hF₁ : ∀ i, Fintype (W₁ i)] [hD₁ : ∀ i, DecidableEq (W₁ i)]
    [hF₂ : ∀ i, Fintype (W₂ i)] [hD₂ : ∀ i, DecidableEq (W₂ i)]
    (F₁ : ∀ i, SimpleGraph (W₁ i)) (F₂ : ∀ i, SimpleGraph (W₂ i))
    (hp₁ : ∀ i, IsPrimeGraph (F₁ i)) (hp₂ : ∀ i, IsPrimeGraph (F₂ i)) :
    ∃ (W : Fin (s₁ + s₂) → Type) (_ : ∀ i, Fintype (W i)) (_ : ∀ i, DecidableEq (W i)) (F : ∀ i, SimpleGraph (W i)),
      (∀ i, IsPrimeGraph (F i)) ∧ Nonempty ((piBox F₁ □ piBox F₂) ≃g piBox F) := by
  let eSum : Fin s₁ ⊕ Fin s₂ ≃ Fin (s₁ + s₂) := finSumFinEquiv
  let W₀ : Fin s₁ ⊕ Fin s₂ → Type := Sum.elim W₁ W₂; let F₀ : ∀ x, SimpleGraph (W₀ x) := Sum.rec F₁ F₂
  let W : Fin (s₁ + s₂) → Type := fun i => W₀ (eSum.symm i); let F : ∀ i, SimpleGraph (W i) := fun i => F₀ (eSum.symm i)
  let instF : ∀ i, Fintype (W i) := fun i => Sum.rec (motive := fun x => Fintype (Sum.elim W₁ W₂ x)) hF₁ hF₂ (eSum.symm i)
  let instD : ∀ i, DecidableEq (W i) := fun i => Sum.rec (motive := fun x => DecidableEq (Sum.elim W₁ W₂ x)) hD₁ hD₂ (eSum.symm i)
  let eqv₀ : ((∀ i, W₁ i) × (∀ j, W₂ j)) ≃ (∀ x, W₀ x) :=
    ⟨fun p => Sum.rec p.1 p.2, fun z => (fun j => z (Sum.inl j), fun j => z (Sum.inr j)),
     fun ⟨_, _⟩ => rfl, fun z => funext fun x => by cases x <;> rfl⟩
  let eqv : ((∀ i, W₁ i) × (∀ j, W₂ j)) ≃ (∀ i, W i) := eqv₀.trans (Equiv.piCongrLeft' W₀ eSum)
  refine ⟨W, instF, instD, F, fun i => Sum.rec (motive := fun x => IsPrimeGraph (F₀ x)) hp₁ hp₂ (eSum.symm i), ⟨⟨eqv, fun {p q} => ⟨?_, ?_⟩⟩⟩⟩
  · rintro ⟨i, hi, hrest⟩
    have hi' : (F₀ (eSum.symm i)).Adj (eqv₀ p (eSum.symm i)) (eqv₀ q (eSum.symm i)) := hi
    have hr' : ∀ x, x ≠ eSum.symm i → eqv₀ p x = eqv₀ q x := fun x hx => by
      have h1 := hrest (eSum x) (fun h => hx (eSum.injective (h.trans (eSum.apply_symm_apply i).symm)))
      change eqv₀ p (eSum.symm (eSum x)) = eqv₀ q (eSum.symm (eSum x)) at h1
      have hs := eSum.symm_apply_apply x; revert h1; rw [hs]; exact id
    cases hk : eSum.symm i with
    | inl j => rw [hk] at hi' hr'; exact Or.inl ⟨⟨j, hi', fun j' hj' => hr' (Sum.inl j') (fun h => hj' (Sum.inl.inj h))⟩,
        funext fun j' => hr' (Sum.inr j') (fun h => by cases h)⟩
    | inr j => rw [hk] at hi' hr'; exact Or.inr ⟨⟨j, hi', fun j' hj' => hr' (Sum.inr j') (fun h => hj' (Sum.inr.inj h))⟩,
        funext fun j' => hr' (Sum.inl j') (fun h => by cases h)⟩
  · rintro (⟨⟨j, hj, hrest⟩, hp2⟩ | ⟨⟨j, hj, hrest⟩, hp1⟩)
    · refine ⟨eSum (Sum.inl j), by change (F₀ _).Adj (eqv₀ p _) (eqv₀ q _); rw [eSum.symm_apply_apply]; exact hj, fun i hi => ?_⟩
      change eqv₀ p (eSum.symm i) = eqv₀ q (eSum.symm i)
      cases hk : eSum.symm i with
      | inl j' => exact hrest j' fun h => hi (by rw [← eSum.apply_symm_apply i, hk, h])
      | inr j' => exact congrFun hp2 j'
    · refine ⟨eSum (Sum.inr j), by change (F₀ _).Adj (eqv₀ p _) (eqv₀ q _); rw [eSum.symm_apply_apply]; exact hj, fun i hi => ?_⟩
      change eqv₀ p (eSum.symm i) = eqv₀ q (eSum.symm i)
      cases hk : eSum.symm i with
      | inl j' => exact congrFun hp1 j'
      | inr j' => exact hrest j' fun h => hi (by rw [← eSum.apply_symm_apply i, hk, h])

private theorem exists_prime_piBox_of_connected :
    ∀ (N : ℕ) (V : Type) [Fintype V] [DecidableEq V], Fintype.card V ≤ N →
      ∀ (F : SimpleGraph V), F.Connected → Nontrivial V →
        ∃ (s : ℕ) (W : Fin s → Type) (_ : ∀ i, Fintype (W i)) (_ : ∀ i, DecidableEq (W i)) (F_fac : ∀ i, SimpleGraph (W i)),
          1 ≤ s ∧ (¬ IsPrimeGraph F → 2 ≤ s) ∧ (∀ i, IsPrimeGraph (F_fac i)) ∧ Nonempty (F ≃g piBox F_fac) := by
  intro N; induction N with
  | zero => intro V _ _ hle _ _ hnt; have := Fintype.one_lt_card_iff_nontrivial.2 hnt; omega
  | succ N ih =>
    intro V _ _ hle F hconn hnt
    by_cases hprime : IsPrimeGraph F
    · exact ⟨1, fun _ => V, fun _ => inferInstance, fun _ => inferInstance, fun _ => F,
        le_rfl, fun h => absurd hprime h, fun _ => hprime,
        ⟨⟨⟨fun v _ => v, fun z => z 0, fun _ => rfl, fun z => funext fun i => by fin_cases i; rfl⟩,
          ⟨fun ⟨_, hi, _⟩ => hi, fun h => ⟨0, h, fun j hj => absurd (Fin.eq_zero j) hj⟩⟩⟩⟩⟩
    · have hex : ∃ (β γ : Type) (G₁ : SimpleGraph β) (G₂ : SimpleGraph γ), Nontrivial β ∧ Nontrivial γ ∧ Nonempty (F ≃g G₁ □ G₂) := by
        by_contra h; push Not at h; exact hprime ⟨hconn, hnt, fun β γ G₁ G₂ hβ hγ => h β γ G₁ G₂ hβ hγ⟩
      obtain ⟨β, γ, G₁, G₂, hβ, hγ, ⟨e⟩⟩ := hex; classical
      have : Fintype (β × γ) := Fintype.ofEquiv V e.toEquiv
      have : Nonempty β := ⟨hβ.exists_pair_ne.choose⟩; have : Nonempty γ := ⟨hγ.exists_pair_ne.choose⟩
      have : Fintype β := Fintype.ofSurjective (Prod.fst : β × γ → β) Prod.fst_surjective
      have : Fintype γ := Fintype.ofSurjective (Prod.snd : β × γ → γ) Prod.snd_surjective
      have hcard : Fintype.card β * Fintype.card γ = Fintype.card V := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
        exact Nat.card_congr e.toEquiv.symm
      have hcβ := Fintype.one_lt_card_iff_nontrivial.2 hβ; have hcγ := Fintype.one_lt_card_iff_nontrivial.2 hγ
      have hconnP : (G₁ □ G₂).Connected := ⟨fun x y => let ⟨w⟩ := hconn.preconnected (e.symm x) (e.symm y);
        by simpa using (w.map e.toHom).reachable⟩
      obtain ⟨hc1, hc2⟩ := boxProd_connected_factors hconnP
      obtain ⟨s₁, W₁, _, _, F₁, hs₁, -, hp₁, ⟨e₁⟩⟩ := ih β (by nlinarith) G₁ hc1 hβ
      obtain ⟨s₂, W₂, _, _, F₂, hs₂, -, hp₂, ⟨e₂⟩⟩ := ih γ (by nlinarith) G₂ hc2 hγ
      obtain ⟨W, _, _, F_comb, hp_comb, ⟨isoBox⟩⟩ := piBox_combine_iso F₁ F₂ hp₁ hp₂
      let isoPair : (G₁ □ G₂) ≃g (piBox F₁ □ piBox F₂) :=
        ⟨e₁.toEquiv.prodCongr e₂.toEquiv, fun {p q} => by simp [SimpleGraph.boxProd_adj, e₁.map_rel_iff, e₂.map_rel_iff]⟩
      exact ⟨s₁ + s₂, W, inferInstance, inferInstance, F_comb, by omega, fun _ => by omega, hp_comb, ⟨e.trans (isoPair.trans isoBox)⟩⟩

theorem productGroup_of_not_isPrimeGraph {V : Type} [Fintype V] [DecidableEq V]
    {H : Subgroup (Perm V)} (hprim : IsPreprimitive H V) {F : SimpleGraph V}
    (hconn : F.Connected) (hnt : Nontrivial V) (hnot : ¬ IsPrimeGraph F)
    (haut : ∀ h ∈ H, ∀ u v : V, F.Adj (h u) (h v) ↔ F.Adj u v) :
    ∃ (m : ℕ) (Δ : Type) (_ : Fintype Δ) (_ : DecidableEq Δ), 2 ≤ m ∧ 2 ≤ Fintype.card Δ ∧
      ∃ e₀ : V ≃ (Fin m → Δ), H.map (permCongrHom e₀).toMonoidHom ≤ productGroup (⊤ : Subgroup (Perm Δ)) m := by
  classical
  obtain ⟨m, W, _, _, F_fac, -, hm2, hprime, ⟨e⟩⟩ := exists_prime_piBox_of_connected (Fintype.card V) V le_rfl F hconn hnt
  have hm2 : 2 ≤ m := hm2 hnot; let H' := H.map (permCongrHom e.toEquiv).toMonoidHom
  have hprim' : IsPreprimitive H' (∀ i, W i) := isPreprimitive_map_permCongr e.toEquiv hprim
  have haut' : ∀ g ∈ H', ∃ (τ : Perm (Fin m)) (ψ : ∀ c : Fin m, W c ≃ W (τ c)), ∀ z c, g z (τ c) = ψ c (z c) := by
    rintro _ ⟨h, hhH, rfl⟩; let φh : F ≃g F := ⟨h, fun {u v} => haut h hhH u v⟩
    obtain ⟨τ, ψ, hψ⟩ := aut_piBox_of_prime_general m W F_fac hprime (e.symm.trans (φh.trans e))
    exact ⟨τ, fun c => (ψ c).toEquiv, fun z c => hψ z c⟩
  let c₀ : Fin m := ⟨0, by omega⟩
  have hcoord_trans : ∀ j : Fin m, ∃ g ∈ H', ∃ (τ : Perm (Fin m)) (ψ : ∀ c, W c ≃ W (τ c)), (∀ z c, g z (τ c) = ψ c (z c)) ∧ τ c₀ = j := by
    let O : Set (Fin m) := {j | ∃ g ∈ H', ∃ (τ : Perm (Fin m)) (ψ : ∀ c, W c ≃ W (τ c)), (∀ z c, g z (τ c) = ψ c (z c)) ∧ τ c₀ = j}
    have hc₀O : c₀ ∈ O := ⟨1, H'.one_mem, 1, fun _ => Equiv.refl _, fun _ _ => rfl, rfl⟩
    have hfwd : ∀ g ∈ H', ∀ (τ : Perm (Fin m)) (ψ : ∀ c, W c ≃ W (τ c)), (∀ z c, g z (τ c) = ψ c (z c)) → ∀ c ∈ O, τ c ∈ O := by
      rintro g hg τ ψ hf c ⟨g₀, hg₀, τ₀, ψ₀, hf₀, hτ₀⟩
      exact ⟨g * g₀, H'.mul_mem hg hg₀, τ * τ₀, fun k => (ψ₀ k).trans (ψ (τ₀ k)),
        fun z k => by simp [Perm.mul_apply, hf, hf₀]; rfl, by simp [Perm.mul_apply, hτ₀]⟩
    have hbwd : ∀ g ∈ H', ∀ (τ : Perm (Fin m)) (ψ : ∀ c, W c ≃ W (τ c)), (∀ z c, g z (τ c) = ψ c (z c)) → ∀ k, τ k ∈ O → k ∈ O :=
      fun g hg τ ψ hf k hk => by
        let ψ' : ∀ c, W c ≃ W (τ⁻¹ c) := fun c => (Equiv.cast (congrArg W (perm_inv_apply_self τ c).symm)).trans (ψ (τ⁻¹ c)).symm
        have hinv : ∀ z c, g⁻¹ z (τ⁻¹ c) = ψ' c (z c) := fun z c => (ψ (τ⁻¹ c)).injective (by
          have h1 := hf (g⁻¹ z) (τ⁻¹ c); rw [perm_inv_apply_self g z] at h1
          dsimp only [ψ', Equiv.trans_apply]; rw [Equiv.apply_symm_apply, ← h1]
          have hcast : ∀ (c' : Fin m) (h : c' = c), z c' = Equiv.cast (congrArg W h.symm) (z c) := by rintro _ rfl; rfl
          exact hcast (τ (τ⁻¹ c)) (perm_inv_apply_self τ c))
        simpa using hfwd g⁻¹ (H'.inv_mem hg) τ⁻¹ ψ' hinv (τ k) hk
    intro j; by_contra hjO; let x₀ : ∀ i, W i := fun i => (hprime i).1.nonempty.some
    have hB : IsBlock H' {w : ∀ i, W i | ∀ c ∈ O, x₀ c = w c} :=
      isBlock_of_equiv_inv (fun u v : ∀ i, W i => ∀ c ∈ O, u c = v c)
        ⟨fun _ _ _ => rfl, fun h c hc => (h c hc).symm, fun h1 h2 c hc => (h1 c hc).trans (h2 c hc)⟩
        (fun g hg u v => by
          obtain ⟨τ, ψ, hf⟩ := haut' g hg
          exact ⟨fun h c hc => by
              have hτc : τ (τ⁻¹ c) = c := perm_inv_apply_self τ c; have h1 := hf u (τ⁻¹ c); have h2 := hf v (τ⁻¹ c)
              rw [h _ (hbwd g hg τ ψ hf (τ⁻¹ c) (hτc.symm ▸ hc))] at h1; have h3 := h1.trans h2.symm; rwa [hτc] at h3,
            fun h c hc => (ψ c).injective (by rw [← hf u c, ← hf v c]; exact h _ (hfwd g hg τ ψ hf c hc))⟩) x₀
    rcases hprim'.isTrivialBlock_of_isBlock hB with hsub | huniv
    · have := (hprime j).2.1; obtain ⟨d, hd⟩ := exists_ne (x₀ j)
      let x₁ : ∀ i, W i := fun i => if h : i = j then h ▸ d else x₀ i
      have hx₁B : x₁ ∈ {w : ∀ i, W i | ∀ c ∈ O, x₀ c = w c} := fun c hc => by
        simp only [x₁]
        split_ifs with h
        · exact absurd h (fun e => hjO (e ▸ hc))
        · rfl
      have hEq := congrFun (hsub hx₁B (fun _ _ => rfl)) j; simp only [x₁, ↓reduceDIte] at hEq; exact hd hEq
    · have := (hprime c₀).2.1; obtain ⟨d, hd⟩ := exists_ne (x₀ c₀)
      let x₁ : ∀ i, W i := fun i => if h : i = c₀ then h ▸ d else x₀ i
      have hEq := (huniv ▸ Set.mem_univ x₁ : x₁ ∈ {w : ∀ i, W i | ∀ c ∈ O, x₀ c = w c}) c₀ hc₀O
      simp only [x₁, ↓reduceDIte] at hEq; exact hd hEq.symm
  choose _ _ τI ψI _ hτI using hcoord_trans
  let Δ := W c₀; let isoW : ∀ i : Fin m, Δ ≃ W i := fun i => (ψI i c₀).trans (Equiv.cast (congrArg W (hτI i)))
  let ePi : (∀ i, W i) ≃ (Fin m → Δ) := Equiv.piCongrRight fun i => (isoW i).symm
  refine ⟨m, Δ, inferInstance, inferInstance, hm2, Fintype.one_lt_card_iff_nontrivial.2 (hprime c₀).2.1, e.toEquiv.trans ePi, ?_⟩
  rintro _ ⟨h, hhH, rfl⟩; obtain ⟨τ, ψ, hψ⟩ := haut' (permCongrHom e.toEquiv h) ⟨h, hhH, rfl⟩
  refine ⟨τ, fun c => (isoW c).trans ((ψ c).trans (isoW (τ c)).symm), fun _ => Subgroup.mem_top _, fun z c => ?_⟩
  change (isoW (τ c)).symm ((permCongrHom e.toEquiv h) (ePi.symm z) (τ c)) = (isoW (τ c)).symm (ψ c (isoW c (z c)))
  rw [hψ (ePi.symm z) c]; rfl

def coordStab {G V Δ : Type*} [Group G] {m : ℕ} (e₀ : V ≃ (Fin m → Δ)) (act : G →* Perm V) (v₀ : V)
    (φ : G → Fin m → Perm Δ) (hφ : ∀ g x j, e₀ (act g x) j = φ g j (e₀ x j)) (j : Fin m) : Subgroup G where
  carrier := {g | e₀ (act g v₀) j = e₀ v₀ j}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by change e₀ (act (a * b) v₀) j = e₀ v₀ j; rw [map_mul, Perm.mul_apply, hφ, hb, ← hφ]; exact ha
  inv_mem' {a} ha := by
    change e₀ (act a⁻¹ v₀) j = e₀ v₀ j
    have h1 := hφ a (act a⁻¹ v₀) j; rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Perm.one_apply] at h1
    exact (φ a j).injective (h1.symm.trans (ha.symm.trans (hφ a v₀ j)))

theorem coordStab_index {G V Δ : Type*} [Group G] [Fintype Δ] {m : ℕ}
    (e₀ : V ≃ (Fin m → Δ)) (act : G →* Perm V) (v₀ : V) (hsurj : Function.Surjective fun g : G => act g v₀)
    (φ : G → Fin m → Perm Δ) (hφ : ∀ g x j, e₀ (act g x) j = φ g j (e₀ x j)) (j : Fin m) :
    (coordStab e₀ act v₀ φ hφ j).index = Fintype.card Δ := by
  have hstep : ∀ a b : G, e₀ (act b v₀) j = φ a j (e₀ (act (a⁻¹ * b) v₀) j) := fun a b => by
    rw [← hφ a (act (a⁻¹ * b) v₀) j, ← Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
  let f : G ⧸ coordStab e₀ act v₀ φ hφ j → Δ := Quotient.lift (fun g => e₀ (act g v₀) j) fun a b hab => by
    rw [hstep a b, show e₀ (act (a⁻¹ * b) v₀) j = e₀ v₀ j from QuotientGroup.leftRel_apply.1 hab, ← hφ a v₀ j]
  have hbij : Function.Bijective f :=
    ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun a b hab => Quotient.sound (QuotientGroup.leftRel_apply.2 <|
      (φ a j).injective ((hstep a b).symm.trans (hab.symm.trans (hφ a v₀ j))))) h,
     fun d => by
       obtain ⟨g, hg⟩ := hsurj (e₀.symm (Function.update (e₀ v₀) j d))
       dsimp only at hg; exact ⟨QuotientGroup.mk g, by change e₀ (act g v₀) j = d; rw [hg]; simp⟩⟩
  rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]

theorem subgroupOf_map_equiv_image {α β : Type*} {H S : Subgroup (Perm α)} (hSH : S ≤ H) (e : α ≃ β) :
    let H' := H.map (permCongrHom e).toMonoidHom
    let φ : H ≃* H' := Subgroup.equivMapOfInjective H (permCongrHom e).toMonoidHom (permCongrHom e).injective
    ((S.subgroupOf H).map φ.toMonoidHom).map H'.subtype = S.map (permCongrHom e).toMonoidHom := by
  intro H' φ; ext g
  exact ⟨fun ⟨_, ⟨⟨x, _⟩, hx, rfl⟩, h⟩ => h ▸ ⟨x, hx, rfl⟩, fun ⟨x, hx, h⟩ => h ▸ ⟨φ ⟨x, hSH hx⟩, ⟨⟨x, hSH hx⟩, hx, rfl⟩, rfl⟩⟩

theorem coordAct_of_le_base {G V Δ : Type*} [Group G] {m : ℕ} (e₀ : V ≃ (Fin m → Δ))
    (act : G →* Perm V) {S : Subgroup (Perm V)}
    (hBase : S.map (permCongrHom e₀).toMonoidHom ≤ baseGroup (⊤ : Subgroup (Perm Δ)) m)
    (hact : ∀ g, act g ∈ S) :
    ∀ g : G, ∃ σ : Fin m → Perm Δ, ∀ x j, e₀ (act g x) j = σ j (e₀ x j) := fun g => by
  obtain ⟨σ, -, hσ⟩ := mem_baseGroup.1 (hBase ⟨act g, hact g, rfl⟩)
  exact ⟨σ, fun x j => by simpa [permCongrHom, Equiv.permCongr_apply] using (congrFun (congrArg (fun p : Perm (Fin m → Δ) => p (e₀ x)) hσ) j).symm⟩

/-- **Lemma A.5 (component form)**: for finite nonabelian simple `T` and primitive
`H ≤ holomorphPerm T` containing `T_L` and `T_R`, every nontrivial symmetrized orbital graph of
`H` on `T` is connected and Cartesian-prime. -/
theorem cartPrime_of_holomorph_comp (hBPS : BaddeleyPraegerSchneider2004)
    {T : Type} [Group T] [Fintype T] [DecidableEq T]
    (hSimple : IsSimpleGroup T) (_hNonab : ∃ x y : T, x * y ≠ y * x)
    {H : Subgroup (Perm T)} (hprim : IsPreprimitive H T)
    (hL : (leftMulHom T).range ≤ H) (hR : (rightMulHom T).range ≤ H)
    (hHol : H ≤ holomorphPerm T) {x₀ y₀ : T} (hne : x₀ ≠ y₀) :
    IsPrimeGraph (symOrbGraph H x₀ y₀ hne) := by
  classical
  have hconn := symOrbGraph_connected_of_isPreprimitive hprim hne; have hnt : Nontrivial T := ⟨⟨x₀, y₀, hne⟩⟩
  by_contra hnot
  obtain ⟨m, Δ, _, _, hm2, hcardΔ, e₀, hHle⟩ :=
    productGroup_of_not_isPrimeGraph hprim hconn hnt hnot (fun h hh => symOrbGraph_aut hne hh)
  set H' := H.map (permCongrHom e₀).toMonoidHom; set TL := (leftMulHom T).range
  have hleft_inj : Function.Injective (leftMulHom T) := fun a b h => by simpa [leftMulHom] using congrArg (fun p : Perm T => p 1) h
  have hTL_norm : (TL.subgroupOf H).Normal := ⟨fun ⟨g, _⟩ ⟨t, hgt⟩ ⟨h, hhH⟩ => by
    obtain ⟨s, α, hα⟩ := hHol hhH; refine ⟨s * α t * s⁻¹, Equiv.ext fun x => ?_⟩
    have hinv : h⁻¹ x = α.symm (s⁻¹ * x) := h.injective (by rw [perm_inv_apply_self, hα, MulEquiv.apply_symm_apply, mul_inv_cancel_left])
    have hg' : g (h⁻¹ x) = t * h⁻¹ x := congrArg (fun p : Perm T => p (h⁻¹ x)) hgt.symm
    change (s * α t * s⁻¹) * x = h (g (h⁻¹ x)); rw [hg', hinv, hα, map_mul, MulEquiv.apply_symm_apply]; group⟩
  have hTL_simple : IsSimpleGroup TL := MulEquiv.isSimpleGroup (MulEquiv.ofBijective (leftMulHom T).rangeRestrict
    ⟨fun _ _ h => hleft_inj (congrArg Subtype.val h), (leftMulHom T).rangeRestrict_surjective⟩).symm
  have hTL_min : IsMinimalNormal (TL.subgroupOf H) := ⟨hTL_norm, fun hbot => by
    obtain ⟨a, ha⟩ := exists_ne (1 : T)
    have hm : (⟨leftMulHom T a, hL ⟨a, rfl⟩⟩ : H) ∈ (⊥ : Subgroup H) := hbot ▸ (⟨a, rfl⟩ : (⟨leftMulHom T a, hL ⟨a, rfl⟩⟩ : H) ∈ TL.subgroupOf H)
    rw [Subgroup.mem_bot] at hm; exact ha (hleft_inj ((congrArg Subtype.val hm).trans (map_one (leftMulHom T)).symm)),
   fun N hN hNle => by
    let N' : Subgroup TL := (N.map H.subtype).subgroupOf TL
    have : N'.Normal := ⟨fun ⟨n, _⟩ ⟨n₀, hn₀, hEq⟩ ⟨t, htTL⟩ =>
      ⟨⟨t, hL htTL⟩ * n₀ * ⟨t, hL htTL⟩⁻¹, hN.conj_mem n₀ hn₀ ⟨t, hL htTL⟩, by change n₀.1 = n at hEq; change t * n₀.1 * t⁻¹ = t * n * t⁻¹; rw [hEq]⟩⟩
    rcases hTL_simple.eq_bot_or_eq_top_of_normal N' with hbot | htop
    · left; rw [eq_bot_iff]; intro n hn; have hm : (⟨n.1, hNle hn⟩ : TL) ∈ N' := ⟨n, hn, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hm; exact Subgroup.mem_bot.2 (Subtype.ext (congrArg (fun x : TL => x.1) hm))
    · right; refine le_antisymm hNle fun n hn => by obtain ⟨n₀, hn₀, hEq⟩ := (htop ▸ Subgroup.mem_top (⟨n.1, hn⟩ : TL) : _ ∈ N'); rwa [← Subtype.ext hEq]⟩
  let φ : H ≃* H' := Subgroup.equivMapOfInjective H (permCongrHom e₀).toMonoidHom (permCongrHom e₀).injective
  have hM_eq := subgroupOf_map_equiv_image hL e₀
  have hM_trans : IsPretransitive (((TL.subgroupOf H).map φ.toMonoidHom).map H'.subtype) (Fin m → Δ) := by
    rw [hM_eq]; exact ⟨fun u v => ⟨⟨permCongrHom e₀ (leftMulHom T (e₀.symm v * (e₀.symm u)⁻¹)), ⟨_, ⟨_, rfl⟩, rfl⟩⟩, by change e₀ ((e₀.symm v * (e₀.symm u)⁻¹) * e₀.symm u) = v; simp⟩⟩
  have hM_base : TL.map (permCongrHom e₀).toMonoidHom ≤ baseGroup (⊤ : Subgroup (Perm Δ)) m :=
    hM_eq ▸ hBPS Δ ⊤ m H' hcardΔ hm2 hHle _ (isMinimalNormal_map_mulEquiv φ hTL_min) hM_trans
  choose φL hφL using coordAct_of_le_base e₀ (leftMulHom T) hM_base (fun t => ⟨t, rfl⟩)
  let K := coordStab e₀ (leftMulHom T) 1 φL hφL; let j₀ : Fin m := ⟨0, by omega⟩
  have hK_idx : (K j₀).index = Fintype.card Δ := coordStab_index e₀ (leftMulHom T) 1 (fun t => ⟨t, mul_one t⟩) φL hφL j₀
  let N₀ : Subgroup T := Subgroup.normalizer (K j₀ : Set T); set k₀ := N₀.index; set a := Fintype.card Δ
  have hcardT : Nat.card T = a ^ m := by rw [Nat.card_congr e₀, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hk₀_le_a : k₀ ≤ a := Nat.le_of_dvd (by omega) (hK_idx ▸ Subgroup.index_dvd_of_le (Subgroup.le_normalizer : K j₀ ≤ N₀))
  have hN₀_ne_top : N₀ ≠ ⊤ := fun htop => by
    have : (K j₀).Normal := Subgroup.normalizer_eq_top_iff.1 htop
    rcases hSimple.eq_bot_or_eq_top_of_normal (K j₀) with hbot | hKtop
    · have h1 : (K j₀).index = Nat.card T := by rw [hbot, Subgroup.index_bot]
      have hlt : a < a ^ m := by
        calc a = a ^ 1 := (pow_one a).symm
          _ < a ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    · have h1 : (K j₀).index = 1 := by rw [hKtop, Subgroup.index_top]
      omega
  have hk₀_ge_2 : 2 ≤ k₀ := by by_contra hlt; have := Subgroup.index_pos (H := N₀); exact hN₀_ne_top (Subgroup.index_eq_one.1 (by omega))
  have hInn_act : ∀ s : T, ∃ τ : Perm (Fin m), ∀ t : T, t ∈ K j₀ ↔ s * t * s⁻¹ ∈ K (τ j₀) := fun s => by
    obtain ⟨τ, σ, -, hform⟩ := hHle ⟨_, H.mul_mem (hL ⟨s, rfl⟩) (hR ⟨s, rfl⟩), rfl⟩; refine ⟨τ, fun t => ?_⟩
    have hfix : ((permCongrHom e₀).toMonoidHom (leftMulHom T s * rightMulHom T s)) (e₀ 1) = e₀ 1 := by
      rw [MulEquiv.coe_toMonoidHom]; change (Equiv.permCongr e₀ _) (e₀ 1) = e₀ 1
      rw [Equiv.permCongr_apply, e₀.symm_apply_apply]; congr 1; change s * (1 * s⁻¹) = 1; simp
    have hσ0 : σ j₀ (e₀ 1 j₀) = e₀ 1 (τ j₀) := by have := hform (e₀ 1) j₀; rw [hfix] at this; exact this.symm
    have hst : e₀ (s * t * s⁻¹) (τ j₀) = σ j₀ (e₀ t j₀) := by
      simpa [permCongrHom, Equiv.permCongr_apply, leftMulHom, rightMulHom, mul_assoc] using hform (e₀ t) j₀
    change e₀ (t * 1) j₀ = e₀ 1 j₀ ↔ e₀ ((s * t * s⁻¹) * 1) (τ j₀) = e₀ 1 (τ j₀)
    simp only [mul_one, hst, ← hσ0]; exact (σ j₀).injective.eq_iff.symm
  choose τInn hτInn using hInn_act
  have hk₀_le_m : k₀ ≤ m := by
    have hle := Nat.card_le_card_of_injective (fun q : T ⧸ N₀ => τInn q.out j₀) fun q₁ q₂ hq => by
      dsimp only at hq
      have hmem : q₁.out⁻¹ * q₂.out ∈ N₀ := Subgroup.mem_normalizer_iff.2 fun t => by
        have h1 := hτInn q₂.out t; have h2 := hτInn q₁.out ((q₁.out⁻¹ * q₂.out) * t * (q₁.out⁻¹ * q₂.out)⁻¹)
        rw [show q₁.out * ((q₁.out⁻¹ * q₂.out) * t * (q₁.out⁻¹ * q₂.out)⁻¹) * q₁.out⁻¹ = q₂.out * t * q₂.out⁻¹ by group, hq] at h2
        exact h1.trans h2.symm
      exact (Quotient.out_eq q₁).symm.trans ((Quotient.sound (QuotientGroup.leftRel_apply.2 hmem)).trans (Quotient.out_eq q₂))
    rwa [← Subgroup.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  let actHom : T →* Perm (T ⧸ N₀) := MulAction.toPermHom T (T ⧸ N₀)
  have hker_bot : actHom.ker = ⊥ := (hSimple.eq_bot_or_eq_top_of_normal actHom.ker).resolve_right fun htop =>
    hN₀_ne_top (eq_top_iff.2 fun t _ => by
      have ht1 : actHom t = 1 := MonoidHom.mem_ker.1 (htop.symm ▸ Subgroup.mem_top t)
      have h1 : (QuotientGroup.mk (t * 1) : T ⧸ N₀) = QuotientGroup.mk (1 : T) := congrArg (fun p => p (QuotientGroup.mk (1 : T))) ht1
      rw [mul_one, QuotientGroup.eq, mul_one] at h1; exact N₀.inv_mem_iff.1 h1)
  have hcard_le_fac : Nat.card T ≤ Nat.factorial k₀ := by
    have hle := Nat.card_le_card_of_injective actHom ((MonoidHom.ker_eq_bot_iff actHom).1 hker_bot)
    rwa [Nat.card_perm, ← Subgroup.index_eq_card] at hle
  have := hs_no_product_decomp_base hk₀_ge_2 hk₀_le_a hk₀_le_m; omega

/-- **Lemma A.5**: For primitive `GalLab f ℓ` of O'Nan–Scott type `TW` or `HC`, every nontrivial
symmetrized component orbital graph on `T` is connected and Cartesian-prime. -/
theorem cartPrime_of_tw_hc (hPrimLit : PrimitiveLiterature) {f : ℤ[X]} {ℓ : Labelling f}
    (hprim : IsPrimitiveGal f) (htwhc : IsTWType (GalLab f ℓ) ∨ IsHCType (GalLab f ℓ)) :
    ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T) (r : ℕ),
      IsSimpleGroup T ∧ (∃ x y : T, x * y ≠ y * x) ∧ 2 ≤ r ∧
      ∃ ι : Fin f.natDegree ≃ (Fin r → T),
        let G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
        baseGroup (leftMulHom T).range r ≤ G' ∧ G' ≤ productGroup (holomorphPerm T) r ∧
        (∀ i j : Fin r, ∃ g ∈ G', ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm T,
          (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j) ∧
        ∀ c : Fin r, IsPreprimitive (prodCompGroup G' c) T ∧ prodCompGroup G' c ≤ holomorphPerm T ∧
          ∀ (x₀ y₀ : T) (hne : x₀ ≠ y₀), IsPrimeGraph (symOrbGraph (prodCompGroup G' c) x₀ y₀ hne) := by
  have hfinish : ∀ (T : Type) [Group T] [Fintype T] [DecidableEq T] (r : ℕ),
      IsSimpleGroup T → (∃ x y : T, x * y ≠ y * x) → 2 ≤ r → ∀ (ι : Fin f.natDegree ≃ (Fin r → T)),
      let G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
      baseGroup (leftMulHom T).range r ≤ G' → G' ≤ productGroup (holomorphPerm T) r →
      (∀ c, (rightMulHom T).range ≤ prodCompGroup G' c) →
      ∀ c : Fin r, IsPreprimitive (prodCompGroup G' c) T ∧ prodCompGroup G' c ≤ holomorphPerm T ∧
        ∀ (x₀ y₀ : T) (hne : x₀ ≠ y₀), IsPrimeGraph (symOrbGraph (prodCompGroup G' c) x₀ y₀ hne) :=
    fun T _ _ _ r hS hN _ ι hBL hTop hR c => by
      have hntT : Nontrivial T := let ⟨x, y, hxy⟩ := hN; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
      have hHp := prodCompGroup_isPreprimitive_of_global (isPreprimitive_map_permCongr ι ((isPrimitiveGal_iff ℓ).1 hprim))
        (hTop.trans (productGroup_mono le_top r)) c
      have hHh := prodCompGroup_le_of_le_productGroup hTop c
      exact ⟨hHp, hHh, fun _ _ hne => cartPrime_of_holomorph_comp hPrimLit.bpsSocleInBase hS hN hHp
        (le_prodCompGroup_of_baseGroup_le hBL c) (hR c) hHh hne⟩
  rcases htwhc with ⟨T, hGrp, hFin, hDec, r, hS, hN, hr2, ι, hBase, hTop, -, -, hTrans, hInn⟩ |
                    ⟨T, hGrp, hFin, hDec, r, hS, hN, hr2, ι, hBase, hTop, hTrans⟩
  · let _ := hGrp; let _ := hFin; let _ := hDec
    refine ⟨T, hGrp, hFin, hDec, r, hS, hN, hr2, ι, hBase, hTop, hTrans, hfinish T r hS hN hr2 ι hBase hTop fun c => ?_⟩
    rintro _ ⟨t, rfl⟩; obtain ⟨g, hgG', -, τ, hτc, σ, hform, hσc⟩ := hInn c t
    rw [show rightMulHom T t = (leftMulHom T t)⁻¹ * σ c from Equiv.ext fun x => by simp [Perm.mul_apply, hσc, leftMulHom, rightMulHom, mul_assoc]]
    exact (prodCompGroup _ c).mul_mem ((prodCompGroup _ c).inv_mem (le_prodCompGroup_of_baseGroup_le hBase c ⟨t, rfl⟩)) ⟨g, hgG', τ, σ, hform, hτc, rfl⟩
  · let _ := hGrp; let _ := hFin; let _ := hDec
    have hBL : baseGroup (leftMulHom T).range r ≤ _ := fun _ ⟨σ, hσ, h⟩ => hBase ⟨σ, fun i hi => Subgroup.mem_sup_left (hσ i hi), h⟩
    have hBR : baseGroup (rightMulHom T).range r ≤ _ := fun _ ⟨σ, hσ, h⟩ => hBase ⟨σ, fun i hi => Subgroup.mem_sup_right (hσ i hi), h⟩
    exact ⟨T, hGrp, hFin, hDec, r, hS, hN, hr2, ι, hBL, hTop, hTrans,
      hfinish T r hS hN hr2 ι hBL hTop fun c => le_prodCompGroup_of_baseGroup_le hBR c⟩

end LemmaA5

end

end GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

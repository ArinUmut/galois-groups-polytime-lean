import GaloisGroups.E2E.Geometry.RecognizePLY
import GaloisGroups.E2E.Geometry.Quotient
import GaloisGroups.E2E.Geometry.ContractBridge
import GaloisGroups.E2E.Classical.Orders
import GaloisGroups.E2E.Classical.OuterQuotient

/-!
# The quotient `A/S` in family (Y)

`S = V ⋊ Sp(B)`, `A = V ⋊ ΓSp(B)`. The pair `(S, A)` is reduced to the linear pair
`Sp(B) ≤ ΓSp(B)` by the homomorphism `π ↦ π - π(0)` (`linHomA`), whose preimage of `Sp(B)` is
`V ⋊ Sp(B)` (`goodPair_affine`).

For the linear pair: `Sp(B) ⊴ ΓSp(B)` (`Sp_normal_GammaSp`); `ΓSp^{(2)} ≤ Sp` since `g ↦ σ_g` maps to
the commutative group `Aut K` and the multiplier is multiplicative on linear similitudes
(`derivedSeries_GammaSp_two_le`); `|ΓSp : Sp| ≤ (q - 1)·|Aut K|` by WP-5's `card_GammaSp_le`.
With `|Aut 𝔽_q| = e ≤ q` this gives `|A : S| ≤ q² ≤ q^m = n` (`goodPair_ASp`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

section Affine

variable {V : Type*} [AddCommGroup V]

theorem zero_of_add {g : Perm V} (h : ∀ x y, g (x + y) = g x + g y) : g 0 = 0 := by
  simpa using h 0 0

theorem affine_lin_mem {H₀ : Subgroup (Perm V)} (hH : ∀ g ∈ H₀, ∀ x y, g (x + y) = g x + g y) {π : Perm V}
    (hπ : π ∈ affineImage H₀ hH) : Equiv.addRight (-(π 0)) * π ∈ H₀ := by
  obtain ⟨g, hg, b, h⟩ := hπ
  have : Equiv.addRight (-(π 0)) * π = g := Equiv.ext fun x => by
    simp only [Perm.mul_apply, Equiv.coe_addRight, h, zero_of_add (hH g hg)]
    abel
  rw [this]; exact hg

/-- The linear part `π ↦ π - π(0)` of an affine map, a homomorphism `V ⋊ A₀ → A₀`. -/
def linHomA {A₀ : Subgroup (Perm V)} (hA : ∀ g ∈ A₀, ∀ x y, g (x + y) = g x + g y) :
    affineImage A₀ hA →* A₀ where
  toFun π := ⟨Equiv.addRight (-((π : Perm V) 0)) * π, affine_lin_mem hA π.2⟩
  map_one' := Subtype.ext (Equiv.ext fun x => by simp)
  map_mul' π₁ π₂ := by
    obtain ⟨g, hg, b, h⟩ := π₁.2
    apply Subtype.ext; apply Equiv.ext; intro x
    change (π₁ : Perm V) ((π₂ : Perm V) x) + -((π₁ : Perm V) ((π₂ : Perm V) 0)) =
      (π₁ : Perm V) ((π₂ : Perm V) x + -((π₂ : Perm V) 0)) + -((π₁ : Perm V) 0)
    have hneg : g (-((π₂ : Perm V) 0)) = -g ((π₂ : Perm V) 0) :=
      map_neg (AddMonoidHom.mk' g (hA g hg)) _
    rw [h, h, h, h, hA g hg, hneg, zero_of_add (hA g hg)]
    abel

theorem linHomA_apply {A₀ : Subgroup (Perm V)} (hA : ∀ g ∈ A₀, ∀ x y, g (x + y) = g x + g y)
    (π : affineImage A₀ hA) (x : V) :
    ((linHomA hA π : A₀) : Perm V) x = (π : Perm V) x + -((π : Perm V) 0) := rfl

theorem linHomA_surjective {A₀ : Subgroup (Perm V)}
    (hA : ∀ g ∈ A₀, ∀ x y, g (x + y) = g x + g y) : Function.Surjective (linHomA hA) := by
  rintro ⟨g, hg⟩
  refine ⟨⟨g, g, hg, 0, fun x => (add_zero _).symm⟩, Subtype.ext (Equiv.ext fun x => ?_)⟩
  rw [linHomA_apply]
  simp [zero_of_add (hA g hg)]

theorem subgroupOf_affine_eq {H₀ A₀ : Subgroup (Perm V)}
    (hH : ∀ g ∈ H₀, ∀ x y, g (x + y) = g x + g y) (hA : ∀ g ∈ A₀, ∀ x y, g (x + y) = g x + g y) :
    (affineImage H₀ hH).subgroupOf (affineImage A₀ hA) =
      (H₀.subgroupOf A₀).comap (linHomA hA) := by
  ext π
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    exact affine_lin_mem hH h
  · intro h
    refine ⟨_, h, (π : Perm V) 0, fun x => ?_⟩
    change (π : Perm V) x = (π : Perm V) x + -((π : Perm V) 0) + (π : Perm V) 0
    abel

/-- `GoodPair` passes from `H₀ ≤ A₀` to `V ⋊ H₀ ≤ V ⋊ A₀`. -/
theorem goodPair_affine {H₀ A₀ : Subgroup (Perm V)}
    (hH : ∀ g ∈ H₀, ∀ x y, g (x + y) = g x + g y) (hA : ∀ g ∈ A₀, ∀ x y, g (x + y) = g x + g y)
    {n : ℕ} (h : GoodPair H₀ A₀ n) : GoodPair (affineImage H₀ hH) (affineImage A₀ hA) n := by
  obtain ⟨hN, ⟨k, hk⟩, hidx⟩ := h
  unfold GoodPair
  rw [subgroupOf_affine_eq hH hA]
  refine ⟨hN.comap _, ⟨k, fun x hx => ?_⟩, ?_⟩
  · rw [Subgroup.mem_comap]
    exact hk (Subgroup.map_derivedSeries_le_derivedSeries (linHomA hA) k ⟨x, hx, rfl⟩)
  · rw [Subgroup.index_comap_of_surjective _ (linHomA_surjective hA)]
    exact hidx

end Affine

section Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V)

/-- `g` is additive, `σ`-semilinear and multiplies `B` by `c` after `σ`. -/
def IsSSim (g : Perm V) (σ : K ≃+* K) (c : K) : Prop :=
  (∀ x y, g (x + y) = g x + g y) ∧ (∀ (a : K) x, g (a • x) = σ a • g x) ∧
    ∀ x y, B (g x) (g y) = c * σ (B x y)

variable {B}

theorem IsSSim.mul {g h : Perm V} {σ τ : K ≃+* K} {c d : K} (hg : IsSSim B g σ c)
    (hh : IsSSim B h τ d) : IsSSim B (g * h) (τ.trans σ) (c * σ d) := by
  refine ⟨fun x y => ?_, fun a x => ?_, fun x y => ?_⟩
  · simp only [Perm.mul_apply, hh.1, hg.1]
  · simp only [Perm.mul_apply, hh.2.1, hg.2.1, RingEquiv.trans_apply]
  · simp only [Perm.mul_apply, hg.2.2, hh.2.2, map_mul, RingEquiv.trans_apply, mul_assoc]

theorem IsSSim.inv {g : Perm V} {σ : K ≃+* K} {c : K} (hc : c ≠ 0) (hg : IsSSim B g σ c) :
    IsSSim B g⁻¹ σ.symm (σ.symm c⁻¹) := by
  have hgi : ∀ x, g (g⁻¹ x) = x := fun x => g.apply_symm_apply x
  refine ⟨fun x y => g.injective ?_, fun a x => g.injective ?_, fun x y => ?_⟩
  · rw [hg.1, hgi, hgi, hgi]
  · rw [hg.2.1, hgi, hgi, RingEquiv.apply_symm_apply]
  · apply σ.injective
    have := hg.2.2 (g⁻¹ x) (g⁻¹ y)
    rw [hgi, hgi] at this
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, this, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]

theorem IsSSim.congr {g : Perm V} {σ σ' : K ≃+* K} {c c' : K} (hg : IsSSim B g σ c)
    (hσ : ∀ a, σ a = σ' a) (hc : c = c') : IsSSim B g σ' c' := by
  refine ⟨hg.1, fun a x => ?_, fun x y => ?_⟩
  · rw [hg.2.1, hσ]
  · rw [hg.2.2, hσ, hc]

theorem mem_GammaSp_iff {g : Perm V} : g ∈ GammaSp K V B ↔ ∃ σ c, c ≠ 0 ∧ IsSSim B g σ c := by
  constructor
  · rintro ⟨σ, c, hc, ha, hs, hb⟩; exact ⟨σ, c, hc, ha, hs, hb⟩
  · rintro ⟨σ, c, hc, ha, hs, hb⟩; exact ⟨σ, c, hc, ha, hs, hb⟩

theorem isSSim_of_mem_Sp {g : Perm V} (hg : g ∈ Sp K V B) : IsSSim B g (RingEquiv.refl K) 1 := by
  obtain ⟨L, hL, rfl⟩ := hg
  exact ⟨fun x y => L.map_add x y, fun a x => L.map_smul a x, fun x y => by
    simp only [RingEquiv.refl_apply, one_mul]; exact hL x y⟩

theorem mem_Sp_of_isSSim {g : Perm V} (hg : IsSSim B g (RingEquiv.refl K) 1) : g ∈ Sp K V B := by
  let L : V ≃ₗ[K] V :=
    { toFun := g, invFun := g.symm, map_add' := hg.1, map_smul' := hg.2.1,
      left_inv := g.left_inv, right_inv := g.right_inv }
  refine ⟨L, fun x y => ?_, rfl⟩
  have := hg.2.2 x y
  simp only [RingEquiv.refl_apply, one_mul] at this
  exact this

/-- `Sp(B) ⊴ ΓSp(B)`. -/
theorem Sp_normal_GammaSp : ((Sp K V B).subgroupOf (GammaSp K V B)).Normal := by
  constructor
  rintro ⟨n, hn'⟩ hn ⟨g, hg⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  obtain ⟨σ, c, hc, hgs⟩ := mem_GammaSp_iff.1 hg
  have h := ((hgs.mul (isSSim_of_mem_Sp hn)).mul (hgs.inv hc))
  refine mem_Sp_of_isSSim (h.congr (fun a => ?_) ?_)
  · simp
  · simp [hc]

variable [Finite K] [Nontrivial V]

theorem isSSim_of_ker {g : GammaSp K V B}
    (hg : g ∈ ((gammaSigma K V).comp (Subgroup.inclusion (GaloisGroups.E2E.GammaSp_le_GammaL B))).ker) :
    ∃ c, c ≠ 0 ∧ IsSSim B (g : Perm V) (RingEquiv.refl K) c := by
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at hg
  obtain ⟨c, hc, hb⟩ := GammaSp_spec B g.2
  obtain ⟨σ, c', -, ha, -, -⟩ := g.2
  refine ⟨c, hc, ha, fun a x => ?_, fun x y => ?_⟩
  · have := gammaSigma_spec (⟨g, GaloisGroups.E2E.GammaSp_le_GammaL B g.2⟩ : GammaL K V) a x
    change (g : Perm V) (a • x) = gammaSigma K V (Subgroup.inclusion (GaloisGroups.E2E.GammaSp_le_GammaL B) g) a •
      (g : Perm V) x at this
    rw [this, hg]; rfl
  · have := hb x y
    change B ((g : Perm V) x) ((g : Perm V) y) =
      c * gammaSigma K V (Subgroup.inclusion (GaloisGroups.E2E.GammaSp_le_GammaL B) g) (B x y) at this
    rw [this, hg]; rfl

/-- `ΓSp(B)^{(2)} ≤ Sp(B)`. -/
theorem derivedSeries_GammaSp_two_le :
    Subgroup.derivedSeries (GammaSp K V B) 2 ≤ (Sp K V B).subgroupOf (GammaSp K V B) := by
  set f := (gammaSigma K V).comp (Subgroup.inclusion (GaloisGroups.E2E.GammaSp_le_GammaL B))
  have h1 : ⁅(⊤ : Subgroup (GammaSp K V B)), ⊤⁆ ≤ f.ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact ringAut_mul_comm _ _
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
  refine (Subgroup.commutator_mono h1 h1).trans ?_
  rw [Subgroup.commutator_le]
  intro a ha b hb
  obtain ⟨c, hc, hca⟩ := isSSim_of_ker ha
  obtain ⟨d, hd, hdb⟩ := isSSim_of_ker hb
  rw [Subgroup.mem_subgroupOf, commutatorElement_def]
  have h := ((hca.mul hdb).mul (hca.inv hc)).mul (hdb.inv hd)
  refine mem_Sp_of_isSSim (h.congr (fun x => rfl) ?_)
  simp only [RingEquiv.trans_apply, RingEquiv.refl_apply, RingEquiv.symm_refl]
  field_simp

/-- `|ΓSp(B) : Sp(B)| ≤ (q - 1)·|Aut K|`. -/
theorem index_Sp_GammaSp_le [Finite V] :
    ((Sp K V B).subgroupOf (GammaSp K V B)).index ≤ (Nat.card K - 1) * Nat.card (RingAut K) := by
  have h1 := Subgroup.index_mul_card ((Sp K V B).subgroupOf (GammaSp K V B))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Sp_le_GammaSp K B)).toEquiv] at h1
  have h2 := card_GammaSp_le (K := K) (V := V) B
  have hpos : 0 < Nat.card (Sp K V B) := Nat.card_pos
  rw [← h1, mul_assoc, mul_comm (Nat.card _)] at h2
  calc _ ≤ _ := Nat.le_of_mul_le_mul_right (by rw [mul_comm]; linarith [h2]) hpos

theorem goodPair_Sp [Finite V] :
    GoodPair (Sp K V B) (GammaSp K V B) ((Nat.card K - 1) * Nat.card (RingAut K)) :=
  ⟨Sp_normal_GammaSp, ⟨2, derivedSeries_GammaSp_two_le⟩, index_Sp_GammaSp_le⟩

end Linear

/-- `|Aut K|` is invariant under field isomorphism. -/
def ringAutCongr {K L : Type*} [Field K] [Field L] (ρ : K ≃+* L) : RingAut K ≃ RingAut L where
  toFun σ := (ρ.symm.trans σ).trans ρ
  invFun τ := (ρ.trans τ).trans ρ.symm
  left_inv σ := RingEquiv.ext fun x => by simp
  right_inv τ := RingEquiv.ext fun x => by simp

theorem card_ringAut_le (K : Type) [Field K] [Finite K] : Nat.card (RingAut K) ≤ Nat.card K := by
  obtain ⟨p, hp, e, he, ⟨ρ⟩⟩ := exists_galoisField K
  rw [Nat.card_congr (ringAutCongr ρ), card_ringAut_galoisField p (by omega : e ≠ 0),
    Nat.card_congr ρ.toEquiv, GaloisField.card p e (by omega)]
  exact e_le_q hp.out

/-- **The quotient in family (Y)**: `V ⋊ Sp(B) ⊴ V ⋊ ΓSp(B)`, solvable quotient, index `≤ q^m`. -/
theorem goodPair_ASp {K : Type} [Field K] [Finite K] {m : ℕ} (hm : 2 ≤ m)
    (B : LinearMap.BilinForm K (Fin m → K)) :
    GoodPair (ASp K B) (AGammaSp K B) (Nat.card (Fin m → K)) := by
  have : Nontrivial (Fin m → K) := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    infer_instance
  obtain ⟨hN, hd, hidx⟩ := goodPair_affine (fun _ hg => Sp_add K B hg)
    (fun _ hg => GammaSp_add K B hg) (goodPair_Sp (B := B))
  refine ⟨hN, hd, hidx.trans ?_⟩
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have h1 := card_ringAut_le K
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
  calc (Nat.card K - 1) * Nat.card (RingAut K) ≤ Nat.card K * Nat.card K :=
        Nat.mul_le_mul (by omega) h1
    _ = Nat.card K ^ 2 := (sq _).symm
    _ ≤ Nat.card K ^ m := Nat.pow_le_pow_right (by omega) hm

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- **Proposition 4.8, family (Y) with `q ≥ 3`**, with the properties of `RecognitionSpec'`. -/
theorem recogPLY_good_Y (hSp : SpTransPairs) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {kL : ℕ} (hk : 2 ≤ kL) (hK : 3 ≤ Nat.card K)
    {B : LinearMap.BilinForm K (Fin (kL + 2) → K)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Ω ≃ (Fin (kL + 2) → K)) (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B) (kP : ℕ)
    (o : Ω) {F₀ : Type} [Field F₀] (ρ₀ : K ≃+* F₀) :
    ∃ S A, recogPLY G kP kL o F₀ = some (S, A) ∧ S ≤ G ∧ G ≤ A ∧ (S.subgroupOf G).Normal ∧
      GoodPair S A (Fintype.card Ω) := by
  obtain ⟨S, A, hrec, hSG, hGA⟩ := recogPLY_le_Y hSp hk hK hBa hBn ι hS hA kP o ρ₀
  rw [recogPLY_Y hSp hk hK hBa hBn ι hS hA kP o ρ₀, Option.some.injEq, Prod.mk.injEq] at hrec
  obtain ⟨rfl, rfl⟩ := hrec
  have hg := goodPair_tr ι.symm (goodPair_ASp (by omega : 2 ≤ kL + 2) B)
  rw [← Nat.card_congr ι, Nat.card_eq_fintype_card] at hg
  exact ⟨_, _, recogPLY_Y hSp hk hK hBa hBn ι hS hA kP o ρ₀, hSG, hGA,
    normal_of_le hg.1 hSG hGA, hg⟩

end GaloisGroups.E2E.Geometry

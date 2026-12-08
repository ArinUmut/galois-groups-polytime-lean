import GaloisGroups.E2E.Primitive.Main.Common
import GaloisGroups.E2E.Classical.Transvections
import GaloisGroups.E2E.Primitive.PhaseC_HA.SharedK0
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.ClassicalUpper
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompNorm
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrder

/-!
# Residual `HA` Coverage Helpers (`Main.CoverageHAHelpers`)

Core structural lemmas supporting `Main.CoverageHA`:
1. `Geometry.affine_coords'` + primitivity → irreducibility of `G₀ ≤ GL_m(p)` and `|G| ≤ p^m * |G₀|`.
2. `2`-transitivity from `SLV` / `Sp` transitivity on nonzero vectors.
3. Order bounds for `b = 1` (`a₀ ≤ 7`, `SUV` with `a₀ ≤ 13`, `OmegaV` with `7 ≤ a₀ ≤ 14`) and
   uniform `b = 1` classical transport `isinF3_b1_classical_setup`.
4. `F3.alt` base-field transport (`GaloisField p 1` vs `ZMod p`) to `IsInF3AltParams`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.Main

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA

/-! ### 1. Affine coordinates and `G₀` irreducibility -/

theorem card_le_pow_mul_stab0 {n p m : ℕ} {G : Subgroup (Perm (Fin n))}
    (κ : Fin n ≃ (Fin m → ZMod p)) [Fact p.Prime] :
    let G' := Geometry.tr κ G
    let G₀ := Geometry.stab0 G'
    Nat.card G ≤ p ^ m * Nat.card G₀ := by
  classical
  intro G' G₀
  have hG_eq : Nat.card G = Nat.card G' :=
    Nat.card_congr (Subgroup.equivMapOfInjective G (Equiv.permCongrHom κ).toMonoidHom
      (Equiv.permCongrHom κ).injective).toEquiv
  have hsub_eq : G₀.subgroupOf G' = MulAction.stabilizer G' (0 : Fin m → ZMod p) := by
    ext g
    simp only [G₀, Geometry.stab0, Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
    change (g.1 ∈ G' ∧ g.1 0 = 0) ↔ g.1 0 = 0
    exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
  have hidx : (G₀.subgroupOf G').index ≤ p ^ m := by
    let _ : Fintype (MulAction.orbit G' (0 : Fin m → ZMod p)) := Fintype.ofFinite _
    have h1 : Nat.card (MulAction.orbit G' (0 : Fin m → ZMod p)) ≤
        Fintype.card (Fin m → ZMod p) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h2 : Fintype.card (Fin m → ZMod p) = p ^ m := by simp [Fintype.card_pi, ZMod.card]
    rw [hsub_eq, MulAction.index_stabilizer]
    exact h1.trans h2.le
  have hcard_sub : Nat.card (G₀.subgroupOf G') = Nat.card G₀ :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Geometry.stab0_le G')).toEquiv
  calc Nat.card G = Nat.card G' := hG_eq
    _ = (G₀.subgroupOf G').index * Nat.card (G₀.subgroupOf G') :=
        (Subgroup.index_mul_card _).symm
    _ = (G₀.subgroupOf G').index * Nat.card G₀ := by rw [hcard_sub]
    _ ≤ p ^ m * Nat.card G₀ := Nat.mul_le_mul_right _ hidx

theorem irreducible_stab0_of_affine {n p m : ℕ} [Fact p.Prime]
    {G : Subgroup (Perm (Fin n))} (hprim : IsPreprimitive G (Fin n))
    (κ : Fin n ≃ (Fin m → ZMod p))
    (hadd : ∀ g ∈ Geometry.stab0 (Geometry.tr κ G), ∀ x y, g (x + y) = g x + g y)
    (hEq : Geometry.tr κ G = affineImage (Geometry.stab0 (Geometry.tr κ G)) hadd) :
    ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ Geometry.stab0 (Geometry.tr κ G), g '' (W : Set _) = (W : Set _)) →
      W = ⊥ ∨ W = ⊤ := by
  classical
  let V := Fin m → ZMod p
  let G' := Geometry.tr κ G
  let G₀ := Geometry.stab0 G'
  have hprim' : IsPreprimitive G' V := by
    let φ : G →* G' :=
      { toFun := fun g => ⟨(Equiv.permCongrHom κ) g.1, g.1, g.2, rfl⟩
        map_one' := Subtype.ext (by ext x; simp)
        map_mul' := fun g₁ g₂ => Subtype.ext (by simp [map_mul]) }
    have hφ : Function.Surjective φ := fun ⟨_, g, hg, rfl⟩ => ⟨⟨g, hg⟩, rfl⟩
    let ψ : Fin n →ₑ[φ] V :=
      { toFun := κ
        map_smul' := fun g x => by
          change κ ((g : Perm (Fin n)) x) = (φ g : Perm V) (κ x)
          simp [φ, Equiv.permCongrHom, Equiv.permCongr_apply] }
    exact (MulAction.isPreprimitive_congr hφ κ.bijective (f := ψ)).1 hprim
  intro W hW_inv
  have hW_inv_inv : ∀ g ∈ G₀, ∀ x : V, g x ∈ W ↔ x ∈ W := fun g hg x => by
    have himg := hW_inv g hg
    constructor
    · intro hgx
      have : g x ∈ g '' (W : Set V) := by rw [himg]; exact hgx
      obtain ⟨y, hyW, hy⟩ := this
      rwa [← g.injective hy]
    · intro hx
      have : g x ∈ g '' (W : Set V) := ⟨x, hx, rfl⟩
      rwa [himg] at this
  have hB_block : MulAction.IsBlock G' (W : Set V) := by
    rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
    intro π₁ π₂ ⟨z, hz₁, hz₂⟩
    have hπ₁ : (π₁ : Perm V) ∈ affineImage (Geometry.stab0 (Geometry.tr κ G)) hadd :=
      (Subgroup.ext_iff.1 hEq _).1 π₁.2
    have hπ₂ : (π₂ : Perm V) ∈ affineImage (Geometry.stab0 (Geometry.tr κ G)) hadd :=
      (Subgroup.ext_iff.1 hEq _).1 π₂.2
    obtain ⟨g₁, hg₁, b₁, hb₁⟩ := hπ₁
    obtain ⟨g₂, hg₂, b₂, hb₂⟩ := hπ₂
    obtain ⟨w₁, hw₁W, hw₁_eq⟩ := hz₁
    obtain ⟨w₂, hw₂W, hw₂_eq⟩ := hz₂
    have hz1' : z = g₁ w₁ + b₁ := hw₁_eq.symm.trans (hb₁ w₁)
    have hz2' : z = g₂ w₂ + b₂ := hw₂_eq.symm.trans (hb₂ w₂)
    ext y
    constructor
    · intro hy
      obtain ⟨u₁, hu₁W, rfl⟩ : ∃ u₁ ∈ W, y = g₁ u₁ + b₁ := by
        obtain ⟨u₁, hu₁W, hu₁_eq⟩ := hy
        exact ⟨u₁, hu₁W, hu₁_eq.symm.trans (hb₁ u₁)⟩
      have hdiff1 : g₁ u₁ - g₁ w₁ ∈ W := by
        have h1 : g₁ (u₁ - w₁) = g₁ u₁ - g₁ w₁ := by
          have hg1_0 : g₁ 0 = 0 := hg₁.2
          have hneg : g₁ (-w₁) = -(g₁ w₁) :=
            eq_neg_of_add_eq_zero_left (by rw [← hadd g₁ hg₁, neg_add_cancel, hg1_0])
          rw [sub_eq_add_neg, hadd g₁ hg₁, hneg, sub_eq_add_neg]
        rw [← h1, hW_inv_inv g₁ hg₁]
        exact W.sub_mem hu₁W hw₁W
      have hshift : (g₁ u₁ + b₁) - (g₂ w₂ + b₂) ∈ W := by
        have : (g₁ u₁ + b₁) - (g₂ w₂ + b₂) = g₁ u₁ - g₁ w₁ := by
          rw [← hz2', hz1']; abel
        rwa [this]
      have hmem2 : g₂⁻¹ (g₁ u₁ + b₁ - (g₂ w₂ + b₂)) ∈ W := by
        rw [← hW_inv_inv g₂ hg₂]
        simpa [perm_apply_inv_self] using hshift
      refine ⟨w₂ + g₂⁻¹ (g₁ u₁ + b₁ - (g₂ w₂ + b₂)), W.add_mem hw₂W hmem2, ?_⟩
      show (π₂ : Perm V) (w₂ + g₂⁻¹ (g₁ u₁ + b₁ - (g₂ w₂ + b₂))) = g₁ u₁ + b₁
      rw [hb₂, hadd g₂ hg₂, perm_apply_inv_self]; abel
    · intro hy
      obtain ⟨u₂, hu₂W, rfl⟩ : ∃ u₂ ∈ W, y = g₂ u₂ + b₂ := by
        obtain ⟨u₂, hu₂W, hu₂_eq⟩ := hy
        exact ⟨u₂, hu₂W, hu₂_eq.symm.trans (hb₂ u₂)⟩
      have hdiff2 : g₂ u₂ - g₂ w₂ ∈ W := by
        have h1 : g₂ (u₂ - w₂) = g₂ u₂ - g₂ w₂ := by
          have hg2_0 : g₂ 0 = 0 := hg₂.2
          have hneg : g₂ (-w₂) = -(g₂ w₂) :=
            eq_neg_of_add_eq_zero_left (by rw [← hadd g₂ hg₂, neg_add_cancel, hg2_0])
          rw [sub_eq_add_neg, hadd g₂ hg₂, hneg, sub_eq_add_neg]
        rw [← h1, hW_inv_inv g₂ hg₂]
        exact W.sub_mem hu₂W hw₂W
      have hshift : (g₂ u₂ + b₂) - (g₁ w₁ + b₁) ∈ W := by
        have : (g₂ u₂ + b₂) - (g₁ w₁ + b₁) = g₂ u₂ - g₂ w₂ := by
          rw [← hz1', hz2']; abel
        rwa [this]
      have hmem1 : g₁⁻¹ (g₂ u₂ + b₂ - (g₁ w₁ + b₁)) ∈ W := by
        rw [← hW_inv_inv g₁ hg₁]
        simpa [perm_apply_inv_self] using hshift
      refine ⟨w₁ + g₁⁻¹ (g₂ u₂ + b₂ - (g₁ w₁ + b₁)), W.add_mem hw₁W hmem1, ?_⟩
      show (π₁ : Perm V) (w₁ + g₁⁻¹ (g₂ u₂ + b₂ - (g₁ w₁ + b₁))) = g₂ u₂ + b₂
      rw [hb₁, hadd g₁ hg₁, perm_apply_inv_self]; abel
  rcases hprim'.isTrivialBlock_of_isBlock hB_block with hsub | huniv
  · left
    rw [Submodule.eq_bot_iff]
    intro w hw
    exact hsub hw W.zero_mem
  · right
    rw [Submodule.eq_top_iff']
    intro v
    change v ∈ (W : Set V)
    rw [huniv]
    trivial

/-! ### 2. `2`-transitivity from `SLV` / `Sp` acting transitively on nonzero vectors -/

theorem twoTrans_of_affine_trans_nonzero {V : Type*} [AddCommGroup V] [Finite V]
    {f : ℤ[X]} {ℓ : Labelling f} (ι : Fin f.natDegree ≃ V)
    (hV_in : ∀ v : V, Equiv.addRight v ∈ Geometry.tr ι (GalLab f ℓ))
    (hG0_trans : ∀ u v : V, u ≠ 0 → v ≠ 0 →
      ∃ g ∈ Geometry.tr ι (GalLab f ℓ), g 0 = 0 ∧ g u = v) :
    IsKTransitiveGal f 2 := by
  classical
  rw [isKTransitiveGal_iff ℓ 2]
  have h2V : IsMultiplyPretransitive (Geometry.tr ι (GalLab f ℓ)) V 2 := by
    rw [Geometry.isMultiplyPretransitive_iff']
    intro x y
    have hx01 : x 0 ≠ x 1 := fun h => by have := x.injective h; omega
    have hy01 : y 0 ≠ y 1 := fun h => by have := y.injective h; omega
    obtain ⟨g, hg, hg0, hgab⟩ := hG0_trans (x 1 - x 0) (y 1 - y 0)
      (sub_ne_zero.2 hx01.symm) (sub_ne_zero.2 hy01.symm)
    refine ⟨Equiv.addRight (y 0) * g * Equiv.addRight (-x 0),
      (Geometry.tr ι (GalLab f ℓ)).mul_mem
        ((Geometry.tr ι (GalLab f ℓ)).mul_mem (hV_in (y 0)) hg) (hV_in (-x 0)),
      fun i => ?_⟩
    fin_cases i
    · change (Equiv.addRight (y 0) * g * Equiv.addRight (-x 0)) (x 0) = y 0
      simp [hg0]
    · change (Equiv.addRight (y 0) * g * Equiv.addRight (-x 0)) (x 1) = y 1
      simp [← sub_eq_add_neg, hgab]
  exact (Geometry.isMultiplyPretransitive_tr_iff ι).1 h2V

private theorem exists_dual_eq_zero_eq_one {K : Type*} [Field K] {a : ℕ}
    (u w : Fin a → K) (hu_not_span : ∀ c : K, u ≠ c • w) :
    ∃ φ : Module.Dual K (Fin a → K), φ w = 0 ∧ φ u = 1 := by
  classical
  have hnot_mem : u ∉ Submodule.span K ({w} : Set (Fin a → K)) := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact hu_not_span c hc.symm
  obtain ⟨φ, hφu, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hnot_mem
  refine ⟨(φ u)⁻¹ • φ, ?_, ?_⟩
  · have hkw : w ∈ LinearMap.ker φ :=
      hφ_ker (Submodule.subset_span (Set.mem_singleton w) : w ∈ Submodule.span K ({w} : Set (Fin a → K)))
    simp [LinearMap.mem_ker.1 hkw]
  · simp [inv_mul_cancel₀ hφu]

theorem slv_trans_nonzero {K : Type*} [Field K] {a : ℕ} (ha : 2 ≤ a)
    (u v : Fin a → K) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ g ∈ SLV K (Fin a → K), g u = v := by
  classical
  have step_noncol : ∀ x y : Fin a → K, x ≠ 0 → y ≠ 0 → (∀ c : K, x ≠ c • y) →
      ∃ g ∈ SLV K (Fin a → K), g x = y := by
    intro x y _ hy hnc
    by_cases hxy : x = y
    · subst hxy; exact ⟨1, (SLV K _).one_mem, rfl⟩
    · have hx_not_span : ∀ c : K, x ≠ c • (y - x) := by
        intro c hc
        have h1 : (1 + c) • x = c • y := by
          calc (1 + c) • x = (1 : K) • x + c • x := add_smul (1 : K) c x
            _ = x + c • x := by rw [one_smul]
            _ = c • (y - x) + c • x := by rw [← hc]
            _ = c • y := by rw [smul_sub, sub_add_cancel]
        rcases eq_or_ne (1 + c) 0 with h0 | h0
        · rw [h0, zero_smul] at h1
          have hc0 : c = -1 := eq_neg_of_add_eq_zero_right h0
          rw [hc0, neg_one_smul] at h1
          exact hy (neg_eq_zero.1 h1.symm)
        · exact hnc ((1 + c)⁻¹ * c) (by
            calc x = (1 + c)⁻¹ • ((1 + c) • x) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
              _ = (1 + c)⁻¹ • (c • y) := by rw [h1]
              _ = ((1 + c)⁻¹ * c) • y := by rw [smul_smul])
      obtain ⟨φ, hφw, hφx⟩ := exists_dual_eq_zero_eq_one x (y - x) hx_not_span
      let g : Perm (Fin a → K) := (LinearEquiv.transvection hφw).toEquiv
      refine ⟨g, transvections_subset_SLV K (Fin a → K) ⟨φ, y - x, hφw, fun _ => rfl⟩, ?_⟩
      change x + φ x • (y - x) = y
      rw [hφx, one_smul, add_sub_cancel]
  by_cases hcol : ∀ c : K, u ≠ c • v
  · exact step_noncol u v hu hv hcol
  · push Not at hcol
    obtain ⟨c0, hc0⟩ := hcol
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin a, u i0 ≠ 0 := Function.ne_iff.1 hu
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin a, j0 ≠ i0 := by
      have : 1 < a := by omega
      by_cases hi : i0.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by
          have h1 : (1 : ℕ) = i0.1 := congrArg Fin.val h
          omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by
          have h0 : (0 : ℕ) = i0.1 := congrArg Fin.val h
          omega⟩
    let w : Fin a → K := u + Pi.single j0 (1 : K)
    have hnw_u : ∀ c : K, u ≠ c • w := fun c hc => by
      have hi := congrArg (fun f : Fin a → K => f i0) hc
      have hj := congrArg (fun f : Fin a → K => f j0) hc
      simp only [w, Pi.smul_apply, Pi.add_apply, Pi.single_eq_of_ne hj0.symm, add_zero,
        Pi.single_eq_same, smul_eq_mul] at hi hj
      have hc1 : c = 1 := by
        have hEq : u i0 * c = u i0 * 1 := by rw [mul_comm, ← hi, mul_one]
        exact mul_left_cancel₀ hi0 hEq
      rw [hc1, one_mul] at hj
      have : (0 : K) = 1 := by linear_combination hj
      exact zero_ne_one this
    have hw0 : w ≠ 0 := fun hw => by
      have := congrArg (fun f : Fin a → K => f i0) hw
      simp only [w, Pi.add_apply, Pi.single_eq_of_ne hj0.symm, add_zero, Pi.zero_apply] at this
      exact hi0 this
    have hnw_v : ∀ c : K, w ≠ c • v := fun c hc => by
      by_cases hc_z : c = 0
      · rw [hc_z, zero_smul] at hc; exact hw0 hc
      · have h1 : u = (c0 * c⁻¹) • w := by
          calc u = c0 • v := hc0
            _ = c0 • ((c⁻¹ * c) • v) := by rw [inv_mul_cancel₀ hc_z, one_smul]
            _ = (c0 * c⁻¹) • (c • v) := by rw [smul_smul, ← mul_assoc, ← smul_smul]
            _ = (c0 * c⁻¹) • w := by rw [← hc]
        exact hnw_u (c0 * c⁻¹) h1
    obtain ⟨g₁, hg₁, huw⟩ := step_noncol u w hu hw0 hnw_u
    obtain ⟨g₂, hg₂, hwv⟩ := step_noncol w v hw0 hv hnw_v
    exact ⟨g₂ * g₁, (SLV K _).mul_mem hg₂ hg₁, by rw [Perm.mul_apply, huw, hwv]⟩

theorem sp_trans_nonzero {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {B : LinearMap.BilinForm K A} (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (u v : A) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ g ∈ Sp K A B, g u = v := by
  classical
  let transv (w : A) (c : K) : A ≃ₗ[K] A :=
    LinearEquiv.ofLinear
      { toFun := fun x => x + (c * B x w) • w
        map_add' := fun x y => by simp only [map_add, LinearMap.add_apply, mul_add, add_smul]; abel
        map_smul' := fun r x => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]; ring_nf }
      { toFun := fun x => x + (-c * B x w) • w
        map_add' := fun x y => by simp only [map_add, LinearMap.add_apply, mul_add, add_smul]; abel
        map_smul' := fun r x => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]; ring_nf }
      (LinearMap.ext fun x => by
        change (x + (-c * B x w) • w) + (c * B (x + (-c * B x w) • w) w) • w = x
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero, neg_mul, neg_smul]; abel)
      (LinearMap.ext fun x => by
        change (x + (c * B x w) • w) + (-c * B (x + (c * B x w) • w) w) • w = x
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero, neg_mul, neg_smul]; abel)
  have hskew : ∀ x y : A, B x y = -B y x := fun x y =>
    (LinearMap.BilinForm.IsAlt.neg_eq hAlt y x).symm
  have hT_Sp : ∀ w c, (transv w c).toEquiv ∈ Sp K A B := fun w c =>
    ⟨transv w c, fun x y => by
      change B (x + (c * B x w) • w) (y + (c * B y w) • w) = B x y
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero]
      rw [hskew w y]; ring, rfl⟩
  by_cases huv : B u v ≠ 0
  · refine ⟨(transv (v - u) (B u v)⁻¹).toEquiv, hT_Sp _ _, ?_⟩
    change u + ((B u v)⁻¹ * B u (v - u)) • (v - u) = v
    rw [map_sub, hAlt u, sub_zero, inv_mul_cancel₀ huv, one_smul, add_sub_cancel]
  · push Not at huv
    obtain ⟨f₁, hf₁⟩ : ∃ f₁, B u f₁ ≠ 0 := by by_contra h; push Not at h; exact hu (hNd.1 u h)
    obtain ⟨f₂, hf₂⟩ : ∃ f₂, B v f₂ ≠ 0 := by by_contra h; push Not at h; exact hv (hNd.1 v h)
    obtain ⟨w, huw, hvw⟩ : ∃ w, B u w ≠ 0 ∧ B v w ≠ 0 := by
      by_cases h1 : B v f₁ ≠ 0
      · exact ⟨f₁, hf₁, h1⟩
      · by_cases h2 : B u f₂ ≠ 0
        · exact ⟨f₂, h2, hf₂⟩
        · push Not at h1 h2; exact ⟨f₁ + f₂, by simp [map_add, h2, hf₁], by simp [map_add, h1, hf₂]⟩
    have h1 : (transv (w - u) (B u w)⁻¹).toEquiv u = w := by
      change u + ((B u w)⁻¹ * B u (w - u)) • (w - u) = w
      rw [map_sub, hAlt u, sub_zero, inv_mul_cancel₀ huw, one_smul, add_sub_cancel]
    have h2 : (transv (v - w) (B w v)⁻¹).toEquiv w = v := by
      change w + ((B w v)⁻¹ * B w (v - w)) • (v - w) = v
      rw [map_sub, hAlt w, sub_zero, inv_mul_cancel₀ (by rw [hskew]; exact neg_ne_zero.2 hvw), one_smul, add_sub_cancel]
    exact ⟨(transv (v - w) (B w v)⁻¹).toEquiv * (transv (w - u) (B u w)⁻¹).toEquiv,
      (Sp K A B).mul_mem (hT_Sp _ _) (hT_Sp _ _), by rw [Perm.mul_apply, h1, h2]⟩

/-! ### 3. `b = 1` order bounds, `7 ≤ a₀` orthogonal normalizer, and `F3.cl` `b = 1` reduction -/

lemma agammaL_of_vtrans_stab0 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G : Subgroup (Perm V)) (hT : ∀ v : V, Equiv.addRight v ∈ G)
    (hS : Geometry.stab0 G ≤ GammaL K V) :
    G ≤ AGammaL K V := by
  intro π hπ
  let b := π 0
  let g : Perm V := Equiv.addRight (-b) * π
  have hg_mem : g ∈ Geometry.stab0 G := by
    refine ⟨G.mul_mem (hT (-b)) hπ, ?_⟩
    change (π 0) + (-b) = 0
    simp [b]
  refine ⟨g, hS hg_mem, b, fun x => ?_⟩
  change π x = (π x + (-b)) + b
  abel

lemma norm_OmegaV_le_GammaOV_ge7 (hTrans : ClassicalPolarGeneration)
    {p dQ a₀ : ℕ} [Fact p.Prime] (hdQ : 1 ≤ dQ) (ha0 : 7 ≤ a₀)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {g : Perm (Fin a₀ → GaloisField p dQ)}
    (hg : g ∈ GammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hnorm : ∀ x ∈ OmegaV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Q,
      g * x * g⁻¹ ∈ OmegaV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Q) :
    g ∈ GammaOV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Q := by
  classical
  let K := GaloisField p dQ; let V := Fin a₀ → K
  let B := QuadraticMap.polarBilin Q
  obtain ⟨σ, hadd, hsmul⟩ := hg
  have hQ_add : ∀ u v : V, Q (u + v) = Q u + Q v + B u v := fun u v => by
    have := QuadraticMap.polarBilin_apply_apply Q u v
    unfold QuadraticMap.polar at this; linear_combination -this
  let Q' : QuadraticForm K V :=
    { toFun := fun u => σ.symm (Q (g u))
      toFun_smul := fun c u => by simp [hsmul, QuadraticMap.map_smul, smul_eq_mul, map_mul]
      exists_companion' := ⟨LinearMap.mk₂ K (fun u v => σ.symm (B (g u) (g v)))
        (fun u₁ u₂ v => by simp [hadd, map_add])
        (fun c u v => by simp [hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul])
        (fun u v₁ v₂ => by simp [hadd, map_add])
        (fun c u v => by simp [hsmul, map_smul, smul_eq_mul, map_mul]),
        fun u v => by simp [hadd, hQ_add, map_add]⟩ }
  let B' := QuadraticMap.polarBilin Q'
  have hB'_eq : ∀ u v : V, B' u v = σ.symm (B (g u) (g v)) := fun u v => by
    have h1 := QuadraticMap.polarBilin_apply_apply Q' u v
    unfold QuadraticMap.polar at h1
    change B' u v = σ.symm (Q (g (u + v))) - σ.symm (Q (g u)) - σ.symm (Q (g v)) at h1
    rw [h1, hadd, hQ_add, map_add, map_add]; ring
  have hOm_le_SO : OmegaV K V Q ≤ SOV K V Q := by
    rw [OmegaV, Subgroup.commutator_le]; intro a ha b hb; rw [commutatorElement_def]
    exact (SOV K V Q).mul_mem ((SOV K V Q).mul_mem ((SOV K V Q).mul_mem ha hb) ((SOV K V Q).inv_mem ha))
      ((SOV K V Q).inv_mem hb)
  have hQ'_inv : ∀ x ∈ OmegaV K V Q, ∀ u : V, Q' (x u) = Q' u := fun x hx u => by
    obtain ⟨L, hL_eq, hLQ⟩ := (hOm_le_SO (hnorm x hx)).1
    have h1 : Q ((g * x * g⁻¹) (g u)) = Q (g u) := by rw [hL_eq]; exact hLQ (g u)
    have hgu : g⁻¹ (g u) = u := g.symm_apply_apply u
    simp only [Perm.mul_apply, hgu] at h1
    exact congrArg σ.symm h1
  have hB'_inv : ∀ x ∈ OmegaV K V Q, ∀ u v : V, B' (x u) (x v) = B' u v := fun x hx u v => by
    have h1 : B' (x u) (x v) = Q' (x u + x v) - Q' (x u) - Q' (x v) := QuadraticMap.polarBilin_apply_apply Q' (x u) (x v)
    have h2 : B' u v = Q' (u + v) - Q' u - Q' v := QuadraticMap.polarBilin_apply_apply Q' u v
    have hx_add : x (u + v) = x u + x v := by
      obtain ⟨L, hL_eq, _⟩ := (hOm_le_SO hx).1; rw [hL_eq]; exact map_add L u v
    rw [h1, ← hx_add, hQ'_inv x hx (u + v), hQ'_inv x hx u, hQ'_inv x hx v, ← h2]
  have hTransO := hTrans.2 p dQ a₀ Q hdQ (by omega) hQnd
  obtain ⟨u₁, -, hu₁_nz, hQu₁⟩ := c2_quad_exists_singular_3d Q (W := ⊤) (by rw [finrank_top, Module.finrank_fin_fun]; omega)
  have hdim_ker : ∀ s : Finset V, a₀ - s.card ≤ Module.finrank K ((⨅ v ∈ s, LinearMap.ker (B v) : Submodule K V)) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      rw [Finset.card_empty, Nat.sub_zero]
      have htop : (⨅ v ∈ (∅ : Finset V), LinearMap.ker (B v) : Submodule K V) = ⊤ := by simp
      rw [htop, finrank_top, Module.finrank_fin_fun]
    | insert v s hv ih =>
      rw [Finset.iInf_insert, Finset.card_insert_of_notMem hv]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K := K) (LinearMap.ker (B v)) (⨅ w ∈ s, LinearMap.ker (B w) : Submodule K V)
      have hV : Module.finrank K V = a₀ := Module.finrank_fin_fun K
      have hsup : Module.finrank K ((LinearMap.ker (B v) ⊔ (⨅ w ∈ s, LinearMap.ker (B w) : Submodule K V) : Submodule K V)) ≤ a₀ :=
        (Submodule.finrank_le (R := K) _).trans_eq hV
      have hker : a₀ - 1 ≤ Module.finrank K (LinearMap.ker (B v)) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (B v)
        have hle1 : Module.finrank K (LinearMap.range (B v)) ≤ 1 :=
          (Submodule.finrank_le (LinearMap.range (B v))).trans_eq (Module.finrank_self K)
        change Module.finrank K (LinearMap.range (B v)) + Module.finrank K (LinearMap.ker (B v)) = Module.finrank K V at hrk
        omega
      change Module.finrank K ((LinearMap.ker (B v) ⊔ (⨅ w ∈ s, LinearMap.ker (B w) : Submodule K V) : Submodule K V)) +
        Module.finrank K ((LinearMap.ker (B v) ⊓ (⨅ w ∈ s, LinearMap.ker (B w) : Submodule K V) : Submodule K V)) =
        Module.finrank K (LinearMap.ker (B v)) + Module.finrank K ((⨅ w ∈ s, LinearMap.ker (B w) : Submodule K V)) at h1
      omega
  have hts3 : ∃ u₂ u₃ : V, u₂ ≠ 0 ∧ u₃ ≠ 0 ∧ Q u₂ = 0 ∧ Q u₃ = 0 ∧
      B u₁ u₂ = 0 ∧ B u₁ u₃ = 0 ∧ B u₂ u₃ = 0 ∧
      u₁ + u₂ ≠ 0 ∧ u₁ + u₃ ≠ 0 ∧ u₂ + u₃ ≠ 0 ∧ u₁ + u₂ + u₃ ≠ 0 := by
    let P1 := LinearMap.ker (B u₁)
    have hP1 : a₀ - 1 ≤ Module.finrank K P1 := by
      have heq : (⨅ v ∈ ({u₁} : Finset V), LinearMap.ker (B v) : Submodule K V) = P1 := by simp [P1]
      have h1 := hdim_ker {u₁}
      rw [Finset.card_singleton, heq] at h1; exact h1
    obtain ⟨W1, hW1_le, hW1_disj, hW1_dim⟩ : ∃ W1 : Submodule K V, W1 ≤ P1 ∧ Disjoint W1 (Submodule.span K {u₁}) ∧ 3 ≤ Module.finrank K W1 := by
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl ((Submodule.span K {u₁}).comap P1.subtype)
      let W1 := C.map P1.subtype
      have h1 : W1 ≤ P1 := Submodule.map_subtype_le P1 C
      have h2 : Disjoint W1 (Submodule.span K {u₁}) := by
        rw [Submodule.disjoint_def]; intro v hv1 hv2
        obtain ⟨x, hxC, rfl⟩ := Submodule.mem_map.1 hv1
        have hx0 : x = 0 := Submodule.disjoint_def.1 hC.disjoint.symm x hxC hv2
        simp [hx0]
      have h3 : Module.finrank K ((Submodule.span K {u₁}).comap P1.subtype) + Module.finrank K C = Module.finrank K P1 := by
        have := Submodule.finrank_sup_add_finrank_inf_eq ((Submodule.span K {u₁}).comap P1.subtype) C
        rw [hC.codisjoint.eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at this; exact this.symm
      have hle1 : Module.finrank K ((Submodule.span K {u₁}).comap P1.subtype) ≤ 1 := by
        have := Submodule.finrank_map_subtype_eq P1 ((Submodule.span K {u₁}).comap P1.subtype)
        have hsub : ((Submodule.span K {u₁}).comap P1.subtype).map P1.subtype ≤ Submodule.span K {u₁} := by
          rintro _ ⟨x, hx, rfl⟩; exact hx
        rw [← this]; exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card ({u₁} : Set V)).trans (by simp))
      have hC_eq : Module.finrank K W1 = Module.finrank K C := Submodule.finrank_map_subtype_eq P1 C
      exact ⟨W1, h1, h2, by rw [hC_eq]; omega⟩
    obtain ⟨u₂, hu₂W1, hu₂_nz, hQu₂⟩ := c2_quad_exists_singular_3d Q hW1_dim
    have hBu₁u₂ : B u₁ u₂ = 0 := hW1_le hu₂W1
    let P2 := LinearMap.ker (B u₁) ⊓ LinearMap.ker (B u₂)
    have hP2 : a₀ - 2 ≤ Module.finrank K P2 := by
      have := hdim_ker ({u₁, u₂} : Finset V)
      have hcard2 : ({u₁, u₂} : Finset V).card ≤ 2 := Finset.card_le_two
      have heq : (⨅ v ∈ ({u₁, u₂} : Finset V), LinearMap.ker (B v)) = P2 := by
        rw [Finset.iInf_insert, Finset.iInf_singleton]
      rw [heq] at this; change a₀ - ({u₁, u₂} : Finset V).card ≤ Module.finrank K P2 at this; omega
    obtain ⟨W2, hW2_le, hW2_disj, hW2_dim⟩ : ∃ W2 : Submodule K V, W2 ≤ P2 ∧ Disjoint W2 (Submodule.span K {u₁, u₂}) ∧ 3 ≤ Module.finrank K W2 := by
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl ((Submodule.span K {u₁, u₂}).comap P2.subtype)
      let W2 := C.map P2.subtype
      have h1 : W2 ≤ P2 := Submodule.map_subtype_le P2 C
      have h2 : Disjoint W2 (Submodule.span K {u₁, u₂}) := by
        rw [Submodule.disjoint_def]; intro v hv1 hv2
        obtain ⟨x, hxC, rfl⟩ := Submodule.mem_map.1 hv1
        have hx0 : x = 0 := Submodule.disjoint_def.1 hC.disjoint.symm x hxC hv2
        simp [hx0]
      have h3 : Module.finrank K ((Submodule.span K {u₁, u₂}).comap P2.subtype) + Module.finrank K C = Module.finrank K P2 := by
        have := Submodule.finrank_sup_add_finrank_inf_eq ((Submodule.span K {u₁, u₂}).comap P2.subtype) C
        rw [hC.codisjoint.eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at this; exact this.symm
      have hle2 : Module.finrank K ((Submodule.span K {u₁, u₂}).comap P2.subtype) ≤ 2 := by
        have := Submodule.finrank_map_subtype_eq P2 ((Submodule.span K {u₁, u₂}).comap P2.subtype)
        have hsub : ((Submodule.span K {u₁, u₂}).comap P2.subtype).map P2.subtype ≤ Submodule.span K {u₁, u₂} := by
          rintro _ ⟨x, hx, rfl⟩; exact hx
        rw [← this]
        exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card ({u₁, u₂} : Set V)).trans (by simp [Finset.card_le_two]))
      have hC_eq : Module.finrank K W2 = Module.finrank K C := Submodule.finrank_map_subtype_eq P2 C
      exact ⟨W2, h1, h2, by rw [hC_eq]; omega⟩
    obtain ⟨u₃, hu₃W2, hu₃_nz, hQu₃⟩ := c2_quad_exists_singular_3d Q hW2_dim
    have hBu₁u₃ : B u₁ u₃ = 0 := (hW2_le hu₃W2).1
    have hBu₂u₃ : B u₂ u₃ = 0 := (hW2_le hu₃W2).2
    refine ⟨u₂, u₃, hu₂_nz, hu₃_nz, hQu₂, hQu₃, hBu₁u₂, hBu₁u₃, hBu₂u₃, ?_, ?_, ?_, ?_⟩
    · intro h; exact hu₂_nz (Submodule.disjoint_def.1 hW1_disj u₂ hu₂W1
        (by rw [eq_neg_of_add_eq_zero_right h]; exact Submodule.neg_mem _ (Submodule.subset_span rfl)))
    · intro h; exact hu₃_nz (Submodule.disjoint_def.1 hW2_disj u₃ hu₃W2
        (by rw [eq_neg_of_add_eq_zero_right h]; exact Submodule.neg_mem _ (Submodule.subset_span (Or.inl rfl))))
    · intro h; exact hu₃_nz (Submodule.disjoint_def.1 hW2_disj u₃ hu₃W2
        (by rw [eq_neg_of_add_eq_zero_right h]; exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr rfl))))
    · intro h; exact hu₃_nz (Submodule.disjoint_def.1 hW2_disj u₃ hu₃W2
        (by rw [eq_neg_of_add_eq_zero_right h]
            exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.subset_span (Or.inl rfl))
              (Submodule.subset_span (Or.inr rfl)))))
  obtain ⟨u₂, u₃, hu₂_nz, hu₃_nz, hQu₂, hQu₃, hB12, hB13, hB23, h12, h13, h23, h123⟩ := hts3
  have hQ'_const : ∀ u : V, u ≠ 0 → Q u = 0 → Q' u = Q' u₁ := fun u hu hQu => by
    obtain ⟨x, hx, hxu⟩ := hTransO.1 u₁ u hu₁_nz hu hQu₁ hQu
    rw [← hxu, hQ'_inv x hx u₁]
  have hQ'_u1_zero : Q' u₁ = 0 := by
    have h1 : Q' u₂ = Q' u₁ := hQ'_const u₂ hu₂_nz hQu₂
    have h2 : Q' u₃ = Q' u₁ := hQ'_const u₃ hu₃_nz hQu₃
    have h3 : Q' (u₁ + u₂) = Q' u₁ := hQ'_const (u₁ + u₂) h12 (by rw [hQ_add, hQu₁, hQu₂, hB12]; simp)
    have h4 : Q' (u₁ + u₃) = Q' u₁ := hQ'_const (u₁ + u₃) h13 (by rw [hQ_add, hQu₁, hQu₃, hB13]; simp)
    have h5 : Q' (u₂ + u₃) = Q' u₁ := hQ'_const (u₂ + u₃) h23 (by rw [hQ_add, hQu₂, hQu₃, hB23]; simp)
    have h6 : Q' (u₁ + (u₂ + u₃)) = Q' u₁ := hQ'_const _ (by rwa [← add_assoc])
      (by rw [hQ_add, hQu₁, hQ_add, hQu₂, hQu₃, hB23, map_add, hB12, hB13]; simp)
    have hQ'_add : ∀ a b : V, B' a b = Q' (a + b) - Q' a - Q' b := QuadraticMap.polarBilin_apply_apply Q'
    have hB12' : B' u₁ u₂ = -Q' u₁ := by rw [hQ'_add, h3, h1]; ring
    have hB13' : B' u₁ u₃ = -Q' u₁ := by rw [hQ'_add, h4, h2]; ring
    have hB123' : B' u₁ (u₂ + u₃) = -Q' u₁ := by rw [hQ'_add, h6, h5]; ring
    rw [map_add, hB12', hB13'] at hB123'
    linear_combination -hB123'
  have hQ'_sing : ∀ u : V, Q u = 0 → Q' u = 0 := fun u hQu => by
    by_cases hu : u = 0
    · rw [hu, map_zero]
    · rw [hQ'_const u hu hQu, hQ'_u1_zero]
  have hhyp_ex : ∃ f₀ : V, Q f₀ = 0 ∧ B u₁ f₀ = 1 := by
    obtain ⟨w, hw⟩ : ∃ w : V, B u₁ w ≠ 0 := by by_contra h; push Not at h; exact hu₁_nz (hQnd.1 u₁ h)
    let w' := (B u₁ w)⁻¹ • w
    have hBu1w' : B u₁ w' = 1 := by simp [w', map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
    have hB_comm : ∀ a b : V, B a b = B b a := fun a b => by
      simp [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
    refine ⟨w' - Q w' • u₁, ?_, ?_⟩
    · rw [sub_eq_add_neg, hQ_add, QuadraticMap.map_neg, QuadraticMap.map_smul Q (Q w') u₁, smul_eq_mul, hQu₁,
        mul_zero, add_zero, map_neg, (B w').map_smul (Q w') u₁, smul_eq_mul, hB_comm w' u₁, hBu1w']
      ring
    · rw [map_sub, hBu1w', map_smul, smul_eq_mul]
      have hBu1u1 : B u₁ u₁ = 0 := by
        have := QuadraticMap.polarBilin_apply_apply Q u₁ u₁
        unfold QuadraticMap.polar at this
        rw [show u₁ + u₁ = (2 : K) • u₁ from (two_smul K u₁).symm, QuadraticMap.map_smul, hQu₁,
          smul_zero, sub_self, sub_zero] at this
        exact this
      rw [hBu1u1, mul_zero, sub_zero]
  obtain ⟨f₀, hQf₀, hBu₁f₀⟩ := hhyp_ex
  let c₀ : K := B' u₁ f₀
  have hB'_sing : ∀ u v : V, Q u = 0 → Q v = 0 → B' u v = c₀ * B u v := fun u v hQu hQv => by
    by_cases hBuv : B u v = 0
    · rw [hBuv, mul_zero]
      have h1 : B' u v = Q' (u + v) - Q' u - Q' v := QuadraticMap.polarBilin_apply_apply Q' u v
      rw [h1, hQ'_sing (u + v) (by rw [hQ_add, hQu, hQv, hBuv]; simp), hQ'_sing u hQu, hQ'_sing v hQv]; ring
    · let v' := (B u v)⁻¹ • v
      have hQv' : Q v' = 0 := by simp [v', QuadraticMap.map_smul, hQv]
      have hBuv' : B u v' = 1 := by simp [v', map_smul, smul_eq_mul, inv_mul_cancel₀ hBuv]
      obtain ⟨x, hx, hxu, hxv⟩ := hTransO.2.1 u₁ f₀ u v' hQu₁ hQf₀ hBu₁f₀ hQu hQv' hBuv'
      have h1 : B' u v' = c₀ := by rw [← hxu, ← hxv, hB'_inv x hx u₁ f₀]
      have h2 : B' u v = B u v * B' u v' := by simp only [v', map_smul, smul_eq_mul]; field_simp [hBuv]
      rw [h2, h1, mul_comm]
  have hsing_span : Submodule.span K {s : V | Q s = 0} = ⊤ := eq_top_iff.2 fun w _ => by
    have hu1_in : u₁ ∈ Submodule.span K {s : V | Q s = 0} := Submodule.subset_span hQu₁
    have hnot_perp : ∀ v : V, B u₁ v ≠ 0 → v ∈ Submodule.span K {s : V | Q s = 0} := fun v hbv => by
      let t := -Q v * (B u₁ v)⁻¹
      have hQtv : Q (t • u₁ + v) = 0 := by
        rw [hQ_add, QuadraticMap.map_smul, hQu₁, smul_eq_mul, mul_zero, zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
        simp only [t]; field_simp [hbv]; ring
      have hv_eq : v = (t • u₁ + v) - t • u₁ := by abel
      rw [hv_eq]; exact Submodule.sub_mem _ (Submodule.subset_span hQtv) (Submodule.smul_mem _ t hu1_in)
    by_cases hbw : B u₁ w ≠ 0
    · exact hnot_perp w hbw
    · push Not at hbw
      have hwf := hnot_perp (w + f₀) (by rw [map_add, hbw, hBu₁f₀, zero_add]; exact one_ne_zero)
      have hf_in : f₀ ∈ Submodule.span K {s : V | Q s = 0} := Submodule.subset_span hQf₀
      have : w = (w + f₀) - f₀ := by abel
      rw [this]; exact Submodule.sub_mem _ hwf hf_in
  have hB'_all : ∀ u v : V, B' u v = c₀ * B u v := fun u v => by
    have hu_sp : u ∈ Submodule.span K {s : V | Q s = 0} := hsing_span ▸ trivial
    induction hu_sp using Submodule.span_induction with
    | mem s hs =>
      have hv_sp : v ∈ Submodule.span K {s : V | Q s = 0} := hsing_span ▸ trivial
      induction hv_sp using Submodule.span_induction with
      | mem t ht => exact hB'_sing s t hs ht
      | zero => simp
      | add x y _ _ ihx ihy => simp [map_add, ihx, ihy, mul_add]
      | smul r x _ ihx => simp [map_smul, smul_eq_mul, ihx]; ring
    | zero => simp
    | add x y _ _ ihx ihy => simp [map_add, ihx, ihy, mul_add]
    | smul r x _ ihx => simp [map_smul, LinearMap.smul_apply, smul_eq_mul, ihx]; ring
  have hQ'_all : ∀ u : V, Q' u = c₀ * Q u := fun u => by
    have hu_sp : u ∈ Submodule.span K {s : V | Q s = 0} := hsing_span ▸ trivial
    induction hu_sp using Submodule.span_induction with
    | mem s hs => rw [hQ'_sing s hs, hs, mul_zero]
    | zero => simp
    | add x y _ _ ihx ihy =>
      have h1 : Q' (x + y) = Q' x + Q' y + B' x y := by
        have := QuadraticMap.polarBilin_apply_apply Q' x y; unfold QuadraticMap.polar at this; linear_combination -this
      rw [h1, hQ_add, ihx, ihy, hB'_all x y]; ring
    | smul r x _ ihx => rw [QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, ihx]; ring
  have hc0_nz : c₀ ≠ 0 := fun h0 => by
    have hB_all0 : ∀ w : V, B (g u₁) w = 0 := fun w => by
      have h1 := hB'_all u₁ (g⁻¹ w)
      have hgw : g (g⁻¹ w) = w := g.apply_symm_apply w
      rw [h0, zero_mul, hB'_eq, hgw] at h1
      exact (map_eq_zero σ.symm).1 h1
    have hg0 : g 0 = 0 := by
      have := hadd 0 0; rw [add_zero] at this
      exact add_left_cancel (a := g 0) (by rw [add_zero]; exact this.symm)
    exact hu₁_nz (g.injective ((hQnd.1 (g u₁) hB_all0).trans hg0.symm))
  refine ⟨⟨σ, hadd, hsmul⟩, σ, σ c₀, (map_ne_zero σ).2 hc0_nz, hsmul, fun u => ?_⟩
  have h1 := congrArg σ (hQ'_all u)
  simpa [Q', map_mul] using h1

lemma card_le_pow_nine_of_le_seven {p f_ext a₀ : ℕ} [Fact p.Prime] (hf : 1 ≤ f_ext)
    (ha1 : 1 ≤ a₀) (ha7 : a₀ ≤ 7) {f : ℤ[X]} {ℓ : Labelling f}
    (hn : f.natDegree = (p ^ f_ext) ^ a₀)
    {G₀ : Subgroup (Perm (Fin a₀ → GaloisField p f_ext))}
    (hG₀ : G₀ ≤ GammaL (GaloisField p f_ext) (Fin a₀ → GaloisField p f_ext))
    (hcard : Nat.card (GalLab f ℓ) ≤ p ^ (f_ext * a₀) * Nat.card G₀) :
    Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9 := by
  have hGamma : Nat.card (GammaL (GaloisField p f_ext) (Fin a₀ → GaloisField p f_ext)) <
      (p ^ f_ext) ^ (8 * a₀) := card_GammaL_lt_pow_eight hf ha1 ha7
  have hG0_le : Nat.card G₀ ≤ (p ^ f_ext) ^ (8 * a₀) :=
    (Nat.card_le_card_of_injective (Subgroup.inclusion hG₀) (Subgroup.inclusion_injective hG₀)).trans hGamma.le
  calc Nat.card (GalLab f ℓ) ≤ p ^ (f_ext * a₀) * Nat.card G₀ := hcard
    _ ≤ p ^ (f_ext * a₀) * (p ^ f_ext) ^ (8 * a₀) := Nat.mul_le_mul_left _ hG0_le
    _ = (p ^ f_ext) ^ a₀ * (p ^ f_ext) ^ (8 * a₀) := by rw [pow_mul]
    _ = ((p ^ f_ext) ^ a₀) ^ 9 := by rw [← pow_add, show a₀ + 8 * a₀ = a₀ * 9 by ring, pow_mul]
    _ = f.natDegree ^ 9 := by rw [← hn]

private lemma exp_bound_ha_suv {a₀ : ℕ} (ha1 : 1 ≤ a₀) (ha13 : a₀ ≤ 13) :
    a₀ + (2 + a₀ * (a₀ + 1) / 2) ≤ 9 * a₀ := by
  by_cases ha2 : 2 ≤ a₀
  · have hdiv : a₀ * (a₀ + 1) ≤ 14 * a₀ := by nlinarith
    have : 2 * (a₀ * (a₀ + 1) / 2) ≤ a₀ * (a₀ + 1) := Nat.mul_div_le _ 2
    omega
  · interval_cases a₀ <;> norm_num

private lemma exp_bound_ha_omega {a₀ : ℕ} (ha1 : 1 ≤ a₀) (ha14 : a₀ ≤ 14) :
    a₀ + (2 + a₀ * (a₀ + 1) / 2) ≤ 9 * a₀ := by
  by_cases ha4 : 4 ≤ a₀
  · have hdiv : a₀ * (a₀ + 1) ≤ 15 * a₀ := by nlinarith
    have : 2 * (a₀ * (a₀ + 1) / 2) ≤ a₀ * (a₀ + 1) := Nat.mul_div_le _ 2
    omega
  · interval_cases a₀ <;> norm_num

lemma card_le_pow_nine_of_SUV_le_13 {p f₀ a₀ : ℕ} [Fact p.Prime] (hf : 1 ≤ f₀)
    (ha1 : 1 ≤ a₀) (ha13 : a₀ ≤ 13) {f : ℤ[X]} {ℓ : Labelling f}
    (hn : f.natDegree = (p ^ (2 * f₀)) ^ a₀)
    {σ₀ : GaloisField p (2 * f₀) ≃+* GaloisField p (2 * f₀)}
    {H : (Fin a₀ → GaloisField p (2 * f₀)) → (Fin a₀ → GaloisField p (2 * f₀)) → GaloisField p (2 * f₀)}
    (hH : IsHermitianForm σ₀ H)
    {G₀ : Subgroup (Perm (Fin a₀ → GaloisField p (2 * f₀)))}
    (hG₀ : G₀ ≤ GammaUV (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)) H)
    (hcard : Nat.card (GalLab f ℓ) ≤ p ^ (2 * f₀ * a₀) * Nat.card G₀) :
    Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9 := by
  let K := GaloisField p (2 * f₀)
  let V := Fin a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = p ^ (2 * f₀) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (2 * f₀) (by omega)
  have hAut : Nat.card (K ≃+* K) = 2 * f₀ := card_ringAut_galoisField p (by omega)
  have hGuv := card_GammaUV_any_le hH
  rw [hAut, hKcard, Module.finrank_fin_fun] at hGuv
  have hG0_le : Nat.card G₀ ≤ Nat.card (GammaUV K V H) :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hG₀) (Subgroup.inclusion_injective hG₀)
  have hq : 2 ≤ p ^ (2 * f₀) := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have h2f_le_q : 2 * f₀ ≤ p ^ (2 * f₀) :=
    (Nat.lt_two_pow_self (n := 2 * f₀)).le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  have h1 : (2 * f₀) * (p ^ (2 * f₀) - 1) ≤ (p ^ (2 * f₀)) ^ 2 := by
    calc (2 * f₀) * (p ^ (2 * f₀) - 1) ≤ p ^ (2 * f₀) * p ^ (2 * f₀) := Nat.mul_le_mul h2f_le_q (Nat.sub_le _ _)
      _ = (p ^ (2 * f₀)) ^ 2 := (pow_two _).symm
  have hG0_pow : Nat.card G₀ ≤ (p ^ (2 * f₀)) ^ (2 + a₀ * (a₀ + 1) / 2) := by
    calc Nat.card G₀ ≤ (2 * f₀) * (p ^ (2 * f₀) - 1) * (p ^ (2 * f₀)) ^ (a₀ * (a₀ + 1) / 2) := hG0_le.trans hGuv
      _ ≤ (p ^ (2 * f₀)) ^ 2 * (p ^ (2 * f₀)) ^ (a₀ * (a₀ + 1) / 2) := Nat.mul_le_mul_right _ h1
      _ = (p ^ (2 * f₀)) ^ (2 + a₀ * (a₀ + 1) / 2) := (pow_add _ _ _).symm
  have hexp : a₀ + (2 + a₀ * (a₀ + 1) / 2) ≤ 9 * a₀ :=
    exp_bound_ha_suv ha1 ha13
  calc Nat.card (GalLab f ℓ) ≤ p ^ (2 * f₀ * a₀) * Nat.card G₀ := hcard
    _ ≤ (p ^ (2 * f₀)) ^ a₀ * (p ^ (2 * f₀)) ^ (2 + a₀ * (a₀ + 1) / 2) := by
        rw [pow_mul]; exact Nat.mul_le_mul_left _ hG0_pow
    _ = (p ^ (2 * f₀)) ^ (a₀ + (2 + a₀ * (a₀ + 1) / 2)) := (pow_add _ _ _).symm
    _ ≤ (p ^ (2 * f₀)) ^ (9 * a₀) := Nat.pow_le_pow_right (by omega) hexp
    _ = ((p ^ (2 * f₀)) ^ a₀) ^ 9 := by rw [mul_comm 9 a₀, pow_mul]
    _ = f.natDegree ^ 9 := by rw [← hn]

lemma card_le_pow_nine_of_OmegaV_le_14 {p fDeg a₀ : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg)
    (ha1 : 1 ≤ a₀) (ha14 : a₀ ≤ 14) {f : ℤ[X]} {ℓ : Labelling f}
    (hn : f.natDegree = (p ^ fDeg) ^ a₀)
    {Q : QuadraticForm (GaloisField p fDeg) (Fin a₀ → GaloisField p fDeg)}
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {G₀ : Subgroup (Perm (Fin a₀ → GaloisField p fDeg))}
    (hG₀ : G₀ ≤ GammaOV (GaloisField p fDeg) (Fin a₀ → GaloisField p fDeg) Q)
    (hcard : Nat.card (GalLab f ℓ) ≤ p ^ (fDeg * a₀) * Nat.card G₀) :
    Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9 := by
  let K := GaloisField p fDeg
  let V := Fin a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = p ^ fDeg := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p fDeg (by omega)
  have hAut : Nat.card (K ≃+* K) = fDeg := card_ringAut_galoisField p (by omega)
  have hGov := card_GammaOV_any_le Q hQnd
  rw [hAut, hKcard, Module.finrank_fin_fun] at hGov
  have hG0_le : Nat.card G₀ ≤ Nat.card (GammaOV K V Q) :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hG₀) (Subgroup.inclusion_injective hG₀)
  have hq : 2 ≤ p ^ fDeg := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hf_le_q : fDeg ≤ p ^ fDeg :=
    (Nat.lt_two_pow_self (n := fDeg)).le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  have h1 : fDeg * (p ^ fDeg - 1) ≤ (p ^ fDeg) ^ 2 := by
    calc fDeg * (p ^ fDeg - 1) ≤ p ^ fDeg * p ^ fDeg := Nat.mul_le_mul hf_le_q (Nat.sub_le _ _)
      _ = (p ^ fDeg) ^ 2 := (pow_two _).symm
  have hG0_pow : Nat.card G₀ ≤ (p ^ fDeg) ^ (2 + a₀ * (a₀ + 1) / 2) := by
    calc Nat.card G₀ ≤ fDeg * (p ^ fDeg - 1) * (p ^ fDeg) ^ (a₀ * (a₀ + 1) / 2) := hG0_le.trans hGov
      _ ≤ (p ^ fDeg) ^ 2 * (p ^ fDeg) ^ (a₀ * (a₀ + 1) / 2) := Nat.mul_le_mul_right _ h1
      _ = (p ^ fDeg) ^ (2 + a₀ * (a₀ + 1) / 2) := (pow_add _ _ _).symm
  have hexp : a₀ + (2 + a₀ * (a₀ + 1) / 2) ≤ 9 * a₀ :=
    exp_bound_ha_omega ha1 ha14
  calc Nat.card (GalLab f ℓ) ≤ p ^ (fDeg * a₀) * Nat.card G₀ := hcard
    _ ≤ (p ^ fDeg) ^ a₀ * (p ^ fDeg) ^ (2 + a₀ * (a₀ + 1) / 2) := by
        rw [pow_mul]; exact Nat.mul_le_mul_left _ hG0_pow
    _ = (p ^ fDeg) ^ (a₀ + (2 + a₀ * (a₀ + 1) / 2)) := (pow_add _ _ _).symm
    _ ≤ (p ^ fDeg) ^ (9 * a₀) := Nat.pow_le_pow_right (by omega) hexp
    _ = ((p ^ fDeg) ^ a₀) ^ 9 := by rw [mul_comm 9 a₀, pow_mul]
    _ = f.natDegree ^ 9 := by rw [← hn]

private lemma gammaL_congr {K M N : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) (g : Perm M) (hg : g ∈ GammaL K M) :
    (permCongrHom e.toEquiv).toMonoidHom g ∈ GammaL K N := by
  obtain ⟨σ, ha', hs'⟩ := hg
  refine ⟨σ, fun x y => ?_, fun c x => ?_⟩
  · change e (g (e.symm (x + y))) = e (g (e.symm x)) + e (g (e.symm y))
    rw [map_add, ha', map_add]
  · change e (g (e.symm (c • x))) = σ c • e (g (e.symm x))
    rw [map_smul, hs', map_smul]

lemma isinF3_b1_classical_setup {p m : ℕ} [Fact p.Prime] {f : ℤ[X]} {ℓ : Labelling f}
    (κ : Fin f.natDegree ≃ (Fin m → ZMod p))
    (hV_tr : ∀ v : Fin m → ZMod p, Equiv.addRight v ∈ Geometry.tr κ (GalLab f ℓ))
    {f_ext a : ℕ} (hf : 1 ≤ f_ext) (ha : 3 ≤ a) (hfa : f_ext * (a * 1) = m)
    {A B : Type} [AddCommGroup A] [Module (GaloisField p f_ext) A]
    [AddCommGroup B] [Module (GaloisField p f_ext) B]
    (ι : (Fin m → ZMod p) ≃+ TensorProduct (GaloisField p f_ext) A B)
    (hdimB : Module.finrank (GaloisField p f_ext) B = 1)
    (hG'_gam : (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map
      (permCongrHom ι.toEquiv).toMonoidHom ≤ GammaL (GaloisField p f_ext) (TensorProduct (GaloisField p f_ext) A B))
    {X : Subgroup (Perm A)} {Xtilde : Subgroup (Perm (TensorProduct (GaloisField p f_ext) A B))}
    (hXt_le : Xtilde ≤ (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map (permCongrHom ι.toEquiv).toMonoidHom)
    (hXt_norm : (Xtilde.subgroupOf ((Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map
      (permCongrHom ι.toEquiv).toMonoidHom)).Normal)
    (ψ : X →* Xtilde) (hψ_bij : Function.Bijective ψ)
    (hψ_tm : ∀ (g : X) (u : A) (w : B),
      (ψ g : Perm _) (u ⊗ₜ[GaloisField p f_ext] w) = ((g : Perm A) u) ⊗ₜ[GaloisField p f_ext] w)
    (eA : A ≃ₗ[GaloisField p f_ext] (Fin a → GaloisField p f_ext)) :
    ∃ ιA : Fin f.natDegree ≃ (Fin a → GaloisField p f_ext),
      f.natDegree = (p ^ f_ext) ^ a ∧
      VTrans (GaloisField p f_ext) a ≤ Geometry.tr ιA (GalLab f ℓ) ∧
      Geometry.tr ιA (GalLab f ℓ) ≤ AGammaL (GaloisField p f_ext) (Fin a → GaloisField p f_ext) ∧
      Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)) ≤ GammaL (GaloisField p f_ext) (Fin a → GaloisField p f_ext) ∧
      X.map (permCongrHom eA.toEquiv).toMonoidHom ≤ Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)) ∧
      (∀ g ∈ Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)),
        ∀ x ∈ X.map (permCongrHom eA.toEquiv).toMonoidHom,
          g * x * g⁻¹ ∈ X.map (permCongrHom eA.toEquiv).toMonoidHom) ∧
      Nat.card (GalLab f ℓ) ≤ p ^ (f_ext * a) * Nat.card (Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ))) := by
  classical
  let K := GaloisField p f_ext
  let VA := Fin a → K
  letI : Module.Finite K B := Module.finite_of_finrank_pos (by rw [hdimB]; omega)
  let basB := Module.finBasisOfFinrankEq K B hdimB
  let w₀ : B := basB ⟨0, by omega⟩
  let eB : B ≃ₗ[K] K := basB.equivFun.trans (LinearEquiv.funUnique (Fin 1) K K)
  let eAB : TensorProduct K A B ≃ₗ[K] A :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K A) eB).trans
      (TensorProduct.rid K A)
  have heB_w0 : eB w₀ = 1 := by
    change basB.equivFun (basB ⟨0, by omega⟩) 0 = 1
    simp [Module.Basis.equivFun_self, w₀]
  have heAB_tmul_w0 : ∀ u : A, eAB (u ⊗ₜ[K] w₀) = u := fun u => by
    change eB w₀ • u = u
    rw [heB_w0, one_smul]
  have heAB_symm : ∀ u : A, eAB.symm u = u ⊗ₜ[K] w₀ := fun u =>
    eAB.injective (by rw [eAB.apply_symm_apply, heAB_tmul_w0])
  let e_all : (Fin m → ZMod p) ≃+ VA :=
    ι.trans (eAB.toAddEquiv.trans eA.toAddEquiv)
  let ιA : Fin f.natDegree ≃ VA := κ.trans e_all.toEquiv
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype VA := Pi.instFintype
  have hdeg : f.natDegree = (p ^ f_ext) ^ a := by
    have h1 : Nat.card (Fin f.natDegree) = Nat.card (Fin a → K) := Nat.card_congr ιA
    rw [Nat.card_fin, Nat.card_fun, Nat.card_fin, GaloisField.card p f_ext (by omega)] at h1
    exact h1
  have htr_eq : Geometry.tr ιA (GalLab f ℓ) =
      (Geometry.tr κ (GalLab f ℓ)).map (permCongrHom e_all.toEquiv).toMonoidHom := by
    ext g
    simp only [Geometry.tr, Subgroup.mem_map, MonoidHom.coe_ofClass, ιA]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(permCongrHom κ) x, ⟨x, hx, rfl⟩, by ext y; simp [permCongrHom, Equiv.permCongr_apply]⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by ext z; simp [permCongrHom, Equiv.permCongr_apply]⟩
  have hstab_eq : Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)) =
      (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map (permCongrHom e_all.toEquiv).toMonoidHom := by
    ext g
    change (g ∈ Geometry.tr ιA (GalLab f ℓ) ∧ g 0 = 0) ↔
      g ∈ (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map (permCongrHom e_all.toEquiv).toMonoidHom
    rw [htr_eq]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h0⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      have h0' : e_all (y (e_all.symm 0)) = 0 := h0
      rw [map_zero] at h0'
      exact e_all.injective (h0'.trans (map_zero e_all).symm)
    · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      change e_all (y (e_all.symm 0)) = 0
      rw [map_zero, hy0, map_zero]
  have hstab_eq2 : Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)) =
      (((Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map (permCongrHom ι.toEquiv).toMonoidHom).map
        (permCongrHom eAB.toEquiv).toMonoidHom).map (permCongrHom eA.toEquiv).toMonoidHom := by
    rw [hstab_eq, Subgroup.map_map, Subgroup.map_map]
    ext g
    simp only [Subgroup.mem_map, MonoidHom.coe_comp, Function.comp_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by ext v; rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by ext v; rfl⟩
  have hV_trA : ∀ v : VA, Equiv.addRight v ∈ Geometry.tr ιA (GalLab f ℓ) := fun v => by
    rw [htr_eq]
    refine ⟨Equiv.addRight (e_all.symm v), hV_tr _, Perm.ext fun x => ?_⟩
    change e_all (e_all.symm x + e_all.symm v) = x + v
    rw [map_add, e_all.apply_symm_apply, e_all.apply_symm_apply]
  have hVTrans : VTrans K a ≤ Geometry.tr ιA (GalLab f ℓ) := by
    rintro _ ⟨v, rfl⟩; exact hV_trA v
  have hG₀_gam : Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)) ≤ GammaL K VA := by
    rw [hstab_eq2]
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact gammaL_congr eA _ (gammaL_congr eAB _ (hG'_gam hg))
  have hAGam : Geometry.tr ιA (GalLab f ℓ) ≤ AGammaL K VA :=
    agammaL_of_vtrans_stab0 _ hV_trA hG₀_gam
  have h_lift_X : ∀ (x : Perm A) (hx : x ∈ X),
      (permCongrHom eA.toEquiv).toMonoidHom x =
        (permCongrHom (eAB.trans eA).toEquiv).toMonoidHom (ψ ⟨x, hx⟩ : Perm _) := fun x hx =>
    Perm.ext fun u => by
      change eA (x (eA.symm u)) = eA (eAB ((ψ ⟨x, hx⟩ : Perm _) (eAB.symm (eA.symm u))))
      rw [heAB_symm (eA.symm u), hψ_tm ⟨x, hx⟩ (eA.symm u) w₀, heAB_tmul_w0]
  have hXmat_le_G0 : X.map (permCongrHom eA.toEquiv).toMonoidHom ≤ Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)) := by
    rw [hstab_eq2]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(permCongrHom eAB.toEquiv).toMonoidHom (ψ ⟨x, hx⟩ : Perm _),
      ⟨(ψ ⟨x, hx⟩ : Perm _), hXt_le (ψ ⟨x, hx⟩).2, rfl⟩, ?_⟩
    rw [h_lift_X x hx]
    rfl
  have hX_norm : ∀ g ∈ Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)),
      ∀ x ∈ X.map (permCongrHom eA.toEquiv).toMonoidHom,
        g * x * g⁻¹ ∈ X.map (permCongrHom eA.toEquiv).toMonoidHom := by
    intro g hg y hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [hstab_eq2] at hg
    obtain ⟨gAB, ⟨gT, hgT, rfl⟩, rfl⟩ := hg
    have hg_eq : (permCongrHom eA.toEquiv).toMonoidHom ((permCongrHom eAB.toEquiv).toMonoidHom gT) =
        (permCongrHom (eAB.trans eA).toEquiv).toMonoidHom gT := by
      ext v; rfl
    rw [hg_eq, h_lift_X x hx]
    let φ1 := (permCongrHom (eAB.trans eA).toEquiv).toMonoidHom
    have hconj : φ1 gT * φ1 (ψ ⟨x, hx⟩ : Perm _) * (φ1 gT)⁻¹ =
        φ1 (gT * (ψ ⟨x, hx⟩ : Perm _) * gT⁻¹) := by
      rw [map_mul, map_mul, map_inv]
    rw [hconj]
    have hxt_conj : gT * (ψ ⟨x, hx⟩ : Perm _) * gT⁻¹ ∈ Xtilde := by
      let G' := (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map (permCongrHom ι.toEquiv).toMonoidHom
      have hx1 : (⟨(ψ ⟨x, hx⟩ : Perm _), hXt_le (ψ ⟨x, hx⟩).2⟩ : G') ∈ Xtilde.subgroupOf G' := by
        rw [Subgroup.mem_subgroupOf]; exact (ψ ⟨x, hx⟩).2
      have hc := hXt_norm.conj_mem _ hx1 ⟨gT, hgT⟩
      rw [Subgroup.mem_subgroupOf] at hc
      exact hc
    obtain ⟨⟨x', hx'⟩, hy⟩ := hψ_bij.2 ⟨_, hxt_conj⟩
    have hy' : (ψ ⟨x', hx'⟩ : Perm _) = gT * (ψ ⟨x, hx⟩ : Perm _) * gT⁻¹ := congrArg Subtype.val hy
    rw [← hy', ← h_lift_X x' hx']
    exact ⟨x', hx', rfl⟩
  have hcard : Nat.card (GalLab f ℓ) ≤ p ^ (f_ext * a) * Nat.card (Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ))) := by
    have hc1 := card_le_pow_mul_stab0 (G := GalLab f ℓ) κ
    dsimp only at hc1
    have hm : m = f_ext * a := (by simpa [mul_one] using hfa : f_ext * a = m).symm
    have hc2 : Nat.card (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))) =
        Nat.card (Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ))) := by
      rw [hstab_eq]
      exact Nat.card_congr (Subgroup.equivMapOfInjective (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ)))
        (permCongrHom e_all.toEquiv).toMonoidHom (permCongrHom e_all.toEquiv).injective).toEquiv
    rw [hc2] at hc1
    rw [hm] at hc1
    exact hc1
  exact ⟨ιA, hdeg, hVTrans, hAGam, hG₀_gam, hXmat_le_G0, hX_norm, hcard⟩

/-! ### 4. `F3.alt` reduction (`b = 1` and `2 ≤ b ≤ a`) -/

private noncomputable def zmodTensorEquivGaloisOne (p : ℕ) [Fact p.Prime] (A B : Type)
    [AddCommGroup A] [Module (GaloisField p 1) A] [AddCommGroup B] [Module (GaloisField p 1) B] :
    let eK := zmodRingEquivGaloisFieldOne p
    letI : Module (ZMod p) A := Module.compHom A eK.toRingHom
    letI : Module (ZMod p) B := Module.compHom B eK.toRingHom
    TensorProduct (ZMod p) A B ≃+ TensorProduct (GaloisField p 1) A B := by
  classical
  let K := GaloisField p 1
  let eK := zmodRingEquivGaloisFieldOne p
  letI mA : Module (ZMod p) A := Module.compHom A eK.toRingHom
  letI mB : Module (ZMod p) B := Module.compHom B eK.toRingHom
  letI mT_Z : Module (ZMod p) (TensorProduct K A B) := Module.compHom (TensorProduct K A B) eK.toRingHom
  letI mT_K : Module K (TensorProduct (ZMod p) A B) := Module.compHom (TensorProduct (ZMod p) A B) eK.symm.toRingHom
  let fwd : TensorProduct (ZMod p) A B →ₗ[ZMod p] TensorProduct K A B :=
    TensorProduct.lift (LinearMap.mk₂ (ZMod p) (fun u w => u ⊗ₜ[K] w)
      (fun u₁ u₂ w => TensorProduct.add_tmul u₁ u₂ w)
      (fun c u w => by
        change (eK c • u) ⊗ₜ[K] w = eK c • (u ⊗ₜ[K] w)
        exact TensorProduct.smul_tmul' (eK c) u w)
      (fun u w₁ w₂ => TensorProduct.tmul_add u w₁ w₂)
      (fun c u w => by
        change u ⊗ₜ[K] (eK c • w) = eK c • (u ⊗ₜ[K] w)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']))
  let bwd : TensorProduct K A B →ₗ[K] TensorProduct (ZMod p) A B :=
    TensorProduct.lift (LinearMap.mk₂ K (fun u w => u ⊗ₜ[ZMod p] w)
      (fun u₁ u₂ w => TensorProduct.add_tmul u₁ u₂ w)
      (fun c u w => by
        change (c • u) ⊗ₜ[ZMod p] w = (eK.symm c : ZMod p) • (u ⊗ₜ[ZMod p] w)
        rw [← TensorProduct.smul_tmul']
        congr 1
        exact (eK.apply_symm_apply c).symm)
      (fun u w₁ w₂ => TensorProduct.tmul_add u w₁ w₂)
      (fun c u w => by
        change u ⊗ₜ[ZMod p] (c • w) = (eK.symm c : ZMod p) • (u ⊗ₜ[ZMod p] w)
        rw [← TensorProduct.tmul_smul]
        congr 1
        exact congrArg (· • w) (eK.apply_symm_apply c).symm))
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul u w =>
          change bwd (fwd (u ⊗ₜ[ZMod p] w)) = u ⊗ₜ[ZMod p] w
          rfl
        | add x y hx hy => simp [map_add, hx, hy]
      right_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul u w =>
          change fwd (bwd (u ⊗ₜ[K] w)) = u ⊗ₜ[K] w
          rfl
        | add x y hx hy => simp [map_add, hx, hy]
      map_add' := fun x y => map_add fwd x y }

private noncomputable def deletedPermGaloisOneEquiv (p c : ℕ) [Fact p.Prime] :
    let eK := zmodRingEquivGaloisFieldOne p
    letI : Module (ZMod p) (DeletedPermModule (GaloisField p 1) c) :=
      Module.compHom (DeletedPermModule (GaloisField p 1) c) eK.toRingHom
    DeletedPermModule (GaloisField p 1) c ≃ₗ[ZMod p] DeletedPermModule (ZMod p) c := by
  let K := GaloisField p 1
  let eK := zmodRingEquivGaloisFieldOne p
  letI : Module (ZMod p) (DeletedPermModule K c) := Module.compHom _ eK.toRingHom
  letI : Module (ZMod p) (sumZeroSubmodule K c) := Module.compHom _ eK.toRingHom
  let H_K := (constVecSubmodule K c).comap (sumZeroSubmodule K c).subtype
  let H_Z := (constVecSubmodule (ZMod p) c).comap (sumZeroSubmodule (ZMod p) c).subtype
  let fwdS : sumZeroSubmodule K c →ₗ[ZMod p] sumZeroSubmodule (ZMod p) c :=
    { toFun := fun v => ⟨fun i => eK.symm (v.1 i), by
        change ∑ i : Fin c, eK.symm (v.1 i) = 0
        rw [← map_sum, v.2, map_zero]⟩
      map_add' := fun u v => Subtype.ext (funext fun i => map_add _ _ _)
      map_smul' := fun r v => Subtype.ext (funext fun i => by
        change eK.symm (eK r * v.1 i) = r * eK.symm (v.1 i)
        rw [map_mul, eK.symm_apply_apply]) }
  let bwdS : sumZeroSubmodule (ZMod p) c →ₗ[ZMod p] sumZeroSubmodule K c :=
    { toFun := fun v => ⟨fun i => eK (v.1 i), by
        change ∑ i : Fin c, eK (v.1 i) = 0
        rw [← map_sum, v.2, map_zero]⟩
      map_add' := fun u v => Subtype.ext (funext fun i => map_add _ _ _)
      map_smul' := fun r v => Subtype.ext (funext fun i => by
        change eK (r * v.1 i) = eK r * eK (v.1 i)
        rw [map_mul]) }
  let fwdQ_add : DeletedPermModule K c →+ DeletedPermModule (ZMod p) c :=
    QuotientAddGroup.lift H_K.toAddSubgroup
      ((Submodule.mkQ H_Z).toAddMonoidHom.comp fwdS.toAddMonoidHom)
      (fun v ⟨r, hr⟩ => by
        change Submodule.mkQ H_Z (fwdS v) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hv : ∀ i, v.1 i = r := fun i => congrFun hr i
        exact ⟨eK.symm r, funext fun i => by simp [fwdS, hv i]⟩)
  let bwdQ_add : DeletedPermModule (ZMod p) c →+ DeletedPermModule K c :=
    QuotientAddGroup.lift H_Z.toAddSubgroup
      ((Submodule.mkQ H_K).toAddMonoidHom.comp bwdS.toAddMonoidHom)
      (fun v ⟨r, hr⟩ => by
        change Submodule.mkQ H_K (bwdS v) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hv : ∀ i, v.1 i = r := fun i => congrFun hr i
        exact ⟨eK r, funext fun i => by simp [bwdS, hv i]⟩)
  let fwdQ : DeletedPermModule K c →ₗ[ZMod p] DeletedPermModule (ZMod p) c :=
    { toFun := fwdQ_add
      map_add' := fwdQ_add.map_add
      map_smul' := fun r q => by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change fwdQ_add (Submodule.Quotient.mk (eK r • v)) = r • fwdQ_add (Submodule.Quotient.mk v)
          have h1 : fwdQ_add (Submodule.Quotient.mk (eK r • v)) =
              Submodule.Quotient.mk (fwdS (eK r • v)) := rfl
          have h2 : fwdQ_add (Submodule.Quotient.mk v) = Submodule.Quotient.mk (fwdS v) := rfl
          have hs : fwdS (eK r • v) = r • fwdS v := fwdS.map_smul r v
          rw [h1, h2, hs, Submodule.Quotient.mk_smul] }
  let bwdQ : DeletedPermModule (ZMod p) c →ₗ[ZMod p] DeletedPermModule K c :=
    { toFun := bwdQ_add
      map_add' := bwdQ_add.map_add
      map_smul' := fun r q => by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change bwdQ_add (Submodule.Quotient.mk (r • v)) = eK r • bwdQ_add (Submodule.Quotient.mk v)
          have h1 : bwdQ_add (Submodule.Quotient.mk (r • v)) =
              Submodule.Quotient.mk (bwdS (r • v)) := rfl
          have h2 : bwdQ_add (Submodule.Quotient.mk v) = Submodule.Quotient.mk (bwdS v) := rfl
          have hs : bwdS (r • v) = eK r • bwdS v := bwdS.map_smul r v
          rw [h1, h2, hs, Submodule.Quotient.mk_smul] }
  exact
    { toLinearMap := fwdQ
      invFun := bwdQ
      left_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk (bwdS (fwdS v)) = Submodule.Quotient.mk v
          congr 1; exact Subtype.ext (funext fun i => eK.apply_symm_apply (v.1 i))
      right_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk (fwdS (bwdS v)) = Submodule.Quotient.mk v
          congr 1; exact Subtype.ext (funext fun i => eK.symm_apply_apply (v.1 i)) }

private lemma finrank_compHom_of_eq {p d : ℕ} [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module (GaloisField p 1) M] (hd : Module.finrank (GaloisField p 1) M = d) (hd_pos : 0 < d) :
    @Module.finrank (ZMod p) M _ _ (Module.compHom M (zmodRingEquivGaloisFieldOne p).toRingHom) = d := by
  let K := GaloisField p 1
  let eK := zmodRingEquivGaloisFieldOne p
  letI : Module (ZMod p) M := Module.compHom M eK.toRingHom
  letI : Module.Finite K M := Module.finite_of_finrank_pos (by rw [hd]; exact hd_pos)
  let bas := Module.finBasisOfFinrankEq K M hd
  let e : M ≃ₗ[ZMod p] (Fin d → ZMod p) :=
    { toFun := fun m i => eK.symm (bas.equivFun m i)
      invFun := fun v => bas.equivFun.symm (fun i => eK (v i))
      left_inv := fun m => by
        apply bas.equivFun.injective
        rw [bas.equivFun.apply_symm_apply]
        funext i
        exact eK.apply_symm_apply _
      right_inv := fun v => funext fun i => by
        change eK.symm (bas.equivFun (bas.equivFun.symm (fun j => eK (v j))) i) = v i
        rw [bas.equivFun.apply_symm_apply]
        exact eK.symm_apply_apply (v i)
      map_add' := fun x y => funext fun i => by simp [map_add]
      map_smul' := fun r x => funext fun i => by
        change eK.symm (bas.equivFun (eK r • x) i) = r * eK.symm (bas.equivFun x i)
        simp [map_mul, eK.symm_apply_apply] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

lemma isinF3_alt_to_params {p m a b c : ℕ} [Fact p.Prime]
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hm : a * b = m) (hc5 : 5 ≤ c)
    (hdim : (¬ p ∣ c ∧ a = c - 1) ∨ (p ∣ c ∧ a = c - 2))
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    {A B : Type} [AddCommGroup A] [Module (GaloisField p 1) A]
    [AddCommGroup B] [Module (GaloisField p 1) B]
    (ι : (Fin m → ZMod p) ≃+ TensorProduct (GaloisField p 1) A B)
    (hdimA : Module.finrank (GaloisField p 1) A = a)
    (hdimB : Module.finrank (GaloisField p 1) B = b)
    (hG'_gam : G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
      GammaL (GaloisField p 1) (TensorProduct (GaloisField p 1) A B))
    {X : Subgroup (Perm A)} {Xtilde : Subgroup (Perm (TensorProduct (GaloisField p 1) A B))}
    (hXt_le : Xtilde ≤ G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
    (hXt_norm : (Xtilde.subgroupOf (G₀.map (permCongrHom ι.toEquiv).toMonoidHom)).Normal)
    (ψ : X →* Xtilde) (hψ_bij : Function.Bijective ψ)
    (hψ_tm : ∀ (g : X) (u : A) (w : B),
      (ψ g : Perm _) (u ⊗ₜ[GaloisField p 1] w) = ((g : Perm A) u) ⊗ₜ[GaloisField p 1] w)
    (φ : X ≃* alternatingGroup (Fin c))
    (eA : A ≃ₗ[GaloisField p 1] DeletedPermModule (GaloisField p 1) c)
    (heA_act : ∀ (g : X) (u : A),
      eA ((g : Perm A) u) = deletedPermLinear (GaloisField p 1) c (φ g : Perm (Fin c)) (eA u)) :
    IsInF3AltParams p m a b c G₀ := by
  let K := GaloisField p 1
  let eK := zmodRingEquivGaloisFieldOne p
  letI mA : Module (ZMod p) A := Module.compHom A eK.toRingHom
  letI mB : Module (ZMod p) B := Module.compHom B eK.toRingHom
  let eTen := zmodTensorEquivGaloisOne p A B
  let ιZ : (Fin m → ZMod p) ≃+ TensorProduct (ZMod p) A B := ι.trans eTen.symm
  have hdimA' : @Module.finrank (ZMod p) A _ _ mA = a := finrank_compHom_of_eq A hdimA (by omega)
  have hdimB' : @Module.finrank (ZMod p) B _ _ mB = b := finrank_compHom_of_eq B hdimB (by omega)
  let G'_K := G₀.map (permCongrHom ι.toEquiv).toMonoidHom
  let G'_Z := G₀.map (permCongrHom ιZ.toEquiv).toMonoidHom
  have hGZ_eq : G'_Z = G'_K.map (permCongrHom eTen.symm.toEquiv).toMonoidHom := by
    rw [Subgroup.map_map]
    ext g
    simp only [Subgroup.mem_map, MonoidHom.coe_comp, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ext z; rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ext z; rfl⟩
  have hGZ_gam : G'_Z ≤ GammaL (ZMod p) (TensorProduct (ZMod p) A B) := by
    rw [hGZ_eq]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨_, hadd, _⟩ := hG'_gam hg
    refine GLV_le_GammaL (ZMod p) _ (Geometry.mem_GLV_of_add _ fun x y => ?_)
    change eTen.symm (g (eTen (x + y))) = eTen.symm (g (eTen x)) + eTen.symm (g (eTen y))
    rw [eTen.map_add, hadd, map_add]
  let φc := (permCongrHom eTen.symm.toEquiv).toMonoidHom
  let XtildeZ : Subgroup (Perm (TensorProduct (ZMod p) A B)) := Xtilde.map φc
  have hXtZ_le : XtildeZ ≤ G'_Z := by rw [hGZ_eq]; exact Subgroup.map_mono hXt_le
  have hXtZ_norm : (XtildeZ.subgroupOf G'_Z).Normal := by
    refine ⟨fun ⟨x, hxZ⟩ hx ⟨g, hgZ⟩ => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    change g * x * g⁻¹ ∈ Xtilde.map φc
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    have hgZ' : g ∈ G'_K.map φc := hGZ_eq ▸ hgZ
    obtain ⟨g₀, hg₀, rfl⟩ := hgZ'
    change φc g₀ * φc x₀ * (φc g₀)⁻¹ ∈ Xtilde.map φc
    rw [← map_inv, ← map_mul, ← map_mul]
    have hx_sub : (⟨x₀, hXt_le hx₀⟩ : G'_K) ∈ Xtilde.subgroupOf G'_K := by
      rw [Subgroup.mem_subgroupOf]; exact hx₀
    have hc := hXt_norm.conj_mem _ hx_sub ⟨g₀, hg₀⟩
    rw [Subgroup.mem_subgroupOf] at hc
    exact ⟨_, hc, rfl⟩
  let iso_xt : Xtilde ≃* XtildeZ :=
    Subgroup.equivMapOfInjective Xtilde φc (permCongrHom eTen.symm.toEquiv).injective
  let ψZ : X →* XtildeZ := iso_xt.toMonoidHom.comp ψ
  have hψZ_bij : Function.Bijective ψZ := iso_xt.bijective.comp hψ_bij
  have hψZ_tm : ∀ (g : X) (u : A) (w : B),
      (ψZ g : Perm _) (u ⊗ₜ[ZMod p] w) = ((g : Perm A) u) ⊗ₜ[ZMod p] w := fun g u w => by
    change eTen.symm ((ψ g : Perm _) (eTen (u ⊗ₜ[ZMod p] w))) = ((g : Perm A) u) ⊗ₜ[ZMod p] w
    have h1 : eTen (u ⊗ₜ[ZMod p] w) = u ⊗ₜ[K] w := rfl
    have h2 : eTen.symm (((g : Perm A) u) ⊗ₜ[K] w) = ((g : Perm A) u) ⊗ₜ[ZMod p] w := rfl
    rw [h1, hψ_tm, h2]
  let eD := deletedPermGaloisOneEquiv p c
  let eA_Z : A ≃ₗ[ZMod p] DeletedPermModule (ZMod p) c :=
    { toFun := fun u => eD (eA u)
      invFun := fun q => eA.symm (eD.symm q)
      left_inv := fun u => by simp
      right_inv := fun q => by simp
      map_add' := fun u v => by simp
      map_smul' := fun r u => by
        change eD (eA (eK r • u)) = r • eD (eA u)
        rw [eA.map_smul]
        exact eD.map_smul r (eA u) }
  have heA_Z_act : ∀ (g : X) (u : A),
      eA_Z ((g : Perm A) u) = deletedPermLinear (ZMod p) c (φ g : Perm (Fin c)) (eA_Z u) := by
    intro g u
    change eD (eA ((g : Perm A) u)) =
      ((deletedPermLinear (ZMod p) c) ↑(φ g)) (eD (eA u))
    rw [heA_act g u]
    generalize eA u = q
    induction q using Submodule.Quotient.induction_on with
    | H v => rfl
  exact ⟨ha, hb, hm, hc5, hdim, A, B, inferInstance, mA, inferInstance, mB, ιZ,
    hdimA', hdimB', hGZ_gam, X, XtildeZ, hXtZ_le, hXtZ_norm, ⟨ψZ, hψZ_bij, hψZ_tm⟩,
    φ, eA_Z, heA_Z_act⟩

end GaloisGroups.E2E.Primitive.Main

import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PAProductCore
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSpPOmega
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineOmega2fAndMain

/-!
# Affine `(n^8, n^9]`, `AffineCompRecogSpec`, and `C₂` Linear Imprimitivity Core (`PAAffineC2Core`)

1. **`(n^8, n^9]` affine order closure**: `IsAffinePolyOrder9`, `IsAffineOrder8To9`,
   `paAffinePolyOrder9Prog` (`IsHABranchQRHFreeAlg`), `card_le_pow_nine_of_ha_stabilizer_le`, and
   `ha_trichotomy_of_aschbacher` (`fha_prime_of_aschbacher` + `Geometry.affine_coords'`).
2. **Concrete `AffineCompRecogSpec` constructors**: discharges every constructor of
   `AffineCompProjClass` (`psl`, `psp`, `psu`, `pomega`, `c3Subfield`), including
   `affineCompRecogSpec_of_hering_large` via `f3_hering_c3_affine_bridge`.
3. **`C₂` linearly imprimitive affine groups (`IsLinearlyImprimitive G₀`)**: maximal-`l` linear
   decomposition (`exists_maximal_affineC2System`) and `c2_affine_product_of_maximal` (hypercube
   non-primitivity gives `3 ≤ |W₀|`, `bpsSocleInBase` + abelian regularity + maximal `l` gives
   prime component orbital graphs and component order `≤ |W₀| · |affC2BlockStab|`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open GaloisGroups.E2E.Geometry

open scoped Classical
open scoped LinearAlgebra.Projectivization

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

/-! ## Section 1: `(n^8, n^9]` Affine Order Closure & Aschbacher Trichotomy -/
section PolyOrderNine

/-- Affine polynomials covered at the `n^9` Landau cutoff. -/
def IsAffinePolyOrder9 (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsAffineType (GalLab f ℓ) ∧ Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9

/-- The `(n^8, n^9]` affine order interval missed by the `n^8` `FrontEnd` cutoff. -/
def IsAffineOrder8To9 (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsAffineType (GalLab f ℓ) ∧
  f.natDegree ^ 8 < Nat.card (GalLab f ℓ) ∧
  Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9

/-- Computable `n^9` affine branch program (`paAffineHAProg`). -/
def paAffinePolyOrder9Prog : BranchProg := paAffineHAProg

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffinePolyOrder9Prog

/-- `IsHABranchQRHFreeAlg` contract for `paAffinePolyOrder9Prog`, closing `(n^8, n^9]`. -/
theorem paAffinePolyOrder9Prog_isHABranchQRHFreeAlg :
    IsHABranchQRHFreeAlg IsAffinePolyOrder9 paAffinePolyOrder9Prog := by
  intro O hO
  refine ⟨fun hLit hPrimLit f a ℓ hg hprim => ?_,
    (paAffineHAProg_isHABranchQRHFreeAlg O hO).2⟩
  have hspec := (paAffineHAProg_isHABranchQRHFreeAlg O hO).1 hLit hPrimLit f a ℓ hg hprim
  exact ⟨hspec.1, fun hAff hP => hspec.2 hAff (Or.inl hP.2)⟩

/-- Explicit completeness of `paAffinePolyOrder9Prog` on `(n^8, n^9]`. -/
theorem paAffinePolyOrder9Prog_complete_8_to_9 {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (h89 : IsAffineOrder8To9 f ℓ) :
    ∃ gens, (paAffinePolyOrder9Prog f a).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  have hspec := (paAffinePolyOrder9Prog_isHABranchQRHFreeAlg O hO).1 hLit hPrimLit f a ℓ hg hprim
  obtain ⟨gens, hrun⟩ := hspec.2 h89.1 ⟨h89.1, h89.2.2⟩
  exact ⟨gens, hrun, hspec.1 gens hrun⟩

/-- If `G = V ⋊ G₀` on `V = 𝔽_p^m` satisfies `|G₀| ≤ (p^m)^8`, then `|G| ≤ (p^m)^9`. -/
theorem card_le_pow_nine_of_ha_stabilizer_le {p : ℕ} [Fact p.Prime] {m : ℕ}
    {G : Subgroup (Perm (Fin m → ZMod p))}
    {hadd : ∀ g ∈ stab0 G, ∀ x y, g (x + y) = g x + g y}
    (hG : G = affineImage (stab0 G) hadd)
    (hcard : Nat.card (stab0 G) ≤ (p ^ m) ^ 8) :
    Nat.card G ≤ (p ^ m) ^ 9 := by
  rw [hG]
  refine (card_affineImage_le (stab0 G) hadd).trans ?_
  have hV : Nat.card (Fin m → ZMod p) = p ^ m := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, ZMod.card]
  rw [hV]
  calc p ^ m * Nat.card (stab0 G)
      ≤ p ^ m * (p ^ m) ^ 8 := Nat.mul_le_mul_left _ hcard
    _ = (p ^ m) ^ 9 := by ring

private lemma isBlock_submodule_of_affineImage {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] {G₀ : Subgroup (Perm V)}
    {hadd : ∀ g ∈ G₀, ∀ x y, g (x + y) = g x + g y}
    (W : Submodule (ZMod p) V) (hW : ∀ g ∈ G₀, g '' (W : Set V) = (W : Set V)) :
    IsBlock (affineImage G₀ hadd) (W : Set V) := by
  rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
  rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ⟨y, ⟨w₁, hw₁, hy1⟩, ⟨w₂, hw₂, hy2⟩⟩
  have hg_mem : g₂⁻¹ * g₁ ∈ affineImage G₀ hadd :=
    (affineImage G₀ hadd).mul_mem ((affineImage G₀ hadd).inv_mem hg₂) hg₁
  obtain ⟨L, hLG, b, hg_eq⟩ := hg_mem
  have hL_eval : ∀ x : V, (g₂⁻¹ * g₁) x = L x + b := hg_eq
  have hL0 : L 0 = 0 := by
    have := hadd L hLG 0 0; rw [add_zero] at this; exact add_eq_left.1 this.symm
  have hLw : ∀ w ∈ W, L w ∈ W := fun w hw => by
    rw [← SetLike.mem_coe, ← hW L hLG]; exact ⟨w, hw, rfl⟩
  have hLinv_w : ∀ w ∈ W, L⁻¹ w ∈ W := fun w hw => by
    rw [← SetLike.mem_coe, ← hW L⁻¹ (G₀.inv_mem hLG)]; exact ⟨w, hw, rfl⟩
  have hy1' : g₁ w₁ = y := hy1
  have hy2' : g₂ w₂ = y := hy2
  have hgw1 : (g₂⁻¹ * g₁) w₁ = w₂ := by
    change g₂⁻¹ (g₁ w₁) = w₂
    rw [hy1', ← hy2']
    change (g₂⁻¹ * g₂) w₂ = w₂; simp
  have hbW : b ∈ W := by
    have hb_eq : b = w₂ - L w₁ := by rw [← hgw1, hL_eval w₁]; abel
    rw [hb_eq]; exact W.sub_mem hw₂ (hLw w₁ hw₁)
  have h_inv_iff : ∀ z : V, (g₂⁻¹ * g₁)⁻¹ z ∈ W ↔ z ∈ W := fun z => by
    have hginv : (g₂⁻¹ * g₁)⁻¹ z = L⁻¹ (z - b) := by
      apply (g₂⁻¹ * g₁).injective
      change ((g₂⁻¹ * g₁) * (g₂⁻¹ * g₁)⁻¹) z = (g₂⁻¹ * g₁) (L⁻¹ (z - b))
      rw [mul_inv_cancel, Perm.one_apply, hL_eval]
      have hid : L (L⁻¹ (z - b)) = z - b := show (L * L⁻¹) (z - b) = z - b by rw [mul_inv_cancel]; rfl
      rw [hid, sub_add_cancel]
    rw [hginv]
    constructor
    · intro hz
      have hLz : L (L⁻¹ (z - b)) ∈ W := hLw _ hz
      have hid : L (L⁻¹ (z - b)) = z - b := show (L * L⁻¹) (z - b) = z - b by rw [mul_inv_cancel]; rfl
      rw [hid] at hLz
      simpa using W.add_mem hLz hbW
    · intro hz
      exact hLinv_w _ (W.sub_mem hz hbW)
  ext z
  simp only [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def, Perm.smul_def,
    Subgroup.coe_inv, SetLike.mem_coe]
  rw [← h_inv_iff (g₂⁻¹ z)]
  have heq : (g₂⁻¹ * g₁)⁻¹ (g₂⁻¹ z) = g₁⁻¹ z := by
    rw [mul_inv_rev, inv_inv]
    change g₁⁻¹ (g₂ (g₂⁻¹ z)) = g₁⁻¹ z
    congr 1; change (g₂ * g₂⁻¹) z = z; simp
  rw [heq]

private lemma submodule_trivial_of_isPreprimitive_affineImage {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] {G₀ : Subgroup (Perm V)}
    {hadd : ∀ g ∈ G₀, ∀ x y, g (x + y) = g x + g y}
    (hprim : IsPreprimitive (affineImage G₀ hadd) V)
    (W : Submodule (ZMod p) V) (hW : ∀ g ∈ G₀, g '' (W : Set V) = (W : Set V)) :
    W = ⊥ ∨ W = ⊤ := by
  rcases hprim.isTrivialBlock_of_isBlock (isBlock_submodule_of_affineImage W hW) with hsub | huniv
  · left
    exact eq_bot_iff.2 fun w hw => hsub hw W.zero_mem
  · right
    exact eq_top_iff.2 fun v _ => by rw [← SetLike.mem_coe, huniv]; exact Set.mem_univ v

/-- `fha_prime_of_aschbacher` bridged to `GalLab f ℓ` via `Geometry.affine_coords'`:
any primitive affine Galois group (`2 ≤ deg f`) either satisfies `|G| ≤ n^9` (`IsAffinePolyOrder9`),
is `C₂` linearly imprimitive, or lies in `F₃`. -/
theorem ha_trichotomy_of_aschbacher (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {ℓ : Labelling f} (hdeg2 : 2 ≤ f.natDegree)
    (hprim : IsPrimitiveGal f) (hAff : IsAffineType (GalLab f ℓ)) :
    IsAffinePolyOrder9 f ℓ ∨
    ∃ (p : ℕ) (_ : Fact p.Prime) (m : ℕ) (κ : Fin f.natDegree ≃ (Fin m → ZMod p))
      (hadd : ∀ g ∈ stab0 (tr κ (GalLab f ℓ)), ∀ x y, g (x + y) = g x + g y),
      stab0 (tr κ (GalLab f ℓ)) ≤ GLV (ZMod p) (Fin m → ZMod p) ∧
      tr κ (GalLab f ℓ) = affineImage (stab0 (tr κ (GalLab f ℓ))) hadd ∧
      (IsLinearlyImprimitive (K := ZMod p) (stab0 (tr κ (GalLab f ℓ))) ∨
        IsInF3 (stab0 (tr κ (GalLab f ℓ)))) := by
  obtain ⟨p, hp, m, κ, _, hGL, hadd, htr⟩ := affine_coords' (GalLab f ℓ) hAff ⟨0, by omega⟩
  have hcard_eq : p ^ m = f.natDegree := by
    have h1 := Fintype.card_congr κ
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1
    exact h1.symm
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, pow_zero] at hcard_eq
    omega
  have hprim_tr : IsPreprimitive (tr κ (GalLab f ℓ)) (Fin m → ZMod p) :=
    isPreprimitive_map_permCongr κ ((isPrimitiveGal_iff ℓ).1 hprim)
  have hprim_aff : IsPreprimitive (affineImage (stab0 (tr κ (GalLab f ℓ))) hadd) (Fin m → ZMod p) :=
    htr ▸ hprim_tr
  have hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ stab0 (tr κ (GalLab f ℓ)), g '' (W : Set _) = (W : Set _)) →
      W = ⊥ ∨ W = ⊤ :=
    fun W hW => submodule_trivial_of_isPreprimitive_affineImage hprim_aff W hW
  rcases fha_prime_of_aschbacher hPrimLit p m (stab0 (tr κ (GalLab f ℓ))) hm hGL hIrr with
    hle8 | hC2 | hF3
  · left
    have hcard_G : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9 := by
      have hcard_tr : Nat.card (GalLab f ℓ) = Nat.card (tr κ (GalLab f ℓ)) :=
        Nat.card_congr (Subgroup.equivMapOfInjective (GalLab f ℓ)
          (Equiv.permCongrHom κ).toMonoidHom (Equiv.permCongrHom κ).injective).toEquiv
      calc Nat.card (GalLab f ℓ) = Nat.card (tr κ (GalLab f ℓ)) := hcard_tr
        _ ≤ (p ^ m) ^ 9 := card_le_pow_nine_of_ha_stabilizer_le htr hle8
        _ = f.natDegree ^ 9 := by rw [hcard_eq]
    exact ⟨hAff, hcard_G⟩
  · right
    exact ⟨p, hp, m, κ, hadd, hGL, htr, Or.inl hC2⟩
  · right
    exact ⟨p, hp, m, κ, hadd, hGL, htr, Or.inr hF3⟩

end PolyOrderNine

/-! ## Section 2: Concrete `AffineCompRecogSpec` Constructors -/
section ConcreteAffineCompSpec

/-- Direct constructor for `AffineCompRecogSpec p e a₀ H` from any projective classification
witness `AffineCompProjClass`. -/
def affineCompRecogSpec_of_projClass {p e a₀ : ℕ} [Fact p.Prime]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {H : Subgroup (Perm Ω)}
    (he : 1 ≤ e) (ha₀ : 2 ≤ a₀) (coordEquiv : Ω ≃ (Fin a₀ → GaloisField p e))
    (le_AGammaL : H.map (Equiv.permCongrHom coordEquiv).toMonoidHom ≤
      AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e))
    (trans_le : paAffTransGroup (Fin a₀ → GaloisField p e) ≤
      H.map (Equiv.permCongrHom coordEquiv).toMonoidHom)
    (projClass :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      AffineCompProjClass p e a₀ (paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e) H₀
        (paAffStabZero_le_GammaL le_AGammaL))) :
    AffineCompRecogSpec p e a₀ H where
  he := he
  ha₀ := ha₀
  coordEquiv := coordEquiv
  le_AGammaL := le_AGammaL
  trans_le := trans_le
  projClass := projClass

/-- Concrete `AffineCompRecogSpec` constructor for the `C₃` subfield branch. -/
def affineCompRecogSpec_of_c3Subfield {p e a₀ : ℕ} [Fact p.Prime]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {H : Subgroup (Perm Ω)}
    (he : 1 ≤ e) (ha₀ : 2 ≤ a₀) (coordEquiv : Ω ≃ (Fin a₀ → GaloisField p e))
    (le_AGammaL : H.map (Equiv.permCongrHom coordEquiv).toMonoidHom ≤
      AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e))
    (trans_le : paAffTransGroup (Fin a₀ → GaloisField p e) ≤
      H.map (Equiv.permCongrHom coordEquiv).toMonoidHom)
    (hC3 :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      PreservesC3FieldExt (paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e) H₀
        (paAffStabZero_le_GammaL le_AGammaL))) :
    AffineCompRecogSpec p e a₀ H :=
  affineCompRecogSpec_of_projClass he ha₀ coordEquiv le_AGammaL trans_le (.c3Subfield hC3)

/-- Concrete `AffineCompRecogSpec` constructor for large (`|H| > ((p^e)^a₀)^10`) projective-primitive
affine components via `f3_hering_c3_affine_bridge` (yields `.psl` or `.psp`, discharging `C₃`). -/
def affineCompRecogSpec_of_hering_large (hPrimLit : PrimitiveLiterature)
    {p e a₀ : ℕ} [Fact p.Prime] {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {H : Subgroup (Perm Ω)}
    (he : 1 ≤ e) (ha₀ : 2 ≤ a₀) (coordEquiv : Ω ≃ (Fin a₀ → GaloisField p e))
    (le_AGammaL : H.map (Equiv.permCongrHom coordEquiv).toMonoidHom ≤
      AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e))
    (trans_le : paAffTransGroup (Fin a₀ → GaloisField p e) ≤
      H.map (Equiv.permCongrHom coordEquiv).toMonoidHom)
    (hcard : ((p ^ e) ^ a₀) ^ 10 < Nat.card (H.map (Equiv.permCongrHom coordEquiv).toMonoidHom))
    (hprim_bar :
      let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      IsPreprimitive (paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e)
        (paAffStabZero (Fin a₀ → GaloisField p e) (H.map (Equiv.permCongrHom coordEquiv).toMonoidHom))
        (paAffStabZero_le_GammaL le_AGammaL))
        (ℙ (GaloisField p e) (Fin a₀ → GaloisField p e))) :
    AffineCompRecogSpec p e a₀ H :=
  affineCompRecogSpec_of_projClass he ha₀ coordEquiv le_AGammaL trans_le (by
    let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
    let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
    let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
      ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    obtain ⟨_, hcls⟩ := f3_hering_c3_affine_bridge hPrimLit he ha₀ le_AGammaL hcard hprim_bar
    rcases hcls with hPSL | ⟨_, B, hAlt, hNd, hSp, hGSp⟩
    · exact .psl hPSL
    · exact .psp B hAlt hNd hSp hGSp)

/-- Concrete `AffineCompRecogSpec` constructor for large symplectic affine components (`paPSp_sandwich`). -/
def affineCompRecogSpec_of_psp_large (hPrimLit : PrimitiveLiterature)
    {p e a₀ : ℕ} [Fact p.Prime] {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {H : Subgroup (Perm Ω)}
    (he : 1 ≤ e) (ha₀ : 9 ≤ a₀) (coordEquiv : Ω ≃ (Fin a₀ → GaloisField p e))
    (le_AGammaL : H.map (Equiv.permCongrHom coordEquiv).toMonoidHom ≤
      AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e))
    (trans_le : paAffTransGroup (Fin a₀ → GaloisField p e) ≤
      H.map (Equiv.permCongrHom coordEquiv).toMonoidHom)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin a₀ → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (hH_Sp :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e) H₀
        (paAffStabZero_le_GammaL le_AGammaL) ≤
        PGammaSp (GaloisField p e) (Fin a₀ → GaloisField p e) B)
    (hprim_bar :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      IsPreprimitive (paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e) H₀
        (paAffStabZero_le_GammaL le_AGammaL))
        (ℙ (GaloisField p e) (Fin a₀ → GaloisField p e)))
    (hcard_bar :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      Nat.card (ℙ (GaloisField p e) (Fin a₀ → GaloisField p e)) ^ 8 <
        Nat.card (paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e) H₀
          (paAffStabZero_le_GammaL le_AGammaL))) :
    AffineCompRecogSpec p e a₀ H :=
  affineCompRecogSpec_of_projClass he (by omega) coordEquiv le_AGammaL trans_le (by
    let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
    let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
    let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
      ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    rcases paPSp_sandwich hPrimLit p e a₀ B he ha₀ hAlt hNd _ hH_Sp hprim_bar hcard_bar with
      hPSp | hC3
    · exact .psp B hAlt hNd hPSp hH_Sp
    · exact .c3Subfield hC3)

/-- Concrete `AffineCompRecogSpec` constructor for large unitary affine components (`paPSU_sandwich`). -/
def affineCompRecogSpec_of_psu_large (hPrimLit : PrimitiveLiterature)
    {p f₀ a₀ : ℕ} [Fact p.Prime] {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {H : Subgroup (Perm Ω)}
    (hf : 1 ≤ f₀) (ha₀ : 9 ≤ a₀) (coordEquiv : Ω ≃ (Fin a₀ → GaloisField p (2 * f₀)))
    (le_AGammaL : H.map (Equiv.permCongrHom coordEquiv).toMonoidHom ≤
      AGammaL (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)))
    (trans_le : paAffTransGroup (Fin a₀ → GaloisField p (2 * f₀)) ≤
      H.map (Equiv.permCongrHom coordEquiv).toMonoidHom)
    (σ : GaloisField p (2 * f₀) ≃+* GaloisField p (2 * f₀))
    (B : (Fin a₀ → GaloisField p (2 * f₀)) → (Fin a₀ → GaloisField p (2 * f₀)) →
      GaloisField p (2 * f₀))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _) (hB : IsHermitianForm σ B)
    (hH_U :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p (2 * f₀)) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p (2 * f₀)) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      paProjImage (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)) H₀
        (paAffStabZero_le_GammaL le_AGammaL) ≤
        PGammaU (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)) B)
    (hinvS :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p (2 * f₀)) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p (2 * f₀)) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      ∀ π ∈ paProjImage (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)) H₀
          (paAffStabZero_le_GammaL le_AGammaL),
        ∀ P : {P : ℙ (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)) //
            B P.rep P.rep = 0}, B (π P.1).rep (π P.1).rep = 0)
    (hprimS :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p (2 * f₀)) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p (2 * f₀)) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      let Hbar := paProjImage (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)) H₀
        (paAffStabZero_le_GammaL le_AGammaL)
      ∃ H_S : Subgroup (Perm
          {P : ℙ (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)) // B P.rep P.rep = 0}),
        (∀ π ∈ Hbar, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
        (∀ πs ∈ H_S, ∃ π ∈ Hbar, ∀ P, (πs P).1 = π P.1) ∧
        IsPreprimitive H_S
          {P : ℙ (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)) // B P.rep P.rep = 0})
    (hcard_S :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p (2 * f₀)) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p (2 * f₀)) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      Nat.card {P : ℙ (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)) //
          B P.rep P.rep = 0} ^ 8 <
        Nat.card (paProjImage (GaloisField p (2 * f₀)) (Fin a₀ → GaloisField p (2 * f₀)) H₀
          (paAffStabZero_le_GammaL le_AGammaL))) :
    AffineCompRecogSpec p (2 * f₀) a₀ H :=
  affineCompRecogSpec_of_projClass (by omega) (by omega) coordEquiv le_AGammaL trans_le (by
    let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
    let H₀ := paAffStabZero (Fin a₀ → GaloisField p (2 * f₀)) H'
    let _ : Nontrivial (Fin a₀ → GaloisField p (2 * f₀)) :=
      ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    exact .psu f₀ rfl σ B hf hσ hne hB
      (paPSU_sandwich hPrimLit p f₀ a₀ σ B hf ha₀ hσ hne hB _ hH_U hinvS hprimS hcard_S) hH_U)

/-- Concrete `AffineCompRecogSpec` constructor for large orthogonal affine components (`paPOmega_sandwich`). -/
def affineCompRecogSpec_of_pomega_large (hPrimLit : PrimitiveLiterature)
    {p e a₀ : ℕ} [Fact p.Prime] {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {H : Subgroup (Perm Ω)}
    (he : 1 ≤ e) (ha₀ : 9 ≤ a₀) (coordEquiv : Ω ≃ (Fin a₀ → GaloisField p e))
    (le_AGammaL : H.map (Equiv.permCongrHom coordEquiv).toMonoidHom ≤
      AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e))
    (trans_le : paAffTransGroup (Fin a₀ → GaloisField p e) ≤
      H.map (Equiv.permCongrHom coordEquiv).toMonoidHom)
    (Q : QuadraticForm (GaloisField p e) (Fin a₀ → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hH_O :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e) H₀
        (paAffStabZero_le_GammaL le_AGammaL) ≤
        PGammaO (GaloisField p e) (Fin a₀ → GaloisField p e) Q)
    (hinvS :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      ∀ π ∈ paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e) H₀
          (paAffStabZero_le_GammaL le_AGammaL),
        ∀ P : {P : ℙ (GaloisField p e) (Fin a₀ → GaloisField p e) // Q P.rep = 0},
          Q (π P.1).rep = 0)
    (hprimS :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      let Hbar := paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e) H₀
        (paAffStabZero_le_GammaL le_AGammaL)
      ∃ H_S : Subgroup (Perm
          {P : ℙ (GaloisField p e) (Fin a₀ → GaloisField p e) // Q P.rep = 0}),
        (∀ π ∈ Hbar, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
        (∀ πs ∈ H_S, ∃ π ∈ Hbar, ∀ P, (πs P).1 = π P.1) ∧
        IsPreprimitive H_S
          {P : ℙ (GaloisField p e) (Fin a₀ → GaloisField p e) // Q P.rep = 0})
    (hcard_S :
      let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
      let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
      let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
        ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      Nat.card {P : ℙ (GaloisField p e) (Fin a₀ → GaloisField p e) // Q P.rep = 0} ^ 8 <
        Nat.card (paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e) H₀
          (paAffStabZero_le_GammaL le_AGammaL))) :
    AffineCompRecogSpec p e a₀ H :=
  affineCompRecogSpec_of_projClass he (by omega) coordEquiv le_AGammaL trans_le (by
    let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
    let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
    let _ : Nontrivial (Fin a₀ → GaloisField p e) :=
      ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    exact .pomega Q hQ
      (paPOmega_sandwich hPrimLit p e a₀ Q he ha₀ hQ _ hH_O hinvS hprimS hcard_S) hH_O)

end ConcreteAffineCompSpec

/-! ## Section 3: `C₂` Linearly Imprimitive Affine Groups & Maximal-`l` Decomposition -/
section C2LinearImprimitive

/-- An `l`-component direct-sum decomposition of `V` permuted by `G₀ ≤ Perm V`. -/
def AffineC2System {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G₀ : Subgroup (Perm V)) (l : ℕ) (W : Fin l → Submodule K V) : Prop :=
  2 ≤ l ∧ (∀ i, W i ≠ ⊥) ∧ (iSup W = ⊤) ∧ (∀ i, Disjoint (W i) (⨆ j ≠ i, W j)) ∧
  ∀ g ∈ G₀, ∃ τ : Perm (Fin l), ∀ i, g '' (W i : Set V) = (W (τ i) : Set V)

/-- A maximal-`l` `C₂` decomposition: no finer linear imprimitivity decomposition exists. -/
def IsMaximalAffineC2System {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G₀ : Subgroup (Perm V)) (l : ℕ) (W : Fin l → Submodule K V) : Prop :=
  AffineC2System G₀ l W ∧
  ∀ l' : ℕ, ∀ W' : Fin l' → Submodule K V, AffineC2System G₀ l' W' → l' ≤ l

/-- The stabilizer action of `G₀` on block `W c₀` as permutations of `W c₀`. -/
def affC2BlockStab {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G₀ : Subgroup (Perm V)) {l : ℕ} (W : Fin l → Submodule K V) (c₀ : Fin l) :
    Subgroup (Perm (W c₀)) where
  carrier := {σ | ∃ g ∈ G₀, g '' (W c₀ : Set V) = (W c₀ : Set V) ∧ ∀ w : W c₀, (σ w : V) = g w.1}
  one_mem' := ⟨1, G₀.one_mem, by simp, fun _ => rfl⟩
  mul_mem' := by
    rintro σ₁ σ₂ ⟨g₁, hg₁, hW₁, h₁⟩ ⟨g₂, hg₂, hW₂, h₂⟩
    refine ⟨g₁ * g₂, G₀.mul_mem hg₁ hg₂, ?_, fun w => ?_⟩
    · ext x
      simp only [Set.mem_image, Perm.mul_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu2 : g₂ u ∈ (W c₀ : Set V) := by rw [← hW₂]; exact ⟨u, hu, rfl⟩
        rw [← hW₁]; exact ⟨g₂ u, hu2, rfl⟩
      · intro hx
        rw [← hW₁] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [← hW₂] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        exact ⟨u, hu, rfl⟩
    · exact (h₁ (σ₂ w)).trans (congrArg g₁ (h₂ w))
  inv_mem' := by
    rintro σ ⟨g, hg, hW, h⟩
    refine ⟨g⁻¹, G₀.inv_mem hg, ?_, fun w => ?_⟩
    · ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [← hW] at hu
        obtain ⟨y, hy, hyu⟩ := hu
        have hinv : g⁻¹ u = y := by rw [← hyu]; change (g⁻¹ * g) y = y; simp
        rwa [hinv]
      · intro hx
        have hgx : g x ∈ (W c₀ : Set V) := by rw [← hW]; exact ⟨x, hx, rfl⟩
        refine ⟨g x, hgx, ?_⟩
        change (g⁻¹ * g) x = x; simp
    · have hw := h (σ⁻¹ w)
      have h1 : ((σ (σ⁻¹ w) : W c₀) : V) = w.1 := by
        congr 1; change (σ * σ⁻¹) w = w; simp
      rw [h1] at hw
      have h2 := congrArg (fun x => g⁻¹ x) hw
      change g⁻¹ w.1 = g⁻¹ (g (σ⁻¹ w).1) at h2
      have h3 : g⁻¹ (g (σ⁻¹ w).1) = (σ⁻¹ w).1 := by change (g⁻¹ * g) _ = _; simp
      exact (h2.trans h3).symm

/-- `C₂` linearly imprimitive affine subfamily with maximal-`l` component stabilizer bound
`|affC2BlockStab| ≤ |W c₀|^9` (which forces `|H_c| ≤ |W c₀|^{10}`). -/
def IsPAAffineC2SmallComp (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsAffineType (GalLab f ℓ) ∧
  ∃ (p : ℕ) (_ : Fact p.Prime) (m : ℕ) (κ : Fin f.natDegree ≃ (Fin m → ZMod p))
    (hadd : ∀ g ∈ stab0 (tr κ (GalLab f ℓ)), ∀ x y, g (x + y) = g x + g y),
    stab0 (tr κ (GalLab f ℓ)) ≤ GLV (ZMod p) (Fin m → ZMod p) ∧
    tr κ (GalLab f ℓ) = affineImage (stab0 (tr κ (GalLab f ℓ))) hadd ∧
    ∃ (l : ℕ) (_ : 2 ≤ l) (W : Fin l → Submodule (ZMod p) (Fin m → ZMod p)),
      IsMaximalAffineC2System (stab0 (tr κ (GalLab f ℓ))) l W ∧
      Nat.card (affC2BlockStab (stab0 (tr κ (GalLab f ℓ))) W ⟨0, by omega⟩) ≤
        Nat.card (W ⟨0, by omega⟩) ^ 9

private lemma affineC2_card_le_dim {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {G₀ : Subgroup (Perm V)} {l : ℕ} {W : Fin l → Submodule K V}
    (hsys : AffineC2System G₀ l W) : l ≤ Module.finrank K V := by
  have hne : ∀ i : Fin l, ∃ v : V, v ∈ W i ∧ v ≠ 0 := fun i => by
    have hbot := hsys.2.1 i
    by_contra hall
    push Not at hall
    exact hbot (eq_bot_iff.2 fun v hv => hall v hv)
  choose v hvW hv0 using hne
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmem1 : c i • v i ∈ W i := (W i).smul_mem (c i) (hvW i)
    have hsum : c i • v i = -(∑ j ∈ Finset.univ.erase i, c j • v j) := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ i)
      rw [hc] at hadd
      exact eq_neg_of_add_eq_zero_left hadd
    have hmem2 : -(∑ j ∈ Finset.univ.erase i, c j • v j) ∈ ⨆ j ≠ i, W j := by
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
      have hjne : j ≠ i := (Finset.mem_erase.1 hj).1
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjne
        ((W j).smul_mem (c j) (hvW j)))
    rw [← hsum] at hmem2
    have hbot := (disjoint_iff.1 (hsys.2.2.2.1 i)).le ⟨hmem1, hmem2⟩
    rw [Submodule.mem_bot] at hbot
    exact (smul_eq_zero.1 hbot).resolve_right (hv0 i)
  simpa [Fintype.card_fin] using hli.fintype_card_le_finrank

/-- Any `IsLinearlyImprimitive G₀` admits a maximal-`l` decomposition. -/
theorem exists_maximal_affineC2System {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {G₀ : Subgroup (Perm V)}
    (hC2 : IsLinearlyImprimitive (K := K) G₀) :
    ∃ (l : ℕ) (W : Fin l → Submodule K V), IsMaximalAffineC2System G₀ l W := by
  let P : ℕ → Prop := fun k => ∃ W : Fin k → Submodule K V, AffineC2System G₀ k W
  let m := Module.finrank K V
  obtain ⟨l₀, W₀, hsys₀⟩ := hC2
  have hl₀_le : l₀ ≤ m := affineC2_card_le_dim hsys₀
  have hP0 : P l₀ := ⟨W₀, hsys₀⟩
  let l := Nat.findGreatest P m
  have hlP : P l := Nat.findGreatest_spec (P := P) (m := l₀) hl₀_le hP0
  obtain ⟨W, hW⟩ := hlP
  refine ⟨l, W, hW, fun l' W' hW' => ?_⟩
  exact Nat.le_findGreatest (affineC2_card_le_dim hW') ⟨W', hW'⟩

private lemma affineC2_transitive_on_blocks {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] {G₀ : Subgroup (Perm V)}
    {hadd : ∀ g ∈ G₀, ∀ x y, g (x + y) = g x + g y}
    (hprim : IsPreprimitive (affineImage G₀ hadd) V)
    {l : ℕ} {W : Fin l → Submodule (ZMod p) V} (hsys : AffineC2System G₀ l W)
    (c₀ i : Fin l) :
    ∃ g ∈ G₀, g '' (W c₀ : Set V) = (W i : Set V) := by
  let O : Set (Fin l) := {j | ∃ g ∈ G₀, g '' (W c₀ : Set V) = (W j : Set V)}
  let U : Submodule (ZMod p) V := ⨆ j ∈ O, W j
  have hU_mem : ∀ g ∈ G₀, ∀ u ∈ U, g u ∈ U := fun g hg => by
    obtain ⟨τ, hτ⟩ := hsys.2.2.2.2 g hg
    have hO_perm : ∀ j : Fin l, j ∈ O ↔ τ j ∈ O := fun j => by
      constructor
      · rintro ⟨h, hh, hWh⟩
        refine ⟨g * h, G₀.mul_mem hg hh, ?_⟩
        rw [Perm.coe_mul, Set.image_comp, hWh, hτ j]
      · rintro ⟨h, hh, hWh⟩
        refine ⟨g⁻¹ * h, G₀.mul_mem (G₀.inv_mem hg) hh, ?_⟩
        rw [Perm.coe_mul, Set.image_comp, hWh]
        ext v
        simp only [Set.mem_image]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rw [← hτ j] at hu
          obtain ⟨y, hy, hyu⟩ := hu
          have heq : g⁻¹ u = y := by rw [← hyu]; change (g⁻¹ * g) y = y; simp
          rwa [heq]
        · intro hv
          refine ⟨g v, ?_, by change (g⁻¹ * g) v = v; simp⟩
          rw [← hτ j]; exact ⟨v, hv, rfl⟩
    have hg0 : g 0 = 0 := by
      have h0 := hadd g hg 0 0; rw [add_zero] at h0; exact add_eq_left.1 h0.symm
    let L_lin : V →ₗ[ZMod p] V :=
      ({ toFun := g, map_zero' := hg0, map_add' := hadd g hg } : V →+ V).toZModLinearMap p
    have hle_comap : U ≤ U.comap L_lin := iSup₂_le fun j hj v hv =>
      Submodule.mem_iSup_of_mem (τ j) (Submodule.mem_iSup_of_mem ((hO_perm j).1 hj) (by
        change g v ∈ W (τ j)
        rw [← SetLike.mem_coe, ← hτ j]; exact ⟨v, hv, rfl⟩))
    exact fun u hu => hle_comap hu
  have hU_inv : ∀ g ∈ G₀, g '' (U : Set V) = (U : Set V) := by
    intro g hg
    ext v
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hU_mem g hg u hu
    · intro hv
      refine ⟨g⁻¹ v, hU_mem g⁻¹ (G₀.inv_mem hg) v hv, by change (g * g⁻¹) v = v; simp⟩
  have hUc0 : c₀ ∈ O := ⟨1, G₀.one_mem, by simp⟩
  have hU_ne : U ≠ ⊥ := fun hbot => by
    have hle : W c₀ ≤ U := le_iSup₂_of_le c₀ hUc0 le_rfl
    rw [hbot, le_bot_iff] at hle
    exact hsys.2.1 c₀ hle
  have hU_top : U = ⊤ :=
    (submodule_trivial_of_isPreprimitive_affineImage hprim U hU_inv).resolve_left hU_ne
  by_contra hiO
  have hU_le : U ≤ ⨆ j ≠ i, W j := iSup₂_le fun j hj => by
    have hjne : j ≠ i := fun h => hiO (h ▸ hj)
    exact le_iSup₂_of_le j hjne le_rfl
  rw [hU_top, top_le_iff] at hU_le
  have hWi := (disjoint_iff.1 (hsys.2.2.2.1 i))
  rw [hU_le, inf_top_eq] at hWi
  exact hsys.2.1 i hWi

private lemma affineC2_directSum_equiv {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] {G₀ : Subgroup (Perm V)}
    {hadd : ∀ g ∈ G₀, ∀ x y, g (x + y) = g x + g y}
    {l : ℕ} {W : Fin l → Submodule (ZMod p) V} (hsys : AffineC2System G₀ l W)
    (c₀ : Fin l) (gBlock : Fin l → Perm V) (hg_mem : ∀ i, gBlock i ∈ G₀)
    (hg_map : ∀ i, gBlock i '' (W c₀ : Set V) = (W i : Set V))
    (hg_c0 : gBlock c₀ = 1) :
    ∃ e : V ≃ₗ[ZMod p] (Fin l → W c₀),
      (∀ i (w : W c₀), (e.symm (Function.update 0 i w) : V) = gBlock i w.1) ∧
      (∀ (w : W c₀), e w.1 = Function.update (0 : Fin l → W c₀) c₀ w) := by
  let Φ : (∀ i : Fin l, W i) →ₗ[ZMod p] V :=
    { toFun := fun f => ∑ i : Fin l, (f i : V)
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.smul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext i
    have hf' := Finset.add_sum_erase Finset.univ (fun j => (f j : V)) (Finset.mem_univ i)
    change (∑ j : Fin l, (f j : V)) = 0 at hf
    rw [hf] at hf'
    have hval : (f i : V) = -(∑ j ∈ Finset.univ.erase i, (f j : V)) := eq_neg_of_add_eq_zero_left hf'
    have hmem2 : -(∑ j ∈ Finset.univ.erase i, (f j : V)) ∈ ⨆ j ≠ i, W j := by
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
      have hjne : j ≠ i := (Finset.mem_erase.1 hj).1
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjne (f j).2)
    rw [← hval] at hmem2
    have hbot := (disjoint_iff.1 (hsys.2.2.2.1 i)).le ⟨(f i).2, hmem2⟩
    rw [Submodule.mem_bot] at hbot
    exact hbot
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hsys.2.2.1]
    refine iSup_le fun i v hv => LinearMap.mem_range.2
      ⟨fun j : Fin l => if h : j = i then (⟨v, h ▸ hv⟩ : W j) else 0, ?_⟩
    change (∑ j : Fin l, ((if h : j = i then (⟨v, h ▸ hv⟩ : W j) else 0 : W j) : V)) = v
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let eSum : (∀ i : Fin l, W i) ≃ₗ[ZMod p] V := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  let L : ∀ i : Fin l, W c₀ ≃ₗ[ZMod p] W i := fun i =>
    let hg0 : gBlock i 0 = 0 := by
      have h0 := hadd _ (hg_mem i) 0 0; rw [add_zero] at h0; exact add_eq_left.1 h0.symm
    let giL : V →ₗ[ZMod p] V :=
      ({ toFun := gBlock i, map_zero' := hg0, map_add' := hadd _ (hg_mem i) } : V →+ V).toZModLinearMap p
    LinearEquiv.ofBijective
      ({ toFun := fun w => ⟨gBlock i w.1, by
           rw [← SetLike.mem_coe, ← hg_map i]; exact ⟨w.1, w.2, rfl⟩⟩
         map_add' := fun u v => Subtype.ext (hadd _ (hg_mem i) u.1 v.1)
         map_smul' := fun r u => Subtype.ext (by
           change gBlock i (r • u.1) = (RingHom.id (ZMod p) r) • gBlock i u.1
           exact giL.map_smul r u.1) } : W c₀ →ₗ[ZMod p] W i)
      ⟨fun u v h => Subtype.ext ((gBlock i).injective (congrArg Subtype.val h)),
       fun y => by
         have hy := y.2
         rw [← SetLike.mem_coe, ← hg_map i] at hy
         obtain ⟨u, hu, huy⟩ := hy
         exact ⟨⟨u, hu⟩, Subtype.ext huy⟩⟩
  let ePi : (Fin l → W c₀) ≃ₗ[ZMod p] (∀ i : Fin l, W i) :=
    { toFun := fun z i => L i (z i)
      invFun := fun y i => (L i).symm (y i)
      left_inv := fun z => funext fun i => (L i).symm_apply_apply (z i)
      right_inv := fun y => funext fun i => (L i).apply_symm_apply (y i)
      map_add' := fun z₁ z₂ => funext fun i => (L i).map_add (z₁ i) (z₂ i)
      map_smul' := fun r z => funext fun i => (L i).map_smul r (z i) }
  let e : V ≃ₗ[ZMod p] (Fin l → W c₀) := (ePi.trans eSum).symm
  refine ⟨e, fun i w => ?_, fun w => e.symm.injective ?_⟩
  · change ∑ j : Fin l, ((L j ((Function.update (0 : Fin l → W c₀) i w) j) : W j) : V) = gBlock i w.1
    rw [Finset.sum_eq_single i]
    · simp only [Function.update_self]; rfl
    · intro j _ hji
      simp only [Function.update_of_ne hji, Pi.zero_apply, map_zero, ZeroMemClass.coe_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [e.symm_apply_apply]
    symm
    change ∑ j : Fin l, ((L j ((Function.update (0 : Fin l → W c₀) c₀ w) j) : W j) : V) = w.1
    rw [Finset.sum_eq_single c₀]
    · simp only [Function.update_self]; change gBlock c₀ w.1 = w.1; rw [hg_c0]; rfl
    · intro j _ hjc
      simp only [Function.update_of_ne hjc, Pi.zero_apply, map_zero, ZeroMemClass.coe_zero]
    · intro hc0; exact absurd (Finset.mem_univ c₀) hc0

private lemma abelian_transitive_regular {Δ : Type*} {A : Subgroup (Perm Δ)}
    (htr : IsPretransitive A Δ) (hab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    {a : Perm Δ} (ha : a ∈ A) {u : Δ} (hau : a u = u) : a = 1 := by
  ext δ
  obtain ⟨⟨b, hb⟩, hbu⟩ := htr.exists_smul_eq u δ
  have hbu' : b u = δ := hbu
  rw [← hbu']
  have hmul := congrArg (fun π : Perm Δ => π u) (hab a ha b hb)
  simpa [Perm.mul_apply, hau] using hmul

private lemma affineC2_minimalNormal_trans {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype V] [Nontrivial V] {H : Subgroup (Perm V)} (hprim : IsPreprimitive H V)
    (hNT_le : paAffTransGroup V ≤ H) (hNT_norm : ((paAffTransGroup V).subgroupOf H).Normal) :
    IsMinimalNormal ((paAffTransGroup V).subgroupOf H) := by
  refine ⟨hNT_norm, fun hbot => ?_, fun K₀ hK₀_norm hK₀_le => ?_⟩
  · have hnt : ∃ v : V, v ≠ 0 := exists_ne 0
    obtain ⟨v, hv⟩ := hnt
    have h1 : (⟨Equiv.addRight v, hNT_le ⟨v, rfl⟩⟩ : H) = 1 :=
      Subgroup.mem_bot.1 (hbot ▸ (⟨v, rfl⟩ : Equiv.addRight v ∈ paAffTransGroup V))
    have h0 := congrArg (fun g : H => g.1 0) h1
    simp at h0
    exact hv h0
  · by_cases hKb : K₀ = ⊥
    · exact Or.inl hKb
    · right
      refine le_antisymm hK₀_le fun ⟨x, hxH⟩ hxN => ?_
      have : K₀.Normal := hK₀_norm
      have hK_tr : IsPretransitive K₀ V :=
        IsQuasiPreprimitive.isPretransitive_of_normal fun hfix => hKb <|
          eq_bot_iff.2 fun a ha => Subgroup.mem_bot.2 <| Subtype.ext <| Equiv.ext fun z =>
            mem_fixedPoints.mp (hfix ▸ Set.mem_univ z) ⟨a, ha⟩
      obtain ⟨k, hk⟩ := hK_tr.exists_smul_eq (0 : V) (x 0)
      have hkN : k.1.1 ∈ paAffTransGroup V := hK₀_le k.2
      obtain ⟨vx, rfl⟩ := hxN
      obtain ⟨vk, hvk⟩ := hkN
      have hkx : vk = vx := by
        have hk0 : k.1.1 0 = (Equiv.addRight vx) 0 := hk
        rw [hvk] at hk0
        simpa using hk0
      have hkeq : k.1 = ⟨Equiv.addRight vx, hxH⟩ := Subtype.ext (by rw [hvk, hkx])
      exact hkeq ▸ k.2

set_option maxHeartbeats 600000 in
/-- **Main maximal-`l` `C₂` structural theorem**: every `C₂` linearly imprimitive primitive affine
group admits a primitive product-action isomorphism `ι : Fin n ≃ (Fin l → W₀)` with `3 ≤ |W₀|`,
base translations `baseGroup (paAffTransGroup W₀) l ≤ G'`, `G' ≤ productGroup ⊤ l`, prime
component orbital graphs, and component order bounded by `|W₀| * |affC2BlockStab G₀ W c₀|`. -/
theorem c2_affine_product_of_maximal (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {ℓ : Labelling f} (hprim : IsPrimitiveGal f)
    {p : ℕ} [Fact p.Prime] {m : ℕ} (κ : Fin f.natDegree ≃ (Fin m → ZMod p))
    {hadd : ∀ g ∈ stab0 (tr κ (GalLab f ℓ)), ∀ x y, g (x + y) = g x + g y}
    (hGL : stab0 (tr κ (GalLab f ℓ)) ≤ GLV (ZMod p) (Fin m → ZMod p))
    (htr : tr κ (GalLab f ℓ) = affineImage (stab0 (tr κ (GalLab f ℓ))) hadd)
    {l : ℕ} {W : Fin l → Submodule (ZMod p) (Fin m → ZMod p)}
    (hmax : IsMaximalAffineC2System (stab0 (tr κ (GalLab f ℓ))) l W) :
    let c₀ : Fin l := ⟨0, by have := hmax.1.1; omega⟩
    let G₀ := stab0 (tr κ (GalLab f ℓ))
    ∃ (hm3 : 3 ≤ Fintype.card (W c₀)) (ι : Fin f.natDegree ≃ (Fin l → W c₀)),
      let G' := (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom
      IsPretransitive (paAffTransGroup (W c₀)) (W c₀) ∧
      baseGroup (paAffTransGroup (W c₀)) l ≤ G' ∧
      G' ≤ productGroup (⊤ : Subgroup (Perm (W c₀))) l ∧
      (∀ (c : Fin l) (x₀ y₀ : W c₀) (hne : x₀ ≠ y₀),
        IsPrimeGraph (symOrbGraph (prodCompGroup G' c) x₀ y₀ hne)) ∧
      Nat.card (prodCompGroup G' c₀) ≤ Nat.card (W c₀) * Nat.card (affC2BlockStab G₀ W c₀) := by
  classical
  have hl2 : 2 ≤ l := hmax.1.1
  let c₀ : Fin l := ⟨0, by omega⟩
  let G₀ := stab0 (tr κ (GalLab f ℓ))
  have hprim_tr : IsPreprimitive (tr κ (GalLab f ℓ)) (Fin m → ZMod p) :=
    isPreprimitive_map_permCongr κ ((isPrimitiveGal_iff ℓ).1 hprim)
  have hprim_aff : IsPreprimitive (affineImage G₀ hadd) (Fin m → ZMod p) := htr ▸ hprim_tr
  have htrans_blk := fun i => affineC2_transitive_on_blocks hprim_aff hmax.1 c₀ i
  choose gRaw hgRaw_mem hgRaw_map using htrans_blk
  let gBlock : Fin l → Perm (Fin m → ZMod p) := fun i => if i = c₀ then 1 else gRaw i
  have hg_mem : ∀ i, gBlock i ∈ G₀ := fun i => by
    by_cases hi : i = c₀ <;> simp [gBlock, hi, G₀.one_mem, hgRaw_mem]
  have hg_map : ∀ i, gBlock i '' (W c₀ : Set _) = (W i : Set _) := fun i => by
    by_cases hi : i = c₀
    · subst hi; simp [gBlock]
    · simp [gBlock, hi, hgRaw_map]
  have hg_c0 : gBlock c₀ = 1 := ite_eq_left rfl
  obtain ⟨e_dec, he_upd, he_sub⟩ :=
    affineC2_directSum_equiv (hadd := hadd) hmax.1 c₀ gBlock hg_mem hg_map hg_c0
  let ι : Fin f.natDegree ≃ (Fin l → W c₀) := κ.trans e_dec.toEquiv
  let G' := (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom
  have hG'_eq : G' = (affineImage G₀ hadd).map (Equiv.permCongrHom e_dec.toEquiv).toMonoidHom := by
    have htr_map : tr κ (GalLab f ℓ) = (GalLab f ℓ).map (Equiv.permCongrHom κ).toMonoidHom := rfl
    rw [← htr, htr_map, Subgroup.map_map]
    ext π
    simp only [Subgroup.mem_map]
    constructor <;> rintro ⟨g, hg, rfl⟩ <;> refine ⟨g, hg, Equiv.ext fun z => by simp [ι]⟩
  have hG'_prim : IsPreprimitive G' (Fin l → W c₀) :=
    isPreprimitive_map_permCongr ι ((isPrimitiveGal_iff ℓ).1 hprim)
  have hBaseVT : baseGroup (paAffTransGroup (W c₀)) l ≤ G' := by
    rw [hG'_eq]
    intro π hπ
    obtain ⟨σ, hσ, rfl⟩ := mem_baseGroup.1 hπ
    choose w hw using fun j => hσ j
    let u : Fin l → W c₀ := fun j => w j
    let b : Fin m → ZMod p := e_dec.symm u
    refine ⟨Equiv.addRight b, addRight_mem_affineImage G₀ hadd b, Equiv.ext fun z => funext fun j => ?_⟩
    change e_dec (e_dec.symm z + b) j = (σ j) (z j)
    dsimp only [b]
    rw [e_dec.map_add, e_dec.apply_symm_apply, e_dec.apply_symm_apply, Pi.add_apply]
    rw [hw j]; rfl
  have h_prodForm : ∀ (L : Perm (Fin m → ZMod p)) (hLG₀ : L ∈ G₀) (b : Fin m → ZMod p)
      (τ : Perm (Fin l)) (hτ : ∀ i, L '' (W i : Set _) = (W (τ i) : Set _)),
      ∃ σ : Fin l → Perm (W c₀),
        (∀ z i, ((Equiv.permCongrHom e_dec.toEquiv) (affPerm L b)) z (τ i) = σ i (z i)) ∧
        (∀ i (w : W c₀), ((σ i w : W c₀) : Fin m → ZMod p) =
          ((gBlock (τ i))⁻¹ * L * gBlock i) w.1 + (e_dec b (τ i)).1) := by
    intro L hLG₀ b τ hτ
    have hL0 : L 0 = 0 := by
      have h0 := hadd L hLG₀ 0 0; rw [add_zero] at h0; exact add_eq_left.1 h0.symm
    have hL_sub : ∀ x y, L (x + y) = L x + L y := hadd L hLG₀
    let σ_lin : Fin l → Perm (W c₀) := fun i =>
      let k := (gBlock (τ i))⁻¹ * L * gBlock i
      have hk_map : k '' (W c₀ : Set _) = (W c₀ : Set _) := by
        ext x
        simp only [k, Perm.coe_mul, Set.image_comp, hg_map i, hτ i]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rw [← hg_map (τ i)] at hy; obtain ⟨u, hu, hu_eq⟩ := hy
          have heq : (gBlock (τ i))⁻¹ (gBlock (τ i) u) = u := by
            change ((gBlock (τ i))⁻¹ * gBlock (τ i)) u = u; simp
          rw [← hu_eq, heq]; exact hu
        · intro hx
          refine ⟨gBlock (τ i) x, (hg_map (τ i)) ▸ ⟨x, hx, rfl⟩, ?_⟩
          change ((gBlock (τ i))⁻¹ * gBlock (τ i)) x = x; simp
      { toFun := fun w => ⟨k w.1, by rw [← SetLike.mem_coe, ← hk_map]; exact ⟨w.1, w.2, rfl⟩⟩
        invFun := fun w => ⟨k⁻¹ w.1, by
          have hw := w.2; rw [← SetLike.mem_coe, ← hk_map] at hw
          obtain ⟨u, hu, hu_eq⟩ := hw
          have heq : k⁻¹ w.1 = u := by rw [← hu_eq]; change (k⁻¹ * k) u = u; simp
          rwa [heq]⟩
        left_inv := fun w => Subtype.ext (by change (k⁻¹ * k) w.1 = w.1; simp)
        right_inv := fun w => Subtype.ext (by change (k * k⁻¹) w.1 = w.1; simp) }
    refine ⟨fun i => Equiv.addRight (e_dec b (τ i)) * σ_lin i, fun z i => ?_, fun i w => rfl⟩
    have hdecomp : e_dec.symm z = ∑ k : Fin l, (gBlock k (z k : Fin m → ZMod p)) := by
      have hz : z = ∑ k : Fin l, Function.update (0 : Fin l → W c₀) k (z k) := by
        ext1 j
        change z j = (∑ k : Fin l, Function.update (0 : Fin l → W c₀) k (z k)) j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Function.update_self]
        · intro k _ hkj; rw [Function.update_of_ne hkj.symm]; rfl
        · intro hj; exact absurd (Finset.mem_univ j) hj
      conv_lhs => rw [hz, map_sum e_dec.symm]
      exact Finset.sum_congr rfl fun k _ => he_upd k (z k)
    have hL_sum : L (e_dec.symm z) = ∑ k : Fin l, L (gBlock k (z k : Fin m → ZMod p)) := by
      rw [hdecomp]
      clear hdecomp
      induction (Finset.univ : Finset (Fin l)) using Finset.induction_on with
      | empty => simp [hL0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hL_sub, ih]
    have hterm : ∀ k : Fin l, e_dec (L (gBlock k (z k : Fin m → ZMod p))) (τ i) =
        if k = i then σ_lin i (z i) else 0 := fun k => by
      have hmemk : L (gBlock k (z k : Fin m → ZMod p)) ∈ W (τ k) := by
        rw [← SetLike.mem_coe, ← hτ k]
        exact ⟨gBlock k (z k : Fin m → ZMod p), (hg_map k) ▸ ⟨(z k).1, (z k).2, rfl⟩, rfl⟩
      let yk : W c₀ := ⟨(gBlock (τ k))⁻¹ (L (gBlock k (z k : Fin m → ZMod p))), by
        rw [← SetLike.mem_coe, ← hg_map (τ k)] at hmemk
        obtain ⟨u, hu, hu_eq⟩ := hmemk
        have heq : (gBlock (τ k))⁻¹ (L (gBlock k (z k : Fin m → ZMod p))) = u := by
          rw [← hu_eq]; change ((gBlock (τ k))⁻¹ * gBlock (τ k)) u = u; simp
        rwa [heq]⟩
      have heq_k : L (gBlock k (z k : Fin m → ZMod p)) = (e_dec.symm (Function.update 0 (τ k) yk) : _) := by
        rw [he_upd (τ k) yk]
        change _ = gBlock (τ k) ((gBlock (τ k))⁻¹ (L (gBlock k (z k : Fin m → ZMod p))))
        symm; change (gBlock (τ k) * (gBlock (τ k))⁻¹) _ = _; simp
      have hcoord_k := congrFun (congrArg e_dec heq_k) (τ i)
      rw [e_dec.apply_symm_apply] at hcoord_k
      by_cases hki : k = i
      · subst hki
        rw [ite_eq_left rfl, hcoord_k, Function.update_self]
        rfl
      · rw [ite_eq_right hki, hcoord_k, Function.update_of_ne (τ.injective.ne hki).symm]; rfl
    change e_dec (affPerm L b (e_dec.symm z)) (τ i) = (σ_lin i (z i) + e_dec b (τ i))
    rw [affPerm_apply, e_dec.map_add, Pi.add_apply, hL_sum, map_sum, Finset.sum_apply]
    have hsum_eq : (∑ k : Fin l, e_dec (L (gBlock k (z k : Fin m → ZMod p))) (τ i)) = σ_lin i (z i) := by
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq' Finset.univ i]
      simp
    rw [hsum_eq]
  have hTop : G' ≤ productGroup (⊤ : Subgroup (Perm (W c₀))) l := by
    rw [hG'_eq]
    rintro _ ⟨g_aff, ⟨L, hLG₀, b, hg_eq⟩, rfl⟩
    have hg_aff : g_aff = affPerm L b := Equiv.ext hg_eq
    subst hg_aff
    obtain ⟨τ, hτ⟩ := hmax.1.2.2.2.2 L hLG₀
    obtain ⟨σ, hform, _⟩ := h_prodForm L hLG₀ b τ hτ
    exact mem_productGroup.2 ⟨τ, σ, fun _ => Subgroup.mem_top _, hform⟩
  have hm3 : 3 ≤ Fintype.card (W c₀) := by
    by_contra hmlt
    have hm2 : 2 ≤ Fintype.card (W c₀) := by
      have hne0 : ∃ w : W c₀, w ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hmax.1.2.1 c₀ (eq_bot_iff.2 fun v hv => congrArg Subtype.val (hall ⟨v, hv⟩))
      obtain ⟨w, hw⟩ := hne0
      exact Fintype.one_lt_card_iff.2 ⟨w, 0, hw⟩
    have hcard2 : Fintype.card (W c₀) = 2 := by omega
    let e2 : W c₀ ≃ Fin 2 := Fintype.equivFinOfCardEq hcard2
    let ι2 : Fin f.natDegree ≃ (Fin l → Fin 2) := ι.trans (Equiv.piCongrRight fun _ => e2)
    let G2 : Subgroup (Perm (Fin l → Fin 2)) :=
      (GalLab f ℓ).map (Equiv.permCongrHom ι2).toMonoidHom
    have hG2_prim : IsPreprimitive G2 (Fin l → Fin 2) :=
      isPreprimitive_map_permCongr ι2 ((isPrimitiveGal_iff ℓ).1 hprim)
    have hG2_wr : G2 ≤ wreathProd (Fin 2) l := by
      rintro _ ⟨g, hgG, rfl⟩
      obtain ⟨τ, σ, _, hform⟩ := mem_productGroup.1 (hTop ⟨g, hgG, rfl⟩)
      refine mem_wreathProd.2 ⟨τ, fun j => e2.symm.trans ((σ j).trans e2), fun z j => ?_⟩
      change e2 (((Equiv.permCongrHom ι).toMonoidHom g) (Equiv.piCongrRight (fun _ => e2.symm) z) (τ j)) = _
      rw [hform]
      simp [e2]
    exact not_isPreprimitive_hypercube_aut hl2 hG2_wr hG2_prim
  have hKtr : IsPretransitive (paAffTransGroup (W c₀)) (W c₀) :=
    ⟨fun x y => ⟨⟨Equiv.addRight (y - x), ⟨y - x, rfl⟩⟩, by change x + (y - x) = y; abel⟩⟩
  have hHc_structure : ∀ c : Fin l, ∀ h ∈ prodCompGroup G' c,
      ∃ g ∈ G₀, g '' (W c₀ : Set _) = (W c₀ : Set _) ∧
        ∃ v₀ : W c₀, ∀ w : W c₀, (h w : Fin m → ZMod p) = g w.1 + v₀.1 := by
    intro c h hh
    obtain ⟨g, hgG, τ, σ, hform, hτc, hσc⟩ := hh
    rw [hG'_eq] at hgG
    obtain ⟨g_aff, ⟨L, hLG₀, b, hg_eq⟩, rfl⟩ := hgG
    have hg_aff : g_aff = affPerm L b := Equiv.ext hg_eq
    subst hg_aff
    have hform' : ∀ z i, (Equiv.permCongrHom e_dec.toEquiv (affPerm L b)) z (τ i) = σ i (z i) := hform
    obtain ⟨τ_L, hτ_L⟩ := hmax.1.2.2.2.2 L hLG₀
    have hτL_eq : τ_L c = c := by
      by_contra hne
      have hntW : Nontrivial (W c₀) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨u, hu⟩ := (exists_ne (0 : W c₀))
      let z : Fin l → W c₀ := Function.update 0 c u
      have hgz := hform' z c
      rw [hτc] at hgz
      have hg0 := hform' 0 (τ_L c)
      have hz0 : z (τ⁻¹ (τ_L c)) = 0 := Function.update_of_ne (by
        intro heq; apply hne
        have heq' : τ_L c = τ c :=
          (Equiv.apply_symm_apply τ (τ_L c)).symm.trans (congrArg τ heq)
        exact heq'.trans hτc) _ _
      have hdiff_c : ∀ j, j ≠ c → ((Equiv.permCongrHom e_dec.toEquiv) (affPerm L b) z j) =
          ((Equiv.permCongrHom e_dec.toEquiv) (affPerm L b) 0 j) := by
        intro j hj
        obtain ⟨k, rfl⟩ := τ.surjective j
        have hkc : k ≠ c := fun h => hj (h ▸ hτc)
        rw [hform' z k, hform' 0 k]
        dsimp only [z]
        rw [Function.update_of_ne hkc]
      have hact_L : L (gBlock c u.1) ∈ W (τ_L c) := by
        rw [← SetLike.mem_coe, ← hτ_L c]
        exact ⟨gBlock c u.1, (hg_map c) ▸ ⟨u.1, u.2, rfl⟩, rfl⟩
      let wL : W c₀ := ⟨(gBlock (τ_L c))⁻¹ (L (gBlock c u.1)), by
        rw [← SetLike.mem_coe, ← hg_map (τ_L c)] at hact_L
        obtain ⟨y, hy, hy_eq⟩ := hact_L
        have heq : (gBlock (τ_L c))⁻¹ (L (gBlock c u.1)) = y := by
          rw [← hy_eq]; change ((gBlock (τ_L c))⁻¹ * gBlock (τ_L c)) y = y; simp
        rwa [heq]⟩
      have hwL0 : wL ≠ 0 := fun h0 => hu <| Subtype.ext <| (gBlock c).injective <|
        L.injective <| by
          have hv : (gBlock (τ_L c))⁻¹ (L (gBlock c u.1)) = 0 := congrArg Subtype.val h0
          have hL0 : L 0 = 0 := by
            have h0 := hadd L hLG₀ 0 0; rw [add_zero] at h0; exact add_eq_left.1 h0.symm
          have hgc0 : gBlock c 0 = 0 := by
            have h0 := hadd _ (hg_mem c) 0 0; rw [add_zero] at h0; exact add_eq_left.1 h0.symm
          have hgtau0 : gBlock (τ_L c) 0 = 0 := by
            have h0 := hadd _ (hg_mem (τ_L c)) 0 0; rw [add_zero] at h0; exact add_eq_left.1 h0.symm
          have hLu : L (gBlock c u.1) = 0 := by
            have hinv := congrArg (gBlock (τ_L c)) hv
            have hid : gBlock (τ_L c) ((gBlock (τ_L c))⁻¹ (L (gBlock c u.1))) = L (gBlock c u.1) := by
              change (gBlock (τ_L c) * (gBlock (τ_L c))⁻¹) _ = _; simp
            rw [hid, hgtau0] at hinv
            exact hinv
          change L (gBlock c u.1) = L (gBlock c 0)
          rw [hLu, hgc0, hL0]
      have hzw : ((Equiv.permCongrHom e_dec.toEquiv) (affPerm L b) z) (τ_L c) =
          ((Equiv.permCongrHom e_dec.toEquiv) (affPerm L b) 0) (τ_L c) + wL := by
        change e_dec (L (e_dec.symm z) + b) (τ_L c) = e_dec (L (e_dec.symm 0) + b) (τ_L c) + wL
        have hz_val : e_dec.symm z = gBlock c u.1 := he_upd c u
        have h0_val : e_dec.symm 0 = 0 := e_dec.symm.map_zero
        have hL0 : L 0 = 0 := by
          have h0 := hadd L hLG₀ 0 0; rw [add_zero] at h0; exact add_eq_left.1 h0.symm
        have hLw_val : L (gBlock c u.1) = e_dec.symm (Function.update 0 (τ_L c) wL) := by
          rw [he_upd (τ_L c) wL]
          change _ = gBlock (τ_L c) ((gBlock (τ_L c))⁻¹ (L (gBlock c u.1)))
          symm; change (gBlock (τ_L c) * (gBlock (τ_L c))⁻¹) _ = _; simp
        rw [hz_val, h0_val, hL0, zero_add, hLw_val, e_dec.map_add, e_dec.apply_symm_apply,
          Pi.add_apply, Function.update_self, add_comm]
      have hsame := hdiff_c (τ_L c) hne
      rw [hzw] at hsame
      exact hwL0 (add_eq_left.1 hsame)
    have hg_fix : gBlock c = gBlock c ∧ (L '' (W c : Set _) = (W c : Set _)) :=
      ⟨rfl, by rw [hτ_L c, hτL_eq]⟩
    let k := (gBlock c)⁻¹ * L * gBlock c
    have hk_mem : k ∈ G₀ := G₀.mul_mem (G₀.mul_mem (G₀.inv_mem (hg_mem c)) hLG₀) (hg_mem c)
    have hk_map : k '' (W c₀ : Set _) = (W c₀ : Set _) := by
      ext x
      simp only [k, Perm.coe_mul, Set.image_comp, hg_map c, hg_fix.2]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [← hg_map c] at hy; obtain ⟨u, hu, rfl⟩ := hy; simpa using hu
      · intro hx
        refine ⟨gBlock c x, (hg_map c) ▸ ⟨x, hx, rfl⟩, ?_⟩
        change ((gBlock c)⁻¹ * gBlock c) x = x; simp
    refine ⟨k, hk_mem, hk_map, e_dec b c, fun w => ?_⟩
    have hz := hform' (Function.update 0 c w) c
    rw [hτc, Function.update_self] at hz
    have hlhs : (Equiv.permCongrHom e_dec.toEquiv (affPerm L b)) (Function.update 0 c w) c =
        e_dec (L (gBlock c w.1) + b) c := by
      change e_dec (affPerm L b (e_dec.symm (Function.update 0 c w))) c = _
      rw [he_upd c w, affPerm_apply]
    rw [hlhs, e_dec.map_add, Pi.add_apply] at hz
    have hLg : L (gBlock c w.1) ∈ W c := by
      rw [← SetLike.mem_coe, ← hg_fix.2]; exact ⟨gBlock c w.1, (hg_map c) ▸ ⟨w.1, w.2, rfl⟩, rfl⟩
    let w' : W c₀ := ⟨k w.1, by rw [← SetLike.mem_coe, ← hk_map]; exact ⟨w.1, w.2, rfl⟩⟩
    have hw'_eq : L (gBlock c w.1) = e_dec.symm (Function.update 0 c w') := by
      rw [he_upd c w']
      change _ = gBlock c ((gBlock c)⁻¹ (L (gBlock c w.1)))
      symm; change (gBlock c * (gBlock c)⁻¹) _ = _; simp
    rw [hw'_eq, e_dec.apply_symm_apply, Function.update_self] at hz
    rw [← hσc]
    exact congrArg Subtype.val hz.symm
  have hNT_norm_at : ∀ c : Fin l, ((paAffTransGroup (W c₀)).subgroupOf (prodCompGroup G' c)).Normal := by
    intro c
    refine ⟨fun ⟨t, htH⟩ ⟨u, htu⟩ ⟨h, hhH⟩ => ?_⟩
    obtain ⟨g, hg, hgW, v₀, hv₀⟩ := hHc_structure c h hhH
    let gu : W c₀ := ⟨g u.1, by rw [← SetLike.mem_coe, ← hgW]; exact ⟨u.1, u.2, rfl⟩⟩
    refine ⟨gu, Equiv.ext fun w => Subtype.ext ?_⟩
    have ht_eq : t = Equiv.addRight u := htu
    have hhw : (h (t (h⁻¹ w)) : Fin m → ZMod p) = g (t (h⁻¹ w)).1 + v₀.1 := hv₀ (t (h⁻¹ w))
    have ht_val : (t (h⁻¹ w) : Fin m → ZMod p) = (h⁻¹ w).1 + u.1 := by rw [ht_eq]; rfl
    have hinv_val : g (h⁻¹ w).1 + v₀.1 = w.1 := by
      rw [← hv₀ (h⁻¹ w)]; congr 1; change (h * h⁻¹) w = w; simp
    change (h (t (h⁻¹ w)) : Fin m → ZMod p) = w.1 + g u.1
    rw [hhw, ht_val, hadd g hg]
    calc g (h⁻¹ w).1 + g u.1 + v₀.1
        = (g (h⁻¹ w).1 + v₀.1) + g u.1 := by abel
      _ = w.1 + g u.1 := by rw [hinv_val]
  have hprime : ∀ (c : Fin l) (x₀ y₀ : W c₀) (hne : x₀ ≠ y₀),
      IsPrimeGraph (symOrbGraph (prodCompGroup G' c) x₀ y₀ hne) := by
    intro c x₀ y₀ hne
    by_contra hnot
    let H_c := prodCompGroup G' c
    have hntW : Nontrivial (W c₀) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have hHc_prim : IsPreprimitive H_c (W c₀) :=
      prodCompGroup_isPreprimitive_of_global hG'_prim (hTop.trans (productGroup_mono le_top l)) c
    have hconn := symOrbGraph_connected_of_isPreprimitive hHc_prim hne
    obtain ⟨s, Δ, _, _, hs2, hΔ2, e_s, hH_prod⟩ :=
      productGroup_of_not_isPrimeGraph hHc_prim hconn hntW hnot
        (fun h hh u v => symOrbGraph_aut hne hh u v)
    have hNT_le : paAffTransGroup (W c₀) ≤ H_c := fun t ht =>
      ⟨baseHom (W c₀) l (Function.update 1 c t), hBaseVT (mem_baseGroup.2 ⟨Function.update 1 c t,
        fun j => by by_cases hj : j = c <;> simp [hj, ht, (paAffTransGroup _).one_mem], rfl⟩),
        1, Function.update 1 c t, fun z j => by simp [baseHom_apply], rfl, by simp⟩
    have hN₀_min := affineC2_minimalNormal_trans (K := ZMod p) hHc_prim hNT_le (hNT_norm_at c)
    let H'' := H_c.map (Equiv.permCongrHom e_s).toMonoidHom
    have hH''_prim : IsPreprimitive H'' (Fin s → Δ) := isPreprimitive_map_permCongr e_s hHc_prim
    let φ_e : H_c ≃* H'' := Subgroup.equivMapOfInjective H_c (Equiv.permCongrHom e_s).toMonoidHom
      (Equiv.permCongrHom e_s).injective
    let N₀'' : Subgroup H'' := ((paAffTransGroup (W c₀)).subgroupOf H_c).map φ_e.toMonoidHom
    have hN₀''_min : IsMinimalNormal N₀'' := by
      refine ⟨⟨fun y ⟨x, hx, hy⟩ g => ?_⟩, fun hbot => hN₀_min.2.1 (eq_bot_iff.2 fun x hx => ?_),
        fun K hKn hKle => ?_⟩
      · refine ⟨φ_e.symm g * x * (φ_e.symm g)⁻¹, hN₀_min.1.conj_mem x hx (φ_e.symm g), ?_⟩
        simp [← hy]
      · have hy : φ_e x ∈ (⊥ : Subgroup H'') := hbot ▸ ⟨x, hx, rfl⟩
        rw [Subgroup.mem_bot] at hy
        exact Subgroup.mem_bot.2 (φ_e.injective (hy.trans (map_one φ_e).symm))
      · let K₀ : Subgroup H_c := K.comap φ_e.toMonoidHom
        have hK₀_norm : K₀.Normal := ⟨fun x hx g => by
          show φ_e (g * x * g⁻¹) ∈ K
          rw [map_mul, map_mul, map_inv]
          exact hKn.conj_mem (φ_e x) hx (φ_e g)⟩
        have hK₀_le : K₀ ≤ (paAffTransGroup (W c₀)).subgroupOf H_c := fun x hx => by
          obtain ⟨y, hy, hyx⟩ := hKle hx
          exact (φ_e.injective hyx.symm) ▸ hy
        rcases hN₀_min.2.2 K₀ hK₀_norm hK₀_le with hKb | hKt
        · left; refine eq_bot_iff.2 fun y hy => Subgroup.mem_bot.2 ?_
          have h1 : φ_e.symm y ∈ K₀ := by show φ_e (φ_e.symm y) ∈ K; simpa using hy
          rw [hKb, Subgroup.mem_bot] at h1
          simpa using congrArg φ_e h1
        · right; refine le_antisymm hKle fun y hy => ?_
          obtain ⟨x, hx, rfl⟩ := hy
          have hxK : x ∈ K₀ := hKt ▸ hx
          exact hxK
    have hN₀''_tr := isPretransitive_of_minimalNormal hH''_prim hN₀''_min
    have hN₁_base : (paAffTransGroup (W c₀)).map (Equiv.permCongrHom e_s).toMonoidHom ≤
        baseGroup (⊤ : Subgroup (Perm Δ)) s := by
      have hmap_eq : N₀''.map H''.subtype =
          (paAffTransGroup (W c₀)).map (Equiv.permCongrHom e_s).toMonoidHom := by
        ext π
        simp only [Subgroup.mem_map, N₀'', φ_e]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, hx, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨φ_e ⟨t, hNT_le ht⟩, ⟨⟨t, hNT_le ht⟩, ht, rfl⟩, rfl⟩
      rw [← hmap_eq]
      exact hPrimLit.bpsSocleInBase Δ (⊤ : Subgroup (Perm Δ)) s H'' hΔ2 hs2 hH_prod
        N₀'' hN₀''_min (hmap_eq ▸ hN₀''_tr)
    have hΔnt : Nontrivial Δ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have hΔne : Nonempty Δ := inferInstance
    have hbase_mem : ∀ v : W c₀, ∃ σ : Fin s → Perm Δ,
        baseHom Δ s σ = (Equiv.permCongrHom e_s).toMonoidHom (Equiv.addRight v) := fun v => by
      obtain ⟨σ, _, hσeq⟩ := mem_baseGroup.1 (hN₁_base ⟨Equiv.addRight v, ⟨v, rfl⟩, rfl⟩)
      exact ⟨σ, hσeq⟩
    choose toFac htoFac_base using hbase_mem
    have htoFac_add : ∀ u v j, toFac (u + v) j = toFac v j * toFac u j := fun u v j => by
      have heq : Equiv.addRight (u + v) = Equiv.addRight v * Equiv.addRight u :=
        Equiv.ext fun x => by simp [Perm.mul_apply, add_assoc]
      have hbase_eq : baseHom Δ s (toFac (u + v)) = baseHom Δ s (fun k => toFac v k * toFac u k) := by
        rw [htoFac_base (u + v), heq, map_mul, ← htoFac_base v, ← htoFac_base u]
        rfl
      exact congrFun (baseHom_injective hbase_eq) j
    have htoFac_zero : ∀ j, toFac 0 j = 1 := fun j => by
      have h1 : (Equiv.addRight (0 : W c₀)) = 1 := Equiv.ext fun x => add_zero x
      have hbase_eq : baseHom Δ s (toFac 0) = baseHom Δ s 1 := by
        rw [htoFac_base 0, h1, map_one, map_one]
      exact congrFun (baseHom_injective hbase_eq) j
    have htoFac_neg : ∀ v j, toFac (-v) j = (toFac v j)⁻¹ := fun v j => by
      have hmul : toFac (-v) j * toFac v j = 1 := by
        rw [← htoFac_add v (-v) j, add_neg_cancel, htoFac_zero]
      exact eq_inv_of_mul_eq_one_left hmul
    have htoFac_comm : ∀ u v j, toFac u j * toFac v j = toFac v j * toFac u j := fun u v j => by
      rw [← htoFac_add v u j, ← htoFac_add u v j, add_comm]
    have htoFac_eval : ∀ v j, e_s v j = toFac v j (e_s 0 j) := fun v j => by
      have h0 : (Equiv.permCongrHom e_s).toMonoidHom (Equiv.addRight v) (e_s 0) = e_s v := by
        change e_s (e_s.symm (e_s 0) + v) = e_s v
        rw [e_s.symm_apply_apply, zero_add]
      rw [← h0, ← htoFac_base v, baseHom_apply]
    have htoFac_one_iff : ∀ v j, toFac v j = 1 ↔ e_s v j = e_s 0 j := fun v j => by
      refine ⟨fun h1 => by rw [htoFac_eval, h1]; rfl, fun heq => ?_⟩
      let Aj : Subgroup (Perm Δ) :=
        { carrier := {σ | ∃ w : W c₀, toFac w j = σ}
          one_mem' := ⟨0, htoFac_zero j⟩
          mul_mem' := by rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₂ + w₁, htoFac_add w₂ w₁ j⟩
          inv_mem' := by rintro _ ⟨w, rfl⟩; exact ⟨-w, htoFac_neg w j⟩ }
      have hAj_tr : IsPretransitive Aj Δ := ⟨fun δ₁ δ₂ => by
        refine ⟨⟨toFac (-e_s.symm (Function.update (e_s 0) j δ₁) +
            e_s.symm (Function.update (e_s 0) j δ₂)) j, ⟨_, rfl⟩⟩, ?_⟩
        change toFac (-e_s.symm (Function.update (e_s 0) j δ₁) +
            e_s.symm (Function.update (e_s 0) j δ₂)) j δ₁ = δ₂
        rw [htoFac_add, htoFac_neg, Perm.mul_apply]
        have h1 := htoFac_eval (e_s.symm (Function.update (e_s 0) j δ₁)) j
        have h2 := htoFac_eval (e_s.symm (Function.update (e_s 0) j δ₂)) j
        rw [e_s.apply_symm_apply, Function.update_self] at h1 h2
        have hinv : (toFac (e_s.symm (Function.update (e_s 0) j δ₁)) j)⁻¹ δ₁ = e_s 0 j :=
          (congrArg (⇑((toFac (e_s.symm (Function.update (e_s 0) j δ₁)) j)⁻¹)) h1).trans
            ((toFac (e_s.symm (Function.update (e_s 0) j δ₁)) j).symm_apply_apply (e_s 0 j))
        rw [hinv]; exact h2.symm⟩
      exact abelian_transitive_regular hAj_tr (by rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩; exact htoFac_comm u w j)
        ⟨v, rfl⟩ (by rw [← htoFac_eval, heq])
    have hsmul_nat : ∀ (n : ℕ) (w : W c₀), ((n : ZMod p) • w) = n • w := fun n w => by
      induction n with
      | zero => simp
      | succ k ih => push_cast; rw [add_smul, one_smul, succ_nsmul, ih]
    let zmodSub : ∀ (P : W c₀ → Prop), P 0 → (∀ {u v}, P u → P v → P (u + v)) →
        Submodule (ZMod p) (W c₀) := fun P h0 haddP =>
      { carrier := {v | P v}
        zero_mem' := h0
        add_mem' := fun hu hv => haddP hu hv
        smul_mem' := fun a u hu => by
          have hns : ∀ n : ℕ, P (n • u) := fun n => by
            induction n with
            | zero => simpa using h0
            | succ k ih => rw [succ_nsmul]; exact haddP ih hu
          rw [← ZMod.natCast_zmod_val a, hsmul_nat]
          exact hns a.val }
    let U : Fin s → Submodule (ZMod p) (W c₀) := fun k =>
      zmodSub (fun v => ∀ j ≠ k, e_s v j = e_s 0 j) (fun _ _ => rfl)
        (fun {u v} hu hv j hj => by
          rw [htoFac_eval, htoFac_add, (htoFac_one_iff u j).2 (hu j hj),
            (htoFac_one_iff v j).2 (hv j hj)]; rfl)
    let U_zero : Fin s → Submodule (ZMod p) (W c₀) := fun k =>
      zmodSub (fun v => e_s v k = e_s 0 k) rfl
        (fun {u v} hu hv => by
          rw [htoFac_eval, htoFac_add, (htoFac_one_iff u k).2 hu,
            (htoFac_one_iff v k).2 hv]; rfl)
    have hU_ne : ∀ k : Fin s, U k ≠ ⊥ := fun k hbot => by
      obtain ⟨δ, hδ⟩ := exists_ne (e_s 0 k)
      let v : W c₀ := e_s.symm (Function.update (e_s 0) k δ)
      have hvU : v ∈ U k := fun j hj => by
        change e_s (e_s.symm (Function.update (e_s 0) k δ)) j = e_s 0 j
        rw [e_s.apply_symm_apply, Function.update_of_ne hj]
      have hv0 : v ≠ 0 := fun h0 => hδ (by
        have h1 := congrArg (fun x : W c₀ => e_s x k) h0
        dsimp only [v] at h1
        rw [e_s.apply_symm_apply, Function.update_self] at h1
        exact h1)
      rw [hbot, Submodule.mem_bot] at hvU
      exact hv0 hvU
    have hU_sup : iSup U = ⊤ := by
      refine eq_top_iff.2 fun v _ => ?_
      let vk : Fin s → W c₀ := fun k => e_s.symm (Function.update (e_s 0) k (e_s v k))
      have hvkU : ∀ k, vk k ∈ U k := fun k j hj => by
        change e_s (e_s.symm (Function.update (e_s 0) k (e_s v k))) j = e_s 0 j
        rw [e_s.apply_symm_apply, Function.update_of_ne hj]
      have hsum_eq : (∑ k : Fin s, vk k) = v := by
        apply e_s.injective
        ext j
        rw [htoFac_eval]
        have hfac : ∀ (S : Finset (Fin s)) (j : Fin s),
            (∀ k ∈ S, k ≠ j → toFac (vk k) j = 1) →
            toFac (∑ k ∈ S, vk k) j = if j ∈ S then toFac (vk j) j else 1 := fun S => by
          induction S using Finset.induction_on with
          | empty => intro j _; simp [htoFac_zero]
          | @insert a S ha ih =>
            intro j hjS
            rw [Finset.sum_insert ha, htoFac_add, ih j (fun k hk => hjS k (Finset.mem_insert_of_mem hk))]
            by_cases haj : a = j
            · subst haj
              simp [ha]
            · have ha1 : toFac (vk a) j = 1 := hjS a (Finset.mem_insert_self a S) haj
              rw [ha1, mul_one]
              by_cases hjS' : j ∈ S <;> simp [hjS', show j ≠ a from fun h => haj h.symm]
        have hfac_u := hfac Finset.univ j fun k _ hkj =>
          (htoFac_one_iff (vk k) j).2 (hvkU k j hkj.symm)
        simp only [Finset.mem_univ, ↓reduceIte] at hfac_u
        rw [hfac_u, ← htoFac_eval]
        dsimp only [vk]
        rw [e_s.apply_symm_apply, Function.update_self]
      rw [← hsum_eq]
      exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k (hvkU k)
    have hU_disj : ∀ k : Fin s, Disjoint (U k) (⨆ j ≠ k, U j) := fun k => by
      refine disjoint_iff.2 (eq_bot_iff.2 fun v ⟨hv1, hv2⟩ => ?_)
      have hle_zero : (⨆ j ≠ k, U j) ≤ U_zero k :=
        iSup₂_le fun j hj w hw => hw k hj.symm
      have hv_k : e_s v k = e_s 0 k := hle_zero hv2
      have hv_all : e_s v = e_s 0 := funext fun j => by
        by_cases hjk : j = k
        · subst hjk; exact hv_k
        · exact hv1 j hjk
      exact (Submodule.mem_bot (ZMod p)).2 (e_s.injective hv_all)
    have hU_inv : ∀ h ∈ paAffStabZero (W c₀) H_c, ∃ τ : Perm (Fin s),
        ∀ k : Fin s, h '' (U k : Set (W c₀)) = (U (τ k) : Set (W c₀)) := by
      rintro h ⟨hhH, hh0⟩
      obtain ⟨τ, ρ, _, hform⟩ := mem_productGroup.1 (hH_prod ⟨h, hhH, rfl⟩)
      refine ⟨τ, fun k => ?_⟩
      have h0_eq : ∀ j, e_s 0 (τ j) = ρ j (e_s 0 j) := fun j => by
        have hz := hform (e_s 0) j
        have h1 : (Equiv.permCongrHom e_s).toMonoidHom h (e_s 0) = e_s 0 := by
          change e_s (h (e_s.symm (e_s 0))) = e_s 0
          rw [e_s.symm_apply_apply, show h 0 = 0 from hh0]
        rw [h1] at hz; exact hz
      have heq_iff : ∀ u : W c₀, (∀ j ≠ k, e_s u j = e_s 0 j) ↔
          ∀ j ≠ τ k, e_s (h u) j = e_s 0 j := fun u => by
        constructor
        · intro hu j hj
          obtain ⟨i, rfl⟩ := τ.surjective j
          have hik : i ≠ k := fun heq => hj (heq ▸ rfl)
          have hgu : e_s (h u) (τ i) = ρ i (e_s u i) := by
            have hz0 := hform (e_s u) i
            change e_s (h (e_s.symm (e_s u))) (τ i) = ρ i (e_s u i) at hz0
            rwa [e_s.symm_apply_apply] at hz0
          rw [hgu, hu i hik, h0_eq i]
        · intro hhu i hi
          have hgu : e_s (h u) (τ i) = ρ i (e_s u i) := by
            have hz0 := hform (e_s u) i
            change e_s (h (e_s.symm (e_s u))) (τ i) = ρ i (e_s u i) at hz0
            rwa [e_s.symm_apply_apply] at hz0
          have htau := hhu (τ i) (τ.injective.ne hi)
          rw [hgu, h0_eq i] at htau
          exact (ρ i).injective htau
      ext w
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact (heq_iff u).1 hu
      · intro hw
        refine ⟨h⁻¹ w, (heq_iff (h⁻¹ w)).2 ?_, by change (h * h⁻¹) w = w; simp⟩
        rw [show h (h⁻¹ w) = w from by change (h * h⁻¹) w = w; simp]
        exact hw
    let L_map : Fin l → (W c₀ →ₗ[ZMod p] (Fin m → ZMod p)) := fun i =>
      let hg0 : gBlock i 0 = 0 := by
        have h0 := hadd _ (hg_mem i) 0 0; rw [add_zero] at h0; exact add_eq_left.1 h0.symm
      let giL : (Fin m → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p) :=
        ({ toFun := gBlock i, map_zero' := hg0, map_add' := hadd _ (hg_mem i) } :
          (Fin m → ZMod p) →+ (Fin m → ZMod p)).toZModLinearMap p
      { toFun := fun w => gBlock i w.1
        map_add' := fun u v => hadd _ (hg_mem i) u.1 v.1
        map_smul' := fun r u => by
          change gBlock i (r • u.1) = (RingHom.id (ZMod p) r) • gBlock i u.1
          exact giL.map_smul r u.1 }
    let eIdx : Fin (l * s) ≃ Fin l × Fin s := finProdFinEquiv.symm
    let W' : Fin (l * s) → Submodule (ZMod p) (Fin m → ZMod p) := fun idx =>
      Submodule.map (L_map (eIdx idx).1) (U (eIdx idx).2)
    have hW'_ne : ∀ idx, W' idx ≠ ⊥ := fun idx hbot => by
      have hk := hU_ne (eIdx idx).2
      apply hk
      refine eq_bot_iff.2 fun u hu => (Submodule.mem_bot (ZMod p)).2 ?_
      have hmem : L_map (eIdx idx).1 u ∈ W' idx := Submodule.mem_map_of_mem hu
      rw [hbot, Submodule.mem_bot] at hmem
      have hg0 : gBlock (eIdx idx).1 0 = 0 := by
        have h0 := hadd (gBlock (eIdx idx).1) (hg_mem (eIdx idx).1) 0 0
        rw [add_zero] at h0; exact add_eq_left.1 h0.symm
      exact Subtype.ext ((gBlock (eIdx idx).1).injective (by
        change L_map (eIdx idx).1 u = gBlock (eIdx idx).1 0
        rw [hmem, hg0]))
    have hW'_sup : iSup W' = ⊤ := eq_top_iff.2 (by
      rw [← hmax.1.2.2.1]
      refine iSup_le fun i v hv => ?_
      rw [← SetLike.mem_coe, ← hg_map i] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      have hw_sup : (⟨w, hw⟩ : W c₀) ∈ iSup U := by rw [hU_sup]; trivial
      have hsub_le : (⨆ k : Fin s, U k).map (L_map i) ≤ iSup W' :=
        Submodule.map_le_iff_le_comap.2 (iSup_le fun k => Submodule.map_le_iff_le_comap.1
          (le_iSup_of_le (finProdFinEquiv (i, k)) (by
            dsimp only [W', eIdx]; rw [Equiv.symm_apply_apply])))
      exact hsub_le (Submodule.mem_map_of_mem hw_sup))
    have hW'_disj : ∀ idx, Disjoint (W' idx) (⨆ j ≠ idx, W' j) := fun idx => by
      refine disjoint_iff.2 (eq_bot_iff.2 fun v ⟨hv1, hv2⟩ => (Submodule.mem_bot (ZMod p)).2 ?_)
      rcases hidx : eIdx idx with ⟨i, k⟩
      have hv1' : v ∈ (U k).map (L_map i) := by
        dsimp only [W'] at hv1; rwa [hidx] at hv1
      obtain ⟨u, hu, rfl⟩ := hv1'
      have hWi_mem : L_map i u ∈ W i := by
        rw [← SetLike.mem_coe, ← hg_map i]; exact ⟨u.1, u.2, rfl⟩
      let M_rest : Submodule (ZMod p) (Fin m → ZMod p) :=
        (⨆ i' ≠ i, W i') ⊔ (⨆ k' ≠ k, U k').map (L_map i)
      have hle_rest : (⨆ j ≠ idx, W' j) ≤ M_rest := iSup₂_le fun j hj => by
        rcases eq_or_ne (eIdx j).1 i with hji | hji
        · have hjk : (eIdx j).2 ≠ k := fun heq => hj (eIdx.injective ((Prod.ext hji heq).trans hidx.symm))
          refine le_sup_of_le_right ?_
          have hsub : W' j = (U (eIdx j).2).map (L_map i) := by dsimp only [W']; rw [hji]
          rw [hsub]
          exact Submodule.map_mono (le_iSup₂_of_le (eIdx j).2 hjk le_rfl)
        · refine le_sup_of_le_left (le_iSup₂_of_le (eIdx j).1 hji fun x hx => ?_)
          obtain ⟨y, hy, rfl⟩ := hx
          rw [← SetLike.mem_coe, ← hg_map (eIdx j).1]; exact ⟨y.1, y.2, rfl⟩
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hle_rest hv2)
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hz
      have hz_Wi : L_map i u' ∈ W i := by
        rw [← SetLike.mem_coe, ← hg_map i]; exact ⟨u'.1, u'.2, rfl⟩
      have hy_diff : y = L_map i u - L_map i u' := eq_sub_of_add_eq hyz
      have hy_bot : y ∈ W i ⊓ ⨆ i' ≠ i, W i' :=
        ⟨hy_diff ▸ (W i).sub_mem hWi_mem hz_Wi, hy⟩
      have hy0 : y = 0 := (Submodule.mem_bot (ZMod p)).1 ((disjoint_iff.1 (hmax.1.2.2.2.1 i)).le hy_bot)
      have hu_eq : u = u' := Subtype.ext ((gBlock i).injective (by
        have h1 : L_map i u = L_map i u' := by rw [← hyz, hy0, zero_add]
        exact h1))
      have hu_bot : u ∈ U k ⊓ ⨆ k' ≠ k, U k' := ⟨hu, hu_eq ▸ hu'⟩
      have hu0 : u = 0 := (Submodule.mem_bot (ZMod p)).1 ((disjoint_iff.1 (hU_disj k)).le hu_bot)
      rw [hu0, map_zero]
    have hW'_inv : ∀ g ∈ G₀, ∃ τ' : Perm (Fin (l * s)),
        ∀ idx, g '' (W' idx : Set _) = (W' (τ' idx) : Set _) := by
      intro g hg
      obtain ⟨τ, hτ⟩ := hmax.1.2.2.2.2 g hg
      have h_pair : ∀ i : Fin l, ∃ σ : Perm (Fin s),
          ∀ k : Fin s, g '' (W' (finProdFinEquiv (i, k)) : Set _) =
            (W' (finProdFinEquiv (τ i, σ k)) : Set _) := fun i => by
        let k_i := (gBlock (τ i))⁻¹ * g * gBlock i
        have hk_mem : k_i ∈ G₀ := G₀.mul_mem (G₀.mul_mem (G₀.inv_mem (hg_mem (τ i))) hg) (hg_mem i)
        have hk_map : k_i '' (W c₀ : Set _) = (W c₀ : Set _) := by
          ext x; simp only [k_i, Perm.coe_mul, Set.image_comp, hg_map i, hτ i]
          constructor
          · rintro ⟨y, hy, rfl⟩
            rw [← hg_map (τ i)] at hy; obtain ⟨u, hu, hu_eq⟩ := hy
            have heq : (gBlock (τ i))⁻¹ (gBlock (τ i) u) = u := by
              change ((gBlock (τ i))⁻¹ * gBlock (τ i)) u = u; simp
            rw [← hu_eq, heq]; exact hu
          · intro hx
            refine ⟨gBlock (τ i) x, (hg_map (τ i)) ▸ ⟨x, hx, rfl⟩, ?_⟩
            change ((gBlock (τ i))⁻¹ * gBlock (τ i)) x = x; simp
        let L_c := gBlock c * k_i * (gBlock c)⁻¹
        have hLc_mem : L_c ∈ G₀ := G₀.mul_mem (G₀.mul_mem (hg_mem c) hk_mem) (G₀.inv_mem (hg_mem c))
        have hLc_map : L_c '' (W c : Set _) = (W c : Set _) := by
          have h1 : ⇑((gBlock c)⁻¹) '' (W c : Set _) = (W c₀ : Set _) := by
            rw [← hg_map c, ← Set.image_comp]
            change ⇑((gBlock c)⁻¹ * gBlock c) '' (W c₀ : Set _) = (W c₀ : Set _)
            rw [inv_mul_cancel]; simp
          have h2 : L_c '' (W c : Set _) = gBlock c '' (k_i '' (⇑((gBlock c)⁻¹) '' (W c : Set _))) := by
            simp only [L_c, Perm.coe_mul, Set.image_comp]
          rw [h2, h1, hk_map, hg_map c]
        obtain ⟨τ_Lc, hτ_Lc⟩ := hmax.1.2.2.2.2 L_c hLc_mem
        have hτLc_fix : τ_Lc c = c := by
          by_contra hne_c
          have hbot : W c = ⊥ := eq_bot_iff.2 fun v hv => by
            have hv1 : v ∈ (W (τ_Lc c) : Set _) := by rw [← hτ_Lc c, hLc_map]; exact hv
            exact (disjoint_iff.1 (hmax.1.2.2.2.1 c)).le
              ⟨hv, Submodule.mem_iSup_of_mem (τ_Lc c)
                (Submodule.mem_iSup_of_mem (fun h => hne_c h) hv1)⟩
          exact hmax.1.2.1 c hbot
        let σ_ki : Perm (W c₀) :=
          { toFun := fun w => ⟨k_i w.1, by rw [← SetLike.mem_coe, ← hk_map]; exact ⟨w.1, w.2, rfl⟩⟩
            invFun := fun w => ⟨k_i⁻¹ w.1, by
              have hw := w.2; rw [← SetLike.mem_coe, ← hk_map] at hw
              obtain ⟨u, hu, hu_eq⟩ := hw
              have heq : k_i⁻¹ w.1 = u := by rw [← hu_eq]; change (k_i⁻¹ * k_i) u = u; simp
              rwa [heq]⟩
            left_inv := fun w => Subtype.ext (by change (k_i⁻¹ * k_i) w.1 = w.1; simp)
            right_inv := fun w => Subtype.ext (by change (k_i * k_i⁻¹) w.1 = w.1; simp) }
        have hσ_mem : σ_ki ∈ paAffStabZero (W c₀) H_c := by
          have haff_mem : (Equiv.permCongrHom e_dec.toEquiv) (affPerm L_c 0) ∈ G' := by
            rw [hG'_eq]; exact ⟨affPerm L_c 0, ⟨L_c, hLc_mem, 0, fun _ => rfl⟩, rfl⟩
          obtain ⟨σ', hform', hσ'_val⟩ := h_prodForm L_c hLc_mem 0 τ_Lc hτ_Lc
          have hσ_eq : σ' c = σ_ki := Equiv.ext fun w => Subtype.ext (by
            have h1 := hσ'_val c w
            rw [e_dec.map_zero, Pi.zero_apply, Submodule.coe_zero, add_zero, hτLc_fix] at h1
            have h2 : ((gBlock c)⁻¹ * L_c * gBlock c) w.1 = k_i w.1 := by
              change (gBlock c)⁻¹ ((gBlock c * k_i * (gBlock c)⁻¹) (gBlock c w.1)) = k_i w.1
              simp only [Perm.mul_apply]
              have hinv1 : (gBlock c)⁻¹ (gBlock c w.1) = w.1 := by
                change ((gBlock c)⁻¹ * gBlock c) w.1 = w.1; simp
              have hinv2 : (gBlock c)⁻¹ (gBlock c (k_i w.1)) = k_i w.1 := by
                change ((gBlock c)⁻¹ * gBlock c) (k_i w.1) = k_i w.1; simp
              rw [hinv1, hinv2]
            exact h1.trans h2)
          refine ⟨⟨_, haff_mem, τ_Lc, σ', hform', hτLc_fix, hσ_eq⟩, Subtype.ext ?_⟩
          change k_i 0 = 0
          have h0 := hadd _ hk_mem 0 0; rw [add_zero] at h0; exact add_eq_left.1 h0.symm
        obtain ⟨σ_s, hσ_s⟩ := hU_inv σ_ki hσ_mem
        refine ⟨σ_s, fun k => ?_⟩
        ext v
        simp only [Set.mem_image, SetLike.mem_coe, W', eIdx, Equiv.symm_apply_apply]
        have hcomp : ∀ u : W c₀, g (L_map i u) = L_map (τ i) (σ_ki u) := fun u => by
          change g (gBlock i u.1) = gBlock (τ i) (k_i u.1)
          change g (gBlock i u.1) = gBlock (τ i) ((gBlock (τ i))⁻¹ (g (gBlock i u.1)))
          symm; change (gBlock (τ i) * (gBlock (τ i))⁻¹) _ = _; simp
        constructor
        · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
          have hu_s : σ_ki u ∈ U (σ_s k) := by rw [← SetLike.mem_coe, ← hσ_s k]; exact ⟨u, hu, rfl⟩
          exact ⟨σ_ki u, hu_s, (hcomp u).symm⟩
        · rintro ⟨w, hw, rfl⟩
          rw [← hσ_s k] at hw
          obtain ⟨u, hu, rfl⟩ := hw
          exact ⟨L_map i u, ⟨u, hu, rfl⟩, hcomp u⟩
      choose σ_fn hσ_fn using h_pair
      refine ⟨
        { toFun := fun idx => finProdFinEquiv (τ (eIdx idx).1, σ_fn (eIdx idx).1 (eIdx idx).2)
          invFun := fun idx' =>
            finProdFinEquiv (τ⁻¹ (eIdx idx').1, (σ_fn (τ⁻¹ (eIdx idx').1)).symm (eIdx idx').2)
          left_inv := fun idx => by
            simp only [eIdx, Equiv.symm_apply_apply]
            have h1 : τ⁻¹ (τ (finProdFinEquiv.symm idx).1) = (finProdFinEquiv.symm idx).1 :=
              Equiv.symm_apply_apply τ _
            rw [h1, Equiv.symm_apply_apply]; exact Equiv.apply_symm_apply _ _
          right_inv := fun idx' => by
            simp only [eIdx, Equiv.symm_apply_apply]
            have h1 : τ (τ⁻¹ (finProdFinEquiv.symm idx').1) = (finProdFinEquiv.symm idx').1 :=
              Equiv.apply_symm_apply τ _
            simp only [h1, Equiv.apply_symm_apply]; exact Equiv.apply_symm_apply _ _ },
        fun idx => by
          have h1 := hσ_fn (eIdx idx).1 (eIdx idx).2
          have h1' := h1
          rw [show finProdFinEquiv (eIdx idx) = idx from finProdFinEquiv.apply_symm_apply idx] at h1'
          exact h1'⟩
    have hls_le : l * s ≤ l := hmax.2 (l * s) W'
      ⟨by have := Nat.mul_le_mul hl2 hs2; omega, hW'_ne, hW'_sup, hW'_disj, hW'_inv⟩
    have h2l : l * 2 ≤ l * s := Nat.mul_le_mul_left l hs2
    omega
  have hcomp_card : Nat.card (prodCompGroup G' c₀) ≤
      Nat.card (W c₀) * Nat.card (affC2BlockStab G₀ W c₀) := by
    refine (card_le_mul_paAffStabZero (prodCompGroup G' c₀)).trans ?_
    refine Nat.mul_le_mul_left _ (Subgroup.card_le_of_le ?_)
    intro h ⟨hhH, hh0⟩
    obtain ⟨g, hg, hgW, v₀, hv₀⟩ := hHc_structure c₀ h hhH
    have hv0_eq : v₀.1 = 0 := by
      have h0 := hv₀ 0
      have hL0 : g 0 = 0 := by
        have h0 := hadd g hg 0 0; rw [add_zero] at h0; exact add_eq_left.1 h0.symm
      have hh0' : (h 0 : Fin m → ZMod p) = 0 := congrArg Subtype.val hh0
      rw [hh0'] at h0
      change (0 : Fin m → ZMod p) = g 0 + v₀.1 at h0
      rw [hL0, zero_add] at h0
      exact h0.symm
    exact ⟨g, hg, hgW, fun w => by rw [hv₀ w, hv0_eq, add_zero]⟩
  exact ⟨hm3, ι, hKtr, hBaseVT, hTop, hprime, hcomp_card⟩

end C2LinearImprimitive

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

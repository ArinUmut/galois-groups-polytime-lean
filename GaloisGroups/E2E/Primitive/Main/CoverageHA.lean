import GaloisGroups.E2E.Primitive.Main.CoverageHAHelpers
import GaloisGroups.E2E.Primitive.Main.CoverageHATensor

/-!
# Residual `HA` Coverage Reduction (`Main.CoverageHA`)

Reduces arbitrary affine primitive Galois groups `IsAffineType (GalLab f ℓ) ∧ IsPrimitiveGal f`
via `Geometry.affine_coords'`, `irreducible_stab0_of_affine`, `fha_prime_of_aschbacher`,
`CoverageHAHelpers`, and `CoverageHATensor` into:
* `IsPAAffineQRHFreeB f ℓ` (order `≤ n^9`, covering `a₀ ≤ 7`, `SUV` with `a₀ ≤ 13`, and
  `OmegaV` with `8 ≤ a₀ ≤ 14`),
* `IsKTransitiveGal f 2` (`b = 1` `SLV` and `Sp`),
* `IsF3AltGalB1 f ℓ` and `IsF3AltGalBGe2 f ℓ`,
* `IsF3ClB1Gal f ℓ` (`b = 1` `SUV` with `a₀ ≥ 14` and `OmegaV` with `a₀ ≥ 15`),
* `IsF3ClBGe2Gal f ℓ` (`2 ≤ b ≤ a₀` `F3.cl` tensors, `7 ≤ a₀` for `OmegaV`),
* `OpenHAResidual f ℓ` (explicit open `HA` boundary: `C₂` linearly imprimitive affine,
  `IsInF3` tensor asymmetry `a < b`, and `F3.cl` `OmegaV` with `2 ≤ b ≤ a₀ ≤ 6`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.Main

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA

/-! ### Auxiliary affine and tensor helpers -/

private lemma ha_gammaL_congr {K M N : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) (g : Perm M) (hg : g ∈ GammaL K M) :
    (permCongrHom e.toEquiv).toMonoidHom g ∈ GammaL K N := by
  obtain ⟨σ, ha', hs'⟩ := hg
  refine ⟨σ, fun x y => ?_, fun c x => ?_⟩
  · change e (g (e.symm (x + y))) = e (g (e.symm x)) + e (g (e.symm y))
    rw [map_add, ha', map_add]
  · change e (g (e.symm (c • x))) = σ c • e (g (e.symm x))
    rw [map_smul, hs', map_smul]

private lemma affine_trans_of_coords {n p m : ℕ} [Fact p.Prime]
    {G : Subgroup (Perm (Fin n))} (hprim : IsPreprimitive G (Fin n))
    (κ : Fin n ≃ (Fin m → ZMod p))
    (hadd : ∀ g ∈ Geometry.stab0 (Geometry.tr κ G), ∀ x y, g (x + y) = g x + g y)
    (hEq : Geometry.tr κ G = affineImage (Geometry.stab0 (Geometry.tr κ G)) hadd) :
    ∀ v : Fin m → ZMod p, Equiv.addRight v ∈ Geometry.tr κ G := by
  classical
  let V := Fin m → ZMod p
  let G' := Geometry.tr κ G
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
  intro v
  obtain ⟨π, hπ⟩ := hprim'.toIsPretransitive.exists_smul_eq (0 : V) v
  have hπ0 : π.1 0 = v := hπ
  have hπ_aff : π.1 ∈ affineImage (Geometry.stab0 (Geometry.tr κ G)) hadd :=
    (Subgroup.ext_iff.1 hEq _).1 π.2
  obtain ⟨g, hg, b, hb⟩ := hπ_aff
  have hgb : v = b := by
    calc v = π.1 0 := hπ0.symm
      _ = g 0 + b := hb 0
      _ = b := by rw [hg.2, zero_add]
  have hmul_mem : π.1 * g⁻¹ ∈ G' := G'.mul_mem π.2 (G'.inv_mem hg.1)
  have hmul_eq : π.1 * g⁻¹ = Equiv.addRight v := Perm.ext fun x => by
    change π.1 (g⁻¹ x) = x + v
    rw [hb (g⁻¹ x), perm_apply_inv_self, hgb]
  rwa [← hmul_eq]

private lemma stab0_eq_tr_inf_stabilizer {n p m : ℕ}
    (κ : Fin n ≃ (Fin m → ZMod p)) (G : Subgroup (Perm (Fin n))) :
    Geometry.stab0 (Geometry.tr κ G) =
      G.map (permCongrHom κ).toMonoidHom ⊓
        MulAction.stabilizer (Perm (Fin m → ZMod p)) (0 : Fin m → ZMod p) := by
  ext g
  simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  rfl

/-! ### Direct reductions into existing `F3.alt` and `F3.cl` branches -/

lemma isF3AltGalB1_of_inF3 {p m : ℕ} [Fact p.Prime] {f : ℤ[X]} {ℓ : Labelling f}
    (hdeg8 : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (κ : Fin f.natDegree ≃ (Fin m → ZMod p)) (hpos : 0 < f.natDegree)
    (hκ0 : κ ⟨0, hpos⟩ = 0)
    (hV_tr : ∀ v : Fin m → ZMod p, Equiv.addRight v ∈ Geometry.tr κ (GalLab f ℓ))
    {a c : ℕ} (ha : 3 ≤ a) (hm : a * 1 = m) (hc5 : 5 ≤ c)
    (hdim : (¬ p ∣ c ∧ a = c - 1) ∨ (p ∣ c ∧ a = c - 2))
    {A B : Type} [AddCommGroup A] [Module (GaloisField p 1) A]
    [AddCommGroup B] [Module (GaloisField p 1) B]
    (ι : (Fin m → ZMod p) ≃+ TensorProduct (GaloisField p 1) A B)
    (hdimA : Module.finrank (GaloisField p 1) A = a)
    (hdimB : Module.finrank (GaloisField p 1) B = 1)
    (hG'_gam : (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map
      (permCongrHom ι.toEquiv).toMonoidHom ≤
        GammaL (GaloisField p 1) (TensorProduct (GaloisField p 1) A B))
    {X : Subgroup (Perm A)} {Xtilde : Subgroup (Perm (TensorProduct (GaloisField p 1) A B))}
    (hXt_le : Xtilde ≤
      (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map (permCongrHom ι.toEquiv).toMonoidHom)
    (hXt_norm : (Xtilde.subgroupOf
      ((Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map
        (permCongrHom ι.toEquiv).toMonoidHom)).Normal)
    (ψ : X →* Xtilde) (hψ_bij : Function.Bijective ψ)
    (hψ_tm : ∀ (g : X) (u : A) (w : B),
      (ψ g : Perm _) (u ⊗ₜ[GaloisField p 1] w) = ((g : Perm A) u) ⊗ₜ[GaloisField p 1] w)
    (φ : X ≃* alternatingGroup (Fin c))
    (eA : A ≃ₗ[GaloisField p 1] DeletedPermModule (GaloisField p 1) c)
    (heA_act : ∀ (g : X) (u : A),
      eA ((g : Perm A) u) = deletedPermLinear (GaloisField p 1) c (φ g : Perm (Fin c)) (eA u)) :
    IsF3AltGalB1 f ℓ := by
  have hma : m = a := by omega
  subst hma
  have hfdeg : f.natDegree = p ^ m := by
    have h1 : Nat.card (Fin f.natDegree) = Nat.card (Fin m → ZMod p) := Nat.card_congr κ
    rw [Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card] at h1
    exact h1
  have hV_left : ∀ v : Fin m → ZMod p, (Equiv.permCongr κ).symm (Equiv.addLeft v) ∈ GalLab f ℓ :=
    fun v => by
      have heq : Equiv.addLeft v = Equiv.addRight v := Perm.ext fun x => add_comm v x
      rw [heq]
      obtain ⟨g, hg, hgx⟩ := hV_tr v
      have : (Equiv.permCongr κ).symm (Equiv.addRight v) = g := by
        rw [← hgx]; exact (Equiv.permCongr κ).symm_apply_apply g
      rwa [this]
  refine ⟨hdeg8, p, m, c, inferInstance, hfdeg, hpos, κ, hκ0, hV_left, ?_⟩
  rw [← stab0_eq_tr_inf_stabilizer κ (GalLab f ℓ)]
  exact isinF3_alt_to_params ha (le_rfl) (mul_one m) hc5 hdim ι hdimA hdimB
    hG'_gam hXt_le hXt_norm ψ hψ_bij hψ_tm φ eA heA_act

lemma isF3AltGalBGe2_of_inF3 {p m : ℕ} [Fact p.Prime] {f : ℤ[X]} {ℓ : Labelling f}
    (hdeg8 : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (κ : Fin f.natDegree ≃ (Fin m → ZMod p)) (hpos : 0 < f.natDegree)
    (hκ0 : κ ⟨0, hpos⟩ = 0)
    (hV_tr : ∀ v : Fin m → ZMod p, Equiv.addRight v ∈ Geometry.tr κ (GalLab f ℓ))
    {a b c : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hba : b ≤ a) (hm : a * b = m) (hc5 : 5 ≤ c)
    (hdim : (¬ p ∣ c ∧ a = c - 1) ∨ (p ∣ c ∧ a = c - 2))
    {A B : Type} [AddCommGroup A] [Module (GaloisField p 1) A]
    [AddCommGroup B] [Module (GaloisField p 1) B]
    (ι : (Fin m → ZMod p) ≃+ TensorProduct (GaloisField p 1) A B)
    (hdimA : Module.finrank (GaloisField p 1) A = a)
    (hdimB : Module.finrank (GaloisField p 1) B = b)
    (hG'_gam : (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map
      (permCongrHom ι.toEquiv).toMonoidHom ≤
        GammaL (GaloisField p 1) (TensorProduct (GaloisField p 1) A B))
    {X : Subgroup (Perm A)} {Xtilde : Subgroup (Perm (TensorProduct (GaloisField p 1) A B))}
    (hXt_le : Xtilde ≤
      (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map (permCongrHom ι.toEquiv).toMonoidHom)
    (hXt_norm : (Xtilde.subgroupOf
      ((Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map
        (permCongrHom ι.toEquiv).toMonoidHom)).Normal)
    (ψ : X →* Xtilde) (hψ_bij : Function.Bijective ψ)
    (hψ_tm : ∀ (g : X) (u : A) (w : B),
      (ψ g : Perm _) (u ⊗ₜ[GaloisField p 1] w) = ((g : Perm A) u) ⊗ₜ[GaloisField p 1] w)
    (φ : X ≃* alternatingGroup (Fin c))
    (eA : A ≃ₗ[GaloisField p 1] DeletedPermModule (GaloisField p 1) c)
    (heA_act : ∀ (g : X) (u : A),
      eA ((g : Perm A) u) = deletedPermLinear (GaloisField p 1) c (φ g : Perm (Fin c)) (eA u)) :
    IsF3AltGalBGe2 f ℓ := by
  subst hm
  have hfdeg : f.natDegree = p ^ (a * b) := by
    have h1 : Nat.card (Fin f.natDegree) = Nat.card (Fin (a * b) → ZMod p) := Nat.card_congr κ
    rw [Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card] at h1
    exact h1
  have hV_left : ∀ v : Fin (a * b) → ZMod p,
      (Equiv.permCongr κ).symm (Equiv.addLeft v) ∈ GalLab f ℓ := fun v => by
    have heq : Equiv.addLeft v = Equiv.addRight v := Perm.ext fun x => add_comm v x
    rw [heq]
    obtain ⟨g, hg, hgx⟩ := hV_tr v
    have : (Equiv.permCongr κ).symm (Equiv.addRight v) = g := by
      rw [← hgx]; exact (Equiv.permCongr κ).symm_apply_apply g
    rwa [this]
  refine ⟨hdeg8, p, a, b, c, inferInstance, hfdeg, hb, hba, hpos, κ, hκ0, hV_left, ?_⟩
  rw [← stab0_eq_tr_inf_stabilizer κ (GalLab f ℓ)]
  exact isinF3_alt_to_params ha (by omega : 1 ≤ b) rfl hc5 hdim ι hdimA hdimB
    hG'_gam hXt_le hXt_norm ψ hψ_bij hψ_tm φ eA heA_act

lemma isF3ClB1_of_inF3 (hPrimLit : PrimitiveLiterature)
    {p m : ℕ} [Fact p.Prime] {f : ℤ[X]} {ℓ : Labelling f}
    (hdeg8 : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (κ : Fin f.natDegree ≃ (Fin m → ZMod p))
    (hV_tr : ∀ v : Fin m → ZMod p, Equiv.addRight v ∈ Geometry.tr κ (GalLab f ℓ))
    {f_ext a : ℕ} (hf : 1 ≤ f_ext) (ha : 3 ≤ a) (hfa : f_ext * (a * 1) = m)
    {A B : Type} [AddCommGroup A] [Module (GaloisField p f_ext) A]
    [AddCommGroup B] [Module (GaloisField p f_ext) B]
    (ι : (Fin m → ZMod p) ≃+ TensorProduct (GaloisField p f_ext) A B)
    (hdimB : Module.finrank (GaloisField p f_ext) B = 1)
    (hG'_gam : (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map
      (permCongrHom ι.toEquiv).toMonoidHom ≤
        GammaL (GaloisField p f_ext) (TensorProduct (GaloisField p f_ext) A B))
    {X : Subgroup (Perm A)} {Xtilde : Subgroup (Perm (TensorProduct (GaloisField p f_ext) A B))}
    (hXt_le : Xtilde ≤
      (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map (permCongrHom ι.toEquiv).toMonoidHom)
    (hXt_norm : (Xtilde.subgroupOf
      ((Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map
        (permCongrHom ι.toEquiv).toMonoidHom)).Normal)
    (ψ : X →* Xtilde) (hψ_bij : Function.Bijective ψ)
    (hψ_tm : ∀ (g : X) (u : A) (w : B),
      (ψ g : Perm _) (u ⊗ₜ[GaloisField p f_ext] w) = ((g : Perm A) u) ⊗ₜ[GaloisField p f_ext] w)
    (eA : A ≃ₗ[GaloisField p f_ext] (Fin a → GaloisField p f_ext))
    (hX_cl : IsClassicalMatrixGroup p f_ext a (X.map (permCongrHom eA.toEquiv).toMonoidHom)) :
    IsKTransitiveGal f 2 ∨ PhaseB_PA_Classical.IsPAAffineQRHFreeB f ℓ ∨ IsF3ClB1Gal f ℓ := by
  obtain ⟨ιA, hdeg, hVTrans, hAGam, hG₀_gam, hXmat_le_G0, hX_norm, hcard⟩ :=
    isinF3_b1_classical_setup κ hV_tr hf ha hfa ι hdimB hG'_gam hXt_le hXt_norm ψ hψ_bij hψ_tm eA
  have hV_trA : ∀ v : Fin a → GaloisField p f_ext, Equiv.addRight v ∈ Geometry.tr ιA (GalLab f ℓ) :=
    fun v => hVTrans ⟨v, rfl⟩
  rcases hX_cl with hSLV | ⟨Bsp, hBa, hBnd, hSp⟩ | ⟨f₀, σ, H, hf_eq, hσ_inv, hσ_ne, hH, hSUV⟩ |
      ⟨Q, hQnd, hOm⟩
  · left
    refine twoTrans_of_affine_trans_nonzero ιA hV_trA fun u v hu hv => ?_
    obtain ⟨g, hg, hgu⟩ := slv_trans_nonzero (by omega : 2 ≤ a) u v hu hv
    have hg0 : g ∈ Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)) := hXmat_le_G0 (hSLV.symm ▸ hg)
    exact ⟨g, (Geometry.stab0_le _ hg0), hg0.2, hgu⟩
  · left
    refine twoTrans_of_affine_trans_nonzero ιA hV_trA fun u v hu hv => ?_
    obtain ⟨g, hg, hgu⟩ := sp_trans_nonzero hBa hBnd u v hu hv
    have hg0 : g ∈ Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)) := hXmat_le_G0 (hSp.symm ▸ hg)
    exact ⟨g, (Geometry.stab0_le _ hg0), hg0.2, hgu⟩
  · subst hf_eq
    have hf0 : 1 ≤ f₀ := by omega
    by_cases ha7 : a ≤ 7
    · exact Or.inr (Or.inl (Or.inl
        (card_le_pow_nine_of_le_seven hf (by omega) ha7 hdeg hG₀_gam hcard)))
    · have hSUV_norm : ∀ g ∈ Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)),
          ∀ x ∈ SUV (GaloisField p (2 * f₀)) (Fin a → GaloisField p (2 * f₀)) H,
            g * x * g⁻¹ ∈ SUV (GaloisField p (2 * f₀)) (Fin a → GaloisField p (2 * f₀)) H := by
        intro g hg x hx
        rw [← hSUV] at hx ⊢
        exact hX_norm g hg x hx
      have hGuv : Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)) ≤
          GammaUV (GaloisField p (2 * f₀)) (Fin a → GaloisField p (2 * f₀)) H := fun g hg =>
        c2_norm_SUV_le_GammaUV hPrimLit.classicalPolarTrans hf0 (by omega : 4 ≤ a)
          σ hσ_inv hσ_ne H hH (hG₀_gam hg) (hSUV_norm g hg)
      by_cases ha13 : a ≤ 13
      · exact Or.inr (Or.inl (Or.inl
          (card_le_pow_nine_of_SUV_le_13 hf0 (by omega) ha13 hdeg hH hGuv hcard)))
      · refine Or.inr (Or.inr ⟨hdeg8, Or.inl ⟨p, f₀, a, inferInstance, hf0, by omega, hdeg,
          σ, H, hσ_inv, hσ_ne, hH, ιA, hVTrans, hAGam, ?_, ?_⟩⟩)
        · rw [← hSUV]
          exact hXmat_le_G0.trans (Geometry.stab0_le _)
        · intro g hg
          exact hGuv hg
  · by_cases ha7 : a ≤ 7
    · exact Or.inr (Or.inl (Or.inl
        (card_le_pow_nine_of_le_seven hf (by omega) ha7 hdeg hG₀_gam hcard)))
    · have hOm_norm : ∀ g ∈ Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)),
          ∀ x ∈ OmegaV (GaloisField p f_ext) (Fin a → GaloisField p f_ext) Q,
            g * x * g⁻¹ ∈ OmegaV (GaloisField p f_ext) (Fin a → GaloisField p f_ext) Q := by
        intro g hg x hx
        rw [← hOm] at hx ⊢
        exact hX_norm g hg x hx
      have hGov : Geometry.stab0 (Geometry.tr ιA (GalLab f ℓ)) ≤
          GammaOV (GaloisField p f_ext) (Fin a → GaloisField p f_ext) Q := fun g hg =>
        norm_OmegaV_le_GammaOV_ge7 hPrimLit.classicalPolarTrans hf (by omega : 7 ≤ a)
          Q hQnd (hG₀_gam hg) (hOm_norm g hg)
      by_cases ha14 : a ≤ 14
      · exact Or.inr (Or.inl (Or.inl
          (card_le_pow_nine_of_OmegaV_le_14 hf (by omega) ha14 hdeg hQnd hGov hcard)))
      · refine Or.inr (Or.inr ⟨hdeg8, Or.inr ⟨p, f_ext, a, inferInstance, hf, by omega, hdeg,
          Q, hQnd, ιA, hVTrans, hAGam, ?_, ?_⟩⟩)
        · rw [← hOm]
          exact hXmat_le_G0.trans (Geometry.stab0_le _)
        · intro g hg
          exact hGov hg

/-! ### `F3.cl b ≥ 2` reduction (`k = 1`, `TensorProduct`, and `Y_B` irreducibility) -/

private def F3ClBGe2WithF (f : ℤ[X]) (ℓ : Labelling f) (p e f₀ f₁ a₀ b : ℕ) [Fact p.Prime] : Prop :=
  ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module (GaloisField p f₀) A)
    (_ : Module (GaloisField p f₁) A)
    (_ : Algebra (GaloisField p f₀) (GaloisField p f₁))
    (_ : IsScalarTower (GaloisField p f₀) (GaloisField p f₁) A)
    (_ : AddCommGroup B) (_ : Module (GaloisField p f₀) B)
    (φ : Fin f.natDegree ≃ (Fin e → ZMod p))
    (ι : (Fin e → ZMod p) ≃+ TensorProduct (GaloisField p f₀) A B),
    Module.finrank (GaloisField p f₁) A = a₀ ∧
    Module.finrank (GaloisField p f₀) B = b ∧
    let G' := (GalLab f ℓ).map (permCongrHom φ).toMonoidHom
    let G₀ := MulAction.stabilizer G' (0 : Fin e → ZMod p)
    let G'' := (G₀.map G'.subtype).map (permCongrHom ι.toEquiv).toMonoidHom
    (∀ v : Fin e → ZMod p, Equiv.addLeft v ∈ G') ∧
    G'' ≤ GammaL (GaloisField p f₀) (TensorProduct (GaloisField p f₀) A B) ∧
    (∀ g ∈ G'', ∃ (σ : GaloisField p f₁ ≃+* GaloisField p f₁)
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm A) (gB : Perm B),
      (∀ c, algebraMap (GaloisField p f₀) (GaloisField p f₁) (σB c) =
        σ (algebraMap (GaloisField p f₀) (GaloisField p f₁) c)) ∧
      (∀ x y, gA (x + y) = gA x + gA y) ∧ (∀ (c : GaloisField p f₁) x, gA (c • x) = σ c • gA x) ∧
      (∀ x y, gB (x + y) = gB x + gB y) ∧ (∀ (c : GaloisField p f₀) x, gB (c • x) = σB c • gB x) ∧
      ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) ∧
    ∃ (Y_B : Subgroup (Perm B)),
      Y_B ≤ GammaL (GaloisField p f₀) B ∧
      (∀ W : Submodule (GaloisField p f₀) B, (∀ y ∈ Y_B, y '' (W : Set B) = (W : Set B)) → W = ⊥ ∨ W = ⊤) ∧
      (∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gB ∈ Y_B ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) ∧
    ∃ (X : Subgroup (Perm A)) (eA : A ≃ₗ[GaloisField p f₁] (Fin a₀ → GaloisField p f₁)),
      IsClassicalMatrixGroup p f₁ a₀ (X.map (permCongrHom eA.toEquiv).toMonoidHom) ∧
      ∃ Xtilde : Subgroup (Perm (TensorProduct (GaloisField p f₀) A B)),
        Xtilde ≤ G'' ∧ (Xtilde.subgroupOf G'').Normal ∧
        ∃ ψ : X →* Xtilde, Function.Bijective ψ ∧
          ∀ (x : X) (u : A) (w : B), (ψ x : Perm _) (u ⊗ₜ[GaloisField p f₀] w) =
            ((x : Perm A) u) ⊗ₜ[GaloisField p f₀] w

lemma isF3ClBGe2Gal_of_inF3 (hPrimLit : PrimitiveLiterature)
    {p m : ℕ} [Fact p.Prime] {f : ℤ[X]} {ℓ : Labelling f}
    (hf_mon : f.Monic) (hf_irr : Irreducible f) (hprim : IsPrimitiveGal f)
    (hAff : IsAffineType (GalLab f ℓ)) (hdeg8 : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (κ : Fin f.natDegree ≃ (Fin m → ZMod p))
    (hV_tr : ∀ v : Fin m → ZMod p, Equiv.addRight v ∈ Geometry.tr κ (GalLab f ℓ))
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ Geometry.stab0 (Geometry.tr κ (GalLab f ℓ)), g '' (W : Set _) = (W : Set _)) →
      W = ⊥ ∨ W = ⊤)
    {f_ext a b : ℕ} (hf : 1 ≤ f_ext) (ha : 3 ≤ a) (hb : 2 ≤ b) (hba : b ≤ a)
    (hm : f_ext * (a * b) = m)
    {A B : Type} [AddCommGroup A] [Module (GaloisField p f_ext) A]
    [AddCommGroup B] [Module (GaloisField p f_ext) B]
    (ι : (Fin m → ZMod p) ≃+ TensorProduct (GaloisField p f_ext) A B)
    (hdimA : Module.finrank (GaloisField p f_ext) A = a)
    (hdimB : Module.finrank (GaloisField p f_ext) B = b)
    (hG'_gam : (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map
      (permCongrHom ι.toEquiv).toMonoidHom ≤
        GammaL (GaloisField p f_ext) (TensorProduct (GaloisField p f_ext) A B))
    {X : Subgroup (Perm A)} {Xtilde : Subgroup (Perm (TensorProduct (GaloisField p f_ext) A B))}
    (hXt_le : Xtilde ≤
      (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map (permCongrHom ι.toEquiv).toMonoidHom)
    (hXt_norm : (Xtilde.subgroupOf
      ((Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map
        (permCongrHom ι.toEquiv).toMonoidHom)).Normal)
    (ψ : X →* Xtilde) (hψ_bij : Function.Bijective ψ)
    (hψ_tm : ∀ (g : X) (u : A) (w : B),
      (ψ g : Perm _) (u ⊗ₜ[GaloisField p f_ext] w) = ((g : Perm A) u) ⊗ₜ[GaloisField p f_ext] w)
    (eA : A ≃ₗ[GaloisField p f_ext] (Fin a → GaloisField p f_ext))
    (hX_cl : IsClassicalMatrixGroup p f_ext a (X.map (permCongrHom eA.toEquiv).toMonoidHom))
    (ha_omega : (¬ ∃ Q : QuadraticForm (GaloisField p f_ext) (Fin a → GaloisField p f_ext),
      (QuadraticMap.polarBilin Q).Nondegenerate ∧
      X.map (permCongrHom eA.toEquiv).toMonoidHom =
        OmegaV (GaloisField p f_ext) (Fin a → GaloisField p f_ext) Q) ∨ 7 ≤ a) :
    IsF3ClBGe2Gal f ℓ := by
  let K := GaloisField p f_ext
  have hfinA : Module.Finite K A := Module.finite_of_finrank_pos (by rw [hdimA]; omega)
  have hfinF : Module.Finite K (Fin a → K) := inferInstance
  letI : Fintype K := Fintype.ofFinite K
  let X_mat := X.map (permCongrHom eA.toEquiv).toMonoidHom
  have hXmat_GL : X_mat ≤ GLV K (Fin a → K) := by
    change X.map (permCongrHom eA.toEquiv).toMonoidHom ≤ GLV K (Fin a → K)
    rcases hX_cl with hSLV | ⟨Bsp, _, _, hSp⟩ | ⟨_, _, _, _, _, _, hSUV⟩ | ⟨Q, _, hOm⟩
    · rw [hSLV]; exact SLV_le_GLV K _
    · rw [hSp]; exact Sp_le_GLV K _ Bsp
    · rw [hSUV.2]; exact fun _ h => SLV_le_GLV K _ h.2
    · rw [hOm]; exact OmegaV_le_GLV K _ Q
  have hX_GL : X ≤ GLV K A := by
    intro x hx
    obtain ⟨L, hL⟩ := hXmat_GL ⟨x, hx, rfl⟩
    refine ⟨eA.trans (L.trans eA.symm), Perm.ext fun u => ?_⟩
    change eA.symm (L (eA u)) = x u
    have hLx : (L : Perm (Fin a → K)) = (permCongrHom eA.toEquiv).toMonoidHom x := hL
    have hpt := congrArg (fun p : Perm (Fin a → K) => p (eA u)) hLx
    change L (eA u) = eA (x (eA.symm (eA u))) at hpt
    rw [eA.symm_apply_apply] at hpt
    exact (congrArg eA.symm hpt).trans (eA.symm_apply_apply _)
  have hXmat_irr : ∀ W' : Submodule K (Fin a → K),
      (∀ x ∈ X_mat, x '' (W' : Set _) = (W' : Set _)) → W' = ⊥ ∨ W' = ⊤ := by
    intro W' hW'
    have hfin_a : 2 ≤ Module.finrank K (Fin a → K) := by rw [Module.finrank_fin_fun]; omega
    rcases hX_cl with hSLV | ⟨Bsp, hBa, hBnd, hSp⟩ | ⟨f₀, σ, H, hf_eq, hσ_inv, hσ_ne, hH, hSUV⟩ |
        ⟨Q, hQnd, hOm⟩
    · exact slv_irreducible hfin_a W' fun x hx => hW' x (by change x ∈ X.map _; rwa [hSLV])
    · exact sp_irreducible hBa hBnd W' fun x hx => hW' x (by change x ∈ X.map _; rwa [hSp])
    · exact suv_irreducible hfin_a hσ_inv hσ_ne hH W' fun x hx => hW' x (by change x ∈ X.map _; rwa [hSUV])
    · have ha7 : 7 ≤ a := by
        rcases ha_omega with hnot | ha7
        · exact absurd ⟨Q, hQnd, hOm⟩ hnot
        · exact ha7
      exact omegaV_irreducible hPrimLit.classicalPolarTrans hf ha7 hQnd W' fun x hx =>
        hW' x (by change x ∈ X.map _; rwa [hOm])
  have hX_irr : ∀ W : Submodule K A, (∀ x ∈ X, x '' (W : Set A) = (W : Set A)) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    let W' : Submodule K (Fin a → K) := W.map eA.toLinearMap
    have hW'_inv : ∀ y ∈ X_mat, y '' (W' : Set _) = (W' : Set _) := by
      rintro _ ⟨x, hx, rfl⟩
      ext v
      simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe, W']
      constructor
      · rintro ⟨_, ⟨u, huW, rfl⟩, rfl⟩
        have hxu : x u ∈ W := by
          have : x u ∈ x '' (W : Set A) := ⟨u, huW, rfl⟩
          rwa [hW x hx] at this
        refine ⟨x u, hxu, ?_⟩
        change eA (x u) = eA (x (eA.symm (eA u)))
        rw [eA.symm_apply_apply]
      · rintro ⟨u, huW, rfl⟩
        have hxu : (x⁻¹ : Perm A) u ∈ W := by
          have : (x⁻¹ : Perm A) u ∈ (x⁻¹ : Perm A) '' (W : Set A) := ⟨u, huW, rfl⟩
          rwa [hW x⁻¹ (X.inv_mem hx)] at this
        refine ⟨eA ((x⁻¹ : Perm A) u), ⟨(x⁻¹ : Perm A) u, hxu, rfl⟩, ?_⟩
        change eA (x (eA.symm (eA ((x⁻¹ : Perm A) u)))) = eA u
        rw [eA.symm_apply_apply, perm_apply_inv_self]
    rcases hXmat_irr W' hW'_inv with hbot | htop
    · left
      rw [Submodule.eq_bot_iff]
      intro u hu
      have : eA u ∈ W' := Submodule.mem_map_of_mem hu
      rw [hbot, Submodule.mem_bot] at this
      exact (LinearEquiv.map_eq_zero_iff eA).1 this
    · right
      rw [Submodule.eq_top_iff']
      intro u
      have : eA u ∈ W' := by rw [htop]; trivial
      obtain ⟨v, hvW, hve⟩ := Submodule.mem_map.1 this
      rwa [eA.injective hve] at hvW
  have hX_cent : ∀ M ∈ GammaL K A, (∀ x ∈ X, M * x = x * M) →
      M ∈ (scalarHom K A).range.map (GammaL K A).subtype := by
    intro M hM hcomm
    let M' := (permCongrHom eA.toEquiv).toMonoidHom M
    have hM' : M' ∈ GammaL K (Fin a → K) := ha_gammaL_congr eA M hM
    have hM'_comm : ∀ y ∈ X_mat, M' * y = y * M' := by
      rintro _ ⟨x, hx, rfl⟩
      rw [← map_mul, ← map_mul, hcomm x hx]
    have hfin_a : Module.finrank (GaloisField p f_ext) (Fin a → GaloisField p f_ext) = a :=
      Module.finrank_fin_fun (GaloisField p f_ext)
    have hfin_a' : Module.finrank K (Fin a → K) = a := hfin_a
    have hcent' : M' ∈ (scalarHom K (Fin a → K)).range.map (GammaL K (Fin a → K)).subtype := by
      rcases hX_cl with hSLV | ⟨Bsp, hBa, hBnd, hSp⟩ | ⟨_, σ, H, _, hσ_inv, hσ_ne, hH, hSUV⟩ |
          ⟨Q, hQnd, hOm⟩
      · exact centralizer_SLV_le_scalars (by omega) hM' fun y hy =>
          hM'_comm y (by change y ∈ X.map _; rwa [hSLV])
      · exact centralizer_Sp_le_scalars hBa hBnd (by omega) hM' fun y hy =>
          hM'_comm y (by change y ∈ X.map _; rwa [hSp])
      · exact centralizer_SUV_le_scalars (by omega) hσ_inv hσ_ne hH hM' fun y hy =>
          hM'_comm y (by change y ∈ X.map _; rwa [hSUV])
      · have ha7 : 7 ≤ a := by
          rcases ha_omega with hnot | ha7
          · exact absurd ⟨Q, hQnd, hOm⟩ hnot
          · exact ha7
        exact centralizer_OmegaV_le_scalars (by omega) hQnd hM' fun y hy =>
          hM'_comm y (by change y ∈ X.map _; rwa [hOm])
    obtain ⟨g_gam, ⟨u, hu⟩, hg_eq⟩ := hcent'
    have hM_eq : M = (scalarHom K A u : Perm A) := Perm.ext fun v => by
      have h1 := congrArg (fun p : Perm (Fin a → K) => p (eA v)) (congrArg Subtype.val hu)
      have h2 := congrArg (fun p : Perm (Fin a → K) => p (eA v)) hg_eq
      have hM'v : M' (eA v) = eA (M v) := by
        change eA (M (eA.symm (eA v))) = eA (M v)
        rw [eA.symm_apply_apply]
      have hsc : (scalarHom K (Fin a → K) u : Perm (Fin a → K)) (eA v) = u • eA v := rfl
      have hpt : eA (M v) = u • eA v := hM'v.symm.trans (h2.symm.trans (h1.symm.trans hsc))
      have hscA : (scalarHom K A u : Perm A) v = (u : K) • v := rfl
      rw [hscA]
      apply eA.injective
      rw [eA.map_smul, hpt]; rfl
    exact ⟨⟨M, hM⟩, ⟨u, Subtype.ext hM_eq.symm⟩, rfl⟩
  let G' := (GalLab f ℓ).map (permCongrHom κ).toMonoidHom
  let G₀ := MulAction.stabilizer G' (0 : Fin m → ZMod p)
  let G'' := (G₀.map G'.subtype).map (permCongrHom ι.toEquiv).toMonoidHom
  have hG0_eq : G₀.map G'.subtype = Geometry.stab0 (Geometry.tr κ (GalLab f ℓ)) := by
    ext g
    simp only [G₀, G', Geometry.stab0, Subgroup.mem_map, MulAction.mem_stabilizer_iff,
      Subgroup.coe_subtype]
    constructor
    · rintro ⟨⟨x, hx⟩, hx0, rfl⟩; exact ⟨hx, hx0⟩
    · rintro ⟨hg, h0⟩; exact ⟨⟨g, hg⟩, h0, rfl⟩
  have hG''_eq : G'' =
      (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))).map (permCongrHom ι.toEquiv).toMonoidHom := by
    dsimp only [G'']; rw [hG0_eq]
  have hG''_gam : G'' ≤ GammaL K (TensorProduct K A B) := by rw [hG''_eq]; exact hG'_gam
  have hXt_le'' : Xtilde ≤ G'' := by rw [hG''_eq]; exact hXt_le
  have hXt_norm'' : (Xtilde.subgroupOf G'').Normal := by rw [hG''_eq]; exact hXt_norm
  have hsplit : ∀ g ∈ G'', ∃ (σ : K ≃+* K) (gA : Perm A) (gB : Perm B),
      (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : K) u, gA (c • u) = σ c • gA u) ∧
      (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : K) w, gB (c • w) = σ c • gB w) ∧
      ∀ u w, g (u ⊗ₜ[K] w) = gA u ⊗ₜ[K] gB w := fun g hg =>
    tensor_split_of_normalizes (by omega) (by omega) hdimA hdimB hG''_gam hX_GL hX_irr hX_cent
      hXt_le'' hXt_norm'' ψ hψ_bij hψ_tm hg
  let Y_B : Subgroup (Perm B) :=
    { carrier := {gB | gB ∈ GammaL K B ∧ ∃ (g : Perm _), g ∈ G'' ∧ ∃ (gA : Perm A),
        ∀ u w, g (u ⊗ₜ[K] w) = gA u ⊗ₜ[K] gB w}
      one_mem' := ⟨(GammaL K B).one_mem, 1, G''.one_mem, 1, fun _ _ => rfl⟩
      mul_mem' := by
        rintro _ _ ⟨h1g, g₁, hg₁, gA₁, hs1⟩ ⟨h2g, g₂, hg₂, gA₂, hs2⟩
        refine ⟨(GammaL K B).mul_mem h1g h2g, g₁ * g₂, G''.mul_mem hg₁ hg₂, gA₁ * gA₂, fun u w => ?_⟩
        rw [Perm.mul_apply, hs2, hs1]; rfl
      inv_mem' := by
        rintro gB ⟨hgB, g, hg, gA, hs⟩
        refine ⟨(GammaL K B).inv_mem hgB, g⁻¹, G''.inv_mem hg, gA⁻¹, fun u w => ?_⟩
        apply g.injective
        rw [perm_apply_inv_self, hs (gA⁻¹ u) (gB⁻¹ w), perm_apply_inv_self, perm_apply_inv_self] }
  have hYB_gam : Y_B ≤ GammaL K B := fun _ h => h.1
  have hYB_cov : ∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gB ∈ Y_B ∧
      ∀ u w, g (u ⊗ₜ[K] w) = gA u ⊗ₜ[K] gB w := fun g hg => by
    obtain ⟨σ, gA, gB, _, _, hb_add, hb_smul, htm⟩ := hsplit g hg
    exact ⟨gA, gB, ⟨⟨σ, hb_add, hb_smul⟩, g, hg, gA, htm⟩, htm⟩
  have hYB_irr : ∀ W : Submodule K B, (∀ y ∈ Y_B, y '' (W : Set B) = (W : Set B)) →
      W = ⊥ ∨ W = ⊤ := by
    intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · by_cases htop : W = ⊤
      · exact Or.inr htop
      · exfalso
        obtain ⟨w₀, hw₀W, hw₀_nz⟩ : ∃ w₀ ∈ W, w₀ ≠ 0 := by
          by_contra h; push Not at h; exact hbot ((Submodule.eq_bot_iff W).2 h)
        obtain ⟨w₁, hw₁_not⟩ : ∃ w₁ : B, w₁ ∉ W := by
          by_contra h; push Not at h; exact htop (Submodule.eq_top_iff'.2 h)
        let basA := Module.finBasisOfFinrankEq K A hdimA
        let u₀ : A := basA ⟨0, by omega⟩
        have hu₀ : u₀ ≠ 0 := basA.ne_zero ⟨0, by omega⟩
        let W_ten : Submodule K (TensorProduct K A B) :=
          Submodule.span K {z : TensorProduct K A B | ∃ u : A, ∃ w ∈ W, z = u ⊗ₜ[K] w}
        let W_V : Submodule (ZMod p) (Fin m → ZMod p) :=
          { carrier := ι.symm '' (W_ten : Set (TensorProduct K A B))
            zero_mem' := ⟨0, W_ten.zero_mem, map_zero ι.symm⟩
            add_mem' := by
              rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
              exact ⟨x + y, W_ten.add_mem hx hy, map_add ι.symm x y⟩
            smul_mem' := by
              rintro r _ ⟨x, hx, rfl⟩
              refine ⟨r.val • x, W_ten.nsmul_mem hx r.val, ?_⟩
              rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] }
        have hWV_inv : ∀ g ∈ Geometry.stab0 (Geometry.tr κ (GalLab f ℓ)),
            g '' (W_V : Set _) = (W_V : Set _) := by
          have hsub_inv : ∀ g ∈ Geometry.stab0 (Geometry.tr κ (GalLab f ℓ)),
              ∀ v ∈ W_V, g v ∈ W_V := by
            rintro g hg _ ⟨z, hz, rfl⟩
            let gT := (permCongrHom ι.toEquiv).toMonoidHom g
            have hgT : gT ∈ G'' := by rw [hG''_eq]; exact ⟨g, hg, rfl⟩
            have hinv_eq : g (ι.symm z) = ι.symm (gT z) := by
              change g (ι.symm z) = ι.symm (ι (g (ι.symm z)))
              rw [ι.symm_apply_apply]
            rw [hinv_eq]
            refine ⟨gT z, ?_, rfl⟩
            obtain ⟨σ, hgT_add, hgT_smul⟩ := hG''_gam hgT
            obtain ⟨gA, gB, hgB_YB, htm⟩ := hYB_cov gT hgT
            let Tpre : Submodule K (TensorProduct K A B) :=
              { carrier := {x | gT x ∈ W_ten}
                zero_mem' := by
                  have hg0 : gT 0 = 0 := add_left_cancel (a := gT 0)
                    (by rw [add_zero]; exact (hgT_add 0 0).symm.trans (by rw [add_zero]))
                  change gT 0 ∈ W_ten
                  rw [hg0]; exact W_ten.zero_mem
                add_mem' := fun {x y} hx hy => by
                  change gT (x + y) ∈ W_ten
                  rw [hgT_add]; exact W_ten.add_mem hx hy
                smul_mem' := fun c {x} hx => by
                  change gT (c • x) ∈ W_ten
                  rw [hgT_smul]; exact W_ten.smul_mem _ hx }
            have hgen : {z : TensorProduct K A B | ∃ u : A, ∃ w ∈ W, z = u ⊗ₜ[K] w} ⊆ (Tpre : Set _) := by
              rintro _ ⟨u, w, hw, rfl⟩
              change gT (u ⊗ₜ[K] w) ∈ W_ten
              rw [htm]
              have hgw : gB w ∈ W := by
                have : gB w ∈ gB '' (W : Set B) := ⟨w, hw, rfl⟩
                rwa [hW gB hgB_YB] at this
              exact Submodule.subset_span ⟨gA u, gB w, hgw, rfl⟩
            have hle : W_ten ≤ Tpre := Submodule.span_le.2 hgen
            exact hle hz
          intro g hg
          ext v
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hsub_inv g hg x hx
          · intro hv
            refine ⟨g⁻¹ v, hsub_inv g⁻¹ ((Geometry.stab0 _).inv_mem hg) v hv, ?_⟩
            exact perm_apply_inv_self g v
        rcases hIrr W_V hWV_inv with hVbot | hVtop
        · have hz_ten : u₀ ⊗ₜ[K] w₀ ∈ W_ten := Submodule.subset_span ⟨u₀, w₀, hw₀W, rfl⟩
          have hz_V : ι.symm (u₀ ⊗ₜ[K] w₀) ∈ W_V := ⟨_, hz_ten, rfl⟩
          rw [hVbot, Submodule.mem_bot] at hz_V
          have h0 : u₀ ⊗ₜ[K] w₀ = 0 := (ι.symm.map_eq_zero_iff).1 hz_V
          exact tensor_tmul_ne_zero hu₀ hw₀_nz h0
        · have hz_V : ι.symm (u₀ ⊗ₜ[K] w₁) ∈ W_V := by rw [hVtop]; trivial
          obtain ⟨z, hz_ten, hz_eq⟩ := hz_V
          have hzw : z = u₀ ⊗ₜ[K] w₁ := ι.symm.injective hz_eq
          subst hzw
          obtain ⟨ξ, hξw₁, hξ_ker⟩ := Submodule.exists_le_ker_of_notMem hw₁_not
          let φproj := haTensorProj (A := A) ξ
          have hker_gen : W_ten ≤ LinearMap.ker φproj := Submodule.span_le.2 (by
            rintro _ ⟨u, w, hw, rfl⟩
            rw [SetLike.mem_coe, LinearMap.mem_ker, haTensorProj_tmul]
            have h0 : ξ w = 0 := LinearMap.mem_ker.1 (hξ_ker hw)
            rw [h0, zero_smul])
          have h0 : φproj (u₀ ⊗ₜ[K] w₁) = 0 := LinearMap.mem_ker.1 (hker_gen hz_ten)
          rw [haTensorProj_tmul] at h0
          have hu0_eq : u₀ = 0 := by
            calc u₀ = ((ξ w₁)⁻¹ * ξ w₁) • u₀ := by rw [inv_mul_cancel₀ hξw₁, one_smul]
              _ = (ξ w₁)⁻¹ • (ξ w₁ • u₀) := by rw [smul_smul]
              _ = 0 := by rw [h0, smul_zero]
          exact hu₀ hu0_eq
  have hmain : F3ClBGe2WithF f ℓ p m f_ext f_ext a b := by
    refine ⟨A, B, inferInstance, inferInstance, inferInstance, Algebra.id K, inferInstance,
      inferInstance, inferInstance, κ, ι, hdimA, hdimB, ?_, hG''_gam, ?_,
      Y_B, hYB_gam, hYB_irr, hYB_cov, X, eA, hX_cl, Xtilde, hXt_le'', hXt_norm'',
      ψ, hψ_bij, hψ_tm⟩
    · intro v
      have heq : Equiv.addLeft v = Equiv.addRight v := Perm.ext fun x => add_comm v x
      rw [heq]; exact hV_tr v
    · intro g hg
      obtain ⟨σ, gA, gB, haA, hsA, haB, hsB, htm⟩ := hsplit g hg
      exact ⟨σ, σ, gA, gB, fun _ => rfl, haA, hsA, haB, hsB, htm⟩
  have hfdeg : f.natDegree = p ^ m := by
    have h1 : Nat.card (Fin f.natDegree) = Nat.card (Fin m → ZMod p) := Nat.card_congr κ
    rw [Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card] at h1
    exact h1
  refine ⟨hf_mon, hf_irr, hprim, hAff, hdeg8, p, m, inferInstance, f_ext, 1, a, b,
    hf, le_rfl, hb, by omega, hfdeg, by rw [Nat.one_mul, ← hm, mul_assoc], ?_⟩
  have hcast : ∀ {e₁ e₂ : ℕ}, e₁ = e₂ →
      F3ClBGe2WithF f ℓ p m f_ext e₁ a b → F3ClBGe2WithF f ℓ p m f_ext e₂ a b := by
    rintro e₁ _ rfl h; exact h
  exact hcast (Nat.one_mul f_ext).symm hmain

/-! ### Full `HA` coverage theorem up to the exact remaining `HA` boundary -/

/-- Explicit residual within `IsAffineType ∧ IsPrimitiveGal` not yet closed by QRH-free
`paAffineHAProg` (`|G| ≤ n^9`), `2`-transitive `IsKTransitiveGal f 2`, `F3.alt` (`B1`/`BGe2`),
or `F3.cl` (`B1`/`BGe2`):
1. `C₂` linearly imprimitive affine groups with `|G| > n^9` (closed by `C₂` component branch
   once integrated in `Coverage.lean`),
2. `IsInF3` tensor asymmetry `a < b`,
3. `F3.cl` `OmegaV` tensor cases with `2 ≤ b ≤ a ≤ 6` (`Omega_4^+`, `Ω_{5,6}` below `7 ≤ a`). -/
def OpenHAResidual (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsAffineType (GalLab f ℓ) ∧ f.natDegree ^ 9 < Nat.card (GalLab f ℓ) ∧
  ∃ (p m : ℕ) (_ : Fact p.Prime) (κ : Fin f.natDegree ≃ (Fin m → ZMod p)),
    let G₀ := Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨
    (∃ (f_ext a b : ℕ), 1 ≤ f_ext ∧ 3 ≤ a ∧ 1 ≤ b ∧ f_ext * (a * b) = m ∧ a < b) ∨
    (∃ (f_ext a b : ℕ), 1 ≤ f_ext ∧ 2 ≤ b ∧ b ≤ a ∧ a ≤ 6 ∧ f_ext * (a * b) = m)

theorem residualHA_covered_or_open (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} (ℓ : Labelling f) (hprim : IsPrimitiveGal f) (hn : 1 ≤ f.natDegree)
    (hAff : IsAffineType (GalLab f ℓ)) (hf_mon : f.Monic) (hf_irr : Irreducible f) :
    PhaseB_PA_Classical.IsPAAffineQRHFreeB f ℓ ∨
    IsKTransitiveGal f 2 ∨
    IsF3AltGalB1 f ℓ ∨
    IsF3AltGalBGe2 f ℓ ∨
    IsF3ClB1Gal f ℓ ∨
    IsF3ClBGe2Gal f ℓ ∨
    OpenHAResidual f ℓ := by
  by_cases hle9 : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9
  · exact Or.inl (Or.inl hle9)
  have hdeg9 : f.natDegree ^ 9 < Nat.card (GalLab f ℓ) := lt_of_not_ge hle9
  have hdeg8 : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hn (by decide)) hdeg9
  have hpos : 0 < f.natDegree := hn
  have hpp : IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) := (isPrimitiveGal_iff ℓ).1 hprim
  obtain ⟨p, hp, m, κ, hκ0, hGL, hadd, hEq⟩ :=
    Geometry.affine_coords' (GalLab f ℓ) hAff ⟨0, hpos⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    have hcard1 : Fintype.card (Fin f.natDegree) = 1 := by
      have h1 := Fintype.card_congr κ
      simpa using h1
    have hdeg1 : f.natDegree = 1 := by simpa [Fintype.card_fin] using hcard1
    have hle1 : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9 := by
      have hc : Nat.card (GalLab f ℓ) ≤ f.natDegree.factorial := by
        calc Nat.card (GalLab f ℓ) ≤ Nat.card (Perm (Fin f.natDegree)) :=
              Subgroup.card_le_card_group _
          _ = f.natDegree.factorial := by
              rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hc' : Nat.card (GalLab f ℓ) ≤ 1 := by simpa [hdeg1] using hc
      calc Nat.card (GalLab f ℓ) ≤ 1 := hc'
        _ = f.natDegree ^ 9 := by rw [hdeg1]; norm_num
    exact hle9 hle1
  have hV_tr := affine_trans_of_coords hpp κ hadd hEq
  have hIrr := irreducible_stab0_of_affine hpp κ hadd hEq
  have hfdeg_pow : f.natDegree = p ^ m := by
    have h1 : Nat.card (Fin f.natDegree) = Nat.card (Fin m → ZMod p) := Nat.card_congr κ
    rw [Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card] at h1
    exact h1
  rcases fha_prime_of_aschbacher hPrimLit p m (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ)))
      hm_pos hGL hIrr with hsmall | hC2 | hF3
  · have hle9 : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9 := by
      calc Nat.card (GalLab f ℓ)
          ≤ p ^ m * Nat.card (Geometry.stab0 (Geometry.tr κ (GalLab f ℓ))) :=
            card_le_pow_mul_stab0 (G := GalLab f ℓ) κ
        _ ≤ p ^ m * (p ^ m) ^ 8 := Nat.mul_le_mul_left _ hsmall
        _ = (p ^ m) ^ 9 := by ring
        _ = f.natDegree ^ 9 := by rw [hfdeg_pow]
    exact Or.inl (Or.inl hle9)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hAff, hdeg9, p, m, hp, κ, Or.inl hC2⟩)))))
  · obtain ⟨f_ext, a, b, hf, ha, hb, hfa, A, B, _, _, _, _, ι, hdimA, hdimB,
      hGt_gam, X, ⟨Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩, hbranch⟩ := hF3
    rcases hbranch with ⟨eA, hX_cl⟩ | ⟨rfl, c, hc5, hdim, φ, eA, heA_act⟩
    · by_cases hb1 : b = 1
      · subst hb1
        rcases isF3ClB1_of_inF3 hPrimLit hdeg8 κ hV_tr hf ha hfa ι hdimB hGt_gam hXt_le hXt_norm
            ψ hψ_bij hψ_tm eA hX_cl with h2 | hpa | hb1c
        · exact Or.inr (Or.inl h2)
        · exact Or.inl hpa
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb1c))))
      · have hb2 : 2 ≤ b := by omega
        by_cases hba : b ≤ a
        · by_cases ha_omega : (¬ ∃ Q : QuadraticForm (GaloisField p f_ext) (Fin a → GaloisField p f_ext),
              (QuadraticMap.polarBilin Q).Nondegenerate ∧
              X.map (permCongrHom eA.toEquiv).toMonoidHom =
                OmegaV (GaloisField p f_ext) (Fin a → GaloisField p f_ext) Q) ∨ 7 ≤ a
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (isF3ClBGe2Gal_of_inF3 hPrimLit hf_mon hf_irr hprim hAff hdeg8 κ hV_tr hIrr
                hf ha hb2 hba hfa ι hdimA hdimB hGt_gam hXt_le hXt_norm ψ hψ_bij hψ_tm eA hX_cl
                ha_omega))))))
          · have ha6 : a ≤ 6 := by
              by_contra h7
              exact ha_omega (Or.inr (by omega))
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hAff, hdeg9, p, m, hp, κ, Or.inr (Or.inr ⟨f_ext, a, b, hf, hb2, hba, ha6, hfa⟩)⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hAff, hdeg9, p, m, hp, κ, Or.inr (Or.inl ⟨f_ext, a, b, hf, ha, hb, hfa, by omega⟩)⟩)))))
    · by_cases hb1 : b = 1
      · subst hb1
        exact Or.inr (Or.inr (Or.inl
          (isF3AltGalB1_of_inF3 hdeg8 κ hpos hκ0 hV_tr ha (by simpa using hfa) hc5 hdim ι hdimA hdimB
            hGt_gam hXt_le hXt_norm ψ hψ_bij hψ_tm φ eA heA_act)))
      · have hb2 : 2 ≤ b := by omega
        by_cases hba : b ≤ a
        · have hfa' : a * b = m := by simpa using hfa
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (isF3AltGalBGe2_of_inF3 hdeg8 κ hpos hκ0 hV_tr ha hb2 hba hfa' hc5 hdim ι hdimA hdimB
              hGt_gam hXt_le hXt_norm ψ hψ_bij hψ_tm φ eA heA_act))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hAff, hdeg9, p, m, hp, κ, Or.inr (Or.inl ⟨1, a, b, le_rfl, ha, hb, hfa, by omega⟩)⟩)))))

end GaloisGroups.E2E.Primitive.Main

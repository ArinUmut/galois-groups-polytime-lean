import Mathlib
import GaloisGroups.E2E.Interface.ClassicalDefs

/-!
# Orders of the classical groups (WP-5, plan §3.3; inventory D.1, D.10, D.20)

The groups are those of `E2E.Interface.ClassicalDefs`, as subgroups of `Perm V`.

* `card_GLV`: `|GL_d(q)| = ∏_{i<d} (q^d - q^i)`, from Mathlib's `Matrix.card_GL_field`.
* `card_SLV_mul`: `|SL_d(q)| (q - 1) = |GL_d(q)|` for `d ≥ 1`.
* `card_ringAut`: a finite field `K` of characteristic `p` has exactly `[K : 𝔽_p]` automorphisms.
* `gammaSigma`: the homomorphism `ΓL(V) → Aut K`, `g ↦ σ_g`, with kernel `GL(V)`
  (`mem_ker_gammaSigma`); `card_GammaL`: `|ΓL_d(q)| = |GL_d(q)| · e` for `q = p^e`, `d ≥ 1`.
-/

noncomputable section

namespace GaloisGroups.E2E

open Equiv

open scoped LinearAlgebra.Projectivization

/-! ### `GL` and `SL` -/

section GLSL

variable (K : Type*) [Field K]

theorem card_GLV_eq_card (V : Type*) [AddCommGroup V] [Module K V] :
    Nat.card (GLV K V) = Nat.card (V ≃ₗ[K] V) :=
  (Nat.card_congr (MonoidHom.ofInjective (linearToPerm_injective K V)).toEquiv).symm

theorem card_SLV_eq_card (V : Type*) [AddCommGroup V] [Module K V] :
    Nat.card (SLV K V) = Nat.card (SpecialLinearGroup K V) := by
  rw [SLV, ← Nat.card_congr (Subgroup.equivMapOfInjective _ _ (linearToPerm_injective K V)).toEquiv]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by simp [MonoidHom.mem_ker])

variable [Fintype K]

/-- `GL(K^d)` (as linear automorphisms) is the matrix group `GL_d(K)`. -/
def linEquivGL (d : ℕ) : ((Fin d → K) ≃ₗ[K] (Fin d → K)) ≃* Matrix.GeneralLinearGroup (Fin d) K :=
  ((Matrix.GeneralLinearGroup.toLin).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin d → K))).symm

theorem card_linearEquiv (d : ℕ) :
    Nat.card ((Fin d → K) ≃ₗ[K] (Fin d → K)) =
      ∏ i : Fin d, (Fintype.card K ^ d - Fintype.card K ^ (i : ℕ)) := by
  rw [Nat.card_congr (linEquivGL K d).toEquiv, Matrix.card_GL_field]

/-- **Order of `GL_d(q)`.** -/
theorem card_GLV (d : ℕ) :
    Nat.card (GLV K (Fin d → K)) = ∏ i : Fin d, (Fintype.card K ^ d - Fintype.card K ^ (i : ℕ)) := by
  rw [card_GLV_eq_card, card_linearEquiv]

/-- **Order of `SL_d(q)`**: `|SL_d(q)| · (q - 1) = |GL_d(q)|`. -/
theorem card_SLV_mul (d : ℕ) [NeZero d] :
    Nat.card (SLV K (Fin d → K)) * (Fintype.card K - 1) = Nat.card (GLV K (Fin d → K)) := by
  rw [card_SLV_eq_card, card_GLV_eq_card,
    ← Nat.card_congr (Matrix.SpecialLinearGroup.toLin'_equiv (n := Fin d) (R := K)).toEquiv,
    Nat.card_congr (linEquivGL K d).toEquiv, ← Matrix.card_SL_mul_card_units, Nat.card_units,
    Nat.card_eq_fintype_card (α := K)]

end GLSL

/-! ### Field automorphisms -/

section RingAut

variable (K : Type*) [Field K] [Finite K]

/-- Ring automorphisms of a field of characteristic `p` are `𝔽_p`-algebra automorphisms. -/
def ringAutEquivAlgEquiv (p : ℕ) [Algebra (ZMod p) K] :
    RingAut K ≃ (K ≃ₐ[ZMod p] K) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ) fun x => by
    have : (σ : K →+* K).comp (algebraMap (ZMod p) K) = algebraMap (ZMod p) K :=
      Subsingleton.elim _ _
    exact RingHom.congr_fun this x
  invFun f := f.toRingEquiv
  left_inv σ := RingEquiv.ext fun _ => rfl
  right_inv f := AlgEquiv.ext fun _ => rfl

/-- **Number of field automorphisms**: `|Aut 𝔽_q| = e` for `q = p^e`. -/
theorem card_ringAut (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    Nat.card (RingAut K) = Module.finrank (ZMod p) K := by
  rw [Nat.card_congr (ringAutEquivAlgEquiv K p), IsGalois.card_aut_eq_finrank]

theorem card_ringAut_galoisField (p : ℕ) [Fact p.Prime] {e : ℕ} (he : e ≠ 0) :
    Nat.card (RingAut (GaloisField p e)) = e := by
  rw [card_ringAut _ p, GaloisField.finrank p he]

end RingAut

/-! ### The field automorphism of a semilinear map -/

section Sigma

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The automorphism `σ` of a semilinear bijection is unique when `V ≠ 0`. -/
theorem sigma_unique [Nontrivial V] {g : Perm V} {σ τ : K ≃+* K}
    (hσ : ∀ (c : K) x, g (c • x) = σ c • g x) (hτ : ∀ (c : K) x, g (c • x) = τ c • g x) :
    σ = τ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  have hgv : g (g.symm w) ≠ 0 := by rwa [apply_symm_apply]
  ext c
  exact smul_left_injective K hgv ((hσ c _).symm.trans (hτ c _))

variable (K V)

/-- The automorphism attached to an element of `ΓL(V)`. -/
def sigmaOf (g : GammaL K V) : RingAut K := Classical.choose g.2

theorem sigmaOf_spec (g : GammaL K V) :
    (∀ x y, (g : Perm V) (x + y) = (g : Perm V) x + (g : Perm V) y) ∧
      ∀ (c : K) x, (g : Perm V) (c • x) = sigmaOf K V g c • (g : Perm V) x :=
  Classical.choose_spec g.2

/-- The homomorphism `ΓL(V) → Aut K`, `g ↦ σ_g`. -/
def gammaSigma [Nontrivial V] : GammaL K V →* RingAut K where
  toFun := sigmaOf K V
  map_one' := (sigma_unique (sigmaOf_spec K V 1).2 fun _ _ => rfl).trans rfl
  map_mul' g h := by
    refine sigma_unique (sigmaOf_spec K V (g * h)).2 fun c x => ?_
    change (g : Perm V) ((h : Perm V) (c • x)) =
      (sigmaOf K V g * sigmaOf K V h) c • (g : Perm V) ((h : Perm V) x)
    rw [(sigmaOf_spec K V h).2, (sigmaOf_spec K V g).2]
    rfl

variable {K V}

theorem gammaSigma_spec [Nontrivial V] (g : GammaL K V) (c : K) (x : V) :
    (g : Perm V) (c • x) = gammaSigma K V g c • (g : Perm V) x :=
  (sigmaOf_spec K V g).2 c x

theorem GammaL_map_add (g : GammaL K V) (x y : V) :
    (g : Perm V) (x + y) = (g : Perm V) x + (g : Perm V) y :=
  (sigmaOf_spec K V g).1 x y

/-- A semilinear bijection with trivial automorphism is linear. -/
def linearOfGammaL (g : GammaL K V) (h : ∀ (c : K) x, (g : Perm V) (c • x) = c • (g : Perm V) x) :
    V ≃ₗ[K] V where
  toFun := g
  invFun := (g : Perm V).symm
  map_add' := GammaL_map_add g
  map_smul' := h
  left_inv := (g : Perm V).left_inv
  right_inv := (g : Perm V).right_inv

/-- The kernel of `g ↦ σ_g` is `GL(V)`. -/
theorem mem_ker_gammaSigma [Nontrivial V] (g : GammaL K V) :
    g ∈ (gammaSigma K V).ker ↔ (g : Perm V) ∈ GLV K V := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h1
    refine ⟨linearOfGammaL g fun c x => ?_, rfl⟩
    rw [gammaSigma_spec, h1]
    rfl
  · rintro ⟨L, hL⟩
    refine sigma_unique (gammaSigma_spec g) fun c x => ?_
    rw [← hL]
    exact L.map_smul c x

theorem ker_gammaSigma [Nontrivial V] :
    (gammaSigma K V).ker = (GLV K V).subgroupOf (GammaL K V) := by
  ext g
  rw [mem_ker_gammaSigma, Subgroup.mem_subgroupOf]

/-- `|ΓL(V)| = |GL(V)| · |σ(ΓL(V))|`. -/
theorem card_GammaL_eq_mul [Nontrivial V] [Finite (Perm V)] :
    Nat.card (GammaL K V) = Nat.card (GLV K V) * Nat.card (gammaSigma K V).range := by
  rw [← Subgroup.card_mul_index (gammaSigma K V).ker, Subgroup.index_ker, ker_gammaSigma,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (GLV_le_GammaL K V)).toEquiv]

/-- Coordinatewise application of a field automorphism, an element of `ΓL(K^d)`. -/
def coordAut (d : ℕ) (σ : RingAut K) : Perm (Fin d → K) where
  toFun x i := σ (x i)
  invFun x i := σ.symm (x i)
  left_inv x := funext fun i => σ.symm_apply_apply (x i)
  right_inv x := funext fun i => σ.apply_symm_apply (x i)

theorem coordAut_mem (d : ℕ) (σ : RingAut K) : coordAut d σ ∈ GammaL K (Fin d → K) :=
  ⟨σ, fun x y => funext fun i => map_add σ (x i) (y i),
    fun c x => funext fun i => map_mul σ c (x i)⟩

theorem gammaSigma_surjective (d : ℕ) [NeZero d] :
    Function.Surjective (gammaSigma K (Fin d → K)) := by
  intro σ
  refine ⟨⟨coordAut d σ, coordAut_mem d σ⟩, sigma_unique (gammaSigma_spec _) fun c x => ?_⟩
  exact funext fun i => map_mul σ c (x i)

/-- **Order of `ΓL_d(q)`**: `|ΓL_d(q)| = |GL_d(q)| · |Aut 𝔽_q|`, `d ≥ 1`. -/
theorem card_GammaL [Fintype K] (d : ℕ) [NeZero d] :
    Nat.card (GammaL K (Fin d → K)) = Nat.card (GLV K (Fin d → K)) * Nat.card (RingAut K) := by
  rw [card_GammaL_eq_mul, MonoidHom.range_eq_top.2 (gammaSigma_surjective d), Subgroup.card_top]

end Sigma

/-! ### A counting lemma -/

/-- If `N ≤ A` lies in the kernel of `f`, then `|f(A)| · |N| ≤ |A|`. -/
theorem card_map_mul_le {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H)
    (A N : Subgroup G) (hN : N ≤ A) (hNf : N ≤ f.ker) :
    Nat.card (A.map f) * Nat.card N ≤ Nat.card A := by
  have e : (f.comp A.subtype).range = A.map f := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← e, ← Subgroup.index_ker, mul_comm, ← Subgroup.card_mul_index (f.comp A.subtype).ker]
  refine Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
    (fun n : N => (⟨⟨n, hN n.2⟩, by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact hNf n.2⟩ : (f.comp A.subtype).ker)) fun a b h => ?_)
  have := congrArg (fun x : (f.comp A.subtype).ker => ((x : A) : G)) h
  exact Subtype.ext this

/-! ### The action on projective points -/

section Projective

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]

theorem GammaL_apply_ne_zero (g : GammaL K V) {v : V} (hv : v ≠ 0) : (g : Perm V) v ≠ 0 := by
  intro h
  apply hv
  apply (g : Perm V).injective
  rw [h, GammaL_map_zero K V g.2]

/-- The semilinear map underlying `g ∈ ΓL(V)`. -/
def gammaSemilinear (g : GammaL K V) : V →ₛₗ[(gammaSigma K V g : K →+* K)] V where
  toFun := g
  map_add' := GammaL_map_add g
  map_smul' := gammaSigma_spec g

theorem gammaSemilinear_injective (g : GammaL K V) : Function.Injective (gammaSemilinear g) :=
  (g : Perm V).injective

/-- The permutation of `ℙ K V` induced by `g ∈ ΓL(V)`: `[v] ↦ [g v]`. -/
def projPerm (g : GammaL K V) : Perm (ℙ K V) where
  toFun := Projectivization.map (gammaSemilinear g) (gammaSemilinear_injective g)
  invFun := Projectivization.map (gammaSemilinear g⁻¹) (gammaSemilinear_injective g⁻¹)
  left_inv p := Projectivization.ind (fun v hv => by
    rw [Projectivization.map_mk, Projectivization.map_mk]
    exact mk_congr _ _ (perm_inv_apply_self (g : Perm V) v)) p
  right_inv p := Projectivization.ind (fun v hv => by
    rw [Projectivization.map_mk, Projectivization.map_mk]
    exact mk_congr _ _ (perm_apply_inv_self (g : Perm V) v)) p

theorem projPerm_mk (g : GammaL K V) (v : V) (hv : v ≠ 0) (hv' : (g : Perm V) v ≠ 0) :
    projPerm g (Projectivization.mk K v hv) = Projectivization.mk K ((g : Perm V) v) hv' :=
  rfl

variable (K V)

/-- The action of `ΓL(V)` on `ℙ K V`. -/
def projHom : GammaL K V →* Perm (ℙ K V) where
  toFun := projPerm
  map_one' := Equiv.ext fun p => Projectivization.ind (fun _ _ => rfl) p
  map_mul' _ _ := Equiv.ext fun p => Projectivization.ind (fun _ _ => rfl) p

variable {K V}

/-- The group induced on points by `S ≤ ΓL(V)` is the image of `S` under `projHom`. -/
theorem projImage_eq_map (S : Subgroup (Perm V)) (hS : S ≤ GammaL K V)
    (h0 : ∀ g ∈ S, g 0 = 0) :
    projImage K V S h0 = (S.subgroupOf (GammaL K V)).map (projHom K V) := by
  ext π
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨⟨g, hS hg⟩, hg, Equiv.ext fun p => Projectivization.ind (fun v hv => ?_) p⟩
    obtain ⟨hv', e⟩ := h v hv
    rw [e]
    rfl
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, fun v hv => ⟨GammaL_apply_ne_zero g hv, rfl⟩⟩

theorem PGammaL_eq_range : PGammaL K V = (projHom K V).range :=
  (projImage_eq_map (K := K) (V := V) (GammaL K V) le_rfl _).trans (by
    rw [Subgroup.subgroupOf_self, ← MonoidHom.range_eq_map])

theorem PGL_eq_map :
    PGL K V = ((GLV K V).subgroupOf (GammaL K V)).map (projHom K V) :=
  projImage_eq_map (K := K) (V := V) _ (GLV_le_GammaL K V) _

theorem PSL_eq_map :
    PSL K V = ((SLV K V).subgroupOf (GammaL K V)).map (projHom K V) :=
  projImage_eq_map (K := K) (V := V) _ ((SLV_le_GLV K V).trans (GLV_le_GammaL K V)) _

variable (K V)

/-- The scalar maps `x ↦ c x`, `c ∈ K^×`, inside `ΓL(V)`. -/
def scalarHom : Kˣ →* GammaL K V where
  toFun c := ⟨linearToPerm K V (LinearEquiv.smulOfUnit c), GLV_le_GammaL K V ⟨_, rfl⟩⟩
  map_one' := Subtype.ext (Equiv.ext fun x => one_smul Kˣ x)
  map_mul' c c' := Subtype.ext (Equiv.ext fun x => mul_smul c c' x)

variable {K V}

theorem scalarHom_apply (c : Kˣ) (x : V) : ((scalarHom K V c : GammaL K V) : Perm V) x = c • x :=
  rfl

theorem scalarHom_mem_GLV (c : Kˣ) : ((scalarHom K V c : GammaL K V) : Perm V) ∈ GLV K V :=
  ⟨_, rfl⟩

theorem det_smulOfUnit [Module.Finite K V] (c : Kˣ) :
    (LinearEquiv.det (LinearEquiv.smulOfUnit c : V ≃ₗ[K] V) : K) = (c : K) ^ Module.finrank K V := by
  have hlin : ((LinearEquiv.smulOfUnit c : V ≃ₗ[K] V) : V →ₗ[K] V) = (c : K) • LinearMap.id :=
    LinearMap.ext fun _ => rfl
  rw [LinearEquiv.coe_det, hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]

theorem scalarHom_mem_SLV_iff [Module.Finite K V] (c : Kˣ) :
    ((scalarHom K V c : GammaL K V) : Perm V) ∈ SLV K V ↔ (c : K) ^ Module.finrank K V = 1 := by
  constructor
  · rintro ⟨L, hL, he⟩
    have hL' : L = LinearEquiv.smulOfUnit c := linearToPerm_injective K V he
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hL'] at hL
    rw [← det_smulOfUnit, hL, Units.val_one]
  · intro h
    refine ⟨LinearEquiv.smulOfUnit c, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← Units.val_inj, det_smulOfUnit, h, Units.val_one]

theorem scalarHom_injective : Function.Injective (scalarHom K V) := by
  intro c c' h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have := congrArg (fun g : GammaL K V => (g : Perm V) v) h
  simp only [scalarHom_apply] at this
  exact Units.ext (smul_left_injective K hv this)

theorem projHom_scalarHom (c : Kˣ) : projHom K V (scalarHom K V c) = 1 :=
  Equiv.ext fun p => Projectivization.ind (fun v hv => by
    change Projectivization.mk K (c • v) (GammaL_apply_ne_zero (scalarHom K V c) hv) =
      Projectivization.mk K v hv
    exact (Projectivization.mk_eq_mk_iff K (c • v) v _ hv).2 ⟨c, rfl⟩) p

theorem scalars_le_ker : (scalarHom K V).range ≤ (projHom K V).ker := by
  rintro _ ⟨c, rfl⟩
  exact projHom_scalarHom c

theorem card_scalars [Finite K] : Nat.card (scalarHom K V).range = Nat.card K - 1 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective
    (scalarHom_injective : Function.Injective (scalarHom K V))).toEquiv, Nat.card_units]

/-- `|PΓL(V)| · (q - 1) ≤ |ΓL(V)|`: the scalars act trivially on points. -/
theorem card_PGammaL_mul_le [Finite K] [Finite V] :
    Nat.card (PGammaL K V) * (Nat.card K - 1) ≤ Nat.card (GammaL K V) := by
  have := card_map_mul_le (projHom K V) ⊤ (scalarHom K V).range le_top scalars_le_ker
  rwa [← MonoidHom.range_eq_map, ← PGammaL_eq_range, card_scalars, Subgroup.card_top] at this

/-- `|PGL(V)| · (q - 1) ≤ |GL(V)|`. -/
theorem card_PGL_mul_le [Finite K] [Finite V] :
    Nat.card (PGL K V) * (Nat.card K - 1) ≤ Nat.card (GLV K V) := by
  have := card_map_mul_le (projHom K V) ((GLV K V).subgroupOf (GammaL K V)) (scalarHom K V).range
    (by rintro _ ⟨c, rfl⟩; exact scalarHom_mem_GLV c) scalars_le_ker
  rwa [← PGL_eq_map, card_scalars,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (GLV_le_GammaL K V)).toEquiv] at this

end Projective

/-! ### Orders of the projective groups over `𝔽_q` -/

section ProjectiveOrders

variable (K : Type*) [Field K] [Fintype K]

/-- **`|PΓL_d(q)|`**: `|PΓL_d(q)| · (q - 1) ≤ ∏_{i<d} (q^d - q^i) · |Aut 𝔽_q|`, `d ≥ 1`. -/
theorem card_PGammaL_mul_le_prod (d : ℕ) [NeZero d] :
    Nat.card (PGammaL K (Fin d → K)) * (Fintype.card K - 1) ≤
      (∏ i : Fin d, (Fintype.card K ^ d - Fintype.card K ^ (i : ℕ))) * Nat.card (RingAut K) := by
  have := card_PGammaL_mul_le (K := K) (V := Fin d → K)
  rwa [Nat.card_eq_fintype_card (α := K), card_GammaL, card_GLV] at this

/-- **`|PΓL_2(q)| ≤ (q + 1) q (q - 1) e`** (used in Proposition 4.1 and 4.5). -/
theorem card_PGammaL_two_le :
    Nat.card (PGammaL K (Fin 2 → K)) ≤
      (Fintype.card K + 1) * Fintype.card K * (Fintype.card K - 1) * Nat.card (RingAut K) := by
  have h := card_PGammaL_mul_le_prod K 2
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [Fin.prod_univ_two] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  have e : (Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) =
      ((Fintype.card K + 1) * Fintype.card K * (Fintype.card K - 1)) * (Fintype.card K - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, Fintype.card K = r + 1 := ⟨Fintype.card K - 1, by omega⟩
    rw [hr]
    have h1 : (r + 1) ^ 2 - 1 = r * (r + 2) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring
    have h2 : (r + 1) ^ 2 - (r + 1) = (r + 1) * r := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring
    rw [h1, h2, Nat.add_sub_cancel]
    ring
  rw [e, mul_right_comm] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

end ProjectiveOrders

/-! ### Affine groups -/

section Affine

variable {V : Type*} [AddCommGroup V]

/-- The affine map `x ↦ g x + b`. -/
def affPerm (g : Perm V) (b : V) : Perm V := Equiv.addRight b * g

@[simp] theorem affPerm_apply (g : Perm V) (b x : V) : affPerm g b x = g x + b := rfl

/-- **Order of an affine group**: `|{x ↦ g x + b : g ∈ S, b ∈ V}| = |S| · |V|`. -/
theorem card_affineImage (S : Subgroup (Perm V)) (hadd : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) :
    Nat.card (affineImage S hadd) = Nat.card S * Nat.card V := by
  have h0 : ∀ g ∈ S, g 0 = 0 := fun g hg => by
    have := hadd g hg 0 0
    rw [add_zero] at this
    exact add_eq_left.1 this.symm
  let Φ : S × V → affineImage S hadd := fun p =>
    ⟨affPerm p.1 p.2, p.1, p.1.2, p.2, fun _ => rfl⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨g, b⟩ ⟨g', b'⟩ h
      have h' := congrArg (fun π : affineImage S hadd => (π : Perm V)) h
      simp only [Φ] at h'
      have hb : b = b' := by
        have := congrArg (fun π : Perm V => π 0) h'
        simpa [h0 _ g.2, h0 _ g'.2] using this
      subst hb
      refine Prod.ext (Subtype.ext (Equiv.ext fun x => ?_)) rfl
      have := congrArg (fun π : Perm V => π x) h'
      simpa using this
    · rintro ⟨π, g, hg, b, hπ⟩
      exact ⟨(⟨g, hg⟩, b), Subtype.ext (Equiv.ext fun x => (hπ x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), Nat.card_prod]

variable (K : Type*) [Field K] [Module K V]

theorem card_AGL : Nat.card (AGL K V) = Nat.card (GLV K V) * Nat.card V :=
  card_affineImage _ _

theorem card_ASL : Nat.card (ASL K V) = Nat.card (SLV K V) * Nat.card V :=
  card_affineImage _ _

theorem card_AGammaL : Nat.card (AGammaL K V) = Nat.card (GammaL K V) * Nat.card V :=
  card_affineImage _ _

end Affine

/-! ### A fiber-counting lemma -/

/-- If `Φ a = Φ b` forces `a⁻¹ b ∈ H`, then `|G| ≤ |H| · |X|`. -/
theorem card_le_card_mul_of_fiber {G X : Type*} [Group G] [Finite G] [Finite X] (H : Subgroup G)
    (Φ : G → X) (hΦ : ∀ a b, Φ a = Φ b → a⁻¹ * b ∈ H) :
    Nat.card G ≤ Nat.card H * Nat.card X := by
  classical
  let r : X → G := Function.invFun Φ
  have hr : ∀ g, Φ (r (Φ g)) = Φ g := fun g => Function.invFun_eq ⟨g, rfl⟩
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun g => ((⟨(r (Φ g))⁻¹ * g, hΦ _ _ (hr g)⟩ : H), Φ g)) fun a b h => ?_
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have := congrArg Subtype.val h1
  simp only at this
  rw [h2] at this
  exact mul_left_cancel this

/-! ### Semilinear similitudes -/

section Symplectic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem GammaSp_le_GammaL (B : LinearMap.BilinForm K V) : GammaSp K V B ≤ GammaL K V := by
  rintro g ⟨σ, -, -, ha, hs, -⟩
  exact ⟨σ, ha, hs⟩

/-- The multiplier of `g ∈ ΓSp(V, B)`, stated with the automorphism `σ_g` of `gammaSigma`. -/
theorem GammaSp_spec [Nontrivial V] (B : LinearMap.BilinForm K V) {g : Perm V}
    (hg : g ∈ GammaSp K V B) :
    ∃ c : K, c ≠ 0 ∧
      ∀ x y, B (g x) (g y) = c * gammaSigma K V ⟨g, GammaSp_le_GammaL B hg⟩ (B x y) := by
  obtain ⟨σ, c, hc, ha, hs, hb⟩ := id hg
  have : σ = gammaSigma K V ⟨g, GammaSp_le_GammaL B hg⟩ :=
    sigma_unique hs (gammaSigma_spec (⟨g, GammaSp_le_GammaL B hg⟩ : GammaL K V))
  exact ⟨c, hc, fun x y => by rw [hb, this]⟩

/-- **`|ΓSp(V, B)| ≤ |Sp(V, B)| · (q - 1) · |Aut 𝔽_q|`**. -/
theorem card_GammaSp_le [Finite K] [Finite V] [Nontrivial V] (B : LinearMap.BilinForm K V) :
    Nat.card (GammaSp K V B) ≤ Nat.card (Sp K V B) * (Nat.card K - 1) * Nat.card (RingAut K) := by
  classical
  have : Finite (RingAut K) := Finite.of_injective (fun σ : RingAut K => (σ : K ≃ K))
    fun a b h => RingEquiv.ext fun x => congrArg (fun e : K ≃ K => e x) h
  let σ : GammaSp K V B → RingAut K := fun g =>
    gammaSigma K V ⟨g, GammaSp_le_GammaL B g.2⟩
  let c : GammaSp K V B → Kˣ := fun g =>
    Units.mk0 (Classical.choose (GammaSp_spec B g.2)) (Classical.choose_spec (GammaSp_spec B g.2)).1
  have hc : ∀ g : GammaSp K V B, ∀ x y, B ((g : Perm V) x) ((g : Perm V) y) =
      (c g : K) * σ g (B x y) := fun g =>
    (Classical.choose_spec (GammaSp_spec B g.2)).2
  have key := card_le_card_mul_of_fiber ((Sp K V B).subgroupOf (GammaSp K V B))
    (fun g => (σ g, c g)) fun a b hab => by
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h1, h2⟩ := hab
      let a' : GammaL K V := ⟨a, GammaSp_le_GammaL B a.2⟩
      let b' : GammaL K V := ⟨b, GammaSp_le_GammaL B b.2⟩
      have hk : a'⁻¹ * b' ∈ (gammaSigma K V).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv]
        change (σ a)⁻¹ * σ b = 1
        rw [h1, inv_mul_cancel]
      obtain ⟨L, hL⟩ := (mem_ker_gammaSigma _).1 hk
      rw [Subgroup.mem_subgroupOf]
      refine ⟨L, fun x y => ?_, hL⟩
      have hb' : ∀ z, (b : Perm V) z = (a : Perm V) (L z) := fun z => by
        have := congrArg (fun π : Perm V => π z) hL
        change (L : V → V) z = ((a : Perm V)⁻¹ * (b : Perm V)) z at this
        rw [this, Perm.mul_apply, perm_apply_inv_self]
      have e1 := hc b x y
      rw [hb', hb', hc a, ← h1, ← h2] at e1
      exact (σ a).injective (mul_left_cancel₀ (c a).ne_zero e1)
  rw [Nat.card_prod] at key
  have hSp : Nat.card ((Sp K V B).subgroupOf (GammaSp K V B)) ≤ Nat.card (Sp K V B) :=
    Nat.card_le_card_of_injective (fun x => (⟨x.1.1, x.2⟩ : Sp K V B))
      fun x y h => by
        have h2 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h2)
  calc Nat.card (GammaSp K V B)
      ≤ Nat.card ((Sp K V B).subgroupOf (GammaSp K V B)) *
          (Nat.card (RingAut K) * Nat.card Kˣ) := key
    _ ≤ Nat.card (Sp K V B) * (Nat.card (RingAut K) * Nat.card Kˣ) := Nat.mul_le_mul_right _ hSp
    _ = Nat.card (Sp K V B) * (Nat.card K - 1) * Nat.card (RingAut K) := by
      rw [Nat.card_units]; ring

end Symplectic

/-! ### The kernel of the action on points, and `|PSL_d(q)|` -/

/-- `|f(A)| · |A ∩ ker f| = |A|`. -/
theorem card_map_mul_card_inf_ker {G H : Type*} [Group G] [Group H] (f : G →* H)
    (A : Subgroup G) : Nat.card (A.map f) * Nat.card (A ⊓ f.ker : Subgroup G) = Nat.card A := by
  have e : (f.comp A.subtype).range = A.map f := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have ek : (f.comp A.subtype).ker ≃ (A ⊓ f.ker : Subgroup G) :=
    { toFun := fun x => ⟨((x : A) : G), Subgroup.mem_inf.2 ⟨(x : A).2, x.2⟩⟩
      invFun := fun y => ⟨⟨y, (Subgroup.mem_inf.1 y.2).1⟩, (Subgroup.mem_inf.1 y.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e, ← Subgroup.index_ker, ← Nat.card_congr ek, mul_comm,
    Subgroup.card_mul_index (f.comp A.subtype).ker]

section Kernel

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]

/-- A linear automorphism fixing every point of `ℙ K V` is a scalar. -/
theorem eq_scalar_of_forall_mk_eq [Module.Free K V] (L : V ≃ₗ[K] V)
    (h : ∀ (v : V) (hv : v ≠ 0), ∃ a : Kˣ, a • v = L v) : ∃ c : Kˣ, ∀ x, L x = c • x := by
  obtain ⟨a, ha⟩ := (L : V →ₗ[K] V).exists_eq_smul_id_of_forall_notLinearIndependent fun v hli => by
    by_cases hv : v = 0
    · exact hli.ne_zero 0 (by simp [hv])
    · obtain ⟨b, hb⟩ := h v hv
      have := (LinearIndependent.pair_iff.1 hli) (b : K) (-1) (by
        simp only [neg_one_smul, LinearEquiv.coe_coe, ← hb, Units.smul_def, add_neg_cancel])
      exact one_ne_zero (neg_eq_zero.1 this.2)
  have hL : ∀ x, L x = a • x := fun x => by
    have := LinearMap.congr_fun ha x
    simpa using this
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    apply L.injective
    rw [hL, zero_smul, map_zero]
  exact ⟨Units.mk0 a ha0, fun x => hL x⟩

/-- The elements of `SL(V)` acting trivially on `ℙ K V` are the scalars `c` with `c^d = 1`. -/
theorem SLV_inf_ker_projHom [Module.Free K V] [Module.Finite K V] :
    ((SLV K V).subgroupOf (GammaL K V) ⊓ (projHom K V).ker : Subgroup (GammaL K V)) =
      (rootsOfUnity (Module.finrank K V) K).map (scalarHom K V) := by
  ext g
  rw [Subgroup.mem_inf, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
  constructor
  · rintro ⟨hSL, hker⟩
    obtain ⟨L, hL, he⟩ := hSL
    have hpt : ∀ (v : V) (hv : v ≠ 0), ∃ a : Kˣ, a • v = L v := fun v hv => by
      have := congrArg (fun π : Perm (ℙ K V) => π (Projectivization.mk K v hv)) hker
      change Projectivization.mk K ((g : Perm V) v) (GammaL_apply_ne_zero g hv) =
        Projectivization.mk K v hv at this
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 this.symm
      exact ⟨a⁻¹, (inv_smul_eq_iff.2 ha.symm).trans (congrArg (fun π : Perm V => π v) he.symm)⟩
    obtain ⟨c, hc⟩ := eq_scalar_of_forall_mk_eq L hpt
    have hg : g = scalarHom K V c :=
      Subtype.ext (Equiv.ext fun x => by rw [← he]; exact hc x)
    refine ⟨c, ?_, hg.symm⟩
    rw [SetLike.mem_coe, mem_rootsOfUnity', ← (scalarHom_mem_SLV_iff c)]
    rw [← hg]
    exact ⟨L, hL, he⟩
  · rintro ⟨c, hc, rfl⟩
    rw [SetLike.mem_coe, mem_rootsOfUnity'] at hc
    exact ⟨(scalarHom_mem_SLV_iff c).2 hc, projHom_scalarHom c⟩

/-- `|PSL(V)| · |μ_d(K)| = |SL(V)|`, `d = dim V`. -/
theorem card_PSL_mul_rootsOfUnity [Module.Free K V] [Module.Finite K V] :
    Nat.card (PSL K V) * Nat.card (rootsOfUnity (Module.finrank K V) K) = Nat.card (SLV K V) := by
  have h := card_map_mul_card_inf_ker (projHom K V) ((SLV K V).subgroupOf (GammaL K V))
  rw [← PSL_eq_map, SLV_inf_ker_projHom,
    Nat.card_congr (Subgroup.equivMapOfInjective _ _ scalarHom_injective).toEquiv.symm,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      ((SLV_le_GLV K V).trans (GLV_le_GammaL K V))).toEquiv] at h
  exact h

end Kernel

/-- In a finite field with `q` elements, `|μ_d| = gcd(d, q - 1)` for `d ≥ 1`. -/
theorem card_rootsOfUnity_finiteField {K : Type*} [Field K] [Fintype K] (d : ℕ) (hd : 1 ≤ d) :
    Nat.card (rootsOfUnity d K) = Nat.gcd d (Fintype.card K - 1) := by
  classical
  set m := Nat.gcd d (Fintype.card K - 1)
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hunits : Nat.card Kˣ = Fintype.card K - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
  have htop : rootsOfUnity (Fintype.card K - 1) K = ⊤ := by
    ext x
    simp only [Subgroup.mem_top, iff_true, mem_rootsOfUnity]
    rw [← hunits]
    exact pow_card_eq_one'
  have he : rootsOfUnity d K = rootsOfUnity m K := by
    rw [← rootsOfUnity_inf_rootsOfUnity, htop, inf_top_eq]
  have hm0 : m ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have : NeZero m := ⟨hm0⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hmd : m ∣ orderOf g := by rw [hg, hunits]; exact Nat.gcd_dvd_right _ _
  have hord : orderOf (g ^ (orderOf g / m)) = m :=
    orderOf_pow_orderOf_div (by rw [hg, hunits]; omega) hmd
  have hprim : IsPrimitiveRoot (g ^ (orderOf g / m)) m := by
    have := IsPrimitiveRoot.orderOf (g ^ (orderOf g / m))
    rwa [hord] at this
  rw [he, hprim.card_rootsOfUnity']

/-! ### The orders in the form of the WP-0 contract `ClassicalOrders` -/

section GaloisFieldOrders

variable (p : ℕ) [Fact p.Prime] (e : ℕ)

theorem fintype_card_galoisField (he : e ≠ 0) [Fintype (GaloisField p e)] :
    Fintype.card (GaloisField p e) = p ^ e := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]

/-- **`|PSL_d(q)| · (q - 1) · gcd(d, q - 1) = |GL_d(q)|`.** -/
theorem card_PSL_mul {K : Type*} [Field K] [Fintype K] (d : ℕ) [NeZero d] :
    Nat.card (PSL K (Fin d → K)) * ((Fintype.card K - 1) * Nat.gcd d (Fintype.card K - 1)) =
      Nat.card (GLV K (Fin d → K)) := by
  have h := card_PSL_mul_rootsOfUnity (K := K) (V := Fin d → K)
  rw [Module.finrank_fin_fun, card_rootsOfUnity_finiteField d (NeZero.one_le)] at h
  rw [← card_SLV_mul K d, ← h]
  ring

/-- **The contract `ClassicalOrders`** (`GL`, `PSL`, `PΓL` over `GaloisField p e`). -/
theorem classicalOrders_proof (he : 1 ≤ e) (d : ℕ) (hd : 1 ≤ d) :
    Nat.card (GLV (GaloisField p e) (Fin d → GaloisField p e)) =
        ∏ i ∈ Finset.range d, ((p ^ e) ^ d - (p ^ e) ^ i) ∧
    Nat.card (PSL (GaloisField p e) (Fin d → GaloisField p e)) *
        ((p ^ e - 1) * Nat.gcd d (p ^ e - 1)) =
        ∏ i ∈ Finset.range d, ((p ^ e) ^ d - (p ^ e) ^ i) ∧
    Nat.card (PGammaL (GaloisField p e) (Fin d → GaloisField p e)) * (p ^ e - 1) ≤
        e * ∏ i ∈ Finset.range d, ((p ^ e) ^ d - (p ^ e) ^ i) := by
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have : NeZero d := ⟨by omega⟩
  have hq := fintype_card_galoisField p e (by omega)
  have hGL : Nat.card (GLV (GaloisField p e) (Fin d → GaloisField p e)) =
      ∏ i ∈ Finset.range d, ((p ^ e) ^ d - (p ^ e) ^ i) := by
    rw [card_GLV, hq, Fin.prod_univ_eq_prod_range (fun i => (p ^ e) ^ d - (p ^ e) ^ i) d]
  refine ⟨hGL, ?_, ?_⟩
  · rw [← hGL, ← card_PSL_mul, hq]
  · have h := card_PGammaL_mul_le_prod (GaloisField p e) d
    rw [card_ringAut_galoisField p (by omega : e ≠ 0), hq,
      Fin.prod_univ_eq_prod_range (fun i => (p ^ e) ^ d - (p ^ e) ^ i) d] at h
    rwa [mul_comm e]

end GaloisFieldOrders

end GaloisGroups.E2E

end

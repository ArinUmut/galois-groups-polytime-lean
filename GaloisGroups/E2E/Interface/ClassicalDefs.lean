import Mathlib
import GaloisGroups.JohnsonOrbital
import GaloisGroups.ProductPrimitive
import GaloisGroups.A3Correct

/-!
# Permutation groups used by the interface (plan §3.3, `ClassicalDefs`)

Definitions only, with the closure proofs that make them subgroups; sanity checks are in
`Sanity.lean`.

* `IsGiant G`: `A_Ω ≤ G`.
* Product action (§2.3 of the paper): `productGroup H r ≤ Perm (Fin r → Δ)` is `H ≀ S_r` in product
  action, in the repository's product form `g z (τ l) = σ l (z l)` (`productForm_mul`,
  `productForm_inv` of `JohnsonOrbital`); `baseGroup H r = H^r`; `wreathProd Δ r = Sym(Δ) ≀ S_r`.
* `KSet m k`, `ksetHom`: `S_m` acting on the `k`-subsets of `[m]` (the vertex type of the repository's
  `johnsonGraph`).
* `IsCameron G m k r` (Definition 2.6): for some bijection of the points with `Δ_{m,k}^r`,
  `A_m^r ≤ G ≤ S_m ≀ S_r` in product action, with `1 ≤ k`, `2k < m`, `1 ≤ r`, `(k, r) ≠ (1, 1)`.
* Classical groups as permutation groups of `V` (a vector space over a field `K`) and of the
  projective space `ℙ K V`: `GLV`, `SLV` (images of `V ≃ₗ[K] V` and of its determinant-one part),
  `GammaL` (additive bijections semilinear for a field automorphism), `Sp B` (isometries of a
  bilinear form), `GammaSp B` (semilinear similitudes); `projImage S` (the induced group on points)
  with `PGL`, `PSL`, `PGammaL`; `affineImage S` (translations composed with `S`) with `AGL`,
  `ASL`, `AGammaL`.
* Family (Q): for `B : V → V → 𝔽₂`, `QFormsOver B` (forms `Q` with polarization `B`), `OmegaEps B d ε`
  (those with `2^{2d-1} + ε 2^{d-1}` zeros) and `spOmega B d ε`, the action of `Sp(V,B)` on
  `Ω^ε` by `Q ↦ Q ∘ g⁻¹`; `stdSympF2 d`, the standard alternating form on `𝔽₂^d × 𝔽₂^d`.
-/

noncomputable section

namespace GaloisGroups.E2E

open Equiv GaloisGroups

open scoped LinearAlgebra.Projectivization

/-! ### Giants -/

/-- `G` contains the alternating group of its point set. -/
def IsGiant {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)) : Prop :=
  alternatingGroup Ω ≤ G

/-! ### Product action -/

section Product

variable {Δ : Type*}

/-- `H ≀ S_r` in product action on `Δ^r`: the permutations `g` of product form
`g z (τ l) = σ l (z l)` with all `σ l ∈ H`. -/
def productGroup (H : Subgroup (Perm Δ)) (r : ℕ) : Subgroup (Perm (Fin r → Δ)) where
  carrier := {g | ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm Δ, (∀ l, σ l ∈ H) ∧
    ∀ z l, g z (τ l) = σ l (z l)}
  one_mem' := ⟨1, 1, fun _ => H.one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨τ₁, σ₁, hσ₁, h₁⟩ ⟨τ₂, σ₂, hσ₂, h₂⟩
    exact ⟨τ₁ * τ₂, fun l => σ₁ (τ₂ l) * σ₂ l, fun l => H.mul_mem (hσ₁ _) (hσ₂ _),
      productForm_mul h₁ h₂⟩
  inv_mem' := by
    rintro g ⟨τ, σ, hσ, h⟩
    exact ⟨τ⁻¹, fun l => (σ (τ⁻¹ l))⁻¹, fun l => H.inv_mem (hσ _), productForm_inv h⟩

theorem mem_productGroup {H : Subgroup (Perm Δ)} {r : ℕ} {g : Perm (Fin r → Δ)} :
    g ∈ productGroup H r ↔ ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm Δ, (∀ l, σ l ∈ H) ∧
      ∀ z l, g z (τ l) = σ l (z l) := Iff.rfl

/-- `Sym(Δ) ≀ S_r` in product action. -/
abbrev wreathProd (Δ : Type*) (r : ℕ) : Subgroup (Perm (Fin r → Δ)) :=
  productGroup (⊤ : Subgroup (Perm Δ)) r

/-- Membership in `Sym(Δ) ≀ S_r` is the repository's product form (the hypothesis `hprod` of
`top_transitive_of_isPreprimitive`). -/
theorem mem_wreathProd {r : ℕ} {g : Perm (Fin r → Δ)} :
    g ∈ wreathProd Δ r ↔ ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm Δ, ∀ z l, g z (τ l) = σ l (z l) :=
  ⟨fun ⟨τ, σ, _, h⟩ => ⟨τ, σ, h⟩, fun ⟨τ, σ, h⟩ => ⟨τ, σ, fun _ => Subgroup.mem_top _, h⟩⟩

/-- The base group homomorphism `(σ_l)_l ↦ baseElt σ`, acting coordinatewise. -/
def baseHom (Δ : Type*) (r : ℕ) : (Fin r → Perm Δ) →* Perm (Fin r → Δ) where
  toFun := baseElt
  map_one' := Equiv.ext fun _ => funext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => funext fun _ => rfl

@[simp] theorem baseHom_apply (r : ℕ) (σ : Fin r → Perm Δ) (z : Fin r → Δ) (l : Fin r) :
    baseHom Δ r σ z l = σ l (z l) := rfl

/-- The base group `H^r`. -/
def baseGroup (H : Subgroup (Perm Δ)) (r : ℕ) : Subgroup (Perm (Fin r → Δ)) :=
  (Subgroup.pi Set.univ fun _ => H).map (baseHom Δ r)

theorem mem_baseGroup {H : Subgroup (Perm Δ)} {r : ℕ} {g : Perm (Fin r → Δ)} :
    g ∈ baseGroup H r ↔ ∃ σ : Fin r → Perm Δ, (∀ l, σ l ∈ H) ∧ baseHom Δ r σ = g := by
  simp [baseGroup, Subgroup.mem_pi]

theorem baseGroup_le_productGroup (H : Subgroup (Perm Δ)) (r : ℕ) :
    baseGroup H r ≤ productGroup H r := by
  intro g hg
  obtain ⟨σ, hσ, rfl⟩ := mem_baseGroup.1 hg
  exact ⟨1, σ, hσ, fun _ _ => rfl⟩

theorem productGroup_mono {H H' : Subgroup (Perm Δ)} (h : H ≤ H') (r : ℕ) :
    productGroup H r ≤ productGroup H' r := by
  rintro g ⟨τ, σ, hσ, hg⟩
  exact ⟨τ, σ, fun l => h (hσ l), hg⟩

end Product

/-! ### `k`-subsets and Cameron groups -/

section Cameron

variable (α : Type*)

/-- The `k`-subsets of `[m]`, the points of `Δ_{m,k}` (and the vertices of `johnsonGraph`). -/
abbrev KSet (m k : ℕ) : Type := {S : Finset (Fin m) // S.card = k}

/-- A permutation of `α` acting on `k`-subsets by images. -/
def ksetPerm (k : ℕ) (σ : Perm α) : Perm {S : Finset α // S.card = k} where
  toFun S := ⟨S.1.map σ.toEmbedding, by rw [Finset.card_map]; exact S.2⟩
  invFun S := ⟨S.1.map σ.symm.toEmbedding, by rw [Finset.card_map]; exact S.2⟩
  left_inv S := Subtype.ext (Finset.ext fun x => by simp)
  right_inv S := Subtype.ext (Finset.ext fun x => by simp)

/-- The action of `Sym(α)` on `k`-subsets. -/
def ksetHom (k : ℕ) : Perm α →* Perm {S : Finset α // S.card = k} where
  toFun := ksetPerm α k
  map_one' := Equiv.ext fun S => Subtype.ext (Finset.ext fun x => by simp [ksetPerm, ← Perm.inv_def])
  map_mul' σ τ := Equiv.ext fun S => Subtype.ext (Finset.ext fun x => by
    simp [ksetPerm, ← Perm.inv_def, mul_inv_rev, Perm.mul_apply])

@[simp] theorem ksetHom_apply_val (k : ℕ) (σ : Perm α) (S : {S : Finset α // S.card = k}) :
    (ksetHom α k σ S).1 = S.1.map σ.toEmbedding := rfl

/-- `S_m ≀ S_r` acting in product action on `Δ_{m,k}^r`. -/
def cameronTop (m k r : ℕ) : Subgroup (Perm (Fin r → KSet m k)) :=
  productGroup (ksetHom (Fin m) k).range r

/-- `A_m^r` acting on `Δ_{m,k}^r`. -/
def cameronBase (m k r : ℕ) : Subgroup (Perm (Fin r → KSet m k)) :=
  baseGroup ((alternatingGroup (Fin m)).map (ksetHom (Fin m) k)) r

/-- **Definition 2.6.** `G` is a Cameron group of type `(m, k, r)`: for some identification
`e` of the points with `Δ_{m,k}^r`, `A_m^r ≤ G ≤ S_m ≀ S_r` in product action, with `1 ≤ k`,
`2k < m` (so `m ≥ 3`), `1 ≤ r` and `(k, r) ≠ (1, 1)`. -/
def IsCameron {Ω : Type*} (G : Subgroup (Perm Ω)) (m k r : ℕ) : Prop :=
  1 ≤ k ∧ 2 * k < m ∧ 1 ≤ r ∧ (k, r) ≠ (1, 1) ∧
    ∃ e : Ω ≃ (Fin r → KSet m k),
      cameronBase m k r ≤ G.map (Equiv.permCongrHom e).toMonoidHom ∧
        G.map (Equiv.permCongrHom e).toMonoidHom ≤ cameronTop m k r

/-- `G` is a Cameron group of some type. -/
def IsCameronGroup {Ω : Type*} (G : Subgroup (Perm Ω)) : Prop :=
  ∃ m k r, IsCameron G m k r

end Cameron

/-! ### Linear and semilinear groups -/

section Linear

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- A linear automorphism as a permutation; `V ≃ₗ[K] V →* Perm V`. -/
def linearToPerm : (V ≃ₗ[K] V) →* Perm V where
  toFun L := L.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem linearToPerm_injective : Function.Injective (linearToPerm K V) := fun _ _ h =>
  LinearEquiv.ext fun x => congrArg (fun g : Perm V => g x) h

/-- `GL(V)` as a permutation group of `V`. -/
def GLV : Subgroup (Perm V) := (linearToPerm K V).range

/-- `SL(V)`: the linear automorphisms of determinant one. -/
def SLV : Subgroup (Perm V) := (LinearEquiv.det (R := K) (M := V)).ker.map (linearToPerm K V)

theorem SLV_le_GLV : SLV K V ≤ GLV K V := by
  rintro g ⟨L, -, rfl⟩
  exact ⟨L, rfl⟩

/-- `ΓL(V)`: additive bijections of `V` that are semilinear for some field automorphism. -/
def GammaL : Subgroup (Perm V) where
  carrier := {g | ∃ σ : K ≃+* K, (∀ x y, g (x + y) = g x + g y) ∧ ∀ (c : K) x, g (c • x) = σ c • g x}
  one_mem' := ⟨RingEquiv.refl K, fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨σ₁, ha₁, hs₁⟩ ⟨σ₂, ha₂, hs₂⟩
    refine ⟨σ₂.trans σ₁, fun x y => ?_, fun c x => ?_⟩
    · simp only [Perm.mul_apply, ha₂, ha₁]
    · simp only [Perm.mul_apply, hs₂, hs₁, RingEquiv.trans_apply]
  inv_mem' := by
    rintro g ⟨σ, ha, hs⟩
    refine ⟨σ.symm, fun x y => g.injective ?_, fun c x => g.injective ?_⟩
    · simp only [ha, perm_apply_inv_self]
    · simp only [hs, perm_apply_inv_self, RingEquiv.apply_symm_apply]

theorem GLV_le_GammaL : GLV K V ≤ GammaL K V := by
  rintro g ⟨L, rfl⟩
  exact ⟨RingEquiv.refl K, fun x y => L.map_add x y, fun c x => L.map_smul c x⟩

theorem GammaL_map_zero {g : Perm V} (hg : g ∈ GammaL K V) : g 0 = 0 := by
  obtain ⟨σ, ha, -⟩ := hg
  have h := ha 0 0
  rw [add_zero] at h
  exact (add_eq_left.1 h.symm)

/-- The isometry group of a bilinear form, inside `V ≃ₗ[K] V`. -/
def isometries (B : LinearMap.BilinForm K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {L | ∀ x y, B (L x) (L y) = B x y}
  one_mem' _ _ := rfl
  mul_mem' {L₁ L₂} h₁ h₂ x y := by
    change B (L₁ (L₂ x)) (L₁ (L₂ y)) = B x y
    rw [h₁, h₂]
  inv_mem' {L} h x y := by
    have := h (L⁻¹ x) (L⁻¹ y)
    change B (L.symm x) (L.symm y) = B x y
    change B (L (L.symm x)) (L (L.symm y)) = B (L.symm x) (L.symm y) at this
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    exact this.symm

/-- `Sp(V, B)` (for an alternating nondegenerate `B`) as a permutation group of `V`. -/
def Sp (B : LinearMap.BilinForm K V) : Subgroup (Perm V) := (isometries K V B).map (linearToPerm K V)

theorem Sp_le_GLV (B : LinearMap.BilinForm K V) : Sp K V B ≤ GLV K V := by
  rintro g ⟨L, -, rfl⟩
  exact ⟨L, rfl⟩

/-- `ΓSp(V, B)`: semilinear similitudes of `B`, `B (g x) (g y) = λ · σ (B x y)` with `λ ≠ 0`, for
the field automorphism `σ` of `g`. -/
def GammaSp (B : LinearMap.BilinForm K V) : Subgroup (Perm V) where
  carrier := {g | ∃ σ : K ≃+* K, ∃ c : K, c ≠ 0 ∧ (∀ x y, g (x + y) = g x + g y) ∧
    (∀ (a : K) x, g (a • x) = σ a • g x) ∧ ∀ x y, B (g x) (g y) = c * σ (B x y)}
  one_mem' := ⟨RingEquiv.refl K, 1, one_ne_zero, fun _ _ => rfl, fun _ _ => rfl,
    fun x y => (one_mul _).symm⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨σ₁, c₁, hc₁, ha₁, hs₁, hb₁⟩ ⟨σ₂, c₂, hc₂, ha₂, hs₂, hb₂⟩
    refine ⟨σ₂.trans σ₁, c₁ * σ₁ c₂, mul_ne_zero hc₁ (by simpa using hc₂),
      fun x y => ?_, fun a x => ?_, fun x y => ?_⟩
    · simp only [Perm.mul_apply, ha₂, ha₁]
    · simp only [Perm.mul_apply, hs₂, hs₁, RingEquiv.trans_apply]
    · simp only [Perm.mul_apply, hb₁, hb₂, map_mul, RingEquiv.trans_apply, mul_assoc]
  inv_mem' := by
    rintro g ⟨σ, c, hc, ha, hs, hb⟩
    refine ⟨σ.symm, σ.symm c⁻¹, by simpa using hc, fun x y => g.injective ?_,
      fun a x => g.injective ?_, fun x y => ?_⟩
    · simp only [ha, perm_apply_inv_self]
    · simp only [hs, perm_apply_inv_self, RingEquiv.apply_symm_apply]
    · have h := hb (g⁻¹ x) (g⁻¹ y)
      simp only [perm_apply_inv_self] at h
      rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hc, map_one, one_mul]

end Linear

/-! ### Groups induced on projective points -/

section Projective

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem mk_congr {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (h : v = w) :
    Projectivization.mk K v hv = Projectivization.mk K w hw := by
  subst h
  rfl

variable (K V)

/-- The group induced on the points of `ℙ K V` by a group `S` of permutations of `V` fixing `0`:
the permutations `π` with `π [v] = [g v]` for some `g ∈ S`. -/
def projImage (S : Subgroup (Perm V)) (h0 : ∀ g ∈ S, g 0 = 0) : Subgroup (Perm (ℙ K V)) where
  carrier := {π | ∃ g ∈ S, ∀ (v : V) (hv : v ≠ 0), ∃ hv' : g v ≠ 0,
    π (Projectivization.mk K v hv) = Projectivization.mk K (g v) hv'}
  one_mem' := ⟨1, S.one_mem, fun v hv => ⟨hv, rfl⟩⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    refine ⟨g₁ * g₂, S.mul_mem hg₁ hg₂, fun v hv => ?_⟩
    obtain ⟨hv₂, e₂⟩ := h₂ v hv
    obtain ⟨hv₁, e₁⟩ := h₁ (g₂ v) hv₂
    exact ⟨hv₁, by rw [Perm.mul_apply, e₂, e₁]; rfl⟩
  inv_mem' := by
    rintro π ⟨g, hg, h⟩
    refine ⟨g⁻¹, S.inv_mem hg, fun v hv => ?_⟩
    have hw : g⁻¹ v ≠ 0 := by
      intro hw
      apply hv
      rw [← perm_apply_inv_self g v, hw, h0 g hg]
    refine ⟨hw, ?_⟩
    obtain ⟨hv', e⟩ := h (g⁻¹ v) hw
    rw [Perm.inv_eq_iff_eq, e]
    exact mk_congr _ _ (perm_apply_inv_self g v).symm

/-- `PGL(V)` on the points of `ℙ K V`. -/
def PGL : Subgroup (Perm (ℙ K V)) :=
  projImage K V (GLV K V) fun _ hg => GammaL_map_zero K V (GLV_le_GammaL K V hg)

/-- `PSL(V)` on the points of `ℙ K V`. -/
def PSL : Subgroup (Perm (ℙ K V)) :=
  projImage K V (SLV K V) fun _ hg => GammaL_map_zero K V (GLV_le_GammaL K V (SLV_le_GLV K V hg))

/-- `PΓL(V)` on the points of `ℙ K V`. -/
def PGammaL : Subgroup (Perm (ℙ K V)) :=
  projImage K V (GammaL K V) fun _ hg => GammaL_map_zero K V hg

end Projective

/-! ### Affine groups -/

section Affine

variable {V : Type*} [AddCommGroup V]

/-- The group of maps `x ↦ g x + b` with `g` in a group `S` of additive permutations of `V`. -/
def affineImage (S : Subgroup (Perm V)) (hadd : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) :
    Subgroup (Perm V) where
  carrier := {π | ∃ g ∈ S, ∃ b : V, ∀ x, π x = g x + b}
  one_mem' := ⟨1, S.one_mem, 0, fun x => (add_zero x).symm⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨g₁, hg₁, b₁, h₁⟩ ⟨g₂, hg₂, b₂, h₂⟩
    refine ⟨g₁ * g₂, S.mul_mem hg₁ hg₂, g₁ b₂ + b₁, fun x => ?_⟩
    rw [Perm.mul_apply, h₂, h₁, hadd g₁ hg₁, Perm.mul_apply, add_assoc]
  inv_mem' := by
    rintro π ⟨g, hg, b, h⟩
    refine ⟨g⁻¹, S.inv_mem hg, g⁻¹ (-b), fun x => ?_⟩
    rw [Perm.inv_eq_iff_eq, h, ← hadd g⁻¹ (S.inv_mem hg), perm_apply_inv_self, neg_add_cancel_right]

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

theorem GammaL_add {g : Perm V} (hg : g ∈ GammaL K V) (x y : V) : g (x + y) = g x + g y := by
  obtain ⟨σ, ha, -⟩ := hg
  exact ha x y

/-- `AGL(V)`. -/
def AGL : Subgroup (Perm V) :=
  affineImage (GLV K V) fun _ hg => GammaL_add K V (GLV_le_GammaL K V hg)

/-- `ASL(V)`. -/
def ASL : Subgroup (Perm V) :=
  affineImage (SLV K V) fun _ hg => GammaL_add K V (GLV_le_GammaL K V (SLV_le_GLV K V hg))

/-- `AΓL(V)`. -/
def AGammaL : Subgroup (Perm V) :=
  affineImage (GammaL K V) fun _ hg => GammaL_add K V hg

end Affine

/-! ### Groups induced on hyperplanes -/

section Hyperplanes

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- The hyperplanes of `V`: subspaces of codimension one. -/
abbrev Hyp : Type _ := {W : Submodule K V // Module.finrank K (V ⧸ W) = 1}

/-- The group induced on hyperplanes by a group `S` of permutations of `V` mapping hyperplanes to
hyperplanes: the permutations `π` with `π W = g(W)` (as sets) for some `g ∈ S`. -/
def hypImage (S : Subgroup (Perm V)) : Subgroup (Perm (Hyp K V)) where
  carrier := {π | ∃ g ∈ S, ∀ W : Hyp K V, ((π W).1 : Set V) = g '' (W.1 : Set V)}
  one_mem' := ⟨1, S.one_mem, fun W => (Set.image_id _).symm⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    refine ⟨g₁ * g₂, S.mul_mem hg₁ hg₂, fun W => ?_⟩
    rw [Perm.mul_apply, h₁, h₂, Perm.coe_mul, Set.image_comp]
  inv_mem' := by
    rintro π ⟨g, hg, h⟩
    refine ⟨g⁻¹, S.inv_mem hg, fun W => ?_⟩
    have e := h (π⁻¹ W)
    rw [perm_apply_inv_self] at e
    rw [e]
    exact (Equiv.symm_image_image g _).symm

/-- `PSL(V)` on the hyperplanes of `V`. -/
def PSLhyp : Subgroup (Perm (Hyp K V)) := hypImage K V (SLV K V)

/-- `PΓL(V)` on the hyperplanes of `V`. -/
def PGammaLhyp : Subgroup (Perm (Hyp K V)) := hypImage K V (GammaL K V)

end Hyperplanes

/-! ### Affine lines -/

/-- `z` lies on the affine line through `x` and `y` (for `x = y` this means `z = x`). -/
def AffOnLine {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (x y z : V) : Prop :=
  ∃ t : K, z = x + t • (y - x)

/-! ### Family (Q): `Sp_{2d}(2)` on `Ω^ε` -/

section Quadratic

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- The quadratic forms `Q : V → 𝔽₂` with polarization `B`: `Q (x + y) = Q x + Q y + B x y`. -/
def QFormsOver (B : V → V → ZMod 2) : Type _ :=
  {Q : V → ZMod 2 // ∀ x y, Q (x + y) = Q x + Q y + B x y}

/-- The number of zeros of a function `V → 𝔽₂`. -/
def zeroCount (Q : V → ZMod 2) : ℕ := (Finset.univ.filter fun x => Q x = 0).card

/-- `Ω^ε` for `dim V = 2d`: the forms with polarization `B` and `2^{2d-1} + ε 2^{d-1}` zeros
(`ε = 1` for `Ω^+`, `ε = -1` for `Ω^-`). -/
def OmegaEps (B : V → V → ZMod 2) (d : ℕ) (ε : ℤ) : Type _ :=
  {Q : QFormsOver B // (zeroCount Q.1 : ℤ) = 2 ^ (2 * d - 1) + ε * 2 ^ (d - 1)}

/-- The action of `Sp(V, B)` (additive bijections preserving `B`) on `Ω^ε` by `Q ↦ Q ∘ g⁻¹`, as the
group of permutations of `Ω^ε` that it induces. -/
def spOmega (B : V → V → ZMod 2) (d : ℕ) (ε : ℤ) : Subgroup (Perm (OmegaEps B d ε)) where
  carrier := {π | ∃ g : Perm V, (∀ x y, g (x + y) = g x + g y) ∧ (∀ x y, B (g x) (g y) = B x y) ∧
    ∀ Q x, (π Q).1.1 x = Q.1.1 (g⁻¹ x)}
  one_mem' := ⟨1, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨g₁, ha₁, hb₁, h₁⟩ ⟨g₂, ha₂, hb₂, h₂⟩
    refine ⟨g₁ * g₂, fun x y => ?_, fun x y => ?_, fun Q x => ?_⟩
    · simp only [Perm.mul_apply, ha₂, ha₁]
    · simp only [Perm.mul_apply, hb₁, hb₂]
    · rw [Perm.mul_apply, h₁, h₂, mul_inv_rev, Perm.mul_apply]
  inv_mem' := by
    rintro π ⟨g, ha, hb, h⟩
    refine ⟨g⁻¹, fun x y => g.injective ?_, fun x y => ?_, fun Q x => ?_⟩
    · simp only [ha, perm_apply_inv_self]
    · have := hb (g⁻¹ x) (g⁻¹ y)
      simp only [perm_apply_inv_self] at this
      exact this.symm
    · have := h (π⁻¹ Q) (g x)
      rw [perm_apply_inv_self, perm_inv_apply_self] at this
      rw [inv_inv, ← this]

/-- The standard alternating form on `𝔽₂^d × 𝔽₂^d`: `B((a, b), (c, e)) = Σ_i (a_i e_i + b_i c_i)`. -/
def stdSympF2 (d : ℕ) (x y : (Fin d → ZMod 2) × (Fin d → ZMod 2)) : ZMod 2 :=
  ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i)

/-- `Sp_{2d}(2)` acting on `Ω^ε` for the standard form. -/
abbrev Sp2dOmega (d : ℕ) (ε : ℤ) := spOmega (stdSympF2 d) d ε

end Quadratic

end GaloisGroups.E2E

end

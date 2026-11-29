import GaloisGroups.E2E.Galois.Resolvent
import GaloisGroups.E2E.Galois.Separation
import GaloisGroups.E2E.Galois.Lemma23

/-!
# The coordinate polynomial (Section 3.3)

Let `L/K` be a finite Galois extension with group `G = Gal(L/K)` (in the paper `K = ℚ` and `L` the
splitting field). `G` acts on a finite set `P` of pairs `(c, x)` and on the finite set `Co` of
coordinates, and `π : P → Co`, `(c, x) ↦ c`, is equivariant. The sets of roots `W_{c,x}` form an
equivariant family `W : P → Finset L`.

* `exists_theta`: some integer `c₀` makes `θ_{c,x} = φ_{c₀}(W_{c,x})` pairwise distinct; `θ` is then
  equivariant (`theta_smul`).
* `exists_eta`: with `Θ_c = {θ_{c,x}}_x`, some integer `c₁` makes `η_c = φ_{c₁}(Θ_c)` pairwise
  distinct, and `η` is equivariant (`eta_smul`).
* For any injective equivariant `θ` and `η`:
  `adjoin_eta_eq_fixedField`: `F_c = K(η_c)` is the fixed field of the stabilizer `G_c`;
  `exists_coordPoly`: `h_c = ∏_x (X - θ_{c,x})` has coefficients in `F_c`;
  `exists_h`, `natDegree_h`, `h_eq_prod`: `h = ∏_{c,x} (X - θ_{c,x})` lies in `K[X]`, has degree
  `|P| = rm`, and is the product of the `h_c`;
  `minpoly_eta_map`: the factor `μ` of `∏_{c'} (Y - η_{c'})` vanishing at `η_c` has the roots
  `η_{c'}`, `c'` in the `G`-orbit of `c`.
-/

namespace GaloisGroups

open Polynomial IntermediateField

open scoped Pointwise Classical

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {P Co : Type*} [Fintype P] [MulAction Gal(L/K) P] [MulAction Gal(L/K) Co]
  (π : P → Co) (hπ : ∀ (σ : Gal(L/K)) p, π (σ • p) = σ • π p)

/-- The pairs `(c, x)` with first coordinate `c`. -/
noncomputable def fiber (c : Co) : Finset P := Finset.univ.filter fun p => π p = c

include hπ in
theorem smul_mem_fiber {c : Co} {p : P} (σ : Gal(L/K)) (hp : p ∈ fiber π c) :
    σ • p ∈ fiber π (σ • c) := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rw [hπ, hp]

include hπ in
theorem image_smul_fiber (σ : Gal(L/K)) (c : Co) :
    (fiber π c).image (σ • ·) = fiber π (σ • c) := by
  ext p
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact smul_mem_fiber π hπ σ hq
  · intro hp
    refine ⟨σ⁻¹ • p, ?_, smul_inv_smul σ p⟩
    have h := smul_mem_fiber π hπ σ⁻¹ hp
    rwa [inv_smul_smul] at h

section Construction

/-- `θ_{c,x} = φ_{c₀}(W_{c,x})`. -/
noncomputable def theta (W : P → Finset L) (d c₀ : ℕ) (p : P) : L := phi d (c₀ : L) (W p)

omit [Fintype P] in
theorem theta_smul (W : P → Finset L) (hW : ∀ (σ : Gal(L/K)) p, W (σ • p) = σ • W p) (d c₀ : ℕ)
    (σ : Gal(L/K)) (p : P) : theta W d c₀ (σ • p) = σ (theta W d c₀ p) := by
  rw [theta, theta, hW, phi_smul]

/-- **Choice of `c₀`.** For distinct sets `W_{c,x}` of size `s` and `d ≥ 2s`, some integer
`1 ≤ c₀ ≤ d·C(|P|, 2) + 1` makes the `θ_{c,x}` pairwise distinct. -/
theorem exists_theta [CharZero L] (W : P → Finset L) (hW : Function.Injective W) {s d : ℕ}
    (hs : ∀ p, (W p).card = s) (hd : 2 * s ≤ d) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ c₀ ≤ d * (Fintype.card P).choose 2 + 1 ∧
      Function.Injective (theta W d c₀) :=
  exists_separating_nat W hW hs hd

/-- `Θ_c = {θ_{c,x} : x}`. -/
noncomputable def Theta (θ : P → L) (c : Co) : Finset L := (fiber π c).image θ

include hπ in
theorem Theta_smul (θ : P → L) (hθ : ∀ (σ : Gal(L/K)) p, θ (σ • p) = σ (θ p)) (σ : Gal(L/K))
    (c : Co) : Theta π θ (σ • c) = σ • Theta π θ c := by
  rw [Theta, Theta, ← image_smul_fiber π hπ, Finset.smul_finset_def, Finset.image_image,
    Finset.image_image]
  exact Finset.image_congr fun p _ => by simp [hθ, AlgEquiv.smul_def]

omit [Field L] in
theorem Theta_injective {θ : P → L} (hθ : Function.Injective θ) (hsurj : Function.Surjective π) :
    Function.Injective (Theta π θ) := by
  intro c c' h
  obtain ⟨p, rfl⟩ := hsurj c
  have hp : θ p ∈ Theta π θ (π p) :=
    Finset.mem_image.2 ⟨p, by simp [fiber], rfl⟩
  rw [h] at hp
  obtain ⟨q, hq, hpq⟩ := Finset.mem_image.1 hp
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  rw [← hq, hθ hpq]

omit [Field L] in
theorem card_Theta {θ : P → L} (hθ : Function.Injective θ) (c : Co) :
    (Theta π θ c).card = (fiber π c).card :=
  Finset.card_image_of_injective _ hθ

/-- `η_c = φ_{c₁}(Θ_c)`. -/
noncomputable def eta (θ : P → L) (d c₁ : ℕ) (c : Co) : L := phi d (c₁ : L) (Theta π θ c)

include hπ in
theorem eta_smul (θ : P → L) (hθ : ∀ (σ : Gal(L/K)) p, θ (σ • p) = σ (θ p)) (d c₁ : ℕ)
    (σ : Gal(L/K)) (c : Co) : eta π θ d c₁ (σ • c) = σ (eta π θ d c₁ c) := by
  rw [eta, eta, Theta_smul π hπ θ hθ, phi_smul]

/-- **Choice of `η`.** If `θ` is injective, `π` is onto and every coordinate has `m` points, then for
`d ≥ 2m` some integer `1 ≤ c₁ ≤ d·C(|Co|, 2) + 1` makes the `η_c` pairwise distinct. -/
theorem exists_eta [Fintype Co] [CharZero L] {θ : P → L} (hθ : Function.Injective θ)
    (hsurj : Function.Surjective π) {m d : ℕ} (hm : ∀ c, (fiber π c).card = m) (hd : 2 * m ≤ d) :
    ∃ c₁ : ℕ, 1 ≤ c₁ ∧ c₁ ≤ d * (Fintype.card Co).choose 2 + 1 ∧
      Function.Injective (eta π θ d c₁) :=
  exists_separating_nat (Theta π θ) (Theta_injective π hθ hsurj)
    (fun c => (card_Theta π hθ c).trans (hm c)) hd

end Construction

section FixedField

variable [FiniteDimensional K L] [IsGalois K L]
  {θ : P → L} (hθ : Function.Injective θ) (hθeq : ∀ (σ : Gal(L/K)) p, θ (σ • p) = σ (θ p))
  {η : Co → L} (hη : Function.Injective η) (hηeq : ∀ (σ : Gal(L/K)) c, η (σ • c) = σ (η c))

omit [FiniteDimensional K L] [IsGalois K L] in
include hη hηeq in
/-- The automorphisms fixing `K(η_c)` form the stabilizer `G_c` of the coordinate `c`. -/
theorem fixingSubgroup_adjoin_eta (c : Co) :
    (adjoin K {η c}).fixingSubgroup = MulAction.stabilizer Gal(L/K) c := by
  rw [fixingSubgroup_adjoin]
  ext σ
  rw [_root_.mem_fixingSubgroup_iff, Set.forall_mem_singleton, MulAction.mem_stabilizer_iff,
    AlgEquiv.smul_def, ← hηeq]
  exact hη.eq_iff

include hη hηeq in
/-- **`F_c = K(η_c)` is the fixed field of `G_c`.** -/
theorem adjoin_eta_eq_fixedField (c : Co) :
    adjoin K {η c} = fixedField (MulAction.stabilizer Gal(L/K) c) := by
  rw [← fixingSubgroup_adjoin_eta hη hηeq c, IsGalois.fixedField_fixingSubgroup]

include hπ hη hηeq hθeq in
/-- **`h_c ∈ F_c[X]`.** The coordinate polynomial `h_c = ∏_x (X - θ_{c,x})` has its coefficients in
`F_c = K(η_c)`. -/
theorem exists_coordPoly (c : Co) :
    ∃ q : (adjoin K {η c})[X], q.map (algebraMap (adjoin K {η c}) L) =
      ∏ p ∈ fiber π c, (X - C (θ p)) := by
  set Q : L[X] := ∏ p ∈ fiber π c, (X - C (θ p)) with hQ
  have hfix : ∀ σ ∈ MulAction.stabilizer Gal(L/K) c, Q.map (σ : L →+* L) = Q := by
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff] at hσ
    have hσ' : σ⁻¹ • c = c := by rw [inv_smul_eq_iff, hσ]
    rw [hQ, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
    refine Finset.prod_nbij' (σ • ·) (σ⁻¹ • ·) (fun p hp => ?_) (fun p hp => ?_)
      (fun p _ => inv_smul_smul σ p) (fun p _ => smul_inv_smul σ p) (fun p _ => by rw [hθeq])
    · have h := smul_mem_fiber π hπ σ hp
      rwa [hσ] at h
    · have h := smul_mem_fiber π hπ σ⁻¹ hp
      rwa [hσ'] at h
  have hmem : Q ∈ lifts (algebraMap (adjoin K {η c}) L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have hn : Q.coeff n ∈ adjoin K {η c} := by
      rw [adjoin_eta_eq_fixedField hη hηeq c, mem_fixedField_iff]
      intro σ hσ
      have h := congrArg (fun R : L[X] => R.coeff n) (hfix σ hσ)
      simpa only [coeff_map, RingHom.coe_coe] using h
    exact ⟨⟨Q.coeff n, hn⟩, rfl⟩
  exact (mem_lifts Q).1 hmem

omit [FiniteDimensional K L] [IsGalois K L] in
/-- `h` is the product of the coordinate polynomials `h_c`. -/
theorem h_eq_prod [Fintype Co] (θ : P → L) :
    ∏ p, (X - C (θ p)) = ∏ c, ∏ p ∈ fiber π c, (X - C (θ p)) :=
  (Finset.prod_fiberwise Finset.univ π _).symm

include hθeq in
/-- **`h ∈ K[X]`.** -/
theorem exists_h : ∃ R : K[X], R.map (algebraMap K L) = ∏ p, (X - C (θ p)) :=
  exists_resolvent (MonoidHom.id _) θ Function.surjective_id hθeq

omit [FiniteDimensional K L] [IsGalois K L] [MulAction Gal(L/K) P] in
/-- `h` has degree `|P|`, which is `rm` for `r` coordinates of `m` points. -/
theorem natDegree_h {R : K[X]} (hR : R.map (algebraMap K L) = ∏ p, (X - C (θ p))) :
    R.natDegree = Fintype.card P :=
  natDegree_resolvent θ hR

include hη hηeq in
/-- **The factor `μ` of `∏_{c'} (Y - η_{c'})` at `η_c`** is `minpoly K η_c`, whose roots are the
`η_{c'}` with `c'` in the `G`-orbit of `c`. -/
theorem minpoly_eta_map [Fintype Co] (c : Co) :
    (minpoly K (η c)).map (algebraMap K L) =
      ∏ c' ∈ orbitFinset Gal(L/K) c, (X - C (η c')) :=
  minpoly_map_eq_prod_orbit (MonoidHom.id _) η Function.surjective_id hη hηeq c

end FixedField

end GaloisGroups

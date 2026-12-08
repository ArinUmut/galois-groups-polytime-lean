import GaloisGroups.E2E.Primitive.WreathLift.KummerDualityAux
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBase
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# Kummer duality

Let `L/K` be a finite Galois extension and let `p` be a positive integer such that `K` contains a
primitive `p`-th root of unity. Write `W = Gal(L/K)` and `μ_p = rootsOfUnity p L`.

1. `subsingleton_hom_of_inPStar`: for `G ∈ P^*` and an abelian group `A`, every monoid
   homomorphism `G →* A` is trivial. In particular, if `W ∈ P^*` then `Hom(W, μ_p) = 1`, which is
   the hypothesis under which the Kummer descent below applies.
2. `exists_pow_eq_of_pow_eq_algebraMap`: if `a ∈ K^×` has a `p`-th root in `L`, then `a` has a
   `p`-th root in `K`, provided `Hom(W, μ_p) = 1`. The proof assigns to a root `β` the Kummer
   character `σ ↦ σ β / β`; a trivial character forces `β` to be fixed by `W`, hence to lie in `K`.
3. `pthPower_mem_range_iff`: the resulting equivalence
   `(∃ b : K, b ^ p = a) ↔ (∃ β : L, β ^ p = algebraMap K L a)` for `a ∈ K^×`, and its
   `P^*`-specialization `pthPower_mem_range_iff_of_inPStar`.
4. `kummerPairing`: the pairing `W × Γ → μ_p`, `(σ, γ) ↦ σ γ / γ`, for a subgroup `Γ ≤ L^×` whose
   `p`-th powers lie in `K`. It is a monoid homomorphism `W →* (Γ →* μ_p)`, and it is injective when
   `Γ` generates `L` over `K` (`kummerPairing_injective`). This is the duality
   `Gal(K(Γ^{1/p})/K) ↪ Hom(Γ, μ_p)`.
5. `card_hom_rootsOfUnity_le_two_pow`: for `W ≤ Perm (Fin r)`, the number of Kummer characters is
   at most `2 ^ (r - 1)`, by transporting `card_hom_zmod_le_two_pow` along
   `μ_p ≃* Multiplicative (ZMod p)`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField

/-! ## 1. Homomorphisms from a `P^*`-group into an abelian group -/

section HomVanishing

variable {G A : Type*} [Group G] [CommGroup A]

/-- **Every homomorphism from a `P^*`-group into an abelian group is trivial.** A group in `P^*`
is perfect (`inPStar_perfect`), and a homomorphism into an abelian group kills commutators. -/
theorem subsingleton_hom_of_inPStar (hG : InPStar G) : Subsingleton (G →* A) := by
  refine ⟨fun χ ψ => ?_⟩
  have hχ : χ = 1 := by
    refine MonoidHom.ext fun g => ?_
    have hcomm : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ χ.ker := by
      rw [Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv,
        map_inv, mul_comm (χ a) (χ b), mul_assoc (χ b) (χ a) (χ a)⁻¹, mul_inv_cancel, mul_one,
        mul_inv_cancel]
    have htop : (⊤ : Subgroup G) ≤ χ.ker := (inPStar_perfect hG) ▸ hcomm
    exact MonoidHom.mem_ker.1 (htop (Subgroup.mem_top g))
  have hψ : ψ = 1 := by
    refine MonoidHom.ext fun g => ?_
    have hcomm : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ ψ.ker := by
      rw [Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv,
        map_inv, mul_comm (ψ a) (ψ b), mul_assoc (ψ b) (ψ a) (ψ a)⁻¹, mul_inv_cancel, mul_one,
        mul_inv_cancel]
    have htop : (⊤ : Subgroup G) ≤ ψ.ker := (inPStar_perfect hG) ▸ hcomm
    exact MonoidHom.mem_ker.1 (htop (Subgroup.mem_top g))
  rw [hχ, hψ]

/-- **`InPStar` gives a trivial Kummer character group.** For `G ∈ P^*`, the group
`Hom(G, μ_p)` is trivial. -/
theorem subsingleton_hom_rootsOfUnity_of_inPStar {G K : Type*} [Group G] [Field K]
    (hG : InPStar G) (p : ℕ) : Subsingleton (G →* rootsOfUnity p K) :=
  subsingleton_hom_of_inPStar hG

end HomVanishing

/-! ## 2. Kummer descent for `p`-th powers -/

section Descent

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- **A `p`-th power of an element of `K` that is a `p`-th power in `L` is a `p`-th power in
`K`**, provided `Hom(Gal(L/K), μ_p) = 1`.

Let `β ^ p = a` with `a ∈ K^×`. The Kummer character `σ ↦ σ β / β` is a homomorphism
`Gal(L/K) →* μ_p`. Its triviality forces `σ β = β` for every `σ`, so `β` is fixed by the Galois
group and therefore lies in `K`. -/
theorem exists_pow_eq_of_pow_eq_algebraMap {p : ℕ} [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p)
    [Subsingleton ((L ≃ₐ[K] L) →* rootsOfUnity p L)]
    {a : K} (ha0 : a ≠ 0) {β : L} (hβ : β ^ p = algebraMap K L a) :
    ∃ b : K, b ^ p = a := by
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne p)] at hβ
    exact ha0 ((algebraMap K L).injective (by simpa using hβ.symm))
  have hβp : ∀ g : L ≃ₐ[K] L, g β ^ p = β ^ p := by
    intro g
    rw [← map_pow, hβ, AlgEquiv.commutes, ← hβ]
  have hχ : kummerChar hζ β hβ0 hβp = 1 := Subsingleton.elim _ 1
  have hfix : ∀ g : L ≃ₐ[K] L, g β = β := by
    intro g
    exact (kummerChar_eq_one_iff hζ β hβ0 hβp g).mp (by rw [hχ]; rfl)
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed β).mpr hfix
  refine ⟨b, ?_⟩
  apply (algebraMap K L).injective
  rw [map_pow, hb, hβ]

/-- **Kummer descent, equivalence form.** For `a ∈ K^×`, `a` is a `p`-th power in `K` if and only
if it is a `p`-th power in `L`, under `Hom(Gal(L/K), μ_p) = 1`. -/
theorem pthPower_mem_range_iff {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    [Subsingleton ((L ≃ₐ[K] L) →* rootsOfUnity p L)] {a : K} (ha0 : a ≠ 0) :
    (∃ b : K, b ^ p = a) ↔ ∃ β : L, β ^ p = algebraMap K L a := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨algebraMap K L b, by rw [← map_pow]⟩
  · rintro ⟨β, hβ⟩
    exact exists_pow_eq_of_pow_eq_algebraMap hζ ha0 hβ

/-- **Kummer descent for a `P^*` Galois group.** If `Gal(L/K) ∈ P^*`, then an element of `K^×`
is a `p`-th power in `K` if and only if it is a `p`-th power in `L`. -/
theorem pthPower_mem_range_iff_of_inPStar {p : ℕ} [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (hW : InPStar (L ≃ₐ[K] L)) {a : K} (ha0 : a ≠ 0) :
    (∃ b : K, b ^ p = a) ↔ ∃ β : L, β ^ p = algebraMap K L a := by
  haveI : Subsingleton ((L ≃ₐ[K] L) →* rootsOfUnity p L) :=
    subsingleton_hom_rootsOfUnity_of_inPStar hW p
  exact pthPower_mem_range_iff hζ ha0

end Descent

/-! ## 3. The Kummer pairing and its injectivity -/

section Pairing

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The image in `L` of a subgroup `Γ ≤ L^×`. -/
def unitsSet (Γ : Subgroup Lˣ) : Set L := {x | ∃ u : Lˣ, u ∈ Γ ∧ (u : L) = x}

/-- **The Kummer pairing.** For a subgroup `Γ ≤ L^×` whose `p`-th powers lie in `K`, the map
`(σ, γ) ↦ σ γ / γ` is a monoid homomorphism `Gal(L/K) →* (Γ →* μ_p)`. The value is a `p`-th root
of unity because `γ ^ p ∈ K` is fixed by `σ`, and multiplicativity in `γ` is multiplicativity
of `σ`. -/
noncomputable def kummerPairing {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (Γ : Subgroup Lˣ)
    (hΓ : ∀ γ ∈ Γ, ∃ a : K, ((γ : Lˣ) : L) ^ p = algebraMap K L a) :
    (L ≃ₐ[K] L) →* (Γ →* rootsOfUnity p L) where
  toFun σ :=
    { toFun := fun γ =>
        rootsOfUnity.mkOfPowEq (σ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) (by
          obtain ⟨a, ha⟩ := hΓ γ γ.2
          have hγ0 : ((γ : Lˣ) : L) ≠ 0 := Units.ne_zero _
          rw [div_pow, ← map_pow, ha, AlgEquiv.commutes, ← ha,
            div_self (pow_ne_zero p hγ0)])
      map_one' := by
        apply Subtype.ext
        apply Units.ext
        simp
      map_mul' γ₁ γ₂ := by
        apply Subtype.ext
        apply Units.ext
        simp only [rootsOfUnity.coe_mkOfPowEq, Subgroup.coe_mul, Units.val_mul]
        rw [map_mul]
        have h₁0 : ((γ₁ : Lˣ) : L) ≠ 0 := Units.ne_zero _
        have h₂0 : ((γ₂ : Lˣ) : L) ≠ 0 := Units.ne_zero _
        field_simp }
  map_one' := by
    refine MonoidHom.ext fun γ => ?_
    apply Subtype.ext
    apply Units.ext
    simp [AlgEquiv.one_apply]
  map_mul' σ τ := by
    refine MonoidHom.ext fun γ => ?_
    refine rootsOfUnity.coe_injective (n := p) ?_
    change (σ * τ) ((γ : Lˣ) : L) / ((γ : Lˣ) : L) =
      (σ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) *
        (τ ((γ : Lˣ) : L) / ((γ : Lˣ) : L))
    obtain ⟨a, ha⟩ := hΓ γ γ.2
    have hγ0 : ((γ : Lˣ) : L) ≠ 0 := Units.ne_zero _
    have hroot : (τ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) ^ p = 1 := by
      rw [div_pow, ← map_pow, ha, AlgEquiv.commutes, ← ha, div_self (pow_ne_zero p hγ0)]
    have hfix : σ (τ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) =
        τ ((γ : Lˣ) : L) / ((γ : Lˣ) : L) :=
      algEquiv_apply_eq_of_pow_eq_one hζ σ hroot
    rw [AlgEquiv.mul_apply]
    calc σ (τ ((γ : Lˣ) : L)) / ((γ : Lˣ) : L)
        = (σ (τ ((γ : Lˣ) : L)) / σ ((γ : Lˣ) : L)) *
            (σ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) := by
          field_simp
      _ = σ (τ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) *
            (σ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) := by
          rw [map_div₀]
      _ = (τ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) *
            (σ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) := by
          rw [hfix]
      _ = (σ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) *
            (τ ((γ : Lˣ) : L) / ((γ : Lˣ) : L)) := mul_comm _ _

/-- Evaluation of the Kummer pairing on the level of `L`. -/
@[simp]
theorem kummerPairing_coe_apply {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (Γ : Subgroup Lˣ)
    (hΓ : ∀ γ ∈ Γ, ∃ a : K, ((γ : Lˣ) : L) ^ p = algebraMap K L a)
    (σ : L ≃ₐ[K] L) (γ : Γ) :
    (((kummerPairing hζ Γ hΓ σ γ : rootsOfUnity p L) : Lˣ) : L) =
      σ ((γ : Lˣ) : L) / ((γ : Lˣ) : L) :=
  rfl

/-- **A trivial Kummer character fixes `Γ`.** If `kummerPairing σ = 1`, then `σ` fixes every
element of `Γ`. -/
theorem kummerPairing_eq_one_fixes {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (Γ : Subgroup Lˣ)
    (hΓ : ∀ γ ∈ Γ, ∃ a : K, ((γ : Lˣ) : L) ^ p = algebraMap K L a)
    {σ : L ≃ₐ[K] L} (hσ : kummerPairing hζ Γ hΓ σ = 1) :
    ∀ u : Lˣ, u ∈ Γ → σ ((u : Lˣ) : L) = ((u : Lˣ) : L) := by
  intro u hu
  have hv := congrArg (fun f : Γ →* rootsOfUnity p L => f ⟨u, hu⟩) hσ
  have hcoe : σ ((u : Lˣ) : L) / ((u : Lˣ) : L) = 1 := by
    have hval := congrArg (fun x : rootsOfUnity p L => ((x : Lˣ) : L)) hv
    rw [kummerPairing_coe_apply] at hval
    simpa using hval
  exact (div_eq_one_iff_eq (Units.ne_zero u)).mp hcoe

/-- **Injectivity of the Kummer pairing.** If the subgroup `Γ ≤ L^×` with `Γ ^ p ⊆ K` generates
`L` over `K`, then `Gal(L/K) →* (Γ →* μ_p)` is injective: an automorphism is determined by its
values on `p`-th roots of a generating set. -/
theorem kummerPairing_injective {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (Γ : Subgroup Lˣ)
    (hΓ : ∀ γ ∈ Γ, ∃ a : K, ((γ : Lˣ) : L) ^ p = algebraMap K L a)
    (hgen : Algebra.adjoin K (unitsSet Γ) = ⊤) :
    Function.Injective (kummerPairing hζ Γ hΓ) := by
  have hone : ∀ {σ : L ≃ₐ[K] L}, kummerPairing hζ Γ hΓ σ = 1 → σ = 1 := by
    intro σ hσ
    have hfix := kummerPairing_eq_one_fixes hζ Γ hΓ hσ
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ Algebra.adjoin K (unitsSet Γ) := by
      rw [hgen]
      simp
    refine Algebra.adjoin_induction (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ hx
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := hy
      exact hfix u hu
    · intro r
      exact σ.commutes r
    · intro x y hx hy ihx ihy
      rw [map_add, ihx, ihy]
    · intro x y hx hy ihx ihy
      rw [map_mul, ihx, ihy]
  intro σ τ hστ
  have h1 : kummerPairing hζ Γ hΓ (σ * τ⁻¹) = 1 := by
    rw [map_mul, map_inv, hστ, mul_inv_cancel]
  have h2 : σ * τ⁻¹ = 1 := hone h1
  calc σ = σ * τ⁻¹ * τ := by group
    _ = 1 * τ := by rw [h2]
    _ = τ := one_mul τ

/-- **Triviality of the pairing on `p`-th powers from `K`.** If `γ = c ^ p` with `c ∈ K`, then
`σ γ / γ = 1`; the pairing therefore factors through `Γ / (Γ ∩ K^{×p})`, as in the duality
`Gal(K(Γ^{1/p})/K) ↪ Hom(Γ / K^{×p}, μ_p)`. -/
theorem kummerPairing_apply_eq_one_of_pow_mem_range {p : ℕ} [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (Γ : Subgroup Lˣ)
    (hΓ : ∀ γ ∈ Γ, ∃ a : K, ((γ : Lˣ) : L) ^ p = algebraMap K L a)
    (σ : L ≃ₐ[K] L) {γ : Γ} {c : K}
    (hγ : ((γ : Lˣ) : L) = algebraMap K L c ^ p) :
    kummerPairing hζ Γ hΓ σ γ = 1 := by
  have hc0 : algebraMap K L c ≠ 0 := by
    intro h
    have hzero : ((γ : Lˣ) : L) = 0 := by
      rw [hγ, h, zero_pow (NeZero.ne p)]
    exact Units.ne_zero (γ : Lˣ) hzero
  refine rootsOfUnity.coe_injective (n := p) ?_
  change σ ((γ : Lˣ) : L) / ((γ : Lˣ) : L) = 1
  rw [hγ, map_pow, AlgEquiv.commutes]
  exact div_self (pow_ne_zero p hc0)

end Pairing

/-! ## 4. `μ_p` as `Multiplicative (ZMod p)` and the character count -/

section Cardinality

variable {K : Type*} [Field K]

/-- **The roots of unity are cyclic of order `p`.** If `ζ ∈ K` is a primitive `p`-th root of
unity, then `μ_p ≃* Multiplicative (ZMod p)`. -/
noncomputable def rootsOfUnityMulEquivZMod {p : ℕ} [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) : rootsOfUnity p K ≃* Multiplicative (ZMod p) := by
  let ζu : Kˣ := hζ.toRootsOfUnity
  have hζu : IsPrimitiveRoot ζu p := IsPrimitiveRoot.coe_units_iff.mp hζ
  have hEq : Subgroup.zpowers ζu = rootsOfUnity p K := hζu.zpowers_eq
  let eAdd : ZMod p ≃+ Additive (rootsOfUnity p K) :=
    (hζu.zmodEquivZPowers).trans
      (AddEquiv.cast (M := fun S : Subgroup Kˣ => Additive S) hEq)
  exact (AddEquiv.toMultiplicativeLeft eAdd).symm

/-- **At most `2 ^ (r - 1)` Kummer characters.** For `H ≤ Perm (Fin r)` and a field `K` containing
a primitive `p`-th root of unity, the number of monoid homomorphisms `H →* μ_p` is at most
`2 ^ (r - 1)`. This is `card_hom_zmod_le_two_pow` transported along `μ_p ≃* Multiplicative (ZMod p)`. -/
theorem card_hom_rootsOfUnity_le_two_pow {r p : ℕ} [Fact p.Prime] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (H : Subgroup (Equiv.Perm (Fin r))) :
    Nat.card (H →* rootsOfUnity p K) ≤ 2 ^ (r - 1) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e : rootsOfUnity p K ≃* Multiplicative (ZMod p) := rootsOfUnityMulEquivZMod hζ
  calc Nat.card (H →* rootsOfUnity p K)
      = Nat.card (H →* Multiplicative (ZMod p)) :=
        Nat.card_congr (MulEquiv.monoidHomCongrRightEquiv e)
    _ ≤ 2 ^ (r - 1) := card_hom_zmod_le_two_pow H

end Cardinality

end GaloisGroups.E2E.Primitive

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.ClassicalCert

/-!
# Commutator perfection of `GL` and `GU`, and characters through the determinant

This file formalizes the group-theoretic part of the proof of `lem:levi`
(`research/paper_m8/sec_levi.tex`): the commutator subgroup of `GL_{d-1}(q)` is `SL_{d-1}(q)`,
the commutator subgroup of `GU_{d-1}(q_0)` is `SU_{d-1}(q_0)` as soon as `SU_{d-1}(q_0)` is
perfect, and a character of the Levi complement `U` that is trivial on the commutator subgroup
factors through the determinant.

## Main results

* `commutator_le_ker`: `[G, G] ≤ ker f` for every homomorphism `f : G →* A` into a commutative
  group.
* `commutator_eq_ker_of_isPerfect`: if `ker f` is perfect then `[G, G] = ker f`.
* `exists_factor_of_isPerfect_ker`: for a surjection `f : G →* A` with perfect kernel, every
  character `χ : G →* M` into a commutative group factors as `χ = ψ ∘ f`.
* `character_eq_of_det_pow`: if `m ∣ d`, `ψ` and `θ` have `m`-power order, `ψ ^ (d - 1) = θ ^ N_F`
  and `N_F ≡ d - 1 (mod m)`, then `ψ = θ`.
* `commutator_GLV_eq_SLV`: `[GL_d(q), GL_d(q)] = SL_d(q)` for `d ≥ 3`, and `detGLV` with
  `detGLV_eq_one_iff`: inside `GL(V)`, `SL(V)` is the determinant-one subgroup.
* `commutator_GUV_eq_SUV`: `[GU(V), GU(V)] = SU(V)` for a form `B`, provided `SU(V)` is perfect;
  the inclusion `[GU, GU] ≤ SU` is unconditional.
* `commutator_perm_fin3`, `index_commutator_perm_fin3`, `hom_perm_fin3_eq_one`: the
  `(d, q_0) = (3, 2)` exception, where `SU_2(2) ≅ S_3` is not perfect (`[S_3, S_3] = A_3` has
  index `2`) and every homomorphism `S_3 → μ_m` with `m` odd is trivial.

## References

* `research/paper_m8/sec_levi.tex`, proof of `lem:levi`.
* `research/m8_closure/M8_Primitive_FP_Closure.md`, Section 2 (the `(d, q_0) = (3, 2)` boundary).
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore

open Equiv
open scoped commutatorElement

/-! ## 1. Commutator subgroups and abelian quotients -/

section Commutator

variable {G A M : Type*}

/-- The commutator subgroup of `G` lies in the kernel of every homomorphism into a commutative
group. -/
theorem commutator_le_ker [Group G] [CommGroup A] (f : G →* A) :
    ⁅(⊤ : Subgroup G), ⊤⁆ ≤ f.ker := by
  rw [Subgroup.commutator_le]
  intro a _ b _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

/-- If the kernel of `f` is perfect, then `[G, G] = ker f`. This is the reduction used for the
Levi complement: `[U, U] = ker det` follows from the perfectness of `SL` and `SU`. -/
theorem commutator_eq_ker_of_isPerfect [Group G] [CommGroup A] (f : G →* A)
    (h : Group.IsPerfect f.ker) : ⁅(⊤ : Subgroup G), ⊤⁆ = f.ker := by
  refine le_antisymm (commutator_le_ker f) ?_
  rw [← Subgroup.isPerfect_iff.mp h]
  exact Subgroup.commutator_mono le_top le_top

/-- A perfect subgroup `H` is contained in `[G, G]`. -/
theorem le_commutator_of_isPerfect [Group G] {H : Subgroup G} (h : Group.IsPerfect H) :
    H ≤ ⁅(⊤ : Subgroup G), ⊤⁆ := by
  rw [← Subgroup.isPerfect_iff.mp h]
  exact Subgroup.commutator_mono le_top le_top

/-- A homomorphism killing the kernel of a surjection factors through it: `χ = ψ ∘ f`. -/
theorem exists_factor_of_ker_le_ker [Group G] [Group A] [Group M] (f : G →* A)
    (hf : Function.Surjective f) (χ : G →* M) (hχ : f.ker ≤ χ.ker) :
    ∃ ψ : A →* M, ψ.comp f = χ := by
  refine ⟨f.liftOfRightInverse (Function.surjInv hf) (Function.rightInverse_surjInv hf)
    ⟨χ, hχ⟩, ?_⟩
  exact MonoidHom.liftOfRightInverse_comp (f := f) (f_inv := Function.surjInv hf)
    (Function.rightInverse_surjInv hf) ⟨χ, hχ⟩

/-- Variant of `exists_factor_of_ker_le_ker` for a character into a commutative group: the
hypothesis `[G, G] ≤ ker χ` is automatic. -/
theorem exists_factor_of_commutator_eq_ker [Group G] [CommGroup A] [CommGroup M] (f : G →* A)
    (hf : Function.Surjective f) (χ : G →* M) (h : ⁅(⊤ : Subgroup G), ⊤⁆ = f.ker) :
    ∃ ψ : A →* M, ψ.comp f = χ :=
  exists_factor_of_ker_le_ker f hf χ (h ▸ commutator_le_ker χ)

/-- The determinant factorisation of `lem:levi`: a character of `G` factors through `f` as soon
as `ker f` is perfect. -/
theorem exists_factor_of_isPerfect_ker [Group G] [CommGroup A] [CommGroup M] (f : G →* A)
    (hf : Function.Surjective f) (h : Group.IsPerfect f.ker) (χ : G →* M) :
    ∃ ψ : A →* M, ψ.comp f = χ :=
  exists_factor_of_commutator_eq_ker f hf χ (commutator_eq_ker_of_isPerfect f h)

end Commutator

/-! ## 2. Characters of `m`-power order -/

section Exponent

variable {M : Type*}

/-- In a group, an element whose `e`-th and `m`-th powers are `1` is `1` when `e` and `m` are
coprime. -/
theorem eq_one_of_pow_eq_one_of_coprime [Group M] {x : M} {m e : ℕ} (hm : x ^ m = 1)
    (he : x ^ e = 1) (h : Nat.Coprime e m) : x = 1 := by
  have h1 : orderOf x ∣ m := orderOf_dvd_of_pow_eq_one hm
  have h2 : orderOf x ∣ e := orderOf_dvd_of_pow_eq_one he
  have h' : Nat.gcd e m = 1 := h
  have h3 : orderOf x ∣ 1 := by
    rw [← h']
    exact Nat.dvd_gcd h2 h1
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

/-- `x ^ n` depends only on `n` modulo an exponent `m` of `x`. -/
theorem pow_eq_pow_mod_of_pow_eq_one [Group M] {x : M} {m : ℕ} (hx : x ^ m = 1) (n : ℕ) :
    x ^ n = x ^ (n % m) := by
  have h : x ^ (m * (n / m)) = 1 := by
    rw [pow_mul, hx, one_pow]
  conv_lhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, h, one_mul]

/-- Two `m`-power order elements whose `e`-th powers agree are equal when `e` is coprime to `m`.
This is the final step `ψ = θ` of `lem:levi`, with `e = d - 1` and `N_F ≡ d - 1 (mod m)`. -/
theorem eq_of_pow_eq_pow_of_coprime [CommGroup M] {ψ θ : M} {m e N : ℕ} (hψ : ψ ^ m = 1)
    (hθ : θ ^ m = 1) (hN : N % m = e % m) (hcop : Nat.Coprime e m) (h : ψ ^ e = θ ^ N) :
    ψ = θ := by
  rw [pow_eq_pow_mod_of_pow_eq_one hθ N] at h
  rw [hN, ← pow_eq_pow_mod_of_pow_eq_one hθ e] at h
  have h1 : (ψ * θ⁻¹) ^ e = 1 := by
    rw [mul_pow, h, inv_pow, mul_inv_cancel]
  have h2 : (ψ * θ⁻¹) ^ m = 1 := by
    rw [mul_pow, hψ, inv_pow, hθ, inv_one, mul_one]
  have h3 := eq_one_of_pow_eq_one_of_coprime h2 h1 hcop
  rwa [mul_inv_eq_one] at h3

/-- `m ∣ d` makes `d - 1` invertible modulo `m`. -/
theorem coprime_sub_one_of_dvd {d m : ℕ} (hm : m ∣ d) (hd : 1 ≤ d) :
    Nat.Coprime (d - 1) m := by
  have h : Nat.Coprime (d - 1) d :=
    (Nat.coprime_self_sub_left hd).mpr (Nat.coprime_one_left d)
  exact h.coprime_dvd_right hm

/-- The character identification of `lem:levi`: if `m ∣ d`, `ψ` and `θ` have `m`-power order,
`ψ ^ (d - 1) = θ ^ N_F` and `N_F ≡ d - 1 (mod m)`, then `ψ = θ`. -/
theorem character_eq_of_det_pow {M : Type*} [CommGroup M] {ψ θ : M} {d m N_F : ℕ}
    (hψ : ψ ^ m = 1) (hθ : θ ^ m = 1) (hm : m ∣ d) (hd : 1 ≤ d)
    (hN : N_F % m = (d - 1) % m) (h : ψ ^ (d - 1) = θ ^ N_F) : ψ = θ :=
  eq_of_pow_eq_pow_of_coprime hψ hθ hN (coprime_sub_one_of_dvd hm hd) h

/-- Every element of `μ_m(ℂ)` has `m`-th power `1`. -/
theorem rootsOfUnity_pow_card {m : ℕ} (x : rootsOfUnity m ℂ) : x ^ m = 1 := by
  apply Subtype.ext
  show ((x : ℂˣ) ^ m) = 1
  exact (mem_rootsOfUnity m (x : ℂˣ)).mp x.2

/-- The `μ_m(ℂ)` form of `eq_one_of_pow_eq_one_of_coprime`. -/
theorem rootsOfUnity_eq_one_of_pow_eq_one {m e : ℕ} {x : rootsOfUnity m ℂ} (he : x ^ e = 1)
    (h : Nat.Coprime e m) : x = 1 :=
  eq_one_of_pow_eq_one_of_coprime (rootsOfUnity_pow_card x) he h

/-- The `μ_m(ℂ)` form of the character identification `ψ = θ` (`m ∣ d`,
`N_F ≡ d - 1 (mod m)`, `ψ ^ (d - 1) = θ ^ N_F`). -/
theorem rootsOfUnity_eq_of_pow_eq_pow {m d N_F : ℕ} {ψ θ : rootsOfUnity m ℂ} (hm : m ∣ d)
    (hd : 1 ≤ d) (hN : N_F % m = (d - 1) % m) (h : ψ ^ (d - 1) = θ ^ N_F) : ψ = θ :=
  character_eq_of_det_pow (rootsOfUnity_pow_card ψ) (rootsOfUnity_pow_card θ) hm hd hN h

end Exponent

/-! ## 3. The linear case: `[GL_d(q), GL_d(q)] = SL_d(q)` -/

section Linear

variable (K : Type*) [Field K]

/-- `[GL(V), GL(V)] ≤ SL(V)`: the determinant of a commutator is a commutator in the abelian
group `Kˣ`, hence `1`. -/
theorem commutator_GLV_le_SLV (V : Type*) [AddCommGroup V] [Module K V] :
    ⁅GLV K V, GLV K V⁆ ≤ SLV K V := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  obtain ⟨La, rfl⟩ := ha
  obtain ⟨Lb, rfl⟩ := hb
  have hmem : ⁅La, Lb⁆ ∈ (LinearEquiv.det (R := K) (M := V)).ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have h := Subgroup.mem_map_of_mem (linearToPerm K V) hmem
  rwa [map_commutatorElement] at h

/-- `[GL(V), GL(V)] = SL(V)` when `SL(V)` is perfect. -/
theorem commutator_GLV_eq_SLV_of_isPerfect (V : Type*) [AddCommGroup V] [Module K V]
    (h : Group.IsPerfect (SLV K V)) : ⁅GLV K V, GLV K V⁆ = SLV K V := by
  refine le_antisymm (commutator_GLV_le_SLV K V) ?_
  calc SLV K V = ⁅SLV K V, SLV K V⁆ := (Subgroup.isPerfect_iff.mp h).symm
    _ ≤ ⁅GLV K V, GLV K V⁆ := Subgroup.commutator_mono (SLV_le_GLV K V) (SLV_le_GLV K V)

/-- **`[GL_d(q), GL_d(q)] = SL_d(q)`** for `d ≥ 3`, from the perfectness of `SL_d(q)`. -/
theorem commutator_GLV_eq_SLV {d : ℕ} (hd : 3 ≤ d) :
    ⁅GLV K (Fin d → K), GLV K (Fin d → K)⁆ = SLV K (Fin d → K) :=
  commutator_GLV_eq_SLV_of_isPerfect K _ (Subgroup.isPerfect_iff.mpr (commutator_SLV_eq_self K hd))

/-- The determinant of a linear automorphism, as a homomorphism on `GL(V)`. -/
def detGLV (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : GLV K V →* Kˣ :=
  (LinearEquiv.det (R := K) (M := V)).comp
    ((MonoidHom.ofInjective (linearToPerm_injective K V)).symm :
      GLV K V ≃* (V ≃ₗ[K] V)).toMonoidHom

/-- `detGLV` is the determinant of the underlying linear map. -/
theorem detGLV_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (L : V ≃ₗ[K] V) :
    detGLV K V ⟨linearToPerm K V L, ⟨L, rfl⟩⟩ = LinearEquiv.det L := by
  have h : ((MonoidHom.ofInjective (linearToPerm_injective K V)).symm
      ⟨linearToPerm K V L, ⟨L, rfl⟩⟩ : V ≃ₗ[K] V) = L := by
    apply linearToPerm_injective K V
    rw [MonoidHom.apply_ofInjective_symm]
  exact congrArg (LinearEquiv.det (R := K) (M := V)) h

/-- The determinant-one condition inside `GL(V)`: `det L = 1` if and only if the permutation
`linearToPerm L` lies in `SL(V)`. -/
theorem detGLV_eq_one_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (L : V ≃ₗ[K] V) :
    detGLV K V ⟨linearToPerm K V L, ⟨L, rfl⟩⟩ = 1 ↔ linearToPerm K V L ∈ SLV K V := by
  rw [detGLV_apply]
  constructor
  · intro h
    exact ⟨L, by simpa using h, rfl⟩
  · rintro ⟨L', hL', hLL'⟩
    have hL' : LinearEquiv.det L' = 1 := by simpa using hL'
    rwa [linearToPerm_injective K V hLL'] at hL'

end Linear

/-! ## 4. The unitary case: `[GU, GU] = SU` -/

section Unitary

variable (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] (B : V → V → K)

/-- `GU(V, B) ≤ GL(V)`. -/
theorem GUV_le_GLV : GUV K V B ≤ GLV K V := by
  rintro g ⟨L, rfl, -⟩
  exact ⟨L, rfl⟩

/-- `[GU, GU] ≤ SU`: a commutator of isometries lies in `GU` and its determinant is `1`, because
`[GU, GU] ≤ [GL, GL] ≤ SL`. -/
theorem commutator_GUV_le_SUV :
    ⁅GUV K V B, GUV K V B⁆ ≤ SUV K V B :=
  le_inf (Subgroup.commutator_le_self (GUV K V B))
    ((Subgroup.commutator_mono (GUV_le_GLV K V B) (GUV_le_GLV K V B)).trans
      (commutator_GLV_le_SLV K V))

/-- **`[GU(V), GU(V)] = SU(V)`**: the inclusion `≤` is the determinant, the inclusion `≥` is the
perfectness of `SU(V)`. -/
theorem commutator_GUV_eq_SUV (hSU : Group.IsPerfect (SUV K V B)) :
    ⁅GUV K V B, GUV K V B⁆ = SUV K V B := by
  refine le_antisymm (commutator_GUV_le_SUV K V B) ?_
  rw [← Subgroup.isPerfect_iff.mp hSU]
  exact Subgroup.commutator_mono inf_le_left inf_le_left

end Unitary

/-- `[GU_r, GU_r] = SU_r` provided `SU_r` is perfect (the paper's `r = d - 1`). -/
theorem commutator_GUV_eq_SUV_fin {K : Type*} [Field K] {r : ℕ}
    (B : (Fin r → K) → (Fin r → K) → K)
    (hSU : Group.IsPerfect (SUV K (Fin r → K) B)) :
    ⁅GUV K (Fin r → K) B, GUV K (Fin r → K) B⁆ = SUV K (Fin r → K) B :=
  commutator_GUV_eq_SUV K (Fin r → K) B hSU

/-- The unitary commutator theorem under the published generation input `ClassicalPolarGeneration`
(`hTrans`), which supplies the perfectness of `SU` for `d ≥ 4`. -/
theorem commutator_GUV_eq_SUV_of_classicalPolarGeneration (hTrans : ClassicalPolarGeneration)
    {p : ℕ} [Fact p.Prime] {f d : ℕ} (hf : 1 ≤ f) (hd : 4 ≤ d)
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)} (hσ_inv : σ.symm = σ)
    (hσ_ne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) →
      GaloisField p (2 * f))
    (hB : IsHermitianForm σ B) :
    ⁅GUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B,
      GUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B⁆ =
      SUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B :=
  commutator_GUV_eq_SUV _ _ B
    (Subgroup.isPerfect_iff.mpr (commutator_SUV_eq_self hTrans hf hd hσ_inv hσ_ne B hB))

/-! ## 5. The `(d, q_0) = (3, 2)` exception: `SU_2(2) ≅ S_3` -/

section Exception

/-- At `(d, q_0) = (3, 2)` we have `g = gcd(3, 2 + 1) = 3`, so the reduction to `m ≥ 2` does not
exclude this case; the paper excludes it by hypothesis. -/
theorem gcd_three_two : Nat.gcd 3 (2 + 1) = 3 := by decide

/-- The unitary exception `(d, q_0) = (3, 3)` has `g = gcd(3, 3 + 1) = 1`. -/
theorem gcd_three_three : Nat.gcd 3 (3 + 1) = 1 := by decide

/-- The unitary exception `(d, q_0) = (4, 2)` has `g = gcd(4, 2 + 1) = 1`. -/
theorem gcd_four_two : Nat.gcd 4 (2 + 1) = 1 := by decide

/-- The linear exceptions `(d, q) = (3, 2), (3, 3)` have `g = gcd(d, q - 1) = 1`. -/
theorem gcd_linear_exceptions : Nat.gcd 3 (2 - 1) = 1 ∧ Nat.gcd 3 (3 - 1) = 1 := by decide

/-- `[S_3, S_3] = A_3`. -/
theorem commutator_perm_fin3 :
    ⁅(⊤ : Subgroup (Perm (Fin 3))), (⊤ : Subgroup (Perm (Fin 3)))⁆ = alternatingGroup (Fin 3) := by
  have hle : ⁅(⊤ : Subgroup (Perm (Fin 3))), (⊤ : Subgroup (Perm (Fin 3)))⁆ ≤
      alternatingGroup (Fin 3) := by
    rw [← commutator_def]
    exact alternatingGroup.commutator_perm_le
  have hne : ⁅(⊤ : Subgroup (Perm (Fin 3))), (⊤ : Subgroup (Perm (Fin 3)))⁆ ≠ ⊥ := by
    intro hbot
    have hcomm : ∀ a b : Perm (Fin 3), a * b = b * a := by
      intro a b
      have hm : ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup (Perm (Fin 3))), (⊤ : Subgroup (Perm (Fin 3)))⁆ :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hm
      exact hm
    have h20 := congrArg (fun g : Perm (Fin 3) => g 0)
      (hcomm (Equiv.swap 0 1) (Equiv.swap 1 2))
    revert h20
    decide
  have hcardA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  set H : Subgroup (Perm (Fin 3)) :=
    ⁅(⊤ : Subgroup (Perm (Fin 3))), (⊤ : Subgroup (Perm (Fin 3)))⁆ with hH
  have hdvd' : Nat.card H ∣ Nat.card (alternatingGroup (Fin 3)) := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  have hdvd : Nat.card H ∣ 3 := by
    rwa [hcardA] at hdvd'
  have hne1 : Nat.card H ≠ 1 := by
    rw [Ne, ← Subgroup.eq_bot_iff_card, hH]
    exact hne
  have hcard : Nat.card H = 3 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have := Subgroup.eq_of_le_of_card_ge hle (by rw [hcardA, hcard])
  rwa [hH] at this

/-- The commutator subgroup has index `2` in `S_3`. -/
theorem index_commutator_perm_fin3 :
    (⁅(⊤ : Subgroup (Perm (Fin 3))), (⊤ : Subgroup (Perm (Fin 3)))⁆).index = 2 := by
  rw [commutator_perm_fin3, alternatingGroup.index_eq_two]

/-- `S_3` is not perfect: `[S_3, S_3] = A_3` has index `2`. Since `SL_2(2) = GL_2(2) = S_3` and
`SU_2(2) ≅ S_3`, this is the exception of `lem:levi` at `(r, q) = (2, 2)`. -/
theorem not_isPerfect_perm_fin3 : ¬ Group.IsPerfect (Perm (Fin 3)) := by
  intro h
  have htop : ⁅(⊤ : Subgroup (Perm (Fin 3))), (⊤ : Subgroup (Perm (Fin 3)))⁆ = ⊤ :=
    h.commutator_eq_top
  have hA : alternatingGroup (Fin 3) = ⊤ := commutator_perm_fin3 ▸ htop
  have hidx := alternatingGroup.index_eq_two (α := Fin 3)
  rw [hA, Subgroup.index_top] at hidx
  exact absurd hidx (by norm_num)

/-- Every homomorphism from `S_3` to a commutative group of odd exponent is trivial. In
`lem:levi` this is the `(d, q_0) = (3, 2)` case: `Hom(SU_2(2), μ_m) = 1` for odd `m`
(in particular `m = 3`). -/
theorem hom_perm_fin3_eq_one {M : Type*} [CommGroup M] (χ : Perm (Fin 3) →* M) {m : ℕ}
    (hm : Odd m) (hexp : ∀ x : M, x ^ m = 1) : χ = 1 := by
  ext σ
  show χ σ = 1
  have hA : σ ^ 2 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    show Equiv.Perm.sign (σ ^ 2) = 1
    rw [map_pow]
    exact Int.units_sq _
  have h2 : χ σ ^ 2 = 1 := by
    have hmem : σ ^ 2 ∈ χ.ker :=
      commutator_le_ker χ (commutator_perm_fin3.symm ▸ hA)
    rwa [MonoidHom.mem_ker, map_pow] at hmem
  have h3 : χ σ ^ m = 1 := hexp (χ σ)
  exact eq_one_of_pow_eq_one_of_coprime h3 h2 (Odd.coprime_two_left hm)

end Exception

end GaloisGroups.E2E.Primitive.PaperCore

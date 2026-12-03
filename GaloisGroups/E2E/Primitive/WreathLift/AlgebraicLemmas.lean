import Mathlib
import GaloisGroups.Subdirect
import GaloisGroups.ProductPrimitive
import GaloisGroups.OuterPart
import GaloisGroups.LinkingTest
import GaloisGroups.E2E.Interface.SLP
import GaloisGroups.E2E.Core.Interp
import GaloisGroups.E2E.Core.Approx
import GaloisGroups.E2E.Core.MatchLabel
import GaloisGroups.E2E.Core.LabApprox
import GaloisGroups.E2E.Core.LabRes
import GaloisGroups.E2E.Core.SymSLP
import GaloisGroups.E2E.Core.LandauProg
import GaloisGroups.E2E.Cameron.TopQuotient
import GaloisGroups.E2E.CameronGalois.ThreeCycles
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.SymPolyNF

/-!
# Algebraic, group-theoretic, and Lipschitz lemmas for `WreathLift`

This module formalizes the foundational lemmas for `GaloisGroups.E2E.Primitive.WreathLift`:

1. The twelve core theorems ported from `FullBAlgorithm.lean` (`prod_sub_prod_norm_le`,
   `derivedSeries_eq_bot_of_surj_normal`, `exists_ker_le_of_nonabelian_simple`,
   `diagonal_normalizer_eq_diag`, `eq_of_map_eq_and_ker_inf_le`,
   `twisted_kummer_cocycle_ratio`, `constructInv_transitivity_index`,
   `telescoping_subgroup_index`, `normalSubgroupInv_subcase4b_index_drop`,
   `simple_quotient_count_bound`, `normalSubgroupInv_circuit_const`, and
   `subcase2a_contragredient_mul`).
2. Lipschitz–`SepPrec`–`ApproxOK` bridges (`slpProd_sub_norm_le`, `eulerTrace_lipschitz_prec`,
   `nf_approx_to_block_sep`).
3. Finite permutation group bounds (`card_hom_zmod_le_two_pow`,
   `relIndex_solvableResidual_le_six_pow`), block-system wreath bridges
   (`induceOnBlocksHom`, `wreath_normalizer_eq_comap_signHom`,
   `case2_exact_extension_recovery`), and `HasWreathTowerRank`.
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive

open Finset BigOperators Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Product-rule Lipschitz propagation (Lemma 1.1) -/

section ProductLipschitz

/-- Norm of a finite product in a `NormedCommRing` with `NormOneClass` is bounded
by `M ^ s.card` when each factor has norm at most `M ≥ 0`. -/
lemma norm_finset_prod_le_pow {ι R : Type*} [DecidableEq ι] [NormedCommRing R] [NormOneClass R]
    (s : Finset ι) (a : ι → R) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ‖∏ i ∈ s, a i‖ ≤ M ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
    calc ‖a x * ∏ i ∈ t, a i‖
        ≤ ‖a x‖ * ‖∏ i ∈ t, a i‖ := norm_mul_le _ _
      _ ≤ M * M ^ t.card :=
          mul_le_mul (ha x (mem_insert_self x t))
            (ih (fun i hi => ha i (mem_insert_of_mem hi))) (norm_nonneg _) hM

/-- Lemma 1.1 (`Full_B_Algorithm.md`):
In any `NormedCommRing` with `NormOneClass` (such as `ℂ`), if `‖a i‖ ≤ M`,
`‖b i‖ ≤ M`, and `‖b i - a i‖ ≤ δ` for all `i ∈ s` (`0 ≤ M`), then
`‖∏ i ∈ s, b i - ∏ i ∈ s, a i‖ ≤ s.card * M ^ (s.card - 1) * δ`. -/
theorem prod_sub_prod_norm_le {ι R : Type*} [DecidableEq ι] [NormedCommRing R] [NormOneClass R]
    (s : Finset ι) (a b : ι → R) (M δ : ℝ) (hM : 0 ≤ M)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (hb : ∀ i ∈ s, ‖b i‖ ≤ M)
    (hd : ∀ i ∈ s, ‖b i - a i‖ ≤ δ) :
    ‖(∏ i ∈ s, b i) - (∏ i ∈ s, a i)‖ ≤ (s.card : ℝ) * M ^ (s.card - 1) * δ := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x t hx ih =>
    have hat : ∀ i ∈ t, ‖a i‖ ≤ M := fun i hi => ha i (mem_insert_of_mem hi)
    have hbt : ∀ i ∈ t, ‖b i‖ ≤ M := fun i hi => hb i (mem_insert_of_mem hi)
    have hdt : ∀ i ∈ t, ‖b i - a i‖ ≤ δ := fun i hi => hd i (mem_insert_of_mem hi)
    have hδ : 0 ≤ δ := le_trans (norm_nonneg _) (hd x (mem_insert_self x t))
    have hprod_a : ‖∏ i ∈ t, a i‖ ≤ M ^ t.card := norm_finset_prod_le_pow t a M hM hat
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hsplit : b x * (∏ i ∈ t, b i) - a x * (∏ i ∈ t, a i) =
        b x * ((∏ i ∈ t, b i) - (∏ i ∈ t, a i)) + (b x - a x) * (∏ i ∈ t, a i) := by
      ring
    rw [hsplit]
    have htri := norm_add_le
      (b x * ((∏ i ∈ t, b i) - (∏ i ∈ t, a i)))
      ((b x - a x) * (∏ i ∈ t, a i))
    have hterm1 : ‖b x * ((∏ i ∈ t, b i) - (∏ i ∈ t, a i))‖ ≤
        M * ((t.card : ℝ) * M ^ (t.card - 1) * δ) := by
      calc ‖b x * ((∏ i ∈ t, b i) - (∏ i ∈ t, a i))‖
          ≤ ‖b x‖ * ‖(∏ i ∈ t, b i) - (∏ i ∈ t, a i)‖ := norm_mul_le _ _
        _ ≤ M * ((t.card : ℝ) * M ^ (t.card - 1) * δ) :=
            mul_le_mul (hb x (mem_insert_self x t)) (ih hat hbt hdt) (norm_nonneg _) hM
    have hterm2 : ‖(b x - a x) * (∏ i ∈ t, a i)‖ ≤ δ * M ^ t.card := by
      calc ‖(b x - a x) * (∏ i ∈ t, a i)‖
          ≤ ‖b x - a x‖ * ‖∏ i ∈ t, a i‖ := norm_mul_le _ _
        _ ≤ δ * M ^ t.card :=
            mul_le_mul (hd x (mem_insert_self x t)) hprod_a (norm_nonneg _) hδ
    have hcard_eq : (t.card + 1 - 1 : ℕ) = t.card := Nat.add_sub_cancel _ 1
    rw [hcard_eq, Nat.cast_add, Nat.cast_one]
    cases ht : t.card with
    | zero =>
      have hte : t = ∅ := Finset.card_eq_zero.mp ht
      subst hte
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, pow_zero, mul_one,
        zero_add, one_mul] at hterm1 hterm2 ⊢
      linarith
    | succ m =>
      have hpow : M * M ^ m = M ^ (m + 1) := (pow_succ' M m).symm
      rw [ht] at hterm1 hterm2
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub] at hterm1
      have hterm1' : M * (((m + 1 : ℕ) : ℝ) * M ^ m * δ) =
          ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * δ := by
        calc M * (((m + 1 : ℕ) : ℝ) * M ^ m * δ)
            = ((m + 1 : ℕ) : ℝ) * (M * M ^ m) * δ := by ring
          _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * δ := by rw [hpow]
      linarith

end ProductLipschitz

/-! ## 2. Intransitive commutator descent (Theorem 3.1 Step 3 and Lemma 2.1(2)) -/

section CommutatorDescent

open scoped commutatorElement

/-- Commutator inclusion for images under a group homomorphism:
`⁅H.map φ, K.map φ⁆ ≤ (H ⊓ K).map φ` whenever `H` and `K` are normal subgroups. -/
lemma commutator_map_le_inf_map {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) (H K : Subgroup G) (hH : H.Normal) (hK : K.Normal) :
    ⁅H.map φ, K.map φ⁆ ≤ (H ⊓ K).map φ := by
  rw [Subgroup.commutator_le]
  rintro x ⟨h, hh, rfl⟩ y ⟨k, hk, rfl⟩
  refine ⟨h * k * h⁻¹ * k⁻¹, ?_, by simp [commutatorElement_def, map_mul, map_inv]⟩
  constructor
  · have h1 : k * h⁻¹ * k⁻¹ ∈ H := hH.conj_mem h⁻¹ (H.inv_mem hh) k
    have h2 : h * (k * h⁻¹ * k⁻¹) ∈ H := H.mul_mem hh h1
    simpa [mul_assoc] using h2
  · have k1 : h * k * h⁻¹ ∈ K := hK.conj_mem k hk h
    exact K.mul_mem k1 (K.inv_mem hk)

/-- Prefix intersection `I_m = K 0 ⊓ ... ⊓ K m` defined by recursion on `m ≤ n`. -/
def prefixInf {G : Type*} [Group G] {n : ℕ} (K : Fin (n + 1) → Subgroup G) :
    (m : ℕ) → m ≤ n → Subgroup G
  | 0, _ => K ⟨0, Nat.zero_lt_succ n⟩
  | m + 1, hm => prefixInf K m (Nat.le_of_succ_le hm) ⊓ K ⟨m + 1, Nat.lt_succ_of_le hm⟩

lemma prefixInf_normal {G : Type*} [Group G] {n : ℕ} (K : Fin (n + 1) → Subgroup G)
    (hnorm : ∀ a, (K a).Normal) : ∀ m (hm : m ≤ n), (prefixInf K m hm).Normal
  | 0, _ => hnorm ⟨0, Nat.zero_lt_succ n⟩
  | m + 1, hm =>
      @Subgroup.normal_inf_normal _ _ _ _
        (prefixInf_normal K hnorm m (Nat.le_of_succ_le hm))
        (hnorm ⟨m + 1, Nat.lt_succ_of_le hm⟩)

lemma prefixInf_le_of_le {G : Type*} [Group G] {n : ℕ} (K : Fin (n + 1) → Subgroup G) :
    ∀ m (hm : m ≤ n) (a : Fin (n + 1)), a.val ≤ m → prefixInf K m hm ≤ K a
  | 0, _, a, ha => by
      have h0 : a = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (Nat.eq_zero_of_le_zero ha)
      rw [h0]
      exact le_refl _
  | m + 1, hm, a, ha => by
      rcases Nat.eq_or_lt_of_le ha with heq | hlt
      · have ha_eq : a = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext heq
        rw [ha_eq]
        exact inf_le_right
      · exact le_trans inf_le_left
          (prefixInf_le_of_le K m (Nat.le_of_succ_le hm) a (Nat.lt_succ_iff.mp hlt))

lemma prefixInf_last_le {G : Type*} [Group G] {n : ℕ} (K : Fin (n + 1) → Subgroup G) :
    prefixInf K n (le_refl n) ≤ ⨅ a : Fin (n + 1), K a := by
  refine le_iInf ?_
  intro a
  exact prefixInf_le_of_le K n (le_refl n) a (Nat.le_of_lt_succ a.isLt)

/-- Theorem 3.1 Step 3 (`NormalSubgroupInv` solvable-quotient lemma):
if `K 0, ..., K n` are normal subgroups of `G` with `⨅ a, K a = ⊥`, and every
`K a` maps onto `⊤ : Subgroup Q` under `φ : G →* Q`, then
`Subgroup.derivedSeries Q n = ⊥` (so `Q` is solvable). -/
theorem derivedSeries_eq_bot_of_surj_normal {G Q : Type*} [Group G] [Group Q]
    (n : ℕ) (K : Fin (n + 1) → Subgroup G) (hnorm : ∀ a, (K a).Normal)
    (hinf : ⨅ a : Fin (n + 1), K a = ⊥)
    (φ : G →* Q) (hsurj : ∀ a : Fin (n + 1), (K a).map φ = ⊤) :
    Subgroup.derivedSeries Q n = ⊥ := by
  have hstep : ∀ m (hm : m ≤ n), Subgroup.derivedSeries Q m ≤ (prefixInf K m hm).map φ := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Subgroup.derivedSeries_zero, prefixInf, hsurj ⟨0, Nat.zero_lt_succ n⟩]
    | succ m ih =>
      intro hm
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      have hI := ih hm'
      have hKm : (K ⟨m + 1, Nat.lt_succ_of_le hm⟩).map φ = ⊤ :=
        hsurj ⟨m + 1, Nat.lt_succ_of_le hm⟩
      calc Subgroup.derivedSeries Q (m + 1)
          = ⁅Subgroup.derivedSeries Q m, Subgroup.derivedSeries Q m⁆ :=
              Subgroup.derivedSeries_succ Q m
        _ ≤ ⁅(prefixInf K m hm').map φ, (⊤ : Subgroup Q)⁆ :=
            Subgroup.commutator_mono hI le_top
        _ = ⁅(prefixInf K m hm').map φ, (K ⟨m + 1, Nat.lt_succ_of_le hm⟩).map φ⁆ := by
            rw [hKm]
        _ ≤ (prefixInf K m hm' ⊓ K ⟨m + 1, Nat.lt_succ_of_le hm⟩).map φ :=
            commutator_map_le_inf_map φ _ _ (prefixInf_normal K hnorm m hm')
              (hnorm ⟨m + 1, Nat.lt_succ_of_le hm⟩)
        _ = (prefixInf K (m + 1) hm).map φ := rfl
  have hlast : Subgroup.derivedSeries Q n ≤ (⨅ a : Fin (n + 1), K a).map φ :=
    le_trans (hstep n (le_refl n)) (Subgroup.map_mono (prefixInf_last_le K))
  rw [hinf, Subgroup.map_bot] at hlast
  exact le_bot_iff.mp hlast

/-- Lemma 2.1(2) (Intransitive simple-quotient descent):
if `K 0, ..., K n` are normal subgroups of `G` with `⨅ a, K a = ⊥`, and
`φ : G →* Q` is surjective onto a nontrivial simple perfect group `Q`
(`⁅⊤, ⊤⁆ = ⊤`), then `K a ≤ φ.ker` for some `a : Fin (n + 1)`. -/
theorem exists_ker_le_of_nonabelian_simple {G Q : Type*} [Group G] [Group Q]
    (n : ℕ) (K : Fin (n + 1) → Subgroup G) (hnorm : ∀ a, (K a).Normal)
    (hinf : ⨅ a : Fin (n + 1), K a = ⊥)
    (φ : G →* Q) (hφ : Function.Surjective φ)
    (hQ_nontriv : (⊤ : Subgroup Q) ≠ ⊥)
    (hQ_simple : ∀ N : Subgroup Q, N.Normal → N = ⊥ ∨ N = ⊤)
    (hQ_perf : (⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ : Subgroup Q) = ⊤) :
    ∃ a : Fin (n + 1), K a ≤ φ.ker := by
  by_contra hnot
  push Not at hnot
  have hsurj : ∀ a : Fin (n + 1), (K a).map φ = ⊤ := by
    intro a
    have hmap_norm : ((K a).map φ).Normal := by
      refine ⟨fun x hx q => ?_⟩
      rcases hx with ⟨k, hk, rfl⟩
      rcases hφ q with ⟨g, rfl⟩
      exact ⟨g * k * g⁻¹, (hnorm a).conj_mem k hk g, by simp [map_mul, map_inv]⟩
    rcases hQ_simple ((K a).map φ) hmap_norm with hbot | htop
    · exfalso
      apply hnot a
      intro g hg
      have hmem : φ g ∈ (K a).map φ := ⟨g, hg, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hmem
    · exact htop
  have hbot : Subgroup.derivedSeries Q n = ⊥ :=
    derivedSeries_eq_bot_of_surj_normal n K hnorm hinf φ hsurj
  have htop : ∀ m : ℕ, Subgroup.derivedSeries Q m = ⊤ := by
    intro m
    induction m with
    | zero => exact Subgroup.derivedSeries_zero Q
    | succ m ihm => rw [Subgroup.derivedSeries_succ, ihm, hQ_perf]
  rw [htop n] at hbot
  exact hQ_nontriv hbot

end CommutatorDescent

/-! ## 3. Unified diagonal-linking kernel & exact extension recovery (Theorems 2.3 and 3.2) -/

section DiagonalLinking

/-- Unified diagonal-linking kernel theorem (Theorems 2.3 and 3.2):
let `A` be a subgroup of `S` with trivial centralizer in `S` (`C_S(A) = 1`;
this holds for `A = A_m ≤ S_m` (`m ≥ 5`) and for `A = T = S` with `Z(T) = 1`).
Let `C` be a linking block with basepoint `c₀ : C` and automorphisms
`β : C → (A ≃* A)` with `β c₀ = refl`. If `u : C → S` has `u c₀ = a₀ ∈ A` and
normalizes the diagonal `D = {c ↦ β c a | a ∈ A}` inside `C → S`, then
`u c = β c a₀` for every `c : C` (so `u ∈ D`). -/
theorem diagonal_normalizer_eq_diag
    {S C : Type*} [Group S] (A : Subgroup S)
    (hcent : ∀ s : S, (∀ a : A, s * (a : S) = (a : S) * s) → s = 1)
    (c₀ : C) (β : C → (A ≃* A)) (hβ0 : β c₀ = MulEquiv.refl A)
    (u : C → S) (a₀ : A) (hu0 : u c₀ = a₀)
    (hnorm : ∀ a : A, ∃ a' : A, ∀ c : C,
      (u c)⁻¹ * ((β c a : A) : S) * u c = ((β c a' : A) : S)) :
    ∀ c : C, u c = ((β c a₀ : A) : S) := by
  intro c
  have hcomm : ∀ x : A, (u c * ((β c a₀ : A) : S)⁻¹) * (x : S) =
      (x : S) * (u c * ((β c a₀ : A) : S)⁻¹) := by
    intro x
    let a : A := (β c).symm x
    have hβa : β c a = x := (β c).apply_symm_apply x
    obtain ⟨a', ha'⟩ := hnorm a
    have ha'0 : ((a' : A) : S) = (a₀ : S)⁻¹ * (a : S) * (a₀ : S) := by
      have h0 := ha' c₀
      rw [hu0, hβ0] at h0
      simpa using h0.symm
    have ha'_eq : a' = a₀⁻¹ * a * a₀ := by
      apply Subtype.ext
      simpa [Subgroup.coe_mul, Subgroup.coe_inv] using ha'0
    have hc := ha' c
    rw [hβa, ha'_eq, map_mul, map_mul, map_inv, hβa] at hc
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hc
    have h1 : (x : S) * u c = u c * (((β c a₀ : A) : S)⁻¹ * (x : S) * ((β c a₀ : A) : S)) := by
      calc (x : S) * u c
          = u c * ((u c)⁻¹ * (x : S) * u c) := by group
        _ = u c * (((β c a₀ : A) : S)⁻¹ * (x : S) * ((β c a₀ : A) : S)) := by rw [hc]
    calc (u c * ((β c a₀ : A) : S)⁻¹) * (x : S)
        = (u c * (((β c a₀ : A) : S)⁻¹ * (x : S) * ((β c a₀ : A) : S))) *
            ((β c a₀ : A) : S)⁻¹ := by group
      _ = ((x : S) * u c) * ((β c a₀ : A) : S)⁻¹ := by rw [← h1]
      _ = (x : S) * (u c * ((β c a₀ : A) : S)⁻¹) := by group
  have hone : u c * ((β c a₀ : A) : S)⁻¹ = 1 := hcent _ hcomm
  exact mul_inv_eq_one.mp hone

/-- Exact extension recovery (`PBar_j = M_cand` in Theorems 2.3 and 3.2):
if `G ≤ M ≤ E`, `π : E →* Q` satisfies `G.map π = M.map π`, and
`π.ker ⊓ M ≤ G`, then `G = M`. -/
theorem eq_of_map_eq_and_ker_inf_le {E Q : Type*} [Group E] [Group Q]
    (π : E →* Q) (G M : Subgroup E)
    (hGM : G ≤ M)
    (hmap : G.map π = M.map π)
    (hker : π.ker ⊓ M ≤ G) :
    G = M := by
  apply le_antisymm hGM
  intro m hm
  have hmem : π m ∈ G.map π := by
    rw [hmap]
    exact ⟨m, hm, rfl⟩
  rcases hmem with ⟨g, hg, hπg⟩
  have hdiff_ker : m * g⁻¹ ∈ π.ker := by
    change π (m * g⁻¹) = 1
    rw [map_mul, map_inv, hπg, mul_inv_cancel]
  have hdiff_M : m * g⁻¹ ∈ M := M.mul_mem hm (M.inv_mem (hGM hg))
  have hdiff_G : m * g⁻¹ ∈ G := hker ⟨hdiff_ker, hdiff_M⟩
  have hm_eq : m = (m * g⁻¹) * g := by group
  rw [hm_eq]
  exact G.mul_mem hdiff_G hg

end DiagonalLinking

/-! ## 4. Case 2a matrix-twisted Kummer cocycle extraction (Section 3.1 Step 4) -/

section TwistedKummer

/-- Section 3.1 Step 4 (`r₂ / r₁ ^ a_g = ζ_g`):
in a field `K` with ring endomorphisms `φ_w, φ_g : K →+* K`, if
`ξ = ζ₀ * Y_v`, `φ_w Y_v = ζ_w * U_w * Y_w`, `φ_g Y_w = ζ_g * U_g * Y_w'`,
`φ_w ζ₀ = ζ₀ ^ a_w`, `φ_g ζ₀ = ζ₀ ^ a_g`, and `φ_g ζ_w = ζ_w ^ a_g`, then
`r₁ = φ_w ξ / (U_w * Y_w)` and `r₂ = φ_g (φ_w ξ) / (φ_g U_w * U_g * Y_w')`
satisfy `r₂ / r₁ ^ a_g = ζ_g`. -/
theorem twisted_kummer_cocycle_ratio {K : Type*} [Field K]
    (φ_w φ_g : K →+* K)
    (ξ Y_v Y_w Y_w' U_w U_g ζ₀ ζ_w ζ_g : K)
    (a_w a_g : ℕ)
    (hYw : Y_w ≠ 0) (hYw' : Y_w' ≠ 0) (hUw : U_w ≠ 0) (hUg : U_g ≠ 0)
    (hζ₀ : ζ₀ ≠ 0) (hζw : ζ_w ≠ 0)
    (hξ : ξ = ζ₀ * Y_v)
    (hYw_eq : φ_w Y_v = ζ_w * U_w * Y_w)
    (hYg_eq : φ_g Y_w = ζ_g * U_g * Y_w')
    (hζ₀w : φ_w ζ₀ = ζ₀ ^ a_w)
    (hζ₀g : φ_g ζ₀ = ζ₀ ^ a_g)
    (hζwg : φ_g ζ_w = ζ_w ^ a_g) :
    let r₁ := φ_w ξ / (U_w * Y_w)
    let r₂ := φ_g (φ_w ξ) / (φ_g U_w * U_g * Y_w')
    r₁ = ζ₀ ^ a_w * ζ_w ∧ r₂ = r₁ ^ a_g * ζ_g ∧ r₂ / r₁ ^ a_g = ζ_g := by
  have hφUw : φ_g U_w ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors φ_g φ_g.injective (mem_nonZeroDivisors_of_ne_zero hUw)
  have hξw : φ_w ξ = (ζ₀ ^ a_w * ζ_w) * (U_w * Y_w) := by
    rw [hξ, map_mul, hζ₀w, hYw_eq]
    ring
  have hr1 : φ_w ξ / (U_w * Y_w) = ζ₀ ^ a_w * ζ_w := by
    rw [hξw, mul_div_cancel_right₀ _ (mul_ne_zero hUw hYw)]
  have hξwg : φ_g (φ_w ξ) = ((ζ₀ ^ a_w * ζ_w) ^ a_g * ζ_g) * (φ_g U_w * U_g * Y_w') := by
    rw [hξw, map_mul, map_mul, map_mul, map_pow, hζ₀g, hζwg, hYg_eq]
    ring
  have hden2 : φ_g U_w * U_g * Y_w' ≠ 0 := mul_ne_zero (mul_ne_zero hφUw hUg) hYw'
  have hr2 : φ_g (φ_w ξ) / (φ_g U_w * U_g * Y_w') = (ζ₀ ^ a_w * ζ_w) ^ a_g * ζ_g := by
    rw [hξwg, mul_div_cancel_right₀ _ hden2]
  have hr1_ne : (ζ₀ ^ a_w * ζ_w) ^ a_g ≠ 0 :=
    pow_ne_zero a_g (mul_ne_zero (pow_ne_zero a_w hζ₀) hζw)
  refine ⟨hr1, ?_, ?_⟩
  · rw [hr2, hr1]
  · rw [hr2, hr1, mul_div_cancel_left₀ _ hr1_ne]

end TwistedKummer

/-! ## 5. Subgroup index identities for `ConstructInv` and Case 2a -/

section IndexIdentities

/-- Theorem 2.2 Step 2 (`ConstructInv` block transitivity):
if `M₁, G_B1 ≤ G` (finite) satisfy `[G_B1 : M₁ ⊓ G_B1] = [G : M₁]`, then
`[M₁ : M₁ ⊓ G_B1] = [G : G_B1]`, proving `M₁` is transitive on the `d = [G : G_B1]` blocks. -/
theorem constructInv_transitivity_index {G : Type*} [Group G] [Finite G]
    (M₁ G_B1 : Subgroup G)
    (heq : (M₁ ⊓ G_B1).relIndex G_B1 = M₁.index) :
    (M₁ ⊓ G_B1).relIndex M₁ = G_B1.index := by
  have h1 : (M₁ ⊓ G_B1).index = (M₁ ⊓ G_B1).relIndex M₁ * M₁.index :=
    (Subgroup.relIndex_mul_index (show M₁ ⊓ G_B1 ≤ M₁ from inf_le_left)).symm
  have h2 : (M₁ ⊓ G_B1).index = (M₁ ⊓ G_B1).relIndex G_B1 * G_B1.index :=
    (Subgroup.relIndex_mul_index (show M₁ ⊓ G_B1 ≤ G_B1 from inf_le_right)).symm
  have hpos : 0 < M₁.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [heq] at h2
  have hmul : (M₁ ⊓ G_B1).relIndex M₁ * M₁.index = G_B1.index * M₁.index := by
    linarith [mul_comm M₁.index G_B1.index]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Four-step telescoping index identity for Case 2a (`W_v ≤ S₀ ≤ S_{P,0} ≤ S_P ≤ P_cyc`):
`[P_cyc : W_v] = [P_cyc : S_P] * [S_P : S_{P,0}] * [S_{P,0} : S₀] * [S₀ : W_v]`. -/
theorem telescoping_subgroup_index {G : Type*} [Group G]
    (W_v S₀ S_P0 S_P : Subgroup G)
    (h1 : W_v ≤ S₀) (h2 : S₀ ≤ S_P0) (h3 : S_P0 ≤ S_P) :
    W_v.index = S_P.index * S_P0.relIndex S_P * S₀.relIndex S_P0 * W_v.relIndex S₀ := by
  have hWS : W_v.relIndex S_P = W_v.relIndex S₀ * S₀.relIndex S_P0 * S_P0.relIndex S_P := by
    have a := Subgroup.relIndex_mul_relIndex W_v S₀ S_P0 h1 h2
    have b := Subgroup.relIndex_mul_relIndex W_v S_P0 S_P (le_trans h1 h2) h3
    rw [← b, ← a]
  have htop := Subgroup.relIndex_mul_index (le_trans (le_trans h1 h2) h3)
  rw [← htop, hWS]
  ring

/-- Theorem 3.1 Subcase 4b index drop (`NormalSubgroupInv`):
if `U ≤ W' ≤ G'`, `W' ⊓ G'_{B₁} ≤ Ũ_{B₁} ≤ G'_{B₁}`, and
`[W' : W' ⊓ G'_{B₁}] = [G' : G'_{B₁}]` (block transitivity of `W'`), then
`[G'_{B₁} : Ũ_{B₁}] ≤ [G' : W']` and `[W' : U] * [G'_{B₁} : Ũ_{B₁}] ≤ [G' : U]`. -/
theorem normalSubgroupInv_subcase4b_index_drop {G : Type*} [Group G] [Finite G]
    (U W' G_B1 U_tilde : Subgroup G)
    (hUW : U ≤ W')
    (hUt_le : U_tilde ≤ G_B1)
    (hWcap : W' ⊓ G_B1 ≤ U_tilde)
    (htrans : (W' ⊓ G_B1).relIndex W' = G_B1.index) :
    U_tilde.relIndex G_B1 ≤ W'.index ∧
      U.relIndex W' * U_tilde.relIndex G_B1 ≤ U.index := by
  have h1 : (W' ⊓ G_B1).index = (W' ⊓ G_B1).relIndex W' * W'.index :=
    (Subgroup.relIndex_mul_index (show W' ⊓ G_B1 ≤ W' from inf_le_left)).symm
  have h2 : (W' ⊓ G_B1).index = (W' ⊓ G_B1).relIndex G_B1 * G_B1.index :=
    (Subgroup.relIndex_mul_index (show W' ⊓ G_B1 ≤ G_B1 from inf_le_right)).symm
  have hpos : 0 < G_B1.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [htrans] at h1
  have heq : W'.index = (W' ⊓ G_B1).relIndex G_B1 := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    linarith [mul_comm G_B1.index W'.index]
  have hle : U_tilde.relIndex G_B1 ≤ (W' ⊓ G_B1).relIndex G_B1 := by
    have hmul := Subgroup.relIndex_mul_relIndex (W' ⊓ G_B1) U_tilde G_B1 hWcap hUt_le
    have hpos_r : 0 < (W' ⊓ G_B1).relIndex U_tilde := by
      rw [Subgroup.relIndex]
      exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    calc U_tilde.relIndex G_B1
        = 1 * U_tilde.relIndex G_B1 := (one_mul _).symm
      _ ≤ (W' ⊓ G_B1).relIndex U_tilde * U_tilde.relIndex G_B1 := Nat.mul_le_mul_right _ hpos_r
      _ = (W' ⊓ G_B1).relIndex G_B1 := hmul
  have hm : U_tilde.relIndex G_B1 ≤ W'.index := heq ▸ hle
  refine ⟨hm, ?_⟩
  have hUW_idx : U.relIndex W' * W'.index = U.index := Subgroup.relIndex_mul_index hUW
  calc U.relIndex W' * U_tilde.relIndex G_B1
      ≤ U.relIndex W' * W'.index := Nat.mul_le_mul_left _ hm
    _ = U.index := hUW_idx

end IndexIdentities

/-! ## 6. Arithmetic bounds and contragredient homomorphism identities -/

section RefereeBounds

/-- Lemma 2.1(2) primitive non-giant simple-quotient count bound:
if `60 ^ q ≤ 4 ^ d`, then `2 * q ≤ d` (so `q ≤ d / 2`), and for `d, b ≥ 2`,
`d / 2 + b / 2 ≤ (d * b) / 2`. -/
theorem simple_quotient_count_bound {q d b : ℕ}
    (hpow : 60 ^ q ≤ 4 ^ d) (hd : 2 ≤ d) (hb : 2 ≤ b) :
    2 * q ≤ d ∧ d / 2 + b / 2 ≤ (d * b) / 2 := by
  refine ⟨?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    have h16 : (16 : ℕ) ^ q ≤ 60 ^ q := Nat.pow_le_pow_left (by norm_num) q
    have h4 : 4 ^ (2 * q) = 16 ^ q := by
      rw [pow_mul]
      norm_num
    have hstrict : 4 ^ d < 4 ^ (2 * q) := Nat.pow_lt_pow_right (by norm_num) hgt
    omega
  · have hsum : d + b ≤ d * b := by nlinarith
    omega

/-- Theorem 3.1 circuit-size constant bound for `NormalSubgroupInv`:
for every `r ≥ 2`, `(9 * r ^ 3 + 2) * 8 ^ (r - 1) ≤ 10 * 16 ^ r`. -/
theorem normalSubgroupInv_circuit_const {r : ℕ} (hr : 2 ≤ r) :
    (9 * r ^ 3 + 2) * 8 ^ (r - 1) ≤ 10 * 16 ^ r := by
  have hpoly : 9 * r ^ 3 + 2 ≤ 80 * 2 ^ r := by
    have h4 : ∀ n, 4 ≤ n → 9 * n ^ 3 + 2 ≤ 80 * 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hcub : 4 * k ^ 2 ≤ k ^ 3 := by
          calc 4 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
            _ = k ^ 3 := by ring
        have hstep : 9 * (k + 1) ^ 3 + 2 ≤ 2 * (9 * k ^ 3 + 2) := by nlinarith
        have hpow : 80 * 2 ^ (k + 1) = 2 * (80 * 2 ^ k) := by ring
        linarith
    rcases lt_or_ge r 4 with hlt | hge
    · interval_cases r <;> norm_num
    · exact h4 r hge
  have h8 : 8 * 8 ^ (r - 1) = 8 ^ r := by
    cases r with
    | zero => omega
    | succ m =>
      simp [pow_succ']
  calc (9 * r ^ 3 + 2) * 8 ^ (r - 1)
      ≤ (80 * 2 ^ r) * 8 ^ (r - 1) := Nat.mul_le_mul_right _ hpoly
    _ = 10 * 2 ^ r * (8 * 8 ^ (r - 1)) := by ring
    _ = 10 * 2 ^ r * 8 ^ r := by rw [h8]
    _ = 10 * (2 * 8) ^ r := by rw [mul_pow]; ring
    _ = 10 * 16 ^ r := by norm_num

/-- Section 3.1 Step 2 contragredient matrix right-action homomorphism:
if `k₁ * ℓ a (h₁ * q * h₁⁻¹) = ∑ b, M₁ a b * ℓ b q` and
`k₂ * ℓ a (h₂ * q * h₂⁻¹) = ∑ b, M₂ a b * ℓ b q`, then
`(k₁ * k₂) * ℓ a ((h₁ * h₂) * q * (h₁ * h₂)⁻¹) = ∑ c, (M₁ * M₂) a c * ℓ c q`. -/
theorem subcase2a_contragredient_mul
    {G R : Type*} [Group G] [CommRing R] {e : ℕ}
    (ℓ : Fin e → G → R)
    (h₁ h₂ : G) (k₁ k₂ : R)
    (M₁ M₂ : Matrix (Fin e) (Fin e) R)
    (hM1 : ∀ (a : Fin e) (q : G), k₁ * ℓ a (h₁ * q * h₁⁻¹) = ∑ b : Fin e, M₁ a b * ℓ b q)
    (hM2 : ∀ (a : Fin e) (q : G), k₂ * ℓ a (h₂ * q * h₂⁻¹) = ∑ b : Fin e, M₂ a b * ℓ b q) :
    ∀ (a : Fin e) (q : G),
      (k₁ * k₂) * ℓ a ((h₁ * h₂) * q * (h₁ * h₂)⁻¹) =
        ∑ c : Fin e, (M₁ * M₂) a c * ℓ c q := by
  intro a q
  have hconj : (h₁ * h₂) * q * (h₁ * h₂)⁻¹ = h₁ * (h₂ * q * h₂⁻¹) * h₁⁻¹ := by group
  rw [hconj, mul_comm k₁ k₂, mul_assoc, hM1 a (h₂ * q * h₂⁻¹), Finset.mul_sum]
  have hinner : ∀ b : Fin e,
      k₂ * (M₁ a b * ℓ b (h₂ * q * h₂⁻¹)) =
        ∑ c : Fin e, (M₁ a b * M₂ b c) * ℓ c q := by
    intro b
    calc k₂ * (M₁ a b * ℓ b (h₂ * q * h₂⁻¹))
        = M₁ a b * (k₂ * ℓ b (h₂ * q * h₂⁻¹)) := by ring
      _ = M₁ a b * ∑ c : Fin e, M₂ b c * ℓ c q := by rw [hM2 b q]
      _ = ∑ c : Fin e, M₁ a b * (M₂ b c * ℓ c q) := Finset.mul_sum _ _ _
      _ = ∑ c : Fin e, (M₁ a b * M₂ b c) * ℓ c q := by
          refine Finset.sum_congr rfl (fun c _ => by ring)
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro c _
  simp only [Matrix.mul_apply, Finset.sum_mul]

end RefereeBounds

/-! ## 7. Lipschitz–`SepPrec`–`ApproxOK` bridge lemmas -/

section LipschitzBridges

/-- Product-rule perturbation bound for a `Finset` of `SLP n` expressions evaluated via
`SLP.evalApprox` at precision `p` from approximate inputs `y` within `δ` of `x`. -/
theorem slpProd_sub_norm_le {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (T : ι → SLP n) (x : Fin n → ℂ) (y : Fin n → ℚ × ℚ) (p : ℕ)
    {M ε : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ j ∈ s, ‖(T j).eval x‖ ≤ M ∧
      ‖toC ((T j).evalApprox p y)‖ ≤ M ∧
      ‖toC ((T j).evalApprox p y) - (T j).eval x‖ ≤ ε) :
    ‖(∏ j ∈ s, toC ((T j).evalApprox p y)) - (∏ j ∈ s, (T j).eval x)‖ ≤
      (s.card : ℝ) * M ^ (s.card - 1) * ε :=
  prod_sub_prod_norm_le s (fun j => (T j).eval x) (fun j => toC ((T j).evalApprox p y))
    M ε hM (fun j hj => (hbound j hj).1) (fun j hj => (hbound j hj).2.1)
    (fun j hj => (hbound j hj).2.2)

/-- Product-rule perturbation bound combined with `SLP.norm_evalApprox_sub_eval_le_of_deg` and
`SLP.norm_values_le_deg` on a labelled polynomial input `GoodInput f a ℓ`. -/
theorem slpProd_eval_sub_norm_le {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (T : ι → SLP f.natDegree) (p : ℕ)
    {M : ℝ} (hM : 1 ≤ M)
    (hM_deg : ∀ j ∈ s, (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg + 1 ≤ M)
    (hsmall : ∀ j ∈ s,
      (4 * (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg) ^ (T j).depth *
        ((2 : ℝ) ^ (-(p : ℤ)) + (2 : ℝ) ^ (-(p : ℤ))) ≤ 1) :
    let c := (labApproxP f a p).run O
    let y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
    ‖(∏ j ∈ s, toC ((T j).evalApprox p y)) - (∏ j ∈ s, slpVal ℓ (T j))‖ ≤
      (s.card : ℝ) * M ^ (s.card - 1) *
        (((s.sup fun j => (4 * (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg) ^ (T j).depth : ℕ) : ℝ) *
          (2 * (2 : ℝ) ^ (-(p : ℤ)))) := by
  intro c y
  have hm := hg.1
  have hx : ∀ i : Fin f.natDegree, ‖(ℓ i : ℂ)‖ ≤ 2 ^ polySize f :=
    fun i => norm_root_le hm (ℓ i).2
  have hR : (1 : ℝ) ≤ 2 ^ polySize f := one_le_pow₀ (by norm_num)
  have hc := (labApprox_spec hO hg p).2
  have hxy : ∀ i : Fin f.natDegree, ‖toC (y i) - (ℓ i : ℂ)‖ ≤ (2 : ℝ) ^ (-(p : ℤ)) :=
    fun i => (hc i).le
  set E_supN : ℕ := s.sup fun j =>
    (4 * (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg) ^ (T j).depth
  refine slpProd_sub_norm_le s T (fun i => (ℓ i : ℂ)) y p (by linarith) fun j hj => ?_
  have herr := SLP.norm_evalApprox_sub_eval_le_of_deg (T j) (fun i => (ℓ i : ℂ)) y p hR hx
    (by positivity) hxy (hsmall j hj)
  have hval_le : ‖(T j).eval fun i => (ℓ i : ℂ)‖ ≤
      (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg := by
    cases hgs : (T j).gates with
    | nil =>
      simp only [SLP.eval, SLP.values, hgs, slpScan]
      exact le_trans (by simp) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR))
    | cons g gs =>
      have hne : (T j).values (fun i => (ℓ i : ℂ)) ≠ [] := by
        apply List.ne_nil_of_length_pos
        simp only [SLP.values, hgs, length_slpScan]
        simp
      have hmem : (T j).eval (fun i => (ℓ i : ℂ)) ∈ (T j).values (fun i => (ℓ i : ℂ)) := by
        simp only [SLP.eval]
        cases hv : (T j).values (fun i => (ℓ i : ℂ)) with
        | nil => exact absurd hv hne
        | cons a as =>
          have key : ∀ (x : ℂ) (xs : List ℂ), (x :: xs).getLastD 0 ∈ x :: xs := by
            intro x xs
            induction xs generalizing x with
            | nil => simp [List.getLastD]
            | cons y ys ih =>
              simp only [List.getLastD, List.getLast?_cons_cons] at ih ⊢
              exact List.mem_cons_of_mem x (ih y)
          exact key a as
      exact SLP.norm_values_le_deg (T j) _ hR hx _ hmem
  have hval_M : ‖(T j).eval fun i => (ℓ i : ℂ)‖ ≤ M :=
    hval_le.trans (by linarith [hM_deg j hj])
  have happ_M : ‖toC ((T j).evalApprox p y)‖ ≤ M := by
    have herr1 : ‖toC ((T j).evalApprox p y) - (T j).eval fun i => (ℓ i : ℂ)‖ ≤ 1 :=
      herr.trans (hsmall j hj)
    have htri := norm_add_le (toC ((T j).evalApprox p y) - (T j).eval fun i => (ℓ i : ℂ))
      ((T j).eval fun i => (ℓ i : ℂ))
    simp only [sub_add_cancel] at htri
    linarith [hM_deg j hj]
  have hsup_leN : (4 * (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg) ^ (T j).depth ≤ E_supN :=
    Finset.le_sup (f := fun j =>
      (4 * (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg) ^ (T j).depth) hj
  have hsup_le : ((4 * (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg) ^ (T j).depth : ℝ) ≤
      (E_supN : ℝ) := by
    exact_mod_cast hsup_leN
  have herr_sup : ‖toC ((T j).evalApprox p y) - (T j).eval fun i => (ℓ i : ℂ)‖ ≤
      (E_supN : ℝ) * (2 * (2 : ℝ) ^ (-(p : ℤ))) := by
    refine herr.trans ?_
    rw [two_mul]
    push_cast at hsup_le ⊢
    exact mul_le_mul_of_nonneg_right hsup_le (by positivity)
  exact ⟨hval_M, happ_M, herr_sup⟩

/-- Euler-trace interpolation precision bridge: wraps `Core.roundPoly_interpolate_approx`
when node approximations and values are within `ε` satisfying `ε * interpErr |O| B δ < 1/2`. -/
theorem eulerTrace_lipschitz_prec {ι : Type*} [DecidableEq ι] (O : Finset ι)
    (v v' r r' : ι → ℂ) {u : ℤ[X]} (hdeg : u.natDegree < O.card)
    (hu : ∀ c ∈ O, aeval (v c) u = r c) {ε δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hεδ : 4 * ε ≤ δ) (he1 : ε * (4 * (B + 2) / δ ^ 2 + 1 / δ) ≤ 1)
    (hsep : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → δ ≤ ‖v i - v j‖) (hv : ∀ i ∈ O, ‖v i‖ ≤ B)
    (hr : ∀ i ∈ O, ‖r i‖ ≤ B) (hv' : ∀ i ∈ O, ‖v' i - v i‖ ≤ ε)
    (hr' : ∀ i ∈ O, ‖r' i - r i‖ ≤ ε) (hsmall : ε * interpErr O.card B δ < 1 / 2) :
    GaloisGroups.roundPoly (Lagrange.interpolate O v' r') O.card = u :=
  roundPoly_interpolate_approx O v v' r r' hdeg hu hδ hB hε0 hε1 hεδ he1 hsep hv hr hv' hr' hsmall

/-- Bridge connecting `NFData.Valid K` and `approxNFGen_spec` to exact block-resolvent
coefficient separation: `approxNFGenP K P` approximates `K.gen` within `2^{-P}` and
strictly closer to `K.gen` than to any other root of `K.μ` once
`matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2) + 2 ≤ P`. -/
theorem nf_approx_to_block_sep {O : GOracle} (hO : Level0Spec O)
    {K : NFData} (hK : K.Valid) {P : ℕ}
    (hP : matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2) + 2 ≤ P) :
    let z := (approxNFGenP K P).run O
    ‖toC z - K.gen‖ < (2 : ℝ) ^ (-(P : ℤ)) ∧
    ∀ β ∈ (fQ K.μ).rootSet ℂ, β ≠ K.gen → 3 * ‖toC z - K.gen‖ < ‖K.gen - β‖ := by
  intro z
  have hz : ‖toC z - K.gen‖ < (2 : ℝ) ^ (-(P : ℤ)) := approxNFGen_spec hO hK P
  refine ⟨hz, fun β hβ hne => ?_⟩
  have hm := hK.1
  have hirr := hK.2.1
  have hsep : (fQ K.μ).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  have hnotnear : β ∉ K.nearRoots := fun hmem =>
    hne (hK.2.2.unique hmem (K.gen_mem_nearRoots hK))
  have hge : (2 : ℝ) ^ (-(K.radius : ℤ)) ≤ ‖toC K.approx - β‖ := by
    rw [norm_sub_rev]
    exact not_lt.1 fun hlt => hnotnear ⟨hβ, hlt⟩
  have hltgen : ‖toC K.approx - K.gen‖ < (2 : ℝ) ^ (-(K.radius : ℤ)) := by
    rw [norm_sub_rev]
    exact (K.gen_mem_nearRoots hK).2
  have hlt : ‖toC K.approx - K.gen‖ < ‖toC K.approx - β‖ := lt_of_lt_of_le hltgen hge
  have hmarg := dist_margin hm hsep K.approx (K.gen_isRoot hK) hβ hlt
    (T := polySize K.μ + 1 + approxSize K.approx + 2) (by omega)
  have htri : ‖toC K.approx - β‖ ≤ ‖toC K.approx - K.gen‖ + ‖K.gen - β‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (toC K.approx) K.gen β
    linarith
  have hgap : ((2 : ℝ) ^ matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2))⁻¹ ≤
      ‖K.gen - β‖ := by
    linarith
  have hpow : 3 * (2 : ℝ) ^ (-(P : ℤ)) ≤
      ((2 : ℝ) ^ matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
    set M := matchExp K.μ.natDegree (polySize K.μ + 1 + approxSize K.approx + 2)
    have hMP : (2 : ℝ) ^ (M + 2) ≤ (2 : ℝ) ^ P := pow_le_pow_right₀ (by norm_num) hP
    have hinv : ((2 : ℝ) ^ P)⁻¹ ≤ ((2 : ℝ) ^ (M + 2))⁻¹ := inv_anti₀ (by positivity) hMP
    have h4 : 3 * ((2 : ℝ) ^ (M + 2))⁻¹ ≤ ((2 : ℝ) ^ M)⁻¹ := by
      rw [pow_add, mul_inv]
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ M)⁻¹ := by positivity
      norm_num
      linarith
    linarith
  linarith

end LipschitzBridges

/-! ## 8. Group bounds, block-system homomorphisms, and wreath-tower specifications -/

section GroupBoundsAndWreathBridges

/-- Helper: `p ≤ 2 ^ (p - 1)` for every natural number `p ≥ 2`. -/
private lemma nat_le_two_pow_pred {p : ℕ} (hp : 2 ≤ p) : p ≤ 2 ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : k - 1 + 1 = k := by omega
    rw [Nat.add_sub_cancel, show k = (k - 1) + 1 from h1.symm, pow_succ]
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- Helper: for any finite `p`-group `Q` and prime `p`,
`Nat.card (Q →* Multiplicative (ZMod p)) ≤ Nat.card Q`. -/
private lemma card_hom_pgroup_le {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) (Q : Type*) [Group Q] [Finite Q],
      Nat.card Q = n → IsPGroup p Q → Nat.card (Q →* Multiplicative (ZMod p)) ≤ Nat.card Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ _ hcard hP
    classical
    haveI : Fintype Q := Fintype.ofFinite Q
    by_cases htriv : Nat.card Q ≤ 1
    · have hsub : Subsingleton Q :=
        Fintype.card_le_one_iff_subsingleton.1 (by simpa [Nat.card_eq_fintype_card] using htriv)
      have hsubHom : Subsingleton (Q →* Multiplicative (ZMod p)) :=
        ⟨fun f g => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩
      haveI : Fintype (Q →* Multiplicative (ZMod p)) := Fintype.ofFinite _
      have hc1 : Nat.card (Q →* Multiplicative (ZMod p)) ≤ 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.2 hsubHom
      have hpos : 1 ≤ Nat.card Q := Nat.card_pos
      omega
    · have hgt1 : 1 < Nat.card Q := by omega
      have : Nontrivial Q :=
        Fintype.one_lt_card_iff_nontrivial.1 (by simpa [Nat.card_eq_fintype_card] using hgt1)
      have : Nontrivial (Subgroup.center Q) := hP.center_nontrivial
      have hZP : IsPGroup p (Subgroup.center Q) := hP.to_subgroup (Subgroup.center Q)
      obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).1 hZP
      haveI : Fintype (Subgroup.center Q) := Fintype.ofFinite _
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, Nat.card_eq_fintype_card] at hk
        have hsub : Subsingleton (Subgroup.center Q) := Fintype.card_le_one_iff_subsingleton.1 hk.le
        exact false_of_nontrivial_of_subsingleton (Subgroup.center Q)
      have hp_dvd : p ∣ Fintype.card (Subgroup.center Q) := by
        rw [← Nat.card_eq_fintype_card, hk]
        exact dvd_pow_self p hk_pos.ne'
      obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd
      have hz_ord' : orderOf z.1 = p := (Subgroup.orderOf_coe z).trans hz_ord
      let N : Subgroup Q := Subgroup.zpowers z.1
      have hN_card : Nat.card N = p := by
        rw [Nat.card_zpowers, hz_ord']
      have hN_norm : N.Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        have hzc : g * z.1 = z.1 * g := Subgroup.mem_center_iff.mp z.2 g
        have hcomm : Commute g z.1 := hzc
        have hmc : g * z.1 ^ m = z.1 ^ m * g := hcomm.zpow_right m
        rw [hmc, mul_inv_cancel_right]
        exact Subgroup.mem_zpowers_iff.2 ⟨m, rfl⟩
      letI : N.Normal := hN_norm
      have hQ_eq : Nat.card (Q ⧸ N) * Nat.card N = Nat.card Q := Subgroup.card_eq_card_quotient_mul_card_subgroup N |>.symm
      rw [hN_card] at hQ_eq
      have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hQN_lt : Nat.card (Q ⧸ N) < n := by
        have hpos : 0 < Nat.card (Q ⧸ N) := Nat.card_pos
        nlinarith
      have hQN_P : IsPGroup p (Q ⧸ N) := hP.to_quotient N
      have hih := ih (Nat.card (Q ⧸ N)) hQN_lt (Q ⧸ N) rfl hQN_P
      let resN : (Q →* Multiplicative (ZMod p)) →* (N →* Multiplicative (ZMod p)) :=
        { toFun := fun φ => φ.comp N.subtype
          map_one' := by ext; simp
          map_mul' := fun φ ψ => by ext; simp }
      haveI : Finite ((Q ⧸ N) →* Multiplicative (ZMod p)) :=
        Finite.of_injective (fun ψ : (Q ⧸ N) →* Multiplicative (ZMod p) => (ψ : (Q ⧸ N) → Multiplicative (ZMod p)))
          DFunLike.coe_injective
      haveI : Finite (N →* Multiplicative (ZMod p)) :=
        Finite.of_injective (fun ψ : N →* Multiplicative (ZMod p) => (ψ : N → Multiplicative (ZMod p)))
          DFunLike.coe_injective
      haveI : Finite (Q →* Multiplicative (ZMod p)) :=
        Finite.of_injective (fun ψ : Q →* Multiplicative (ZMod p) => (ψ : Q → Multiplicative (ZMod p)))
          DFunLike.coe_injective
      have hker_le : Nat.card resN.ker ≤ Nat.card ((Q ⧸ N) →* Multiplicative (ZMod p)) := by
        refine Nat.card_le_card_of_injective
          (fun f : resN.ker => QuotientGroup.lift N f.1 (fun x hx => by
            have hf : resN f.1 = 1 := f.2
            have := congrArg (fun g : N →* Multiplicative (ZMod p) => g ⟨x, hx⟩) hf
            simpa [resN] using this)) ?_
        intro f g hfg
        apply Subtype.ext
        ext q
        have hq := congrArg (fun h : (Q ⧸ N) →* Multiplicative (ZMod p) => h (QuotientGroup.mk q)) hfg
        simpa using hq
      have hN_hom_le : Nat.card (N →* Multiplicative (ZMod p)) ≤ p := by
        have hinj : Function.Injective
            (fun (φ : N →* Multiplicative (ZMod p)) => φ ⟨z.1, Subgroup.mem_zpowers z.1⟩) := by
          intro φ ψ h
          ext ⟨x, hx⟩
          obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
          change φ (⟨z.1, Subgroup.mem_zpowers z.1⟩ ^ m) = ψ (⟨z.1, Subgroup.mem_zpowers z.1⟩ ^ m)
          rw [map_zpow, map_zpow]
          exact congrArg (· ^ m) h
        refine (Nat.card_le_card_of_injective _ hinj).trans ?_
        have hZp : Nat.card (Multiplicative (ZMod p)) = p := by
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_nat_card]
          simp [ZMod.card]
        exact le_of_eq hZp
      have hrange_le : Nat.card resN.range ≤ p :=
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hN_hom_le
      have hprod := Subgroup.card_mul_index resN.ker
      rw [Subgroup.index_ker] at hprod
      calc Nat.card (Q →* Multiplicative (ZMod p))
          = Nat.card resN.ker * Nat.card resN.range := hprod.symm
        _ ≤ Nat.card ((Q ⧸ N) →* Multiplicative (ZMod p)) * p :=
            Nat.mul_le_mul hker_le hrange_le
        _ ≤ Nat.card (Q ⧸ N) * p := Nat.mul_le_mul_right p hih
        _ = Nat.card Q := hQ_eq

/-- Lemma 1.1 (`Extraction_and_V.md`): for every subgroup `H ≤ Perm (Fin r)` and prime `p`,
`Nat.card (H →* Multiplicative (ZMod p)) ≤ 2 ^ (r - 1)`. -/
theorem card_hom_zmod_le_two_pow {r p : ℕ} [Fact p.Prime] (H : Subgroup (Perm (Fin r))) :
    Nat.card (H →* Multiplicative (ZMod p)) ≤ 2 ^ (r - 1) := by
  classical
  let Q : Sylow p H := default
  let resQ : (H →* Multiplicative (ZMod p)) → (Q →* Multiplicative (ZMod p)) :=
    fun φ => φ.comp Q.toSubgroup.subtype
  have hres_inj : Function.Injective resQ := by
    intro φ₁ φ₂ h
    ext x
    let φ : H →* Multiplicative (ZMod p) := φ₁ * φ₂⁻¹
    have hQle : Q.toSubgroup ≤ φ.ker := by
      intro q hq
      have hq' := congrArg (fun ψ : Q →* Multiplicative (ZMod p) => ψ ⟨q, hq⟩) h
      change φ₁ q = φ₂ q at hq'
      change φ₁ q * (φ₂ q)⁻¹ = 1
      rw [hq', mul_inv_cancel]
    have hdvd_idx : φ.ker.index ∣ Q.toSubgroup.index := Subgroup.index_dvd_of_le hQle
    have hnot_dvd : ¬ p ∣ Q.toSubgroup.index := Q.not_dvd_index
    have hdvd_p : φ.ker.index ∣ p := by
      rw [Subgroup.index_ker]
      have hcard_range : Nat.card φ.range ∣ Nat.card (Multiplicative (ZMod p)) :=
        Subgroup.card_subgroup_dvd_card φ.range
      have hZp : Nat.card (Multiplicative (ZMod p)) = p := by simp [ZMod.card]
      rwa [hZp] at hcard_range
    have hcop : Nat.Coprime p Q.toSubgroup.index := (Fact.out : p.Prime).coprime_iff_not_dvd.2 hnot_dvd
    have hidx1 : φ.ker.index = 1 := by
      rcases (Nat.dvd_prime Fact.out).1 hdvd_p with h1 | hp_eq
      · exact h1
      · exfalso; rw [hp_eq] at hdvd_idx; exact hnot_dvd hdvd_idx
    have hker_top : φ.ker = ⊤ := Subgroup.index_eq_one.1 hidx1
    have hx_ker : x ∈ φ.ker := hker_top ▸ Subgroup.mem_top x
    change φ₁ x * (φ₂ x)⁻¹ = 1 at hx_ker
    exact (mul_inv_eq_one (G := Multiplicative (ZMod p))).1 hx_ker
  haveI : Finite (Q →* Multiplicative (ZMod p)) :=
    Finite.of_injective (fun ψ : Q →* Multiplicative (ZMod p) => (ψ : Q → Multiplicative (ZMod p)))
      DFunLike.coe_injective
  have hcard1 : Nat.card (H →* Multiplicative (ZMod p)) ≤ Nat.card (Q →* Multiplicative (ZMod p)) :=
    Nat.card_le_card_of_injective resQ hres_inj
  have hcardQ : Nat.card Q ≤ Nat.card Q := le_rfl
  have hP : IsPGroup p Q := Q.isPGroup
  have hcard2 := card_hom_pgroup_le (Nat.card Q) Q rfl hP
  have hdvd_H : Nat.card Q ∣ Nat.card H := Subgroup.card_subgroup_dvd_card Q.toSubgroup
  have hdvd_S : Nat.card H ∣ Nat.card (Perm (Fin r)) := Subgroup.card_subgroup_dvd_card H
  have hdvd_fac : Nat.card Q ∣ r.factorial := by
    have hS : Nat.card (Perm (Fin r)) = r.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    exact hdvd_H.trans (hS ▸ hdvd_S)
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).1 hP
  have hk_le : k ≤ (r - 1) / (p - 1) := by
    have hpk_dvd : p ^ k ∣ r.factorial := hk ▸ hdvd_fac
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [Nat.factorial_zero] at hpk_dvd
      have hpk_eq : p ^ k = 1 := Nat.eq_one_of_dvd_one hpk_dvd
      have hk0 : k = 0 := by
        by_contra hne
        have : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hne
        omega
      simp [hk0]
    · have hk_mult : k ≤ multiplicity p r.factorial :=
        (multiplicity_dvd_iff_le (Nat.factorial_ne_zero r)).1 hpk_dvd
      have hlt := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hr0
      have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
      have hmul : (p - 1) * k ≤ r - 1 := by
        calc (p - 1) * k ≤ (p - 1) * multiplicity p r.factorial := Nat.mul_le_mul_left _ hk_mult
          _ ≤ r - 1 := by omega
      exact (Nat.le_div_iff_mul_le hp1).2 (by simpa [Nat.mul_comm] using hmul)
  have hpow_le : p ^ k ≤ 2 ^ (r - 1) := by
    have hp2 : p ≤ 2 ^ (p - 1) := nat_le_two_pow_pred (Fact.out : p.Prime).two_le
    calc p ^ k ≤ (2 ^ (p - 1)) ^ k := Nat.pow_le_pow_left hp2 k
      _ = 2 ^ ((p - 1) * k) := (pow_mul 2 (p - 1) k).symm
      _ ≤ 2 ^ (r - 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc (p - 1) * k ≤ (p - 1) * ((r - 1) / (p - 1)) := Nat.mul_le_mul_left _ hk_le
          _ ≤ r - 1 := Nat.mul_div_le (r - 1) (p - 1)
  exact hcard1.trans (hcard2.trans (hk ▸ hpow_le))

/-- Pure block-system membership predicate for `blocks : List (List (Fin n))` stabilized by a
subgroup `G : Subgroup (Perm (Fin n))`. -/
def IsBlockSystemSubgroup {n : ℕ} (blocks : List (List (Fin n))) (G : Subgroup (Perm (Fin n))) : Prop :=
  (∀ i : Fin blocks.length, blocks[i] ≠ []) ∧
  (∀ x : Fin n, ∃! i : Fin blocks.length, x ∈ blocks[i]) ∧
  (∀ g ∈ G, ∀ i : Fin blocks.length, ∃ j : Fin blocks.length, ∀ x ∈ blocks[i], g x ∈ blocks[j])

/-- Pure block-induced permutation map for any `g : Perm (Fin n)` relative to `blocks`. -/
def blockPermOf {n : ℕ} (blocks : List (List (Fin n))) (g : Perm (Fin n)) :
    Perm (Fin blocks.length) :=
  let mapIdx : Fin blocks.length → Fin blocks.length := fun i =>
    match blocks[i].head? with
    | none => i
    | some x => ((List.finRange blocks.length).find? fun j => decide (g x ∈ blocks[j])).getD i
  let invIdx : Fin blocks.length → Fin blocks.length := fun j =>
    ((List.finRange blocks.length).find? fun i : Fin blocks.length => mapIdx i == j).getD j
  let okL : Bool := (List.finRange blocks.length).all fun i : Fin blocks.length => invIdx (mapIdx i) == i
  let okR : Bool := (List.finRange blocks.length).all fun j : Fin blocks.length => mapIdx (invIdx j) == j
  if h : okL = true ∧ okR = true then
    ⟨mapIdx, invIdx,
      fun i => by simpa [okL, beq_iff_eq] using (List.all_eq_true.1 h.1) i (List.mem_finRange i),
      fun j => by simpa [okR, beq_iff_eq] using (List.all_eq_true.1 h.2) j (List.mem_finRange j)⟩
  else 1

theorem blockPermOf_spec {n : ℕ} {blocks : List (List (Fin n))} {G : Subgroup (Perm (Fin n))}
    (hB : IsBlockSystemSubgroup blocks G) {g : Perm (Fin n)} (hg : g ∈ G) (i : Fin blocks.length) :
    ∀ x ∈ blocks[i], g x ∈ blocks[blockPermOf blocks g i] := by
  obtain ⟨hne, hpart, hstab⟩ := hB
  let mapIdx : Fin blocks.length → Fin blocks.length := fun i =>
    match blocks[i].head? with
    | none => i
    | some x => ((List.finRange blocks.length).find? fun j => decide (g x ∈ blocks[j])).getD i
  let invIdx : Fin blocks.length → Fin blocks.length := fun j =>
    ((List.finRange blocks.length).find? fun i : Fin blocks.length => mapIdx i == j).getD j
  have hmap : ∀ k : Fin blocks.length, ∀ x ∈ blocks[k], g x ∈ blocks[mapIdx k] := by
    intro k x hx
    obtain ⟨j, hj⟩ := hstab g hg k
    suffices hmj : mapIdx k = j by
      have : g x ∈ blocks[j] := hj x hx
      simpa [hmj] using this
    dsimp only [mapIdx]
    cases hh : blocks[k].head? with
    | none => exact absurd (List.head?_eq_none_iff.1 hh) (hne k)
    | some x₀ =>
      have hx₀ : x₀ ∈ blocks[k] := List.mem_of_head? hh
      have hj0 : g x₀ ∈ blocks[j] := hj x₀ hx₀
      cases hf : (List.finRange blocks.length).find? fun r => decide (g x₀ ∈ blocks[r]) with
      | none =>
        have hnone := List.find?_eq_none.1 hf j (List.mem_finRange j)
        simp only [decide_eq_true_eq] at hnone
        exact absurd hj0 hnone
      | some j' =>
        have hj'mem : g x₀ ∈ blocks[j'] := by simpa using List.find?_some hf
        have hjeq : j' = j := (hpart (g x₀)).unique hj'mem hj0
        dsimp only
        rw [hf]
        exact hjeq
  have hinj : Function.Injective mapIdx := by
    intro k₁ k₂ heq
    by_contra hk
    obtain ⟨x₁, hx₁⟩ := List.exists_mem_of_ne_nil _ (hne k₁)
    obtain ⟨x₂, hx₂⟩ := List.exists_mem_of_ne_nil _ (hne k₂)
    have h1 : g x₁ ∈ blocks[mapIdx k₁] := hmap k₁ x₁ hx₁
    have h2 : g x₂ ∈ blocks[mapIdx k₁] := by
      simp only [heq]
      exact hmap k₂ x₂ hx₂
    obtain ⟨j₁, hj₁⟩ := hstab g⁻¹ (G.inv_mem hg) (mapIdx k₁)
    have hg1 : g⁻¹ (g x₁) ∈ blocks[j₁] := hj₁ (g x₁) h1
    have hg2 : g⁻¹ (g x₂) ∈ blocks[j₁] := hj₁ (g x₂) h2
    simp only [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] at hg1 hg2
    have hk1 : k₁ = j₁ := (hpart x₁).unique hx₁ hg1
    have hk2 : k₂ = j₁ := (hpart x₂).unique hx₂ hg2
    exact hk (hk1.trans hk2.symm)
  have hbij : Function.Bijective mapIdx := (Fintype.bijective_iff_injective_and_card mapIdx).2 ⟨hinj, rfl⟩
  have hokL : ((List.finRange blocks.length).all fun i : Fin blocks.length => invIdx (mapIdx i) == i) = true := by
    rw [List.all_eq_true]
    intro i _
    rw [beq_iff_eq]
    dsimp only [invIdx]
    cases hf : (List.finRange blocks.length).find? fun k : Fin blocks.length => mapIdx k == mapIdx i with
    | none =>
      have := List.find?_eq_none.1 hf i (List.mem_finRange i)
      simp at this
    | some k =>
      have hk := List.find?_some hf
      simp only [beq_iff_eq] at hk
      exact hinj hk
  have hokR : ((List.finRange blocks.length).all fun j : Fin blocks.length => mapIdx (invIdx j) == j) = true := by
    rw [List.all_eq_true]
    intro j _
    rw [beq_iff_eq]
    obtain ⟨i, hi⟩ := hbij.2 j
    dsimp only [invIdx]
    cases hf : (List.finRange blocks.length).find? fun k : Fin blocks.length => mapIdx k == j with
    | none =>
      have := List.find?_eq_none.1 hf i (List.mem_finRange i)
      simp [hi] at this
    | some k =>
      have hk := List.find?_some hf
      simpa [beq_iff_eq] using hk
  have hperm_eq : blockPermOf blocks g i = mapIdx i := by
    dsimp only [blockPermOf]
    split_ifs with h
    · rfl
    · exact absurd ⟨hokL, hokR⟩ h
  simp only [hperm_eq]
  exact hmap i

/-- Group homomorphism `G →* Perm (Fin blocks.length)` induced by a block system `blocks`. -/
def induceOnBlocksHom {n : ℕ} (blocks : List (List (Fin n))) (G : Subgroup (Perm (Fin n)))
    (hB : IsBlockSystemSubgroup blocks G) : G →* Perm (Fin blocks.length) where
  toFun g := blockPermOf blocks g.1
  map_one' := by
    refine Equiv.Perm.ext fun i => ?_
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hB.1 i)
    have hmem := blockPermOf_spec hB G.one_mem i x hx
    simp only [Perm.one_apply] at hmem
    exact ((hB.2.1 x).unique hmem hx)
  map_mul' g₁ g₂ := by
    refine Equiv.Perm.ext fun i => ?_
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hB.1 i)
    have h1 := blockPermOf_spec hB g₂.2 i x hx
    have h2 := blockPermOf_spec hB g₁.2 (blockPermOf blocks g₂.1 i) (g₂.1 x) h1
    have h12 := blockPermOf_spec hB (G.mul_mem g₁.2 g₂.2) i x hx
    simp only [Perm.mul_apply] at h12 ⊢
    exact (hB.2.1 (g₁.1 (g₂.1 x))).unique h12 h2

/-- Wreath-tower rank predicate for `HasWreathTowerRank f r`: `f` has a chain of subfields
`ℚ = K₀ < K₁ < ... < K_t = ℚ(α)` where `[K₁ : ℚ] ≤ r` and each step either has
relative degree `≤ r` or (`[K_{i-1} : ℚ] ≤ r` and giant Galois group on the step).
In particular, every irreducible `f` of degree `n ≥ 1` satisfies `HasWreathTowerRank f n`. -/
def HasWreathTowerRank (f : ℤ[X]) (r : ℕ) : Prop :=
  1 ≤ f.natDegree ∧
  ∃ (α : ℂ) (_ : α ∈ (fQ f).rootSet ℂ) (chain : List (IntermediateField ℚ ℂ)),
    chain.head? = some ⊥ ∧
    chain.getLast? = some (IntermediateField.adjoin ℚ {α}) ∧
    chain.IsChain (· < ·) ∧
    (∀ i : ℕ, (hi : i + 1 < chain.length) →
      let A := chain[i]'(by omega)
      let B := chain[i + 1]'hi
      Module.finrank ℚ B ≤ r ∨
      (Module.finrank ℚ A ≤ r ∧ (Module.finrank ℚ B / Module.finrank ℚ A ≤ r ∨
        ∃ m : ℕ, Module.finrank ℚ B = m * Module.finrank ℚ A ∧
          ∃ (h : A[X]) (e : Fin m ≃ h.rootSet ℂ),
            h.Monic ∧ Irreducible h ∧ IsGiant (galPermGroup h ℂ e))))

/-- Every monic irreducible `f : ℤ[X]` (`deg f ≥ 1`) trivially has wreath-tower rank `f.natDegree`. -/
theorem hasWreathTowerRank_self {f : ℤ[X]} (hm : f.Monic) (hirr : Irreducible f)
    (hdeg : 1 ≤ f.natDegree) : HasWreathTowerRank f f.natDegree := by
  have hirrQ := irreducible_map_rat hm.isPrimitive hirr
  have hd : (fQ f).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hirrQ.ne_zero]
    exact_mod_cast (by rw [fQ, hm.natDegree_map]; omega : (fQ f).natDegree ≠ 0)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (fQ f) hd
  have hαr : α ∈ (fQ f).rootSet ℂ := (mem_rootSet_of_ne hirrQ.ne_zero).2 hα
  have hmin : Polynomial.map (Int.castRingHom ℚ) f = minpoly ℚ α :=
    minpoly.eq_of_irreducible_of_monic hirrQ hα (by simpa [fQ] using hm.map (Int.castRingHom ℚ))
  have hrank : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) = f.natDegree := by
    rw [IntermediateField.adjoin.finrank ((isIntegral_root hm ⟨α, hαr⟩).tower_top : IsIntegral ℚ α)]
    change (minpoly ℚ α).natDegree = f.natDegree
    rw [← hmin, hm.natDegree_map]
  by_cases h1 : f.natDegree = 1
  · have hrank1 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) = 1 :=
      hrank.trans h1
    have hbot : IntermediateField.adjoin ℚ ({α} : Set ℂ) = ⊥ :=
      IntermediateField.finrank_eq_one_iff.1 hrank1
    refine ⟨hdeg, α, hαr, [⊥], rfl, ?_, List.isChain_singleton _, fun i hi => by simp at hi⟩
    simp [hbot]
  · have hgt : 1 < Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) := by
      omega
    have hlt : (⊥ : IntermediateField ℚ ℂ) < IntermediateField.adjoin ℚ ({α} : Set ℂ) := by
      refine lt_of_le_of_ne bot_le ?_
      intro heq
      have hf : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) = 1 := by
        rw [← heq]
        exact IntermediateField.finrank_bot
      omega
    refine ⟨hdeg, α, hαr, [⊥, IntermediateField.adjoin ℚ {α}], rfl, rfl,
      List.isChain_pair.2 hlt, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    left
    change Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) ≤ f.natDegree
    exact hrank.le

/-- Theorem 2.3 (`Full_B_Algorithm.md`): for `A_m^r ≤ M ≤ N_M ≤ S_m ≀ S_r` and
`π = Wr.signHom m r : S_m ≀ S_r →* C₂ ≀ S_r`, if `G ≤ N_M` contains `M` and `G.map π = GBar`,
then `G = π⁻¹(GBar) ∩ N_M`. -/
theorem wreath_normalizer_eq_comap_signHom {m r : ℕ}
    (G N_M : Subgroup (Wr m r)) (hGN : G ≤ N_M) (hker : Wr.altBase m r ≤ G) :
    G = (G.map (Wr.signHom m r)).comap (Wr.signHom m r) ⊓ N_M := by
  have h1 := Wr.eq_comap_map_signHom hker
  have hle : (G.map (Wr.signHom m r)).comap (Wr.signHom m r) ≤ N_M := by
    simpa [← h1] using hGN
  exact h1.trans (inf_of_le_left hle).symm

/-- Theorem 3.2 (`Full_B_Algorithm.md`): exact extension recovery `PBar_j = M_cand`
for `PBar_j ≤ M_cand ≤ E` with `π_j(PBar_j) = π_j(M_cand)` and `ker(π_j) ∩ M_cand ≤ PBar_j`. -/
theorem case2_exact_extension_recovery {E Q : Type*} [Group E] [Group Q]
    (π : E →* Q) (PBar_j M_cand : Subgroup E)
    (hPM : PBar_j ≤ M_cand)
    (hmap : PBar_j.map π = M_cand.map π)
    (hker : π.ker ⊓ M_cand ≤ PBar_j) :
    PBar_j = M_cand :=
  eq_of_map_eq_and_ker_inf_le π PBar_j M_cand hPM hmap hker

end GroupBoundsAndWreathBridges

end GaloisGroups.E2E.Primitive

end

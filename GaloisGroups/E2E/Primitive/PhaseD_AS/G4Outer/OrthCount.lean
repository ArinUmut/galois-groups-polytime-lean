import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.CosetOrthHelpers
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.POmegaOddInv

/-!
# Orthogonal Counting, Reflection Parity, and `-Id ∈ Ω` (`PhaseD_AS.G4Outer.OrthCount`)

Cardinality and reflection-cycle parity lemmas over `GaloisField p e` (`p ≠ 2`) built directly
from `verifyOrthWittB_sound` and `ClassicalPolarGeneration`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
open scoped LinearAlgebra.Projectivization

noncomputable section

section FieldCounts

lemma nz_mul_pair_card {K : Type*} [Field K] [Fintype K] [DecidableEq K] (t : K) :
    (Finset.univ.filter (fun p : K × K => p.1 * p.2 = t)).card =
      if t = 0 then 2 * Fintype.card K - 1 else Fintype.card K - 1 := by
  classical
  let q := Fintype.card K
  have hq : 1 ≤ q := Fintype.card_pos
  by_cases ht : t = 0
  · subst ht
    rw [if_pos rfl]
    have hsplit : Finset.univ.filter (fun p : K × K => p.1 * p.2 = 0) =
        (Finset.univ.filter (fun p : K × K => p.1 = 0)) ∪
        (Finset.univ.filter (fun p : K × K => p.2 = 0)) := by
      ext p; simp [mul_eq_zero]
    rw [hsplit]
    have hunion := Finset.card_union_add_card_inter
      (Finset.univ.filter (fun p : K × K => p.1 = 0))
      (Finset.univ.filter (fun p : K × K => p.2 = 0))
    have hc1 : (Finset.univ.filter (fun p : K × K => p.1 = 0)).card = q := by
      have heq : Finset.univ.filter (fun p : K × K => p.1 = 0) =
          Finset.univ.image (fun y : K => ((0 : K), y)) := by
        ext ⟨x, y⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_univ]
    have hc2 : (Finset.univ.filter (fun p : K × K => p.2 = 0)).card = q := by
      have heq : Finset.univ.filter (fun p : K × K => p.2 = 0) =
          Finset.univ.image (fun x : K => (x, (0 : K))) := by
        ext ⟨x, y⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_univ]
    have hci : ((Finset.univ.filter (fun p : K × K => p.1 = 0)) ∩
        (Finset.univ.filter (fun p : K × K => p.2 = 0))).card = 1 := by
      have heq : (Finset.univ.filter (fun p : K × K => p.1 = 0)) ∩
          (Finset.univ.filter (fun p : K × K => p.2 = 0)) = {((0 : K), (0 : K))} := by
        ext ⟨x, y⟩; simp
      rw [heq, Finset.card_singleton]
    omega
  · rw [if_neg ht]
    have heq : Finset.univ.filter (fun p : K × K => p.1 * p.2 = t) =
        (Finset.univ.filter (fun x : K => x ≠ 0)).image (fun x => (x, x⁻¹ * t)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        have hx : x ≠ 0 := fun h0 => ht (by simpa [h0] using h.symm)
        refine ⟨x, hx, rfl, ?_⟩
        rw [← h, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
      · rintro ⟨x, hx, rfl, rfl⟩
        rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using (Prod.mk.inj h).1)]
    have hu : Finset.univ.filter (fun x : K => x ≠ 0) ∪ {(0 : K)} = Finset.univ := by
      ext x; simp [em]
    have hd : Disjoint (Finset.univ.filter (fun x : K => x ≠ 0)) {(0 : K)} := by
      rw [Finset.disjoint_singleton_right]; simp
    have hcard_u := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, Finset.card_singleton] at hcard_u
    omega

/-- Exact `ℤ`-cardinality of `{(u, v) ∈ K^{m+1} × K^{m+1} | ∑ u_i v_i = t}`. -/
lemma hypQuadSum_card {K : Type*} [Field K] [Fintype K] [DecidableEq K] (m : ℕ) (t : K) :
    ((Finset.univ.filter (fun u : Fin (m + 1) → K × K =>
        (∑ i, (u i).1 * (u i).2) = t)).card : ℤ) =
      (Fintype.card K : ℤ) ^ m *
        ((Fintype.card K : ℤ) ^ (m + 1) + if t = 0 then (Fintype.card K : ℤ) - 1 else -1) := by
  classical
  let q : ℕ := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  induction m generalizing t with
  | zero =>
    have heq : (Finset.univ.filter (fun u : Fin 1 → K × K =>
        (∑ i, (u i).1 * (u i).2) = t)).card =
        (Finset.univ.filter (fun p : K × K => p.1 * p.2 = t)).card := by
      refine Finset.card_bij (fun u _ => u 0) ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one] at hu ⊢; exact hu
      · intro u₁ _ u₂ _ h; funext i; fin_cases i; exact h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨fun _ => p, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one]; exact hp
    by_cases ht0 : t = 0
    · rw [heq, nz_mul_pair_card, ite_eq_left ht0, ite_eq_left ht0]
      have hz1 : ((2 * Fintype.card K - 1 : ℕ) : ℤ) = 2 * (Fintype.card K : ℤ) - 1 := by
        zify [show 1 ≤ 2 * Fintype.card K by omega]
      rw [hz1]; ring
    · rw [heq, nz_mul_pair_card, ite_eq_right ht0, ite_eq_right ht0]
      have hz1 : ((Fintype.card K - 1 : ℕ) : ℤ) = (Fintype.card K : ℤ) - 1 := by
        zify [show 1 ≤ Fintype.card K by omega]
      rw [hz1]; ring
  | succ m ih =>
    let e : (Fin (m + 2) → K × K) ≃ (K × K) × (Fin (m + 1) → K × K) :=
      { toFun := fun u => (u 0, fun i => u i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun u => Fin.cons_self_tail u
        right_inv := fun ⟨a, r⟩ => Prod.ext rfl (funext fun i => by simp) }
    have hcard : (Finset.univ.filter (fun u : Fin (m + 2) → K × K =>
        (∑ i, (u i).1 * (u i).2) = t)).card =
        ∑ p : K × K, (Finset.univ.filter (fun r : Fin (m + 1) → K × K =>
          (∑ i, (r i).1 * (r i).2) = t - p.1 * p.2)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun u _ => ⟨u 0, fun i => u i.succ⟩) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [Fin.sum_univ_succ] at hu
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact eq_sub_of_add_eq' hu
      · intro u₁ _ u₂ _ h
        apply e.injective
        exact Prod.ext (Sigma.ext_iff.1 h).1 (eq_of_heq (Sigma.ext_iff.1 h).2)
      · rintro ⟨p, r⟩ hr
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hr
        refine ⟨Fin.cons p r, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact add_eq_of_eq_sub' hr
    have hz : ((Finset.univ.filter (fun u : Fin (m + 2) → K × K =>
        (∑ i, (u i).1 * (u i).2) = t)).card : ℤ) =
        ∑ p : K × K, ((Finset.univ.filter (fun r : Fin (m + 1) → K × K =>
          (∑ i, (r i).1 * (r i).2) = t - p.1 * p.2)).card : ℤ) := by
      exact_mod_cast hcard
    rw [hz]
    have hconst : ∀ p : K × K,
        ((Finset.univ.filter (fun r : Fin (m + 1) → K × K =>
          (∑ i, (r i).1 * (r i).2) = t - p.1 * p.2)).card : ℤ) =
        if p.1 * p.2 = t then
          (q : ℤ) ^ m * ((q : ℤ) ^ (m + 1) + (q : ℤ) - 1)
        else
          (q : ℤ) ^ m * ((q : ℤ) ^ (m + 1) - 1) := fun p => by
      rw [ih (t - p.1 * p.2)]
      by_cases hp : p.1 * p.2 = t
      · rw [if_pos hp, if_pos (sub_eq_zero.2 hp.symm)]; dsimp only [q]; ring
      · rw [if_neg hp, if_neg (fun h0 => hp (sub_eq_zero.1 h0).symm)]; dsimp only [q]; ring
    rw [Finset.sum_congr rfl fun p _ => hconst p,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : K × K => p.1 * p.2 = t)]
    rw [Finset.sum_congr rfl (fun p hp => if_pos (Finset.mem_filter.1 hp).2), Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun p hp => if_neg (Finset.mem_filter.1 hp).2), Finset.sum_const, nsmul_eq_mul]
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (K × K)))
      (p := fun p : K × K => p.1 * p.2 = t)
    have hcard_all : (Finset.univ (α := K × K)).card = q * q := by simp [q]
    rw [hcard_all] at hadd
    have hcomp : ((Finset.univ.filter (fun p : K × K => ¬ p.1 * p.2 = t)).card : ℤ) =
        (q : ℤ) * (q : ℤ) - ((Finset.univ.filter (fun p : K × K => p.1 * p.2 = t)).card : ℤ) := by
      omega
    rw [hcomp, nz_mul_pair_card]
    by_cases ht : t = 0
    · subst ht; simp only [↓reduceIte]
      have hz1 : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by zify [show 1 ≤ 2 * q by omega]
      rw [hz1]; ring
    · simp only [ht, ↓reduceIte]
      have hz1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by zify [show 1 ≤ q by omega]
      rw [hz1]; ring

lemma sq_eq_pair_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {q0 : K} (hq0 : q0 ≠ 0) (t : K) :
    (Finset.univ.filter (fun z : K => q0 * z * z = t)).card =
      if t = 0 then 1 else if IsSquare (t / q0) then 2 else 0 := by
  classical
  by_cases ht : t = 0
  · subst ht; simp only [↓reduceIte]
    have heq : Finset.univ.filter (fun z : K => q0 * z * z = 0) = {(0 : K)} := by
      ext z; simp [mul_assoc, hq0]
    rw [heq, Finset.card_singleton]
  · simp only [ht, ↓reduceIte]
    by_cases hsq : IsSquare (t / q0)
    · rw [if_pos hsq]
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h0 => ht (by
        have : t / q0 = 0 := by rw [hr, h0, mul_zero]
        exact (div_eq_zero_iff.1 this).resolve_right hq0)
      have hr_ne : r ≠ -r := fun h => hr0 (by
        have h2r : (2 : K) * r = 0 := by linear_combination h
        exact (mul_eq_zero.1 h2r).resolve_left h2)
      have hprod : r * r * q0 = t := (eq_div_iff hq0).1 hr.symm
      have heq : Finset.univ.filter (fun z : K => q0 * z * z = t) = {r, -r} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hz
          have hz2 : z * z = r * r := mul_left_cancel₀ hq0 (by linear_combination hz - hprod)
          have hfac : (z - r) * (z + r) = 0 := by linear_combination hz2
          rcases mul_eq_zero.1 hfac with h | h
          · exact Or.inl (sub_eq_zero.1 h)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h)
        · rintro (rfl | rfl) <;> linear_combination hprod
      rw [heq, Finset.card_pair hr_ne]
    · rw [if_neg hsq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _ hz; apply hsq
      exact ⟨z, (div_eq_iff hq0).2 (by linear_combination hz.symm)⟩

lemma aniso2_pair_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {q0 q1 : K} (hq0 : q0 ≠ 0) (hq1 : q1 ≠ 0)
    (han : ∀ y : K, y * y * q0 ≠ -q1) (t : K) :
    (Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = t)).card =
      if t = 0 then 1 else Fintype.card K + 1 := by
  classical
  let q := Fintype.card K
  have hzero : ∀ a b : K, q0 * a * a + q1 * b * b = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    by_cases hb : b = 0
    · subst hb; simp only [mul_zero, add_zero] at hab
      exact ⟨by simpa [hq0] using mul_eq_zero.1 hab, rfl⟩
    · exfalso; apply han (a / b)
      have h1 : (a / b) * (a / b) * q0 = (q0 * a * a) / (b * b) := by field_simp
      rw [h1, eq_neg_iff_add_eq_zero]
      field_simp; linear_combination hab
  by_cases ht : t = 0
  · subst ht; simp only [↓reduceIte]
    have heq : Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = 0) =
        {((0 : K), (0 : K))} := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h => hzero a b h, by rintro ⟨rfl, rfl⟩; simp⟩
    rw [heq, Finset.card_singleton]
  · simp only [ht, ↓reduceIte]
    have himage_card : ∀ (f : K → K), (∀ x y : K, f x = f y ↔ x * x = y * y) →
        q + 1 ≤ 2 * (Finset.univ.image f).card := fun f hf => by
      have hsum : (Finset.univ : Finset K).card =
          ∑ z ∈ Finset.univ.image f, (Finset.univ.filter (fun x : K => f x = z)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp
        · intro z₁ _ z₂ _ hne; exact Finset.disjoint_left.2 fun x hx1 hx2 => by
            simp only [Finset.mem_filter] at hx1 hx2; exact hne (hx1.2.symm.trans hx2.2)
      have h0mem : f 0 ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ 0)
      have hfib0 : (Finset.univ.filter (fun x : K => f x = f 0)).card = 1 := by
        have heq : Finset.univ.filter (fun x : K => f x = f 0) = {(0 : K)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by
            have h0 : x * x = 0 * 0 := (hf x 0).1 h
            simp only [mul_zero] at h0
            exact mul_self_eq_zero.1 h0, fun h => by rw [h]⟩
        rw [heq, Finset.card_singleton]
      have hfib_le : ∀ z ∈ (Finset.univ.image f).erase (f 0),
          (Finset.univ.filter (fun x : K => f x = z)).card ≤ 2 := fun z hz => by
        obtain ⟨x0, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hz)
        calc (Finset.univ.filter (fun x : K => f x = f x0)).card
            ≤ ({x0, -x0} : Finset K).card := Finset.card_le_card fun x hx => by
              rw [Finset.mem_filter] at hx
              have hfac : (x - x0) * (x + x0) = 0 := by linear_combination (hf x x0).1 hx.2
              rcases mul_eq_zero.1 hfac with h | h
              · exact Finset.mem_insert.2 (Or.inl (sub_eq_zero.1 h))
              · exact Finset.mem_insert.2 (Or.inr (by
                  rw [Finset.mem_singleton]; exact eq_neg_of_add_eq_zero_left h))
          _ ≤ 2 := Finset.card_le_two
      have hpos : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.2 ⟨f 0, h0mem⟩
      have hle : q ≤ 1 + 2 * ((Finset.univ.image f).card - 1) := by
        have hsum' := hsum
        rw [Finset.card_univ, ← Finset.add_sum_erase _ _ h0mem, hfib0] at hsum'
        have hs := Finset.sum_le_sum hfib_le
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0mem] at hs
        calc q = 1 + ∑ z ∈ (Finset.univ.image f).erase (f 0),
              (Finset.univ.filter (fun x : K => f x = z)).card := hsum'
          _ ≤ 1 + ((Finset.univ.image f).card - 1) * 2 := Nat.add_le_add_left hs 1
          _ = 1 + 2 * ((Finset.univ.image f).card - 1) := by ring
      omega
    have hrep : ∀ c : K, ∃ a b : K, q0 * a * a + q1 * b * b = c := fun c => by
      let S1 := Finset.univ.image (fun a : K => q0 * a * a)
      let S2 := Finset.univ.image (fun b : K => c - q1 * b * b)
      have hc1 : q + 1 ≤ 2 * S1.card := himage_card (fun a => q0 * a * a) fun x y =>
        ⟨fun h => sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination h)).resolve_left hq0),
         fun h => by linear_combination q0 * h⟩
      have hc2 : q + 1 ≤ 2 * S2.card := himage_card (fun b => c - q1 * b * b) fun x y =>
        ⟨fun h => sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination -h)).resolve_left hq1),
         fun h => by linear_combination -(q1 * h)⟩
      have hnot_disj : ¬ Disjoint S1 S2 := fun hdisj => by
        have hle := Finset.card_le_univ (S1 ∪ S2)
        rw [Finset.card_union_of_disjoint hdisj] at hle
        change S1.card + S2.card ≤ q at hle; omega
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.1 hnot_disj
      obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hz1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hz2
      exact ⟨a, b, by linear_combination ha - hb⟩
    have hle_fib : ∀ x₀ x₁ : K, x₀ ≠ 0 → x₁ ≠ 0 →
        (Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = x₀)).card ≤
        (Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = x₁)).card :=
      fun x₀ x₁ hx₀ hx₁ => by
        obtain ⟨a₀, b₀, hab⟩ := hrep (q0 * (x₁ / x₀))
        have hdet : a₀ * a₀ + (q1 / q0) * b₀ * b₀ = x₁ / x₀ := by
          apply mul_left_cancel₀ hq0
          calc q0 * (a₀ * a₀ + (q1 / q0) * b₀ * b₀)
              = q0 * a₀ * a₀ + q1 * b₀ * b₀ := by field_simp [hq0]
            _ = q0 * (x₁ / x₀) := hab
        let step : K × K → K × K := fun p => (a₀ * p.1 - (q1 / q0) * b₀ * p.2, b₀ * p.1 + a₀ * p.2)
        have hstep_inj : Function.Injective step := fun p₁ p₂ h => by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp only [step] at h1 h2
          have hcdiv : x₁ / x₀ ≠ 0 := div_ne_zero hx₁ hx₀
          have hx : (x₁ / x₀) * (p₁.1 - p₂.1) = 0 := by
            calc (x₁ / x₀) * (p₁.1 - p₂.1) = (a₀ * a₀ + (q1 / q0) * b₀ * b₀) * (p₁.1 - p₂.1) := by rw [hdet]
              _ = a₀ * ((a₀ * p₁.1 - (q1 / q0) * b₀ * p₁.2) - (a₀ * p₂.1 - (q1 / q0) * b₀ * p₂.2)) +
                  (q1 / q0) * b₀ * ((b₀ * p₁.1 + a₀ * p₁.2) - (b₀ * p₂.1 + a₀ * p₂.2)) := by ring
              _ = 0 := by rw [h1, h2]; ring
          have hy : (x₁ / x₀) * (p₁.2 - p₂.2) = 0 := by
            calc (x₁ / x₀) * (p₁.2 - p₂.2) = (a₀ * a₀ + (q1 / q0) * b₀ * b₀) * (p₁.2 - p₂.2) := by rw [hdet]
              _ = a₀ * ((b₀ * p₁.1 + a₀ * p₁.2) - (b₀ * p₂.1 + a₀ * p₂.2)) -
                  b₀ * ((a₀ * p₁.1 - (q1 / q0) * b₀ * p₁.2) - (a₀ * p₂.1 - (q1 / q0) * b₀ * p₂.2)) := by ring
              _ = 0 := by rw [h1, h2]; ring
          exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left hcdiv))
            (sub_eq_zero.1 ((mul_eq_zero.1 hy).resolve_left hcdiv))
        refine Finset.card_le_card_of_injOn step (fun p hp => ?_) (fun p₁ _ p₂ _ h => hstep_inj h)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hval : q0 * (step p).1 * (step p).1 + q1 * (step p).2 * (step p).2 =
            (x₁ / x₀) * (q0 * p.1 * p.1 + q1 * p.2 * p.2) := by
          dsimp only [step]
          have hq0_sq : q0 * ((a₀ * p.1 - (q1 / q0) * b₀ * p.2) * (a₀ * p.1 - (q1 / q0) * b₀ * p.2)) +
              q1 * ((b₀ * p.1 + a₀ * p.2) * (b₀ * p.1 + a₀ * p.2)) =
              (q0 * a₀ * a₀ + q1 * b₀ * b₀) * (p.1 * p.1 + (q1 / q0) * p.2 * p.2) := by
            field_simp [hq0]; ring
          have hq0_r : (q0 * a₀ * a₀ + q1 * b₀ * b₀) * (p.1 * p.1 + (q1 / q0) * p.2 * p.2) =
              (x₁ / x₀) * (q0 * p.1 * p.1 + q1 * p.2 * p.2) := by
            rw [hab]; field_simp [hq0]
          calc q0 * (a₀ * p.1 - q1 / q0 * b₀ * p.2) * (a₀ * p.1 - q1 / q0 * b₀ * p.2) +
                q1 * (b₀ * p.1 + a₀ * p.2) * (b₀ * p.1 + a₀ * p.2)
              = q0 * ((a₀ * p.1 - q1 / q0 * b₀ * p.2) * (a₀ * p.1 - q1 / q0 * b₀ * p.2)) +
                q1 * ((b₀ * p.1 + a₀ * p.2) * (b₀ * p.1 + a₀ * p.2)) := by ring
            _ = _ := hq0_sq.trans hq0_r
        rw [hval, hp, div_mul_cancel₀ _ hx₀]
    have hsum_all : (Finset.univ (α := K × K)).card =
        ∑ c : K, (Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = c)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro c₁ _ c₂ _ hne; exact Finset.disjoint_left.2 fun p h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    have hzero_card : (Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = 0)).card = 1 := by
      have heq : Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = 0) =
          {((0 : K), (0 : K))} := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun h => hzero a b h, by rintro ⟨rfl, rfl⟩; simp⟩
      rw [heq, Finset.card_singleton]
    have hsplit_c := Finset.add_sum_erase Finset.univ
      (fun c : K => (Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = c)).card)
      (Finset.mem_univ (0 : K))
    have hconst_c : ∑ c ∈ Finset.univ.erase (0 : K),
        (Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = c)).card =
        (q - 1) * (Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = t)).card := by
      rw [Finset.sum_congr rfl fun c hc => le_antisymm (hle_fib c t (Finset.mem_erase.1 hc).1 ht)
            (hle_fib t c ht (Finset.mem_erase.1 hc).1),
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ (0 : K))]
      rfl
    have hcard_prod : (Finset.univ (α := K × K)).card = q * q := by simp [q]
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hmul : (q - 1) * (Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = t)).card =
        (q - 1) * (q + 1) := by
      have hmain : q * q = 1 + (q - 1) *
          (Finset.univ.filter (fun p : K × K => q0 * p.1 * p.1 + q1 * p.2 * p.2 = t)).card := by
        rw [← hcard_prod, hsum_all, ← hsplit_c, hzero_card, hconst_c]
      have hZ : ((q : ℤ) - 1) * ((Finset.univ.filter (fun p : K × K =>
            q0 * p.1 * p.1 + q1 * p.2 * p.2 = t)).card : ℤ) = ((q : ℤ) - 1) * ((q : ℤ) + 1) := by
        zify [show 1 ≤ q by omega] at hmain; nlinarith
      have hcast : (((q - 1) * (Finset.univ.filter (fun p : K × K =>
            q0 * p.1 * p.1 + q1 * p.2 * p.2 = t)).card : ℕ) : ℤ) =
          (((q - 1) * (q + 1) : ℕ) : ℤ) := by
        push_cast [show 1 ≤ q by omega]; exact hZ
      exact Int.ofNat.inj hcast
    exact Nat.mul_left_cancel (by omega : 0 < q - 1) hmul

end FieldCounts

section ProjectiveAndRefl

private lemma polar_self_two_mul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (w : V) :
    QuadraticMap.polarBilin Q w w = 2 * Q w := by
  have h := QuadraticMap.map_add Q w w
  change Q (w + w) = Q w + Q w + QuadraticMap.polarBilin Q w w at h
  have h2 : w + w = (2 : K) • w := by module
  rw [h2, QuadraticMap.map_smul Q, smul_eq_mul] at h
  linear_combination -h

/-- Orthogonal reflection `v ↦ v - (B v w / Q w) • w` as a linear equivalence. -/
def reflEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) : V ≃ₗ[K] V :=
  let B := QuadraticMap.polarBilin Q
  { toFun := fun v => v - (B v w / Q w) • w
    invFun := fun v => v - (B v w / Q w) • w
    left_inv := fun v => by
      change (v - (B v w / Q w) • w) - (B (v - (B v w / Q w) • w) w / Q w) • w = v
      have hBww : B w w = 2 * Q w := polar_self_two_mul Q w
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hBww]
      have hbw : (B v w - B v w / Q w * (2 * Q w)) / Q w = -(B v w / Q w) := by
        field_simp; ring
      rw [hbw, neg_smul, sub_neg_eq_add, sub_add_cancel]
    right_inv := fun v => by
      change (v - (B v w / Q w) • w) - (B (v - (B v w / Q w) • w) w / Q w) • w = v
      have hBww : B w w = 2 * Q w := polar_self_two_mul Q w
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hBww]
      have hbw : (B v w - B v w / Q w * (2 * Q w)) / Q w = -(B v w / Q w) := by
        field_simp; ring
      rw [hbw, neg_smul, sub_neg_eq_add, sub_add_cancel]
    map_add' := fun u v => by
      rw [map_add, LinearMap.add_apply, add_div, add_smul]; abel
    map_smul' := fun c v => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc,
        smul_sub, smul_smul]; rfl }

def negReflEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) : V ≃ₗ[K] V :=
  { toFun := fun v => -(reflEquiv Q w hw v)
    invFun := fun v => -(reflEquiv Q w hw v)
    left_inv := fun v => by simp only [map_neg, neg_neg]; exact (reflEquiv Q w hw).left_inv v
    right_inv := fun v => by simp only [map_neg, neg_neg]; exact (reflEquiv Q w hw).right_inv v
    map_add' := fun u v => by simp only [map_add, neg_add]
    map_smul' := fun c v => by simp only [map_smul, smul_neg, RingHom.id_apply] }

lemma reflEquiv_quad {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) (v : V) :
    Q (reflEquiv Q w hw v) = Q v := by
  change Q (v - (QuadraticMap.polarBilin Q v w / Q w) • w) = Q v
  rw [sub_eq_add_neg, QuadraticMap.map_add Q]
  change Q v + Q (-((QuadraticMap.polarBilin Q v w / Q w) • w)) +
      QuadraticMap.polarBilin Q v (-((QuadraticMap.polarBilin Q v w / Q w) • w)) = Q v
  have hQneg : Q (-((QuadraticMap.polarBilin Q v w / Q w) • w)) =
      (QuadraticMap.polarBilin Q v w / Q w) ^ 2 * Q w := by
    rw [QuadraticMap.map_neg, QuadraticMap.map_smul Q, smul_eq_mul]; ring
  have hBneg : QuadraticMap.polarBilin Q v (-((QuadraticMap.polarBilin Q v w / Q w) • w)) =
      -(QuadraticMap.polarBilin Q v w ^ 2 / Q w) := by
    rw [map_neg, map_smul, smul_eq_mul]; field_simp
  rw [hQneg, hBneg]; field_simp; ring

lemma reflEquiv_mem_GOV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) :
    (reflEquiv Q w hw).toEquiv ∈ GOV K V Q :=
  ⟨reflEquiv Q w hw, rfl, reflEquiv_quad Q w hw⟩

lemma reflEquiv_mem_GLV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) :
    (reflEquiv Q w hw).toEquiv ∈ GLV K V :=
  ⟨reflEquiv Q w hw, rfl⟩

lemma reflEquiv_det_neg_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Nontrivial V]
    (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) :
    LinearMap.det (reflEquiv Q w hw : V →ₗ[K] V) = -1 := by
  classical
  let B := QuadraticMap.polarBilin Q
  let Wperp : Submodule K V :=
    { carrier := {v | B v w = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy => by change B (_ + _) w = 0; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      smul_mem' := fun c _ hx => by change B (_ • _) w = 0; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero] }
  have hBww : B w w = 2 * Q w := polar_self_two_mul Q w
  have h2Q : 2 * Q w ≠ 0 := mul_ne_zero h2 hw
  let e : (K × Wperp) ≃ₗ[K] V :=
    { toFun := fun p => p.1 • w + p.2.1
      invFun := fun v => (B v w / (2 * Q w), ⟨v - (B v w / (2 * Q w)) • w, by
        change B (v - (B v w / (2 * Q w)) • w) w = 0
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hBww]
        field_simp [h2Q]; ring⟩)
      left_inv := fun ⟨c, u, hu⟩ => by
        have hBu : B u w = 0 := hu
        have hc : B (c • w + u) w / (2 * Q w) = c := by
          rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            hBu, hBww, add_zero]; field_simp [h2Q]
        ext
        · exact hc
        · simp only [hc, add_sub_cancel_left]
      right_inv := fun v => by simp
      map_add' := fun p₁ p₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_eq_mul, smul_add, smul_smul]; rfl }
  let b1 := Module.Basis.singleton Unit K
  let bW := Module.Basis.ofVectorSpace K Wperp
  letI : Fintype (Module.Free.ChooseBasisIndex K Wperp) := Fintype.ofFinite _
  let b := (b1.prod bW).map e
  have hmat : LinearMap.toMatrix b b (reflEquiv Q w hw : V →ₗ[K] V) =
      Matrix.diagonal (Sum.elim (fun _ : Unit => (-1 : K)) (fun _ => (1 : K))) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rcases j with u | j
    · have hj : b (Sum.inl u) = w := by simp [b, b1, e]
      have hact : (reflEquiv Q w hw : V →ₗ[K] V) (b (Sum.inl u)) = (-1 : K) • b (Sum.inl u) := by
        rw [hj]; dsimp only [LinearEquiv.coe_coe, reflEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hBww, show 2 * Q w / Q w = (2 : K) from by field_simp [hw], two_smul]
        module
      change (b.repr ((reflEquiv Q w hw : V →ₗ[K] V) (b (Sum.inl u)))) i = _
      rw [hact, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
      rcases i with u' | i <;> simp [Finsupp.single_apply]
    · have hj : b (Sum.inr j) = (bW j).1 := by simp [b, bW, e]
      have hBj : B (b (Sum.inr j)) w = 0 := by rw [hj]; exact (bW j).2
      have hact : (reflEquiv Q w hw : V →ₗ[K] V) (b (Sum.inr j)) = b (Sum.inr j) := by
        dsimp only [LinearEquiv.coe_coe, reflEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hBj, zero_div, zero_smul, sub_zero]
      change (b.repr ((reflEquiv Q w hw : V →ₗ[K] V) (b (Sum.inr j)))) i = _
      rw [hact, Module.Basis.repr_self]
      rcases i with u' | i
      · simp [Matrix.diagonal]
      · simp [Matrix.diagonal, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  simp [Fintype.prod_sum_type]

lemma reflEquiv_mem_GammaL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) :
    (reflEquiv Q w hw).toEquiv ∈ GammaL K V :=
  GLV_le_GammaL K V (reflEquiv_mem_GLV Q w hw)

lemma proj_reflEquiv_fixed_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) (hw0 : w ≠ 0)
    (P : ℙ K V) (hPw : P ≠ Projectivization.mk K w hw0) :
    projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ P = P ↔
      QuadraticMap.polarBilin Q P.rep w = 0 := by
  have hmk : projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ P =
      Projectivization.mk K (reflEquiv Q w hw P.rep)
        ((reflEquiv Q w hw).map_ne_zero_iff.2 P.rep_ne_zero) := by
    conv_lhs => rw [← P.mk_rep]
    change projPerm ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
      (Projectivization.mk K P.rep P.rep_ne_zero) = _
    exact projPerm_mk _ _ _ _
  rw [hmk]
  conv_lhs => rhs; rw [← P.mk_rep]
  rw [Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [Units.smul_def] at hc
    dsimp only [reflEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hc
    by_contra hB
    have hc1 : (1 - (c : K)) ≠ 0 := fun h0 => by
      have hc_eq : (c : K) = 1 := (sub_eq_zero.1 h0).symm
      rw [hc_eq, one_smul] at hc
      have hzero : (QuadraticMap.polarBilin Q P.rep w / Q w) • w = 0 := sub_eq_self.1 hc.symm
      rcases smul_eq_zero.1 hzero with hdiv | hw'
      · exact hB ((div_eq_zero_iff.1 hdiv).resolve_right hw)
      · exact hw0 hw'
    have h1 : (1 - (c : K)) • P.rep = (QuadraticMap.polarBilin Q P.rep w / Q w) • w := by
      rw [sub_smul, one_smul, hc]; abel
    have hrep_w : ((1 - (c : K))⁻¹ * (QuadraticMap.polarBilin Q P.rep w / Q w)) • w = P.rep := by
      have h2 := congrArg ((1 - (c : K))⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_smul] at h2
      exact h2.symm
    apply hPw
    rw [← P.mk_rep, Projectivization.mk_eq_mk_iff]
    let coeff : K := (1 - (c : K))⁻¹ * (QuadraticMap.polarBilin Q P.rep w / Q w)
    have hnz : coeff ≠ 0 := mul_ne_zero (inv_ne_zero hc1) (div_ne_zero hB hw)
    exact ⟨Units.mk0 coeff hnz, by rw [Units.smul_def, Units.val_mk0]; exact hrep_w⟩
  · intro hB
    refine ⟨1, ?_⟩
    dsimp only [reflEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hB, zero_div, zero_smul, sub_zero, one_smul]

lemma proj_reflEquiv_self {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (_h2 : (2 : K) ≠ 0) (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) (hw0 : w ≠ 0) :
    projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
      (Projectivization.mk K w hw0) = Projectivization.mk K w hw0 := by
  change projPerm ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
    (Projectivization.mk K w hw0) = _
  rw [projPerm_mk, Projectivization.mk_eq_mk_iff]
  refine ⟨-1, ?_⟩
  change -1 • w = w - (QuadraticMap.polarBilin Q w w / Q w) • w
  have hBww : QuadraticMap.polarBilin Q w w = 2 * Q w := polar_self_two_mul Q w
  rw [hBww, show 2 * Q w / Q w = (2 : K) from by field_simp [hw], two_smul]
  rw [Units.smul_def, Units.val_neg, Units.val_one]; module
  exact (reflEquiv Q w hw).map_ne_zero_iff.2 hw0

lemma perm_sign_involution_eq {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hinv : σ * σ = 1) :
    ((Finset.univ (α := α)).card - (Finset.univ.filter (fun x : α => σ x = x)).card) % 2 = 0 ∧
    Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ (((Finset.univ (α := α)).card - (Finset.univ.filter (fun x : α => σ x = x)).card) / 2) := by
  classical
  have hσ2 : ∀ x : α, σ (σ x) = x := fun x => congrArg (· x) hinv
  suffices h : ∀ (k : ℕ) (τ : Equiv.Perm α),
      (∀ x, τ (τ x) = x) →
      (Finset.univ.filter (fun x : α => τ x ≠ x)).card = k →
      k % 2 = 0 ∧ Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (k / 2) by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (p := fun x => σ x = x)
    have hcard : (Finset.univ.filter (fun x : α => σ x ≠ x)).card =
        (Finset.univ (α := α)).card - (Finset.univ.filter (fun x : α => σ x = x)).card := by
      have heq_f : Finset.univ.filter (fun x : α => ¬ σ x = x) =
          Finset.univ.filter (fun x : α => σ x ≠ x) := rfl
      rw [heq_f] at hadd
      omega
    simpa [hcard] using h _ σ hσ2 rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro τ hτ2 hk
    by_cases hk0 : k = 0
    · subst hk0
      have hτ1 : τ = 1 := by
        ext x; by_contra hx
        have hpos : 0 < (Finset.univ.filter (fun x : α => τ x ≠ x)).card :=
          Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
        omega
      subst hτ1; simp
    · obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (fun x : α => τ x ≠ x)).card)
      have hxne : τ x ≠ x := (Finset.mem_filter.1 hx).2
      let s := Equiv.swap x (τ x)
      let τ' := s * τ
      have hτ'2 : ∀ y, τ' (τ' y) = y := fun y => by
        dsimp only [τ', s, Equiv.Perm.mul_apply]
        by_cases hyx : y = x
        · subst hyx; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        · by_cases hyτ : y = τ x
          · subst hyτ; rw [hτ2, Equiv.swap_apply_left, hτ2, Equiv.swap_apply_left]
          · have hτyx : τ y ≠ x := fun h => hyτ (by rw [← h, hτ2])
            have hτyτ : τ y ≠ τ x := fun h => hyx (τ.injective h)
            rw [Equiv.swap_apply_of_ne_of_ne hτyx hτyτ, hτ2, Equiv.swap_apply_of_ne_of_ne hyx hyτ]
      have hset : Finset.univ.filter (fun y : α => τ y ≠ y) =
          insert x (insert (τ x) (Finset.univ.filter (fun y : α => τ' y ≠ y))) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hy
          by_cases hyx : y = x
          · exact Or.inl hyx
          · by_cases hyτ : y = τ x
            · exact Or.inr (Or.inl hyτ)
            · right; right
              dsimp only [τ', s, Equiv.Perm.mul_apply]
              have hτyx : τ y ≠ x := fun h => hyτ (by rw [← h, hτ2])
              have hτyτ : τ y ≠ τ x := fun h => hyx (τ.injective h)
              rwa [Equiv.swap_apply_of_ne_of_ne hτyx hτyτ]
        · rintro (rfl | rfl | hy)
          · exact hxne
          · intro h; exact hxne (by simpa [h] using hτ2 x)
          · dsimp only [τ', s, Equiv.Perm.mul_apply] at hy
            by_cases hyx : y = x
            · subst hyx; exact hxne
            · by_cases hyτ : y = τ x
              · subst hyτ; exact fun h => hxne (by simpa [h] using hτ2 x)
              · have hτyx : τ y ≠ x := fun h => hyτ (by rw [← h, hτ2])
                have hτyτ : τ y ≠ τ x := fun h => hyx (τ.injective h)
                rwa [Equiv.swap_apply_of_ne_of_ne hτyx hτyτ] at hy
      have hx_not : x ∉ Finset.univ.filter (fun y : α => τ' y ≠ y) := by
        intro h; exact (Finset.mem_filter.1 h).2 (by simp [τ', s, Equiv.Perm.mul_apply, Equiv.swap_apply_right])
      have hτx_not : τ x ∉ Finset.univ.filter (fun y : α => τ' y ≠ y) := by
        intro h; exact (Finset.mem_filter.1 h).2 (by simp [τ', s, Equiv.Perm.mul_apply, hτ2, Equiv.swap_apply_left])
      have hk' : (Finset.univ.filter (fun y : α => τ' y ≠ y)).card + 2 = k := by
        rw [← hk, hset, Finset.card_insert_of_notMem (by simp [hxne.symm, hx_not]),
          Finset.card_insert_of_notMem hτx_not]
      obtain ⟨hmod, hsgn⟩ := ih (k - 2) (by omega) τ' hτ'2 (by omega)
      have hs_sign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hxne.symm
      have hmul : Equiv.Perm.sign τ' = Equiv.Perm.sign s * Equiv.Perm.sign τ := map_mul _ _ _
      rw [hs_sign] at hmul
      refine ⟨by omega, ?_⟩
      have heq_sgn : Equiv.Perm.sign τ = -Equiv.Perm.sign τ' := by
        have h1 : (-1 : ℤˣ) * Equiv.Perm.sign τ = Equiv.Perm.sign τ' := hmul.symm
        calc Equiv.Perm.sign τ = (-1 : ℤˣ) * ((-1 : ℤˣ) * Equiv.Perm.sign τ) := by simp
          _ = (-1 : ℤˣ) * Equiv.Perm.sign τ' := by rw [h1]
          _ = -Equiv.Perm.sign τ' := by simp
      rw [heq_sgn, hsgn, show k / 2 = (k - 2) / 2 + 1 from by omega, pow_succ]
      simp

end ProjectiveAndRefl

section SubspaceProjCounts

open Classical in
lemma singPtsO_subspace_card_rel {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [Nontrivial V]
    (Q : QuadraticForm K V) (W : Submodule K V) :
    letI : Fintype (ℙ K V) := Fintype.ofFinite _
    ((Finset.univ.filter (fun P : ℙ K V => P ∈ SingPtsO Q ∧ P.rep ∈ W)).card : ℤ) *
        ((Fintype.card K : ℤ) - 1) + 1 =
      ((Finset.univ.filter (fun v : V => Q v = 0 ∧ v ∈ W)).card : ℤ) := by
  classical
  letI : Fintype (ℙ K V) := Fintype.ofFinite _
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let S_P := Finset.univ.filter (fun P : ℙ K V => P ∈ SingPtsO Q ∧ P.rep ∈ W)
  let S_V := (Finset.univ.filter (fun v : V => Q v = 0 ∧ v ∈ W)).erase 0
  have hfib : S_V.card = S_P.card * (q - 1) := by
    let f : V → ℙ K V := fun v => if hv : v = 0 then Classical.arbitrary (ℙ K V) else Projectivization.mk K v hv
    have hmap : ∀ v ∈ S_V, f v ∈ S_P := fun v hv => by
      have hv0 : v ≠ 0 := (Finset.mem_erase.1 hv).1
      have hQv : Q v = 0 ∧ v ∈ W := (Finset.mem_filter.1 (Finset.mem_erase.1 hv).2).2
      simp only [f, dif_neg hv0, S_P, Finset.mem_filter, Finset.mem_univ, true_and]
      let P0 := Projectivization.mk K v hv0
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v P0.rep hv0 P0.rep_ne_zero).1
        (Projectivization.mk_rep P0).symm
      have hrep_P0 : P0.rep = (c⁻¹ : Kˣ) • v := by
        rw [← hc, inv_smul_smul]
      refine ⟨?_, ?_⟩
      · change Q P0.rep = 0
        rw [hrep_P0, Units.smul_def, QuadraticMap.map_smul Q, hQv.1, smul_zero]
      · change P0.rep ∈ W
        rw [hrep_P0, Units.smul_def]; exact W.smul_mem _ hQv.2
    have hcard_fib : ∀ P ∈ S_P, (S_V.filter (fun v => f v = P)).card = q - 1 := fun P hP => by
      have hP' := (Finset.mem_filter.1 hP).2
      have hQP : Q P.rep = 0 := hP'.1
      have heq : S_V.filter (fun v => f v = P) =
          (Finset.univ : Finset Kˣ).image (fun c : Kˣ => (c : K) • P.rep) := by
        ext v
        simp only [Finset.mem_filter, S_V, Finset.mem_erase, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨hv0, _⟩, hfv⟩
          simp only [f, dif_neg hv0] at hfv
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K P.rep v P.rep_ne_zero hv0).1
            (P.mk_rep.trans hfv.symm)
          exact ⟨c⁻¹, by rw [← hc, ← Units.smul_def c⁻¹, inv_smul_smul]⟩
        · rintro ⟨c, rfl⟩
          have hnz : (c : K) • P.rep ≠ 0 := smul_ne_zero c.ne_zero P.rep_ne_zero
          refine ⟨⟨hnz, ⟨by rw [QuadraticMap.map_smul Q, hQP, smul_zero], W.smul_mem _ hP'.2⟩⟩, ?_⟩
          simp only [f, dif_neg hnz]
          conv_rhs => rw [← P.mk_rep]
          exact (Projectivization.mk_eq_mk_iff K ((c : K) • P.rep) P.rep hnz P.rep_ne_zero).2
            ⟨c, by rw [Units.smul_def]⟩
      rw [heq, Finset.card_image_of_injective _ (fun c₁ c₂ h =>
        Units.ext (smul_left_injective K P.rep_ne_zero h)), Finset.card_univ, Fintype.card_units]
    rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_congr rfl hcard_fib,
      Finset.sum_const, smul_eq_mul]
  have h0_mem : (0 : V) ∈ Finset.univ.filter (fun v : V => Q v = 0 ∧ v ∈ W) := by simp
  have hV_eq : (Finset.univ.filter (fun v : V => Q v = 0 ∧ v ∈ W)).card = S_V.card + 1 :=
    (Finset.card_erase_add_one h0_mem).symm
  rw [hV_eq, hfib]
  push_cast [show 1 ≤ q by omega]
  ring

open Classical in
lemma nonSing_target_card_rel {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [Nontrivial V]
    (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K V) (W : Submodule K V)
    (c₀ : K) (hc₀ : c₀ ≠ 0) :
    letI : Fintype (ℙ K V) := Fintype.ofFinite _
    2 * (Finset.univ.filter (fun P : ℙ K V => P.rep ∈ W ∧ Q P.rep ≠ 0 ∧ IsSquare (Q P.rep / c₀))).card =
      (Finset.univ.filter (fun v : V => v ∈ W ∧ Q v = c₀)).card := by
  classical
  letI : Fintype (ℙ K V) := Fintype.ofFinite _
  let S_P := Finset.univ.filter (fun P : ℙ K V => P.rep ∈ W ∧ Q P.rep ≠ 0 ∧ IsSquare (Q P.rep / c₀))
  let S_V := Finset.univ.filter (fun v : V => v ∈ W ∧ Q v = c₀)
  have hv0 : ∀ v ∈ S_V, v ≠ 0 := fun v hv h0 => by
    have hQ := (Finset.mem_filter.1 hv).2.2
    rw [h0, QuadraticMap.map_zero] at hQ; exact hc₀ hQ.symm
  let f : V → ℙ K V := fun v => if hv : v = 0 then Classical.arbitrary (ℙ K V) else Projectivization.mk K v hv
  have hmap : ∀ v ∈ S_V, f v ∈ S_P := fun v hv => by
    have h0 := hv0 v hv
    have hv' := (Finset.mem_filter.1 hv).2
    simp only [f, dif_neg h0, S_P, Finset.mem_filter, Finset.mem_univ, true_and]
    let P0 := Projectivization.mk K v h0
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K v P0.rep h0 P0.rep_ne_zero).1
      (Projectivization.mk_rep P0).symm
    have hrep : P0.rep = (t⁻¹ : Kˣ) • v := by rw [← ht, inv_smul_smul]
    change P0.rep ∈ W ∧ Q P0.rep ≠ 0 ∧ IsSquare (Q P0.rep / c₀)
    refine ⟨by rw [hrep, Units.smul_def]; exact W.smul_mem _ hv'.1, ?_, ?_⟩
    · rw [hrep, Units.smul_def, QuadraticMap.map_smul Q, hv'.2, smul_eq_mul]
      exact mul_ne_zero (mul_ne_zero (t⁻¹ : Kˣ).ne_zero (t⁻¹ : Kˣ).ne_zero) hc₀
    · rw [hrep, Units.smul_def, QuadraticMap.map_smul Q, hv'.2, smul_eq_mul, mul_div_cancel_right₀ _ hc₀]
      exact ⟨(t⁻¹ : Kˣ), rfl⟩
  have hcard_fib : ∀ P ∈ S_P, (S_V.filter (fun v => f v = P)).card = 2 := fun P hP => by
    obtain ⟨hPW, hQnz, r, hr⟩ := (Finset.mem_filter.1 hP).2
    have hr0 : r ≠ 0 := fun h0 => hQnz (by
      have h1 : Q P.rep / c₀ = 0 := by rw [hr, h0, mul_zero]
      exact (div_eq_zero_iff.1 h1).resolve_right hc₀)
    have hne : r⁻¹ ≠ -r⁻¹ := fun h => inv_ne_zero hr0 (by
      have h2r : (2 : K) * r⁻¹ = 0 := by linear_combination h
      exact (mul_eq_zero.1 h2r).resolve_left h2)
    have hQrep : Q P.rep = r * r * c₀ := (div_eq_iff hc₀).1 hr
    have heq : S_V.filter (fun v => f v = P) = {r⁻¹ • P.rep, (-r⁻¹) • P.rep} := by
      ext v
      simp only [Finset.mem_filter, S_V, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hQv⟩, hfv⟩
        have hv : v ≠ 0 := fun h0 => hc₀ (by rw [h0, QuadraticMap.map_zero] at hQv; exact hQv.symm)
        simp only [f, dif_neg hv] at hfv
        obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K P.rep v P.rep_ne_zero hv).1
          (P.mk_rep.trans hfv.symm)
        have hv_eq : v = (t⁻¹ : Kˣ) • P.rep := by rw [← ht, inv_smul_smul]
        have ht2 : (t⁻¹ : K) * (t⁻¹ : K) = r⁻¹ * r⁻¹ := by
          have hq := congrArg Q hv_eq
          rw [hQv, Units.smul_def, Units.val_inv_eq_inv_val, QuadraticMap.map_smul Q, hQrep, smul_eq_mul] at hq
          have h2' : ((t : K)⁻¹ * (t : K)⁻¹ - r⁻¹ * r⁻¹) * (r * r * c₀) = 0 := by
            have : (t : K)⁻¹ * (t : K)⁻¹ * (r * r * c₀) = c₀ := hq.symm
            calc ((t : K)⁻¹ * (t : K)⁻¹ - r⁻¹ * r⁻¹) * (r * r * c₀)
                = (t : K)⁻¹ * (t : K)⁻¹ * (r * r * c₀) - (r⁻¹ * r) * (r⁻¹ * r) * c₀ := by ring
              _ = c₀ - 1 * 1 * c₀ := by rw [this, inv_mul_cancel₀ hr0]
              _ = 0 := by ring
          exact sub_eq_zero.1 ((mul_eq_zero.1 h2').resolve_right (mul_ne_zero (mul_ne_zero hr0 hr0) hc₀))
        have hfac : ((t : K)⁻¹ - r⁻¹) * ((t : K)⁻¹ + r⁻¹) = 0 := by linear_combination ht2
        rcases mul_eq_zero.1 hfac with h | h
        · exact Or.inl (by rw [hv_eq, Units.smul_def, Units.val_inv_eq_inv_val, sub_eq_zero.1 h])
        · exact Or.inr (by rw [hv_eq, Units.smul_def, Units.val_inv_eq_inv_val, eq_neg_of_add_eq_zero_left h])
      · rintro (rfl | rfl)
        · have hnz : r⁻¹ • P.rep ≠ 0 := smul_ne_zero (inv_ne_zero hr0) P.rep_ne_zero
          refine ⟨⟨W.smul_mem _ hPW, ?_⟩, ?_⟩
          · rw [QuadraticMap.map_smul Q, smul_eq_mul, hQrep]; field_simp [hr0]
          · simp only [f, dif_neg hnz]; conv_rhs => rw [← P.mk_rep]
            exact (Projectivization.mk_eq_mk_iff K _ _ hnz P.rep_ne_zero).2
              ⟨Units.mk0 r⁻¹ (inv_ne_zero hr0), by rw [Units.smul_def, Units.val_mk0]⟩
        · have hnz : (-r⁻¹) • P.rep ≠ 0 := smul_ne_zero (neg_ne_zero.2 (inv_ne_zero hr0)) P.rep_ne_zero
          refine ⟨⟨W.smul_mem _ hPW, ?_⟩, ?_⟩
          · rw [QuadraticMap.map_smul Q, smul_eq_mul, hQrep]; field_simp [hr0]
          · simp only [f, dif_neg hnz]; conv_rhs => rw [← P.mk_rep]
            exact (Projectivization.mk_eq_mk_iff K _ _ hnz P.rep_ne_zero).2
              ⟨Units.mk0 (-r⁻¹) (neg_ne_zero.2 (inv_ne_zero hr0)), by rw [Units.smul_def, Units.val_mk0]⟩
    rw [heq, Finset.card_pair (fun h => hne (smul_left_injective K P.rep_ne_zero h))]
  have hfib := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.sum_congr rfl hcard_fib, Finset.sum_const, nsmul_eq_mul, mul_comm] at hfib
  exact hfib.symm

end SubspaceProjCounts

section WittBasisParity

lemma proj_refl_sign_from_fix {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [Nontrivial V]
    (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0)
    (α : Type*) [Fintype α] [DecidableEq α] (ι : α → ℙ K V) (hι : Function.Injective ι)
    (hpres : ∀ P : α, ∃ P', ι P' = projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ (ι P)) :
    let σ : Equiv.Perm α := Equiv.ofBijective (fun P => Classical.choose (hpres P))
      (by
        have hinj : Function.Injective (fun P => Classical.choose (hpres P)) := fun P₁ P₂ h => by
          apply hι
          have h1 : projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ (ι P₁) =
              projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ (ι P₂) :=
            (Classical.choose_spec (hpres P₁)).symm.trans ((congrArg ι h).trans (Classical.choose_spec (hpres P₂)))
          exact (projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩).injective h1
        exact (Finite.injective_iff_bijective.1 hinj))
    ((Finset.univ (α := α)).card - (Finset.univ.filter (fun P : α => σ P = P)).card) % 2 = 0 ∧
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^
      (((Finset.univ (α := α)).card - (Finset.univ.filter (fun P : α => σ P = P)).card) / 2) := by
  intro σ
  have hσ_spec : ∀ P : α, ι (σ P) =
      projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ (ι P) :=
    fun P => Classical.choose_spec (hpres P)
  have hinv : σ * σ = 1 := by
    ext P; apply hι
    change ι (σ (σ P)) = ι P
    rw [hσ_spec (σ P), hσ_spec P]
    have hr2 : (⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ : GammaL K V) *
        ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ = 1 := by
      ext v; exact (reflEquiv Q w hw).left_inv v
    have hmap := map_mul (projHom K V) ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
      ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
    rw [hr2, map_one] at hmap
    exact congrArg (· (ι P)) hmap.symm
  simpa using perm_sign_involution_eq σ hinv

open Classical in
/-- For `O(2m₀ + 1, q)` (`q` odd, `1 ≤ m₀`), `w₁ = LB(e₀ + f₀)` (`Q = 1`) and
`w₂ = LB(e₀ + pK f₀)` (`Q = pK`) have `|S ∩ w₁^⊥|` and `|S ∩ w₂^⊥|` differing by `2 * q^{m₀ - 1}`,
so `negReflEquiv w₁` and `negReflEquiv w₂` are in `SOV K V Q`. -/
theorem oddDim_witt_refl_opp_sign {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hp2 : D.p ≠ 2) (hd_odd : D.d % 2 = 1)
    {hyp aniso : List (Fin D.d → Fin D.q)}
    (hv : verifyOrthWittB D.ops D.p D.d D.formMat hyp aniso = true)
    (LB : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_std : let _ : Fact D.p.Prime := G.hp
      ∀ i : Fin D.d, LB (Pi.single i 1) =
        fun r => G.eF ⟨((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) r⟩)
    (pK_q : Fin D.q)
    (hpK_nsq : letI : Fact D.p.Prime := G.hp; letI := D.ops.toField G.hOps; ¬ IsSquare (G.eF ⟨pK_q⟩))
    (hpK_nz : letI : Fact D.p.Prime := G.hp; letI := D.ops.toField G.hOps; G.eF ⟨pK_q⟩ ≠ 0) :
    letI : Fact D.p.Prime := G.hp
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    letI : Fintype K := Fintype.ofFinite K
    let V := Fin D.d → K
    letI : Fintype V := Fintype.ofFinite V
    letI : Fintype (ℙ K V) := Fintype.ofFinite _
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    ∃ (w₁ w₂ : V) (hw₁ : Q w₁ ≠ 0) (hw₂ : Q w₂ ≠ 0),
      (negReflEquiv Q w₁ hw₁).toEquiv ∈ SOV K V Q ∧
      (negReflEquiv Q w₂ hw₂).toEquiv ∈ SOV K V Q ∧
      ((Finset.univ.filter (fun P : {P : ℙ K V // P ∈ SingPtsO Q} =>
          QuadraticMap.polarBilin Q P.1.rep w₁ = 0)).card : ℤ) -
        ((Finset.univ.filter (fun P : {P : ℙ K V // P ∈ SingPtsO Q} =>
          QuadraticMap.polarBilin Q P.1.rep w₂ = 0)).card : ℤ) =
        (if IsSquare (Q (fun r => G.eF ⟨(aniso.getD 0 (fun _ => D.ops.zero)) r⟩))
          then 2 * (Fintype.card K : ℤ) ^ (D.d / 2 - 1)
          else -2 * (Fintype.card K : ℤ) ^ (D.d / 2 - 1)) := by
  classical
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  letI : Fintype K := Fintype.ofFinite K
  let V := Fin D.d → K
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype (ℙ K V) := Fintype.ofFinite _
  let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
  let B := QuadraticMap.polarBilin Q
  let pK : K := G.eF ⟨pK_q⟩
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : D.p ∣ 2 := (CharP.cast_eq_zero_iff K D.p 2).1 (by simpa using h0)
    have hp := G.hp.out
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by norm_num) D.p hdvd) with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  obtain ⟨heven, han_le, hlen, _, _, _, _, haniso⟩ :=
    verifyOrthWittB_sound G.hOps G.eF D.formMat hyp aniso hv
  obtain ⟨hm, hQ_form, _⟩ := g4Orth_basis_form G.hOps G.eF D.formMat hyp aniso hv LB hLB_std
  let m := hyp.length / 2
  change hyp.length = 2 * m at hm
  have hd9 := G.hd9
  have hlen_add : hyp.length + aniso.length = D.d := by simpa [List.length_append] using hlen
  have han_len : aniso.length = 1 := by omega
  have hm_eq : m = D.d / 2 := by omega
  have hm_ge : 4 ≤ m := by omega
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  rcases aniso with _ | ⟨a₀, _ | ⟨_, _⟩⟩
  · simp at han_len
  · have hqA_nz : Q (fun r => G.eF ⟨a₀ r⟩) ≠ 0 := haniso.2
    let qA : K := Q (fun r => G.eF ⟨a₀ r⟩)
    have hQ_u : ∀ u : Fin D.d → K,
        Q (LB u) = (∑ r : Fin m, u ⟨2 * r.1, by omega⟩ * u ⟨2 * r.1 + 1, by omega⟩) +
          u ⟨2 * m, by omega⟩ * u ⟨2 * m, by omega⟩ * qA := fun u => by
      have hbase := hQ_form u
      rw [hbase]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [vecAtOr0_lt u (by omega), vecAtOr0_lt u (by omega)]
      · dsimp only [orthAnisoQuadB, qA]
        rw [vecAtOr0_lt u (by omega)]
        rw [show (⟨hyp.length, by omega⟩ : Fin D.d) = ⟨2 * m, by omega⟩ from Fin.ext hm]
        ring
    have hB_u : ∀ u v : Fin D.d → K,
        B (LB u) (LB v) =
          (∑ r : Fin m, (u ⟨2 * r.1, by omega⟩ * v ⟨2 * r.1 + 1, by omega⟩ +
            u ⟨2 * r.1 + 1, by omega⟩ * v ⟨2 * r.1, by omega⟩)) +
          2 * u ⟨2 * m, by omega⟩ * v ⟨2 * m, by omega⟩ * qA := fun u v => by
      have h1 := QuadraticMap.map_add Q (LB u) (LB v)
      rw [← LB.map_add, hQ_u, hQ_u, hQ_u, ← QuadraticMap.polarBilin_apply_apply Q] at h1
      dsimp only [B]
      have hsum : (∑ r : Fin m, ((u + v) ⟨2 * r.1, by omega⟩) * ((u + v) ⟨2 * r.1 + 1, by omega⟩)) =
          (∑ r : Fin m, u ⟨2 * r.1, by omega⟩ * u ⟨2 * r.1 + 1, by omega⟩) +
          (∑ r : Fin m, v ⟨2 * r.1, by omega⟩ * v ⟨2 * r.1 + 1, by omega⟩) +
          (∑ r : Fin m, (u ⟨2 * r.1, by omega⟩ * v ⟨2 * r.1 + 1, by omega⟩ +
            u ⟨2 * r.1 + 1, by omega⟩ * v ⟨2 * r.1, by omega⟩)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Pi.add_apply]; ring
      rw [hsum] at h1
      have hlast : (u + v) ⟨2 * m, by omega⟩ * (u + v) ⟨2 * m, by omega⟩ * qA =
          u ⟨2 * m, by omega⟩ * u ⟨2 * m, by omega⟩ * qA +
          v ⟨2 * m, by omega⟩ * v ⟨2 * m, by omega⟩ * qA +
          2 * u ⟨2 * m, by omega⟩ * v ⟨2 * m, by omega⟩ * qA := by
        simp only [Pi.add_apply]; ring
      rw [hlast] at h1; change ((QuadraticMap.polarBilin Q) (LB u)) (LB v) = _; linear_combination -h1
    let wVec : K → V := fun c => LB (Pi.single ⟨0, by omega⟩ 1 + c • Pi.single ⟨1, by omega⟩ 1)
    have hwVec_Q : ∀ c : K, Q (wVec c) = c := fun c => by
      dsimp only [wVec]; rw [hQ_u]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [Pi.single_apply, Fin.ext_iff, show 2 * m ≠ 0 by omega, show 2 * m ≠ 1 by omega]
      · intro r _ hr
        have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
        simp [Pi.single_apply, Fin.ext_iff, show 2 * r.1 ≠ 0 by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hw₁ : Q (wVec 1) ≠ 0 := by rw [hwVec_Q]; exact one_ne_zero
    have hw₂ : Q (wVec pK) ≠ 0 := by rw [hwVec_Q]; exact hpK_nz
    have hSOV : ∀ (w : V) (hw : Q w ≠ 0), (negReflEquiv Q w hw).toEquiv ∈ SOV K V Q := fun w hw => by
      let Lneg : V ≃ₗ[K] V := negReflEquiv Q w hw
      refine ⟨⟨Lneg, rfl, fun v => by
        change Q (-reflEquiv Q w hw v) = Q v
        rw [QuadraticMap.map_neg, reflEquiv_quad]⟩, Lneg, ?_, rfl⟩
      change LinearEquiv.det Lneg = 1
      apply Units.ext
      have hsmul : (Lneg : V →ₗ[K] V) = (-1 : K) • (reflEquiv Q w hw : V →ₗ[K] V) := by
        apply LinearMap.ext; intro v; simp [Lneg, negReflEquiv, neg_one_smul]
      rw [Units.val_one, LinearEquiv.coe_det, hsmul, LinearMap.det_smul,
        reflEquiv_det_neg_one h2K Q w hw, Module.finrank_fin_fun]
      have hpow : (-1 : K) ^ D.d = -1 := Odd.neg_one_pow (Nat.odd_iff.2 hd_odd)
      rw [hpow]; ring
    have hcount_perp : ∀ (c : K) (hc : c ≠ 0),
        let Wc : Submodule K V :=
          { carrier := {v | B v (wVec c) = 0}
            zero_mem' := by simp
            add_mem' := fun hx hy => by change B (_ + _) _ = 0; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
            smul_mem' := fun a _ hx => by change B (_ • _) _ = 0; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero] }
        ((Finset.univ.filter (fun v : V => Q v = 0 ∧ v ∈ Wc)).card : ℤ) =
          (Fintype.card K : ℤ) ^ (m - 1) *
            ((Fintype.card K : ℤ) ^ m + if IsSquare (c / qA) then (Fintype.card K : ℤ) - 1 else -((Fintype.card K : ℤ) - 1)) := by
      intro c hc Wc
      let u0_idx : Fin D.d := ⟨0, by omega⟩
      let u1_idx : Fin D.d := ⟨1, by omega⟩
      have hB_iff : ∀ u : Fin D.d → K, B (LB u) (wVec c) = 0 ↔ u u1_idx = -c * u u0_idx := fun u => by
        dsimp only [wVec, u0_idx, u1_idx]; rw [hB_u, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff,
            show 2 * m ≠ 0 by omega, show 2 * m ≠ 1 by omega, show (0 + 1 : ℕ) ≠ 0 by omega,
            ↓reduceIte, mul_zero, add_zero, zero_ne_one, one_ne_zero, mul_one]
          exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
        · intro r _ hr
          have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
          simp [Pi.single_apply, Fin.ext_iff, show 2 * r.1 ≠ 0 by omega, show 2 * r.1 ≠ 1 by omega]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hm1 : m = (m - 1) + 1 := by omega
      let m1 := m - 1
      let toTriple : V → (K × K) × (Fin m1 → K × K) := fun v =>
        let u := LB.symm v
        ((u ⟨0, by omega⟩, u ⟨2 * m, by omega⟩),
         fun r => (u ⟨2 * (r.1 + 1), by omega⟩, u ⟨2 * (r.1 + 1) + 1, by omega⟩))
      let fromTriple : (K × K) × (Fin m1 → K × K) → V := fun p =>
        LB fun i =>
          if hi0 : i.1 = 0 then p.1.1
          else if hi1 : i.1 = 1 then -c * p.1.1
          else if him : i.1 = 2 * m then p.1.2
          else if i.1 % 2 = 0 then (p.2 ⟨i.1 / 2 - 1, by omega⟩).1
          else (p.2 ⟨i.1 / 2 - 1, by omega⟩).2
      have hcard_eq : (Finset.univ.filter (fun v : V => Q v = 0 ∧ v ∈ Wc)).card =
          ∑ az : K × K, (Finset.univ.filter (fun rest : Fin m1 → K × K =>
            (∑ r : Fin m1, (rest r).1 * (rest r).2) = c * az.1 * az.1 - qA * az.2 * az.2)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun v _ => ⟨(toTriple v).1, (toTriple v).2⟩) ?_ ?_ ?_
        · intro v hv
          obtain ⟨hQv, hvW⟩ := (Finset.mem_filter.1 hv).2
          have hBu : B (LB (LB.symm v)) (wVec c) = 0 := by rw [LB.apply_symm_apply]; exact hvW
          have hu1 := (hB_iff (LB.symm v)).1 hBu
          have hQv' := hQ_u (LB.symm v)
          rw [LB.apply_symm_apply, hQv] at hQv'
          have hsum_split : (∑ r : Fin m, (LB.symm v) ⟨2 * r.1, by omega⟩ *
              (LB.symm v) ⟨2 * r.1 + 1, by omega⟩) =
              (LB.symm v) u0_idx * (LB.symm v) u1_idx +
              ∑ r : Fin m1, ((toTriple v).2 r).1 * ((toTriple v).2 r).2 := by
            rw [← Equiv.sum_comp (finCongr hm1).symm, Fin.sum_univ_succ]; rfl
          rw [hsum_split, hu1] at hQv'
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, toTriple]
          linear_combination -hQv'
        · intro v₁ hv₁ v₂ hv₂ h
          have hv1W : (LB.symm v₁) u1_idx = -c * (LB.symm v₁) u0_idx :=
            (hB_iff _).1 (by rw [LB.apply_symm_apply]; exact (Finset.mem_filter.1 hv₁).2.2)
          have hv2W : (LB.symm v₂) u1_idx = -c * (LB.symm v₂) u0_idx :=
            (hB_iff _).1 (by rw [LB.apply_symm_apply]; exact (Finset.mem_filter.1 hv₂).2.2)
          have h1 : (toTriple v₁).1 = (toTriple v₂).1 := Sigma.ext_iff.1 h |>.1
          have h2 : (toTriple v₁).2 = (toTriple v₂).2 := eq_of_heq (Sigma.ext_iff.1 h).2
          apply LB.symm.injective; ext i
          by_cases hi0 : i.1 = 0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact congrArg Prod.fst h1
          · by_cases hi1 : i.1 = 1
            · rw [show i = u1_idx from Fin.ext hi1, hv1W, hv2W,
                congrArg (fun x => -c * x) (congrArg Prod.fst h1)]
            · by_cases him : i.1 = 2 * m
              · rw [show i = ⟨2 * m, by omega⟩ from Fin.ext him]; exact congrArg Prod.snd h1
              · have hj_lt : i.1 / 2 - 1 < m1 := by omega
                have hrest := congrFun h2 ⟨i.1 / 2 - 1, hj_lt⟩
                by_cases hev : i.1 % 2 = 0
                · have := congrArg Prod.fst hrest; dsimp only [toTriple] at this
                  rwa [show (⟨2 * (i.1 / 2 - 1 + 1), _⟩ : Fin D.d) = i from Fin.ext (by dsimp; omega)] at this
                · have := congrArg Prod.snd hrest; dsimp only [toTriple] at this
                  rwa [show (⟨2 * (i.1 / 2 - 1 + 1) + 1, _⟩ : Fin D.d) = i from Fin.ext (by dsimp; omega)] at this
        · rintro ⟨az, rest⟩ hrest
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hrest
          refine ⟨fromTriple (az, rest), ?_, ?_⟩
          · have hB_eq : B (fromTriple (az, rest)) (wVec c) = 0 := by
              dsimp only [fromTriple]; rw [hB_iff]
              change (if _ : (1 : ℕ) = 0 then _ else if _ : (1 : ℕ) = 1 then _ else _) =
                -c * (if _ : (0 : ℕ) = 0 then _ else _)
              rw [dite_eq_right (by omega), dite_eq_left rfl, dite_eq_left rfl]
            have hQ_eq : Q (fromTriple (az, rest)) = 0 := by
              let fn : Fin D.d → K := fun i =>
                if hi0 : i.1 = 0 then az.1
                else if hi1 : i.1 = 1 then -c * az.1
                else if him : i.1 = 2 * m then az.2
                else if i.1 % 2 = 0 then (rest ⟨i.1 / 2 - 1, by omega⟩).1
                else (rest ⟨i.1 / 2 - 1, by omega⟩).2
              change Q (LB fn) = 0; rw [hQ_u]
              have hsum_fn : (∑ r : Fin m, fn ⟨2 * r.1, by omega⟩ * fn ⟨2 * r.1 + 1, by omega⟩) =
                  fn ⟨0, by omega⟩ * fn ⟨1, by omega⟩ +
                  ∑ r : Fin m1, fn ⟨2 * (r.1 + 1), by omega⟩ * fn ⟨2 * (r.1 + 1) + 1, by omega⟩ := by
                rw [← Equiv.sum_comp (finCongr hm1).symm, Fin.sum_univ_succ]; rfl
              have h0term : fn ⟨0, by omega⟩ * fn ⟨1, by omega⟩ = az.1 * (-c * az.1) := by
                dsimp only [fn]
                rw [dite_eq_left rfl, dite_eq_right (by omega), dite_eq_left rfl]
              have hmterm : fn ⟨2 * m, by omega⟩ = az.2 := by
                dsimp only [fn]
                have h1m : ¬ (2 * m = 0) := by omega
                have h2m : ¬ (2 * m = 1) := by omega
                rw [dite_eq_right h1m, dite_eq_right h2m, dite_eq_left rfl]
              have hrest_sum : (∑ r : Fin m1, fn ⟨2 * (r.1 + 1), by omega⟩ * fn ⟨2 * (r.1 + 1) + 1, by omega⟩) =
                  ∑ r : Fin m1, (rest r).1 * (rest r).2 := by
                refine Finset.sum_congr rfl fun r _ => ?_
                have h0a : ¬ (2 * (r.1 + 1) = 0) := by omega
                have h1a : ¬ (2 * (r.1 + 1) = 1) := by omega
                have h2a : ¬ (2 * (r.1 + 1) = 2 * m) := by omega
                have h3a : (2 * (r.1 + 1)) % 2 = 0 := by omega
                have h0b : ¬ (2 * (r.1 + 1) + 1 = 0) := by omega
                have h1b : ¬ (2 * (r.1 + 1) + 1 = 1) := by omega
                have h2b : ¬ (2 * (r.1 + 1) + 1 = 2 * m) := by omega
                have h3b : ¬ ((2 * (r.1 + 1) + 1) % 2 = 0) := by omega
                dsimp only [fn]
                rw [dite_eq_right h0a, dite_eq_right h1a, dite_eq_right h2a, ite_eq_left h3a,
                  dite_eq_right h0b, dite_eq_right h1b, dite_eq_right h2b, ite_eq_right h3b]
                exact congrArg₂ (· * ·)
                  (congrArg (fun k => (rest k).1) (Fin.ext (by dsimp; omega)))
                  (congrArg (fun k => (rest k).2) (Fin.ext (by dsimp; omega)))
              rw [hsum_fn, h0term, hmterm, hrest_sum, hrest]; ring
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ_eq, hB_eq⟩
          · ext
            · dsimp only [toTriple, fromTriple]; rw [LB.symm_apply_apply]; exact dite_eq_left rfl
            · dsimp only [toTriple, fromTriple]; rw [LB.symm_apply_apply]
              have h1 : ¬ (2 * m = 0) := by omega
              have h2' : ¬ (2 * m = 1) := by omega
              dsimp only; rw [dite_eq_right h1, dite_eq_right h2', dite_eq_left rfl]
            · refine heq_of_eq (funext fun r => ?_)
              dsimp only [toTriple, fromTriple]; rw [LB.symm_apply_apply]
              have h0a : ¬ (2 * (r.1 + 1) = 0) := by omega
              have h1a : ¬ (2 * (r.1 + 1) = 1) := by omega
              have h2a : ¬ (2 * (r.1 + 1) = 2 * m) := by omega
              have h3a : (2 * (r.1 + 1)) % 2 = 0 := by omega
              have h0b : ¬ (2 * (r.1 + 1) + 1 = 0) := by omega
              have h1b : ¬ (2 * (r.1 + 1) + 1 = 1) := by omega
              have h2b : ¬ (2 * (r.1 + 1) + 1 = 2 * m) := by omega
              have h3b : ¬ ((2 * (r.1 + 1) + 1) % 2 = 0) := by omega
              dsimp only
              rw [dite_eq_right h0a, dite_eq_right h1a, dite_eq_right h2a, ite_eq_left h3a,
                dite_eq_right h0b, dite_eq_right h1b, dite_eq_right h2b, ite_eq_right h3b]
              exact Prod.ext
                (congrArg (fun k => (rest k).1) (Fin.ext (by dsimp; omega)))
                (congrArg (fun k => (rest k).2) (Fin.ext (by dsimp; omega)))
      have hm1' : m1 = (m - 2) + 1 := by omega
      rw [hcard_eq, Nat.cast_sum]
      let q := Fintype.card K
      have hconst : ∀ az : K × K,
          ((Finset.univ.filter (fun rest : Fin m1 → K × K =>
            (∑ r : Fin m1, (rest r).1 * (rest r).2) = c * az.1 * az.1 - qA * az.2 * az.2)).card : ℤ) =
          (q : ℤ) ^ (m - 2) *
            ((q : ℤ) ^ (m - 1) + if c * az.1 * az.1 - qA * az.2 * az.2 = 0 then (q : ℤ) - 1 else -1) := fun az => by
        have heq_m1 : (Finset.univ.filter (fun rest : Fin m1 → K × K =>
            (∑ r : Fin m1, (rest r).1 * (rest r).2) = c * az.1 * az.1 - qA * az.2 * az.2)).card =
            (Finset.univ.filter (fun rest : Fin ((m - 2) + 1) → K × K =>
            (∑ r : Fin ((m - 2) + 1), (rest r).1 * (rest r).2) = c * az.1 * az.1 - qA * az.2 * az.2)).card :=
          Finset.card_bij (fun r _ => r ∘ (finCongr hm1').symm)
            (fun r hr => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
              rwa [Equiv.sum_comp (finCongr hm1').symm (fun i => (r i).1 * (r i).2)])
            (fun _ _ _ _ h => funext fun i => by simpa using congrFun h (finCongr hm1' i))
            (fun r hr => ⟨r ∘ finCongr hm1', by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
              rwa [Equiv.sum_comp (finCongr hm1') (fun i => (r i).1 * (r i).2)],
              funext fun i => by simp⟩)
        rw [heq_m1]; dsimp only [q]
        convert hypQuadSum_card (m - 2) (c * az.1 * az.1 - qA * az.2 * az.2) using 2 <;>
          simp only [show m - 2 + 1 = m - 1 from by omega]
      rw [Finset.sum_congr rfl fun az _ => hconst az,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun az : K × K => c * az.1 * az.1 - qA * az.2 * az.2 = 0)]
      rw [Finset.sum_congr rfl (fun _ hz' => by rw [ite_eq_left (Finset.mem_filter.1 hz').2]), Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun _ hz' => by rw [ite_eq_right (Finset.mem_filter.1 hz').2]), Finset.sum_const, nsmul_eq_mul]
      have hzero_az : (Finset.univ.filter (fun az : K × K => c * az.1 * az.1 - qA * az.2 * az.2 = 0)).card =
          if IsSquare (c / qA) then 2 * q - 1 else 1 := by
        by_cases hsq : IsSquare (c / qA)
        · rw [if_pos hsq]
          obtain ⟨r, hr⟩ := hsq
          have hr0 : r ≠ 0 := fun h0 => hc (by
            have : c / qA = 0 := by rw [hr, h0, mul_zero]
            exact (div_eq_zero_iff.1 this).resolve_right hqA_nz)
          have hfac : ∀ az : K × K, c * az.1 * az.1 - qA * az.2 * az.2 = 0 ↔
              az.2 = r * az.1 ∨ az.2 = -r * az.1 := fun ⟨a, z⟩ => by
            have hc_eq : c = r * r * qA := (div_eq_iff hqA_nz).1 hr
            have hq1 : c * a * a - qA * z * z = -qA * ((z - r * a) * (z + r * a)) := by
              rw [hc_eq]; ring
            rw [hq1, mul_eq_zero, neg_eq_zero, or_iff_right hqA_nz, mul_eq_zero]
            constructor
            · rintro (h | h)
              · exact Or.inl (sub_eq_zero.1 h)
              · exact Or.inr (by linear_combination h)
            · rintro (h | h) <;> dsimp only at h <;> [left; right] <;> rw [h] <;> ring
          have hsplit : Finset.univ.filter (fun az : K × K => c * az.1 * az.1 - qA * az.2 * az.2 = 0) =
              Finset.univ.image (fun a : K => (a, r * a)) ∪
              Finset.univ.image (fun a : K => (a, -r * a)) := by
            ext ⟨a, z⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfac, Finset.mem_union,
              Finset.mem_image, Prod.mk.injEq, exists_eq_left', eq_comm]
          rw [hsplit]
          have hunion := Finset.card_union_add_card_inter
            (Finset.univ.image (fun a : K => (a, r * a)))
            (Finset.univ.image (fun a : K => (a, -r * a)))
          have hc1 : (Finset.univ.image (fun a : K => (a, r * a))).card = q := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
          have hc2 : (Finset.univ.image (fun a : K => (a, -r * a))).card = q := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
          have hci : (Finset.univ.image (fun a : K => (a, r * a)) ∩
              Finset.univ.image (fun a : K => (a, -r * a))).card = 1 := by
            have heq : Finset.univ.image (fun a : K => (a, r * a)) ∩
                Finset.univ.image (fun a : K => (a, -r * a)) = {((0 : K), (0 : K))} := by
              ext ⟨a, z⟩
              simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
                Prod.mk.injEq, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨a₁, ha₁, hz1⟩, ⟨a₂, ha₂, hz2⟩⟩
                subst ha₁; subst ha₂
                have h2r : (2 : K) * r * a₂ = 0 := by linear_combination hz1 - hz2
                have ha0 : a₂ = 0 := (mul_eq_zero.1 h2r).resolve_left (mul_ne_zero h2K hr0)
                exact ⟨ha0, by rw [← hz1, ha0, mul_zero]⟩
              · rintro ⟨rfl, rfl⟩; exact ⟨⟨0, rfl, by ring⟩, ⟨0, rfl, by ring⟩⟩
            rw [heq, Finset.card_singleton]
          omega
        · rw [if_neg hsq]
          have heq : Finset.univ.filter (fun az : K × K => c * az.1 * az.1 - qA * az.2 * az.2 = 0) =
              {((0 : K), (0 : K))} := by
            ext ⟨a, z⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · intro h
              by_cases ha0 : a = 0
              · subst ha0
                have hqzz : qA * (z * z) = 0 := by linear_combination -h
                exact ⟨rfl, mul_self_eq_zero.1 ((mul_eq_zero.1 hqzz).resolve_left hqA_nz)⟩
              · exfalso; apply hsq
                exact ⟨z / a, by
                  rw [div_mul_div_comm, div_eq_div_iff hqA_nz (mul_ne_zero ha0 ha0)]
                  linear_combination h⟩
            · rintro ⟨rfl, rfl⟩; simp
          rw [heq, Finset.card_singleton]
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (K × K)))
        (p := fun az : K × K => c * az.1 * az.1 - qA * az.2 * az.2 = 0)
      have hcard_prod : (Finset.univ (α := K × K)).card = q * q := by simp [q]
      rw [hcard_prod] at hadd
      have hcomp : ((Finset.univ.filter (fun az : K × K => ¬ c * az.1 * az.1 - qA * az.2 * az.2 = 0)).card : ℤ) =
          (q : ℤ) * (q : ℤ) - ((Finset.univ.filter (fun az : K × K => c * az.1 * az.1 - qA * az.2 * az.2 = 0)).card : ℤ) := by
        omega
      rw [hcomp, hzero_az]
      have hq_ge : 2 ≤ q := Fintype.one_lt_card
      have hpow_split : (q : ℤ) ^ (m - 1) = (q : ℤ) * (q : ℤ) ^ (m - 2) := by
        have : m - 1 = (m - 2) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hpow_m : (q : ℤ) ^ m = (q : ℤ) * (q : ℤ) ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      dsimp only [q] at hpow_m hpow_split
      by_cases hsq : IsSquare (c / qA)
      · rw [ite_eq_left hsq, ite_eq_left hsq]
        have hz1 : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by zify [show 1 ≤ 2 * q by omega]
        rw [hz1]; dsimp only [q]; rw [hpow_m, hpow_split]; ring
      · rw [ite_eq_right hsq, ite_eq_right hsq]
        dsimp only [q]; rw [hpow_m, hpow_split]; ring
    refine ⟨wVec 1, wVec pK, hw₁, hw₂, hSOV (wVec 1) hw₁, hSOV (wVec pK) hw₂, ?_⟩
    let W1 : Submodule K V :=
      { carrier := {v | B v (wVec 1) = 0}
        zero_mem' := by simp
        add_mem' := fun hx hy => by change B (_ + _) _ = 0; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
        smul_mem' := fun a _ hx => by change B (_ • _) _ = 0; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero] }
    let W2 : Submodule K V :=
      { carrier := {v | B v (wVec pK) = 0}
        zero_mem' := by simp
        add_mem' := fun hx hy => by change B (_ + _) _ = 0; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
        smul_mem' := fun a _ hx => by change B (_ • _) _ = 0; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero] }
    have hc1 := singPtsO_subspace_card_rel Q W1
    have hc2 := singPtsO_subspace_card_rel Q W2
    have hv1 := hcount_perp 1 one_ne_zero
    have hv2 := hcount_perp pK hpK_nz
    dsimp only at hv1 hv2 hc1 hc2
    have heq_sub1 : (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ SingPtsO Q} =>
        B P.1.rep (wVec 1) = 0)).card =
        (Finset.univ.filter (fun P : ℙ K V => P ∈ SingPtsO Q ∧ P.rep ∈ W1)).card :=
      Finset.card_bij (fun P _ => P.1) (fun P hP => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact ⟨P.2, hP⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun P hP => ⟨⟨P, (Finset.mem_filter.1 hP).2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hP).2.2⟩, rfl⟩)
    have heq_sub2 : (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ SingPtsO Q} =>
        B P.1.rep (wVec pK) = 0)).card =
        (Finset.univ.filter (fun P : ℙ K V => P ∈ SingPtsO Q ∧ P.rep ∈ W2)).card :=
      Finset.card_bij (fun P _ => P.1) (fun P hP => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact ⟨P.2, hP⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun P hP => ⟨⟨P, (Finset.mem_filter.1 hP).2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hP).2.2⟩, rfl⟩)
    rw [heq_sub1, heq_sub2]
    have hdiff : (((Finset.univ.filter (fun P : ℙ K V => P ∈ SingPtsO Q ∧ P.rep ∈ W1)).card : ℤ) -
        ((Finset.univ.filter (fun P : ℙ K V => P ∈ SingPtsO Q ∧ P.rep ∈ W2)).card : ℤ)) *
        ((Fintype.card K : ℤ) - 1) =
        ((Finset.univ.filter (fun v : V => Q v = 0 ∧ v ∈ W1)).card : ℤ) -
        ((Finset.univ.filter (fun v : V => Q v = 0 ∧ v ∈ W2)).card : ℤ) := by
      linear_combination hc1 - hc2
    rw [hv1, hv2] at hdiff
    have hq1 : (Fintype.card K : ℤ) - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); omega
    have hnot_both : IsSquare (pK / qA) ↔ ¬ IsSquare (1 / qA) := by
      constructor
      · rintro ⟨r, hr⟩ ⟨s, hs⟩
        apply hpK_nsq
        have hs0 : s ≠ 0 := fun h0 => by
          have : 1 / qA = 0 := by rw [hs, h0, mul_zero]
          exact one_ne_zero (div_eq_zero_iff.1 this |>.resolve_right hqA_nz)
        have h1 := (div_eq_iff hqA_nz).1 hr
        have h2 := (div_eq_iff hqA_nz).1 hs
        refine ⟨r / s, ?_⟩
        rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hs0 hs0)]
        calc pK * (s * s) = (r * r * qA) * (s * s) := by rw [← h1]
          _ = (r * r) * (s * s * qA) := by ring
          _ = r * r := by rw [← h2, mul_one]
      · intro hns
        obtain ⟨a₁, b₁, hb₁⟩ := g4_square_or_nonsq_mul_square G.he G.hq hp2 G.hOps G.eF
          (1 / qA) (div_ne_zero one_ne_zero hqA_nz)
        cases b₁
        · exfalso; apply hns; exact ⟨a₁, by simpa using hb₁⟩
        · obtain ⟨a₂, b₂, hb₂⟩ := g4_square_or_nonsq_mul_square G.he G.hq hp2 G.hOps G.eF pK hpK_nz
          cases b₂
          · exfalso; apply hpK_nsq; exact ⟨a₂, by simpa using hb₂⟩
          · simp at hb₁ hb₂
            refine ⟨G.eF ⟨ffFindNonSquare D.q D.ops⟩ * a₂ * a₁, ?_⟩
            calc pK / qA = pK * (1 / qA) := by ring
              _ = (G.eF ⟨ffFindNonSquare D.q D.ops⟩ * (a₂ * a₂)) *
                    (G.eF ⟨ffFindNonSquare D.q D.ops⟩ * (a₁ * a₁)) := by rw [hb₂, one_div, hb₁]
              _ = (G.eF ⟨ffFindNonSquare D.q D.ops⟩ * a₂ * a₁) *
                    (G.eF ⟨ffFindNonSquare D.q D.ops⟩ * a₂ * a₁) := by ring
    have hm_s : (Fintype.card K : ℤ) ^ m = (Fintype.card K : ℤ) * (Fintype.card K : ℤ) ^ (D.d / 2 - 1) := by
      rw [hm_eq]; conv_lhs => rw [show D.d / 2 = (D.d / 2 - 1) + 1 from by omega, pow_succ']
    by_cases hsq1 : IsSquare qA
    · have hsq1' : IsSquare (1 / qA) := by obtain ⟨r, hr⟩ := hsq1; exact ⟨r⁻¹, by rw [hr]; field_simp⟩
      have hns2 : ¬ IsSquare (pK / qA) := fun h => (hnot_both.1 h) hsq1'
      rw [ite_eq_left hsq1', ite_eq_right hns2] at hdiff
      change _ = if IsSquare (Q (fun r => G.eF ⟨a₀ r⟩)) then _ else _
      rw [show Q (fun r => G.eF ⟨a₀ r⟩) = qA from rfl, ite_eq_left hsq1]
      have hrhs : (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) ^ m + ((Fintype.card K : ℤ) - 1)) -
          (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) ^ m + -((Fintype.card K : ℤ) - 1)) =
          (2 * (Fintype.card K : ℤ) ^ (D.d / 2 - 1)) * ((Fintype.card K : ℤ) - 1) := by
        rw [hm_s, hm_eq]; ring
      rw [hrhs] at hdiff; exact mul_right_cancel₀ hq1 hdiff
    · have hns1 : ¬ IsSquare (1 / qA) := fun ⟨r, hr⟩ => hsq1 ⟨r⁻¹, by
        have hr0 : r ≠ 0 := fun h0 => one_ne_zero (div_eq_zero_iff.1 (by rw [hr, h0, mul_zero]) |>.resolve_right hqA_nz)
        have := congrArg Inv.inv hr; simp at this; rw [this]⟩
      have hsq2 : IsSquare (pK / qA) := hnot_both.2 hns1
      rw [ite_eq_right hns1, ite_eq_left hsq2] at hdiff
      change _ = if IsSquare (Q (fun r => G.eF ⟨a₀ r⟩)) then _ else _
      rw [show Q (fun r => G.eF ⟨a₀ r⟩) = qA from rfl, ite_eq_right hsq1]
      have hrhs : (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) ^ m + -((Fintype.card K : ℤ) - 1)) -
          (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) ^ m + ((Fintype.card K : ℤ) - 1)) =
          (-2 * (Fintype.card K : ℤ) ^ (D.d / 2 - 1)) * ((Fintype.card K : ℤ) - 1) := by
        rw [hm_s, hm_eq]; ring
      rw [hrhs] at hdiff; exact mul_right_cancel₀ hq1 hdiff
  · simp at han_len

end WittBasisParity

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

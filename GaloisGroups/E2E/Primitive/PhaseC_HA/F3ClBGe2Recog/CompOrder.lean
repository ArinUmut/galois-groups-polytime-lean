import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundLift
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompNorm

/-!
# Orthogonal Normalizer and Order Bounds for `IsF3ClBGe2Gal`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial LinearAlgebra.Projectivization
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-- Every 3-dimensional subspace of a finite vector space with a quadratic form `Q` contains a
nonzero singular vector (`Q u = 0`). Works in every characteristic (including `p = 2`). -/
lemma c2_quad_exists_singular_3d {p dQ a₀ : ℕ} [hp : Fact p.Prime]
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    {W : Submodule (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)}
    (hdim : 3 ≤ Module.finrank (GaloisField p dQ) W) :
    ∃ u ∈ W, u ≠ 0 ∧ Q u = 0 := by
  classical
  let K := GaloisField p dQ; let V := Fin a₀ → K
  change 3 ≤ Module.finrank K W at hdim
  haveI : Fintype K := Fintype.ofFinite K
  let B := QuadraticMap.polarBilin Q
  have hB_comm : ∀ u v : V, B u v = B v u := fun u v => by
    simp [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  -- Pick 3 linearly independent vectors `x, y, z ∈ W`
  let bas := Module.finBasis K W
  let x : V := (bas ⟨0, by omega⟩).1
  let y : V := (bas ⟨1, by omega⟩).1
  let z : V := (bas ⟨2, by omega⟩).1
  have hxW : x ∈ W := (bas ⟨0, by omega⟩).2
  have hyW : y ∈ W := (bas ⟨1, by omega⟩).2
  have hzW : z ∈ W := (bas ⟨2, by omega⟩).2
  have hind : ∀ a b c : K, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0 := fun a b c h => by
    have hW : a • bas ⟨0, by omega⟩ + b • bas ⟨1, by omega⟩ + c • bas ⟨2, by omega⟩ = 0 := Subtype.ext h
    let g : Fin (Module.finrank K W) → K := fun i =>
      if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else 0
    have hsum : ∑ i, g i • bas i = 0 := by
      have hs : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (Module.finrank K W))), g i • bas i = 0 := by
        rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
        simpa [g, add_assoc] using hW
      rw [← hs]; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have h0 : i.1 ≠ 0 := fun h0 => hi (by simp [Fin.ext_iff, h0])
      have h1 : i.1 ≠ 1 := fun h1 => hi (by simp [Fin.ext_iff, h1])
      have h2 : i.1 ≠ 2 := fun h2 => hi (by simp [Fin.ext_iff, h2])
      simp [g, h0, h1, h2]
    have hg0 := (Fintype.linearIndependent_iff.1 bas.linearIndependent) g hsum
    exact ⟨by simpa [g] using hg0 ⟨0, by omega⟩, by simpa [g] using hg0 ⟨1, by omega⟩, by simpa [g] using hg0 ⟨2, by omega⟩⟩
  have hQ_add : ∀ u v : V, Q (u + v) = Q u + Q v + B u v := fun u v => by
    have := QuadraticMap.polarBilin_apply_apply Q u v
    unfold QuadraticMap.polar at this; linear_combination -this
  by_cases hQx : Q x = 0
  · exact ⟨x, hxW, fun h0 => one_ne_zero (hind 1 0 0 (by simp [h0])).1, hQx⟩
  by_cases hQy : Q y = 0
  · exact ⟨y, hyW, fun h0 => one_ne_zero (hind 0 1 0 (by simp [h0])).2.1, hQy⟩
  by_cases hQz : Q z = 0
  · exact ⟨z, hzW, fun h0 => one_ne_zero (hind 0 0 1 (by simp [h0])).2.2, hQz⟩
  by_cases hp2 : p = 2
  · -- Char 2: `t ↦ t^2` is surjective on finite field `K`!
    have hchar2 : (2 : K) = 0 := by
      have h : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
      have h2 : ((2 : ℕ) : K) = 0 := by rwa [← hp2]
      simpa using h2
    have hsq_surj : Function.Surjective (fun t : K => t ^ 2) :=
      Finite.injective_iff_surjective.1 fun a b hab => by
        have hpow : ∀ t : K, t ^ p = t ^ 2 := fun t => congrArg (HPow.hPow t) hp2
        exact frobenius_inj K p (by change a ^ p = b ^ p; rw [hpow a, hpow b]; exact hab)
    -- Find two linearly independent `u₁, u₂ ∈ span {x, y, z}` with `B u₁ u₂ = 0`!
    have horth_pair : ∃ u₁ u₂ : V, u₁ ∈ W ∧ u₂ ∈ W ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ (∀ c : K, u₂ ≠ c • u₁) ∧ B u₁ u₂ = 0 := by
      by_cases hxy : B x y = 0
      · exact ⟨x, y, hxW, hyW, fun h0 => one_ne_zero (hind 1 0 0 (by simp [h0])).1,
          fun h0 => one_ne_zero (hind 0 1 0 (by simp [h0])).2.1,
          fun c hc => one_ne_zero (hind (-c) 1 0 (by rw [hc]; simp)).2.1, hxy⟩
      · let z' := z + (B x z * (B x y)⁻¹) • y + (B y z * (B x y)⁻¹) • x
        have hz'W : z' ∈ W := W.add_mem (W.add_mem hzW (W.smul_mem _ hyW)) (W.smul_mem _ hxW)
        have hBxx : B x x = 0 := by
          have := QuadraticMap.polarBilin_apply_apply Q x x
          unfold QuadraticMap.polar at this
          rw [show x + x = (2 : K) • x from (two_smul K x).symm, hchar2, zero_smul, map_zero] at this
          have h2Q : Q x + Q x = 0 := by rw [← two_mul, hchar2, zero_mul]
          linear_combination this - h2Q
        have hBxz' : B x z' = 0 := by
          simp only [z', map_add, map_smul, smul_eq_mul, hBxx, mul_zero, add_zero]
          have : B x z + B x z * (B x y)⁻¹ * B x y = (2 : K) * B x z := by field_simp [hxy]; ring
          rw [this, hchar2, zero_mul]
        exact ⟨x, z', hxW, hz'W, fun h0 => one_ne_zero (hind 1 0 0 (by simp [h0])).1,
          fun h0 => one_ne_zero (hind (B y z * (B x y)⁻¹) (B x z * (B x y)⁻¹) 1 (by
            have : (B y z * (B x y)⁻¹) • x + (B x z * (B x y)⁻¹) • y + (1 : K) • z = z' := by simp only [z', one_smul]; abel
            rw [this, h0])).2.2,
          fun c hc => one_ne_zero (hind (B y z * (B x y)⁻¹ - c) (B x z * (B x y)⁻¹) 1 (by
            have : (B y z * (B x y)⁻¹ - c) • x + (B x z * (B x y)⁻¹) • y + (1 : K) • z = z' - c • x := by
              simp only [z', one_smul, sub_smul]; abel
            rw [this, hc, sub_self])).2.2, hBxz'⟩
    obtain ⟨u₁, u₂, hu₁W, hu₂W, hu₁_nz, hu₂_nz, hdep12, hB12⟩ := horth_pair
    by_cases hQ1 : Q u₁ = 0; · exact ⟨u₁, hu₁W, hu₁_nz, hQ1⟩
    obtain ⟨t, ht⟩ := hsq_surj (Q u₂ * (Q u₁)⁻¹)
    refine ⟨t • u₁ + u₂, W.add_mem (W.smul_mem t hu₁W) hu₂W,
      fun h0 => hdep12 (-t) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0), ?_⟩
    dsimp only at ht
    rw [hQ_add, QuadraticMap.map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, hB12, mul_zero, add_zero, ← pow_two, ht]
    have : Q u₂ * (Q u₁)⁻¹ * Q u₁ + Q u₂ = (2 : K) * Q u₂ := by field_simp [hQ1]; ring
    rw [this, hchar2, zero_mul]
  · -- Odd char: orthogonalize `{x, y, z}` and intersect two `(q + 1)/2`-element sets of squares by pigeonhole!
    have h2nz : (2 : K) ≠ 0 := by
      intro h2; have hdiv := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h2)
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) hdiv) hp.out.two_le)
    have hB_diag : ∀ u : V, B u u = 2 * Q u := fun u => by
      have := QuadraticMap.polarBilin_apply_apply Q u u
      unfold QuadraticMap.polar at this
      rw [show u + u = (2 : K) • u from (two_smul K u).symm, QuadraticMap.map_smul, smul_eq_mul] at this
      linear_combination this
    let y₁ := y - (B x y * (2 * Q x)⁻¹) • x
    have hy₁W : y₁ ∈ W := W.sub_mem hyW (W.smul_mem _ hxW)
    have hBxy₁ : B x y₁ = 0 := by
      simp only [y₁, map_sub, map_smul, smul_eq_mul, hB_diag x]; field_simp [h2nz, hQx]; ring
    by_cases hQy₁ : Q y₁ = 0
    · exact ⟨y₁, hy₁W, fun h0 => one_ne_zero (hind (-(B x y * (2 * Q x)⁻¹)) 1 0 (by
        have : (-(B x y * (2 * Q x)⁻¹)) • x + (1 : K) • y + (0 : K) • z = y₁ := by simp only [y₁, one_smul, zero_smul, add_zero, neg_smul, sub_eq_add_neg]; abel
        rw [this, h0])).2.1, hQy₁⟩
    let z₁ := z - (B x z * (2 * Q x)⁻¹) • x - (B y₁ z * (2 * Q y₁)⁻¹) • y₁
    have hz₁W : z₁ ∈ W := W.sub_mem (W.sub_mem hzW (W.smul_mem _ hxW)) (W.smul_mem _ hy₁W)
    have hBxz₁ : B x z₁ = 0 := by
      simp only [z₁, map_sub, map_smul, smul_eq_mul, hB_diag x, hBxy₁, mul_zero, sub_zero]; field_simp [h2nz, hQx]; ring
    have hBy₁z₁ : B y₁ z₁ = 0 := by
      have hBy₁x : B y₁ x = 0 := (hB_comm y₁ x).trans hBxy₁
      simp only [z₁, map_sub, map_smul, smul_eq_mul, hBy₁x, mul_zero, sub_zero, hB_diag y₁]; field_simp [h2nz, hQy₁]; ring
    let S₁ : Finset K := Finset.univ.image fun a : K => a ^ 2 * Q x
    let S₂ : Finset K := Finset.univ.image fun b : K => -(b ^ 2 * Q y₁ + Q z₁)
    have hsq_card : ∀ (c d : K), c ≠ 0 → (Finset.univ.image fun a : K => a ^ 2 * c + d).card * 2 ≥ Fintype.card K + 1 := fun c d hc => by
      let f : K → K := fun a => a ^ 2 * c + d
      have hfib2 : ∀ y ∈ Finset.univ.image f, (Finset.univ.filter fun a => f a = y).card ≤ 2 := fun y hy => by
        obtain ⟨a0, -, rfl⟩ := Finset.mem_image.1 hy
        have hsub : (Finset.univ.filter fun a => f a = f a0) ⊆ ({a0, -a0} : Finset K) := fun a ha => by
          have heq : a ^ 2 * c + d = a0 ^ 2 * c + d := (Finset.mem_filter.1 ha).2
          have hsq : a ^ 2 = a0 ^ 2 := mul_right_cancel₀ hc (add_right_cancel heq)
          have hfac : (a - a0) * (a + a0) = 0 := by linear_combination hsq
          rcases mul_eq_zero.1 hfac with h1 | h2
          · simp [sub_eq_zero.1 h1]
          · simp [eq_neg_of_add_eq_zero_left h2]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hfib0 : (Finset.univ.filter fun a => f a = f 0).card = 1 := by
        have heq : (Finset.univ.filter fun a => f a = f 0) = {0} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add]
          constructor
          · intro h; have h1 : a ^ 2 = 0 := mul_right_cancel₀ hc (by linear_combination h)
            exact eq_zero_of_pow_eq_zero h1
          · rintro rfl; simp
        rw [heq, Finset.card_singleton]
      have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ.image f) (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a))
      have hf0_mem : f 0 ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ 0)
      rw [← Finset.add_sum_erase _ _ hf0_mem, hfib0] at hpart
      have hrest : ∑ y ∈ (Finset.univ.image f).erase (f 0), (Finset.univ.filter fun a => f a = y).card ≤
          ((Finset.univ.image f).card - 1) * 2 := by
        calc _ ≤ ∑ _y ∈ (Finset.univ.image f).erase (f 0), 2 := Finset.sum_le_sum fun y hy => hfib2 y (Finset.mem_of_mem_erase hy)
          _ = ((Finset.univ.image f).erase (f 0)).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = ((Finset.univ.image f).card - 1) * 2 := by rw [Finset.card_erase_of_mem hf0_mem]
      have hpos : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.2 ⟨f 0, hf0_mem⟩
      rw [Finset.card_univ] at hpart
      change Fintype.card K + 1 ≤ (Finset.univ.image f).card * 2
      omega
    have hS1 : S₁.card * 2 ≥ Fintype.card K + 1 := by simpa [S₁] using hsq_card (Q x) 0 hQx
    have hS2 : S₂.card * 2 ≥ Fintype.card K + 1 := by
      have h2 := hsq_card (-Q y₁) (-Q z₁) (neg_ne_zero.2 hQy₁)
      have heq : S₂ = Finset.univ.image fun b : K => b ^ 2 * (-Q y₁) + (-Q z₁) := by
        ext r; simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]; exact exists_congr fun b => by ring_nf
      rwa [← heq] at h2
    have hinter : (S₁ ∩ S₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have h1 := Finset.card_union_add_card_inter S₁ S₂
      rw [hemp, Finset.card_empty, add_zero] at h1
      have h2 : (S₁ ∪ S₂).card ≤ Fintype.card K := Finset.card_le_univ _
      omega
    obtain ⟨r, hr⟩ := hinter
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hr).1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hr).2
    refine ⟨a • x + b • y₁ + z₁, W.add_mem (W.add_mem (W.smul_mem a hxW) (W.smul_mem b hy₁W)) hz₁W, ?_, ?_⟩
    · intro h0
      have hcoeff : ∃ c₁ c₂ : K, a • x + b • y₁ + z₁ = c₁ • x + c₂ • y + (1 : K) • z := by
        refine ⟨a - b * (B x y * (2 * Q x)⁻¹) - B x z * (2 * Q x)⁻¹ + B y₁ z * (2 * Q y₁)⁻¹ * (B x y * (2 * Q x)⁻¹),
          b - B y₁ z * (2 * Q y₁)⁻¹, ?_⟩
        simp only [z₁, y₁, sub_smul, smul_sub, smul_smul, one_smul]; module
      obtain ⟨c₁, c₂, hce⟩ := hcoeff
      rw [hce] at h0; exact one_ne_zero (hind c₁ c₂ 1 h0).2.2
    · simp only [hQ_add, QuadraticMap.map_smul, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, hBxy₁, hBxz₁, hBy₁z₁, mul_zero, add_zero, ← pow_two]
      linear_combination ha - hb

/-- Every `g ∈ GammaL(A)` normalizing `OmegaV(A, Q)` (`a₀ ≥ 9`) lies in `GammaOV(A, Q)`. -/
lemma c2_norm_OmegaV_le_GammaOV (hTrans : ClassicalPolarGeneration)
    {p dQ a₀ : ℕ} [Fact p.Prime] (hdQ : 1 ≤ dQ) (ha0 : 9 ≤ a₀)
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
  -- Pulled-back quadratic form `Q' u := σ.symm (Q (g u))` is `OmegaV`-invariant!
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
  -- Build a totally singular 3-space `{u₁, u₂, u₃}` via `c2_quad_exists_singular_3d`!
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
  -- Pick `u₂ ∈ u₁^⊥ \ ⟨u₁⟩` singular, and `u₃ ∈ ⟨u₁, u₂⟩^⊥ \ ⟨u₁, u₂⟩` singular
  have hts3 : ∃ u₂ u₃ : V, u₂ ≠ 0 ∧ u₃ ≠ 0 ∧ Q u₂ = 0 ∧ Q u₃ = 0 ∧
      B u₁ u₂ = 0 ∧ B u₁ u₃ = 0 ∧ B u₂ u₃ = 0 ∧
      u₁ + u₂ ≠ 0 ∧ u₁ + u₃ ≠ 0 ∧ u₂ + u₃ ≠ 0 ∧ u₁ + u₂ + u₃ ≠ 0 := by
    let P1 := LinearMap.ker (B u₁)
    have hP1 : a₀ - 1 ≤ Module.finrank K P1 := by
      have heq : (⨅ v ∈ ({u₁} : Finset V), LinearMap.ker (B v) : Submodule K V) = P1 := by simp [P1]
      have h1 := hdim_ker {u₁}
      rw [Finset.card_singleton, heq] at h1
      exact h1
    obtain ⟨W1, hW1_le, hW1_disj, hW1_dim⟩ : ∃ W1 : Submodule K V, W1 ≤ P1 ∧ Disjoint W1 (Submodule.span K {u₁}) ∧ 3 ≤ Module.finrank K W1 := by
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl ((Submodule.span K {u₁}).comap P1.subtype)
      let W1 := C.map P1.subtype
      have h1 : W1 ≤ P1 := Submodule.map_subtype_le P1 C
      have h2 : Disjoint W1 (Submodule.span K {u₁}) := by
        rw [Submodule.disjoint_def]; intro v hv1 hv2
        obtain ⟨x, hxC, rfl⟩ := Submodule.mem_map.1 hv1
        have hxS : x ∈ (Submodule.span K {u₁}).comap P1.subtype := hv2
        have hx0 : x = 0 := Submodule.disjoint_def.1 hC.disjoint.symm x hxC hxS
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
  -- 3-line proof that `Q' u = 0` for EVERY singular `u`!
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
  -- Pick one hyperbolic pair `(e₀, f₀)` (`Q e₀ = Q f₀ = 0, B e₀ f₀ = 1`) and put `c₀ := B' e₀ f₀`!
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
  -- Show `B' u v = c₀ * B u v` for ALL singular `u, v`, hence for ALL `u, v ∈ V` (since singular vectors span `V`)!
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
      have h2 : B' u v = B u v * B' u v' := by
        simp only [v', map_smul, smul_eq_mul]; field_simp [hBuv]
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
    | smul r x _ ihx =>
      rw [QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, ihx]; ring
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

/-! ### Section 3: Main dimension & polar-preservation bounds from `IsF3ClBGe2Gal` -/

private lemma c2_norm_SUV_le_GammaUV_eq (hTrans : ClassicalPolarGeneration)
    {p dQ f_u a₀ : ℕ} [Fact p.Prime] (hdQ : dQ = 2 * f_u) (hfu : 1 ≤ f_u) (ha0 : 12 ≤ a₀)
    (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ) (hσi : σ₀.symm = σ₀) (hσn : σ₀ ≠ RingEquiv.refl _)
    (H : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hH : IsHermitianForm σ₀ H) {g : Perm (Fin a₀ → GaloisField p dQ)}
    (hg : g ∈ GammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hnorm : ∀ x ∈ SUV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) H,
      g * x * g⁻¹ ∈ SUV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) H) :
    g ∈ GammaUV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) H := by
  subst hdQ
  exact c2_norm_SUV_le_GammaUV hTrans hfu (by omega) σ₀ hσi hσn H hH hg hnorm

set_option maxHeartbeats 600000 in
/-- From `IsF3ClBGe2Gal`, extracts:
1. `14 ≤ a₀ ∧ 6 * b ≤ a₀` for all 4 classical types;
2. `26 ≤ a₀ ∧ 12 * b ≤ a₀` and `G''`-preservation of the polar form (`GammaSp`, `GammaUV`, `GammaOV`)
   whenever `X ∈ {Sp, SUV, OmegaV}`;
3. Irreducibility of the actual `G''`-action on `B` (from `IsPrimitiveGal f`). -/
lemma c2_order_bounds_and_polar (hTrans : ClassicalPolarGeneration)
    {p f₀ k a₀ b : ℕ} [hp : Fact p.Prime] (hf0 : 1 ≤ f₀) (hk1 : 1 ≤ k) (hb : 2 ≤ b) (hbka : b ≤ k * a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p (k * f₀)))
    {G'' : Subgroup (Perm (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p (k * f₀)) (Fin b → GaloisField p f₀)))}
    (hG''_big : (p ^ (k * f₀)) ^ (7 * a₀ * b) < Nat.card G'')
    (hG''_add : letI := alg; ∀ g ∈ G'', ∀ t₁ t₂, (g : Perm _) (t₁ + t₂) = g t₁ + g t₂)
    (hG''_split : letI := alg; ∀ g ∈ G'',
      ∃ (σ : GaloisField p (k * f₀) ≃+* GaloisField p (k * f₀))
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p (k * f₀))) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p (k * f₀)) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p (k * f₀)) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : GaloisField p (k * f₀)) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    {X : Subgroup (Perm (Fin a₀ → GaloisField p (k * f₀)))}
    (hX_cl : IsClassicalMatrixGroup p (k * f₀) a₀ X)
    {Xtilde : Subgroup (Perm (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p (k * f₀)) (Fin b → GaloisField p f₀)))}
    (hXt_le : Xtilde ≤ G'') (hXt_norm : (Xtilde.subgroupOf G'').Normal)
    (ψ : X →* Xtilde) (hψ_bij : Function.Bijective ψ)
    (hψ_tm : letI := alg; ∀ (x : X) (u : Fin a₀ → GaloisField p (k * f₀)) (w : Fin b → GaloisField p f₀),
      (ψ x : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = ((x : Perm _) u) ⊗ₜ[GaloisField p f₀] w) :
    letI := alg
    let dQ := k * f₀; let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let A := Fin a₀ → K_Q; let B := Fin b → K_q
    (14 ≤ a₀ ∧ 6 * b ≤ a₀) ∧
    (∀ Bform : LinearMap.BilinForm K_Q A, Bform.IsAlt → Bform.Nondegenerate → X = Sp K_Q A Bform →
      26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
      ∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaSp K_Q A Bform ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) ∧
    (∀ (f_u : ℕ) (σ₀ : K_Q ≃+* K_Q) (H : A → A → K_Q),
      dQ = 2 * f_u → σ₀.symm = σ₀ → σ₀ ≠ RingEquiv.refl _ → IsHermitianForm σ₀ H → X = SUV K_Q A H →
      26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
      ∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaUV K_Q A H ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) ∧
    (∀ Q : QuadraticForm K_Q A, (QuadraticMap.polarBilin Q).Nondegenerate → X = OmegaV K_Q A Q →
      26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
      ∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaOV K_Q A Q ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) := by
  classical
  letI := alg
  let dQ := k * f₀; let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  have hdQ1 : 1 ≤ dQ := Nat.mul_pos (by omega) (by omega)
  have hfdQ : f₀ ≤ dQ := Nat.le_mul_of_pos_left f₀ (by omega)
  have ha0_pos : 1 ≤ a₀ := by
    by_contra h0; push Not at h0; have ha0 : a₀ = 0 := by omega
    rw [ha0] at hbka; simp at hbka; omega
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  haveI : Finite (K_Q ≃+* K_Q) := Finite.of_injective _ DFunLike.coe_injective
  have hKQ_card : Fintype.card K_Q = p ^ dQ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  haveI : Nontrivial A := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  haveI : Nontrivial B := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hdQ_lt_Q : dQ < p ^ dQ :=
    lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_left hp.out.two_le dQ)
  -- Helper: bound `|G''| ≤ |M_A| * |PGammaL K_q B|` whenever `G''` splits with `gA ∈ M_A` (closed under `K_q^×`-scalars)
  have hG''_le_mul : ∀ (M_A : Subgroup (Perm A)),
      (∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gA ∈ M_A ∧ gB ∈ GammaL K_q B ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
      (∀ gA ∈ M_A, ∀ c : K_qˣ,
        let sc : Perm A :=
          { toFun := fun u => algebraMap K_q K_Q c.1 • u
            invFun := fun u => (algebraMap K_q K_Q c.1)⁻¹ • u
            left_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero _).2 c.ne_zero), one_smul]
            right_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ ((map_ne_zero _).2 c.ne_zero), one_smul] }
        sc * gA ∈ M_A) →
      Nat.card G'' ≤ Nat.card M_A * Nat.card (PGammaL K_q B) := fun M_A hsp habs => by
    have hρB_ex : ∀ g : G'', ∃ pB : PGammaL K_q B, ∀ (gA : Perm A) (gB : Perm B) (hgB : gB ∈ GammaL K_q B),
        (∀ u w, (g.1 : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) → pB.1 = projHom K_q B ⟨gB, hgB⟩ := by
      intro g; obtain ⟨gA0, gB0, _, hgB0, htm0⟩ := hsp g.1 g.2
      obtain ⟨_, _, _, _, _, haA0, _, haB0, _, htm_add⟩ := hG''_split g.1 g.2
      have hgA0_add : ∀ u₁ u₂, gA0 (u₁ + u₂) = gA0 u₁ + gA0 u₂ := by
        obtain ⟨_, _, gA', gB', _, haA', _, haB', _, htm'⟩ := hG''_split g.1 g.2
        obtain ⟨c, _, hcA, _⟩ := c2_tensor_factor_unique ha0_pos (by omega) haA' haB' (fun u w => (htm' u w).symm.trans (htm0 u w))
        intro u₁ u₂; rw [hcA (u₁ + u₂), hcA u₁, hcA u₂, haA', smul_add]
      have hgB0_add : ∀ w₁ w₂, gB0 (w₁ + w₂) = gB0 w₁ + gB0 w₂ := hgB0.choose_spec.1
      refine ⟨⟨projHom K_q B ⟨gB0, hgB0⟩, by rw [PGammaL_eq_range]; exact ⟨⟨gB0, hgB0⟩, rfl⟩⟩, fun gA gB hgB htm => ?_⟩
      obtain ⟨c, hc_nz, _, hcB⟩ := c2_tensor_factor_unique ha0_pos (by omega) hgA0_add hgB0_add
        (fun u w => (htm0 u w).symm.trans (htm u w))
      ext P; induction P using Projectivization.ind with | h v hv =>
        have hv0 : gB0 v ≠ 0 := GammaL_apply_ne_zero ⟨gB0, hgB0⟩ hv
        have hv1 : gB v ≠ 0 := GammaL_apply_ne_zero ⟨gB, hgB⟩ hv
        rw [show projHom K_q B ⟨gB0, hgB0⟩ (Projectivization.mk K_q v hv) = Projectivization.mk K_q (gB0 v) hv0 from rfl,
          show projHom K_q B ⟨gB, hgB⟩ (Projectivization.mk K_q v hv) = Projectivization.mk K_q (gB v) hv1 from rfl]
        symm; rw [Projectivization.mk_eq_mk_iff]; exact ⟨Units.mk0 c⁻¹ (inv_ne_zero hc_nz), (hcB v).symm⟩
    let ρB : G'' →* PGammaL K_q B :=
      { toFun := fun g => Classical.choose (hρB_ex g)
        map_one' := Subtype.ext ((Classical.choose_spec (hρB_ex 1) 1 1 (GammaL K_q B).one_mem (fun _ _ => rfl)).trans (map_one _))
        map_mul' := fun g₁ g₂ => Subtype.ext (by
          obtain ⟨gA₁, gB₁, _, hgB₁, htm₁⟩ := hsp g₁.1 g₁.2
          obtain ⟨gA₂, gB₂, _, hgB₂, htm₂⟩ := hsp g₂.1 g₂.2
          have htm12 : ∀ u w, ((g₁ * g₂).1 : Perm _) (u ⊗ₜ[K_q] w) = (gA₁ * gA₂) u ⊗ₜ[K_q] (gB₁ * gB₂) w :=
            fun u w => by change g₁.1 (g₂.1 _) = _; rw [htm₂, htm₁]; rfl
          rw [Classical.choose_spec (hρB_ex (g₁ * g₂)) _ _ ((GammaL K_q B).mul_mem hgB₁ hgB₂) htm12]
          change projHom K_q B (⟨gB₁, hgB₁⟩ * ⟨gB₂, hgB₂⟩) = _
          rw [map_mul, ← Classical.choose_spec (hρB_ex g₁) _ _ hgB₁ htm₁, ← Classical.choose_spec (hρB_ex g₂) _ _ hgB₂ htm₂]; rfl) }
    have hker_le : Nat.card ρB.ker ≤ Nat.card M_A := by
      have hex : ∀ g : ρB.ker, ∃ gA : M_A, ∀ u w, (g.1.1 : Perm _) (u ⊗ₜ[K_q] w) = gA.1 u ⊗ₜ[K_q] w := fun g => by
        obtain ⟨gA, gB, hgA, hgB, htm⟩ := hsp g.1.1 g.1.2
        have hB1 : projHom K_q B ⟨gB, hgB⟩ = 1 :=
          (Classical.choose_spec (hρB_ex g.1) gA gB hgB htm).symm.trans (congrArg Subtype.val g.2)
        have hker_sc := gammaL_ker_projHom_eq_scalars (K := K_q) (V := B) (by rw [Module.finrank_fin_fun]; omega)
        have hgB_sc : (⟨gB, hgB⟩ : GammaL K_q B) ∈ (projHom K_q B).ker := hB1
        rw [hker_sc] at hgB_sc; obtain ⟨c, hc⟩ := hgB_sc
        have hgB_eq : ∀ w, gB w = c.1 • w := fun w => congrFun (congrArg DFunLike.coe (congrArg Subtype.val hc.symm)) w
        let sc : Perm A :=
          { toFun := fun u => algebraMap K_q K_Q c.1 • u
            invFun := fun u => (algebraMap K_q K_Q c.1)⁻¹ • u
            left_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero _).2 c.ne_zero), one_smul]
            right_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ ((map_ne_zero _).2 c.ne_zero), one_smul] }
        exact ⟨⟨sc * gA, habs gA hgA c⟩, fun u w => by
          rw [htm, hgB_eq, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          have : c.1 • gA u = algebraMap K_q K_Q c.1 • gA u := funext fun i => by
            change c.1 • gA u i = algebraMap K_q K_Q c.1 * gA u i; exact Algebra.smul_def _ _
          rw [this]; rfl⟩
      have hg0 : ∀ g ∈ G'', (g : Perm _) 0 = 0 := fun g hg => by
        have := hG''_add g hg 0 0; rw [add_zero] at this
        exact add_left_cancel (a := (g : Perm _) 0) (by rw [add_zero]; exact this.symm)
      refine Nat.card_le_card_of_injective (fun g => Classical.choose (hex g)) fun g₁ g₂ h => ?_
      dsimp only at h
      have h1 := Classical.choose_spec (hex g₁); have h2 := Classical.choose_spec (hex g₂)
      rw [h] at h1
      refine Subtype.ext (Subtype.ext (Equiv.ext fun t => ?_))
      induction t using TensorProduct.induction_on with
      | zero => rw [hg0 _ g₁.1.2, hg0 _ g₂.1.2]
      | tmul u w => rw [h1 u w, h2 u w]
      | add x y ihx ihy => rw [hG''_add _ g₁.1.2, hG''_add _ g₂.1.2, ihx, ihy]
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ρB.ker
    have hquot : Nat.card (G'' ⧸ ρB.ker) = Nat.card ρB.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ρB).toEquiv
    have hrange_le : Nat.card ρB.range ≤ Nat.card (PGammaL K_q B) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [hmul, hquot, mul_comm]; exact Nat.mul_le_mul hker_le hrange_le
  -- Step 1: `|G''| ≤ |GammaL A| * |PGammaL B| < dQ * Q^(a₀^2) * q^(b^2)` ⇒ `14 ≤ a₀ ∧ 6 * b ≤ a₀`!
  have hPG_B_lt : Nat.card (PGammaL K_q B) < (p ^ f₀) ^ (b * b) := card_PGammaL_lt_pow hf0 hb
  have hqbb_le_Qab : (p ^ f₀) ^ (b * b) ≤ (p ^ dQ) ^ (a₀ * b) := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hp.out.pos (by
      have : f₀ * (b * b) ≤ f₀ * (k * a₀ * b) := Nat.mul_le_mul_left f₀ (Nat.mul_le_mul_right b hbka)
      change f₀ * (b * b) ≤ (k * f₀) * (a₀ * b); nlinarith)
  have hGammaL_lt : Nat.card (GammaL K_Q A) < dQ * (p ^ dQ) ^ (a₀ * a₀) := by
    have hGL_le : GLV K_Q A ≤ GammaL K_Q A := by
      rintro _ ⟨L, rfl⟩; exact ⟨RingEquiv.refl K_Q, L.map_add, L.map_smul⟩
    have h1 : Nat.card (GammaL K_Q A) ≤ Nat.card (K_Q ≃+* K_Q) * Nat.card (GLV K_Q A) :=
      c2_card_le_mul_of_witness (GammaL K_Q A) (GLV K_Q A) hGL_le
        (fun g => g.2.choose) (fun g₁ g₂ hσ => by
          let σ₁ := g₁.2.choose; obtain ⟨ha₁, hs₁⟩ := g₁.2.choose_spec
          let σ₂ := g₂.2.choose; obtain ⟨ha₂, hs₂⟩ := g₂.2.choose_spec
          have h1r : ∀ x, g₁.1 (g₁.1⁻¹ x) = x := g₁.1.apply_symm_apply
          have h1l : ∀ x, g₁.1⁻¹ (g₁.1 x) = x := g₁.1.symm_apply_apply
          have h2r : ∀ x, g₂.1 (g₂.1⁻¹ x) = x := g₂.1.apply_symm_apply
          have h2l : ∀ x, g₂.1⁻¹ (g₂.1 x) = x := g₂.1.symm_apply_apply
          have hinv1_a : ∀ u v, g₁.1⁻¹ (u + v) = g₁.1⁻¹ u + g₁.1⁻¹ v := fun u v =>
            g₁.1.injective (by rw [ha₁, h1r, h1r, h1r])
          have hinv1_s : ∀ r u, g₁.1⁻¹ (r • u) = σ₁.symm r • g₁.1⁻¹ u := fun r u =>
            g₁.1.injective (by rw [hs₁, h1r, h1r]; exact congrArg (· • u) (RingEquiv.apply_symm_apply σ₁ r).symm)
          have hinv2_a : ∀ x y, g₂.1⁻¹ (x + y) = g₂.1⁻¹ x + g₂.1⁻¹ y := fun x y =>
            g₂.1.injective (by rw [ha₂, h2r, h2r, h2r])
          have hinv2_s : ∀ s x, g₂.1⁻¹ (s • x) = σ₂.symm s • g₂.1⁻¹ x := fun s x =>
            g₂.1.injective (by rw [hs₂, h2r, h2r]; exact congrArg (· • x) (RingEquiv.apply_symm_apply σ₂ s).symm)
          refine ⟨LinearEquiv.ofLinearMap
            { toFun := fun u => g₁.1⁻¹ (g₂.1 u)
              map_add' := fun u v => by rw [ha₂, hinv1_a]
              map_smul' := fun r u => by rw [hs₂, hinv1_s, ← hσ, RingEquiv.symm_apply_apply]; rfl }
            { toFun := fun u => g₂.1⁻¹ (g₁.1 u)
              map_add' := fun u v => by rw [ha₁, hinv2_a]
              map_smul' := fun r u => by rw [hs₁, hinv2_s, hσ, RingEquiv.symm_apply_apply]; rfl }
            (LinearMap.ext fun u => by change g₁.1⁻¹ (g₂.1 (g₂.1⁻¹ (g₁.1 u))) = u; rw [h2r, h1l])
            (LinearMap.ext fun u => by change g₂.1⁻¹ (g₁.1 (g₁.1⁻¹ (g₂.1 u))) = u; rw [h1r, h2l]), rfl⟩)
    rw [card_ringAut_galoisField p (by omega)] at h1
    have hGL_lt : Nat.card (GLV K_Q A) < (p ^ dQ) ^ (a₀ * a₀) := by
      have hfin : Module.finrank K_Q A = a₀ := Module.finrank_fin_fun K_Q
      have hlt := card_GLV_lt_pow (K := K_Q) (V := A) (by rw [hfin]; exact ha0_pos)
      rw [hfin, hKQ_card] at hlt; exact hlt
    exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left hGL_lt (by omega))
  have hG''_le_GL : Nat.card G'' ≤ Nat.card (GammaL K_Q A) * Nat.card (PGammaL K_q B) :=
    hG''_le_mul (GammaL K_Q A)
      (fun g hg => by obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG''_split g hg; exact ⟨gA, gB, ⟨σ, haA, hsA⟩, ⟨σB, haB, hsB⟩, htm⟩)
      (fun gA ⟨σ, haA, hsA⟩ c => ⟨σ, fun u₁ u₂ => by simp [haA, smul_add], fun r u => by
        change algebraMap K_q K_Q c.1 • gA (r • u) = σ r • (algebraMap K_q K_Q c.1 • gA u)
        rw [hsA, smul_comm]⟩)
  have h6b_a0 : 6 * b ≤ a₀ := by
    have hpow : (p ^ dQ) ^ (7 * a₀ * b) < (p ^ dQ) ^ (1 + a₀ * a₀ + a₀ * b) := by
      calc (p ^ dQ) ^ (7 * a₀ * b) < Nat.card G'' := hG''_big
        _ ≤ Nat.card (GammaL K_Q A) * Nat.card (PGammaL K_q B) := hG''_le_GL
        _ < (dQ * (p ^ dQ) ^ (a₀ * a₀)) * (p ^ f₀) ^ (b * b) := Nat.mul_lt_mul_of_lt_of_le' hGammaL_lt hPG_B_lt.le Nat.card_pos
        _ ≤ (p ^ dQ * (p ^ dQ) ^ (a₀ * a₀)) * (p ^ dQ) ^ (a₀ * b) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hdQ_lt_Q.le) hqbb_le_Qab
        _ = (p ^ dQ) ^ (1 + a₀ * a₀ + a₀ * b) := by rw [← pow_succ', ← pow_add]; ring_nf
    have hexp : 7 * a₀ * b < 1 + a₀ * a₀ + a₀ * b := (Nat.pow_lt_pow_iff_right (by omega : 1 < p ^ dQ)).1 hpow
    nlinarith
  have ha0_14 : 14 ≤ a₀ := by
    have hq_le_Q : (p ^ f₀) ^ (b * b) ≤ (p ^ dQ) ^ (b * b) := Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.out.pos hfdQ) _
    have hpow : (p ^ dQ) ^ (7 * a₀ * b) < (p ^ dQ) ^ (1 + a₀ * a₀ + b * b) := by
      calc (p ^ dQ) ^ (7 * a₀ * b) < Nat.card G'' := hG''_big
        _ ≤ Nat.card (GammaL K_Q A) * Nat.card (PGammaL K_q B) := hG''_le_GL
        _ < (dQ * (p ^ dQ) ^ (a₀ * a₀)) * (p ^ f₀) ^ (b * b) := Nat.mul_lt_mul_of_lt_of_le' hGammaL_lt hPG_B_lt.le Nat.card_pos
        _ ≤ (p ^ dQ * (p ^ dQ) ^ (a₀ * a₀)) * (p ^ dQ) ^ (b * b) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hdQ_lt_Q.le) hq_le_Q
        _ = (p ^ dQ) ^ (1 + a₀ * a₀ + b * b) := by rw [← pow_succ', ← pow_add]; ring_nf
    have hexp : 7 * a₀ * b < 1 + a₀ * a₀ + b * b := (Nat.pow_lt_pow_iff_right (by omega : 1 < p ^ dQ)).1 hpow
    by_contra hlt; push Not at hlt
    have hb2 : b = 2 := by omega
    subst hb2; nlinarith
  -- Helper: every `gA` in `hG''_split g` normalizes `X` (from `(Xtilde.subgroupOf G'').Normal`)!
  have hgA_norm_X : ∀ g ∈ G'', ∀ (gA : Perm A) (gB : Perm B),
      (∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
      ∀ x ∈ X, gA * x * gA⁻¹ ∈ X := by
    intro g hg gA gB htm x hx
    have hconj : g * (ψ ⟨x, hx⟩).1 * g⁻¹ ∈ Xtilde := hXt_norm.conj_mem ⟨_, hXt_le (ψ ⟨x, hx⟩).2⟩ (ψ ⟨x, hx⟩).2 ⟨g, hg⟩
    obtain ⟨y, hy⟩ := hψ_bij.2 ⟨g * (ψ ⟨x, hx⟩).1 * g⁻¹, hconj⟩
    have hginv : ∀ u w, g⁻¹ (u ⊗ₜ[K_q] w) = gA⁻¹ u ⊗ₜ[K_q] gB⁻¹ w := fun u w =>
      g.injective (by
        have h1 : g (g⁻¹ (u ⊗ₜ[K_q] w)) = u ⊗ₜ[K_q] w := g.apply_symm_apply _
        have h2 : gA (gA⁻¹ u) = u := gA.apply_symm_apply u
        have h3 : gB (gB⁻¹ w) = w := gB.apply_symm_apply w
        rw [h1, htm, h2, h3])
    have heq_tm : ∀ u w, (gA * x * gA⁻¹) u ⊗ₜ[K_q] w = y.1 u ⊗ₜ[K_q] w := fun u w => by
      have h1 := hψ_tm y u w
      have h2 : (ψ y : Perm _) (u ⊗ₜ[K_q] w) = (g * (ψ ⟨x, hx⟩).1 * g⁻¹) (u ⊗ₜ[K_q] w) :=
        congrArg (fun t : Xtilde => t.1 (u ⊗ₜ[K_q] w)) hy
      rw [h2] at h1
      have h3 : gB (gB⁻¹ w) = w := gB.apply_symm_apply w
      rw [Perm.mul_apply, Perm.mul_apply, hginv, hψ_tm ⟨x, hx⟩, htm, h3] at h1
      exact h1
    obtain ⟨w0, hw0⟩ : ∃ w0 : B, w0 ≠ 0 := exists_ne 0
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin b, w0 i0 ≠ 0 := by by_contra h; push Not at h; exact hw0 (funext h)
    let ev : TensorProduct K_q A B →ₗ[K_q] A :=
      TensorProduct.lift (LinearMap.mk₂ K_q (fun (u : A) (w : B) => w i0 • u)
        (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => by rw [smul_comm])
        (fun _ _ _ => add_smul _ _ _)
        (fun _ _ _ => mul_smul _ _ _))
    have hxeq : gA * x * gA⁻¹ = y.1 := Equiv.ext fun u => by
      have h1 := congrArg ev (heq_tm u w0)
      simp only [ev, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at h1
      have h2 := congrArg (fun v : A => (w0 i0)⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ hi0] using h2
    exact hxeq ▸ y.2
  -- Helper: from `|G''| ≤ dQ * (Q - 1) * Q^(a₀(a₀+1)/2) * q^(b^2)` get `26 ≤ a₀ ∧ 12 * b ≤ a₀`!
  have htri_bounds : ∀ (M_A : Subgroup (Perm A)),
      Nat.card G'' ≤ Nat.card M_A * Nat.card (PGammaL K_q B) →
      Nat.card M_A ≤ dQ * (p ^ dQ - 1) * (p ^ dQ) ^ (a₀ * (a₀ + 1) / 2) →
      26 ≤ a₀ ∧ 12 * b ≤ a₀ := fun M_A hG_le hMA_le => by
    have hq_le_Q : (p ^ f₀) ^ (b * b) ≤ (p ^ dQ) ^ (b * b) := Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.out.pos hfdQ) _
    have hpow : (p ^ dQ) ^ (7 * a₀ * b) < (p ^ dQ) ^ (2 + a₀ * (a₀ + 1) / 2 + b * b) := by
      calc (p ^ dQ) ^ (7 * a₀ * b) < Nat.card G'' := hG''_big
        _ ≤ Nat.card M_A * Nat.card (PGammaL K_q B) := hG_le
        _ < (dQ * (p ^ dQ - 1) * (p ^ dQ) ^ (a₀ * (a₀ + 1) / 2)) * (p ^ f₀) ^ (b * b) :=
            Nat.mul_lt_mul_of_le_of_lt hMA_le hPG_B_lt (by
              have : 0 < Nat.card M_A := Nat.card_pos; omega)
        _ ≤ (p ^ dQ * p ^ dQ * (p ^ dQ) ^ (a₀ * (a₀ + 1) / 2)) * (p ^ dQ) ^ (b * b) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hdQ_lt_Q.le (Nat.sub_le _ _))) hq_le_Q
        _ = (p ^ dQ) ^ (2 + a₀ * (a₀ + 1) / 2 + b * b) := by
            rw [← pow_two, ← pow_add, ← pow_add]
    have hexp : 7 * a₀ * b < 2 + a₀ * (a₀ + 1) / 2 + b * b :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < p ^ dQ)).1 hpow
    have h2exp : 14 * a₀ * b < 4 + a₀ * (a₀ + 1) + 2 * b * b := by
      have hdiv : a₀ * (a₀ + 1) / 2 * 2 ≤ a₀ * (a₀ + 1) := Nat.div_mul_le_self _ 2
      nlinarith
    have h6bb : 6 * (b * b) ≤ a₀ * b := by nlinarith
    have h41 : 41 * a₀ * b < 12 + 3 * a₀ * a₀ + 3 * a₀ := by nlinarith
    have h12b : 12 * b ≤ a₀ := by nlinarith
    have h26 : 26 ≤ a₀ := by
      by_contra hlt; push Not at hlt
      have hb2 : b = 2 := by omega
      subst hb2; nlinarith
    exact ⟨h26, h12b⟩
  -- Assemble all 4 clauses!
  refine ⟨⟨ha0_14, h6b_a0⟩, ?_, ?_, ?_⟩
  · -- Case `Sp`
    intro Bform hAlt hNd hX_eq
    have hpres : ∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaSp K_Q A Bform ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := fun g hg => by
      obtain ⟨σ, σB, gA, gB, _, haA, hsA, _, _, htm⟩ := hG''_split g hg
      exact ⟨gA, gB, c2_norm_Sp_le_GammaSp (by omega) Bform hAlt hNd ⟨σ, haA, hsA⟩
        (fun x hx => hX_eq ▸ hgA_norm_X g hg gA gB htm x (hX_eq.symm ▸ hx)), htm⟩
    have hG_le := hG''_le_mul (GammaSp K_Q A Bform)
      (fun g hg => by
        obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG''_split g hg
        exact ⟨gA, gB, c2_norm_Sp_le_GammaSp (by omega) Bform hAlt hNd ⟨σ, haA, hsA⟩
          (fun x hx => hX_eq ▸ hgA_norm_X g hg gA gB htm x (hX_eq.symm ▸ hx)), ⟨σB, haB, hsB⟩, htm⟩)
      (fun gA ⟨σ, c_sp, hc_sp_nz, haA, hsA, hB_sp⟩ c =>
        ⟨σ, (algebraMap K_q K_Q c.1) ^ 2 * c_sp, mul_ne_zero (pow_ne_zero 2 ((map_ne_zero _).2 c.ne_zero)) hc_sp_nz,
          fun u₁ u₂ => by simp [haA, smul_add],
          fun r u => by
            change algebraMap K_q K_Q c.1 • gA (r • u) = σ r • (algebraMap K_q K_Q c.1 • gA u)
            rw [hsA, smul_comm],
          fun u v => by
            change Bform (algebraMap K_q K_Q c.1 • gA u) (algebraMap K_q K_Q c.1 • gA v) = _
            rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hB_sp]; ring⟩)
    have hSp_tri : Nat.card (Sp K_Q A Bform) ≤ (p ^ dQ) ^ (a₀ * (a₀ + 1) / 2) := by
      rw [← hKQ_card]
      exact c2_card_isometry_le_pow_tri (RingEquiv.refl K_Q) rfl (fun u v => Bform u v)
        (fun _ _ _ => by simp) (fun _ _ _ => by simp [map_smul, LinearMap.smul_apply, smul_eq_mul])
        (fun _ _ _ => by simp) (fun _ _ _ => by simp [map_smul, smul_eq_mul])
        hNd.1 (Sp K_Q A Bform) (Sp_le_GLV K_Q A Bform) (fun g ⟨L, hLB, hL⟩ u v => by rw [← hL]; exact hLB u v)
    have hMA_le := (c2_card_GammaSp_le_mul_Sp (p := p) (dQ := dQ) (a₀ := a₀) hdQ1 Bform).trans (Nat.mul_le_mul_left _ hSp_tri)
    exact ⟨(htri_bounds _ hG_le hMA_le).1, (htri_bounds _ hG_le hMA_le).2, hpres⟩
  · -- Case `SU`
    intro f_u σ₀ H hdQ_2fu hσi hσn hH hX_eq
    have hfu1 : 1 ≤ f_u := by omega
    have hpres : ∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaUV K_Q A H ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := fun g hg => by
      obtain ⟨σ, σB, gA, gB, _, haA, hsA, _, _, htm⟩ := hG''_split g hg
      exact ⟨gA, gB, c2_norm_SUV_le_GammaUV_eq hTrans hdQ_2fu hfu1 (by omega) σ₀ hσi hσn H hH ⟨σ, haA, hsA⟩
        (fun x hx => hX_eq ▸ hgA_norm_X g hg gA gB htm x (hX_eq.symm ▸ hx)), htm⟩
    have hG_le := hG''_le_mul (GammaUV K_Q A H)
      (fun g hg => by
        obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG''_split g hg
        exact ⟨gA, gB, c2_norm_SUV_le_GammaUV_eq hTrans hdQ_2fu hfu1 (by omega) σ₀ hσi hσn H hH ⟨σ, haA, hsA⟩
          (fun x hx => hX_eq ▸ hgA_norm_X g hg gA gB htm x (hX_eq.symm ▸ hx)), ⟨σB, haB, hsB⟩, htm⟩)
      (fun gA ⟨⟨σ, haA, hsA⟩, τ, c_u, hc_u_nz, hτ_s, hH_u⟩ c =>
        ⟨⟨σ, fun u₁ u₂ => by simp [haA, smul_add], fun r u => by
            change algebraMap K_q K_Q c.1 • gA (r • u) = σ r • (algebraMap K_q K_Q c.1 • gA u)
            rw [hsA, smul_comm]⟩,
          τ, σ₀ (algebraMap K_q K_Q c.1) * algebraMap K_q K_Q c.1 * c_u,
          mul_ne_zero (mul_ne_zero ((map_ne_zero σ₀).2 ((map_ne_zero _).2 c.ne_zero)) ((map_ne_zero _).2 c.ne_zero)) hc_u_nz,
          fun r u => by
            change algebraMap K_q K_Q c.1 • gA (r • u) = τ r • (algebraMap K_q K_Q c.1 • gA u)
            rw [hτ_s, smul_comm],
          fun u v => by
            change H (algebraMap K_q K_Q c.1 • gA u) (algebraMap K_q K_Q c.1 • gA v) = _
            rw [hH.smul_left, hH.smul_right, hH_u]; ring⟩)
    have hGU_tri : Nat.card (GUV K_Q A H) ≤ (p ^ dQ) ^ (a₀ * (a₀ + 1) / 2) := by
      rw [← hKQ_card]
      exact c2_card_isometry_le_pow_tri σ₀ hσi H hH.add_left hH.smul_left hH.add_right hH.smul_right
        hH.nondeg (GUV K_Q A H) (fun _ ⟨L, hL, _⟩ => ⟨L, hL.symm⟩) (fun _ ⟨L, hL, hLH⟩ u v => by rw [hL]; exact hLH u v)
    have hMA_le : Nat.card (GammaUV K_Q A H) ≤ dQ * (p ^ dQ - 1) * (p ^ dQ) ^ (a₀ * (a₀ + 1) / 2) := by
      have hGU_le : GUV K_Q A H ≤ GammaUV K_Q A H := by
        rintro _ ⟨L, rfl, hLH⟩
        exact ⟨⟨RingEquiv.refl _, L.map_add, L.map_smul⟩, RingEquiv.refl _, 1, one_ne_zero, L.map_smul,
          fun u v => by simpa using hLH u v⟩
      have h1 : Nat.card (GammaUV K_Q A H) ≤ Nat.card ((K_Q ≃+* K_Q) × K_Qˣ) * Nat.card (GUV K_Q A H) :=
        c2_card_le_mul_of_witness (GammaUV K_Q A H) (GUV K_Q A H) hGU_le
          (fun g => (g.2.2.choose, Units.mk0 g.2.2.choose_spec.choose g.2.2.choose_spec.choose_spec.1))
          (fun g₁ g₂ hpair => by
            have hτ : g₁.2.2.choose = g₂.2.2.choose := congrArg Prod.fst hpair
            have hc : g₁.2.2.choose_spec.choose = g₂.2.2.choose_spec.choose := congrArg (fun p => p.2.1) hpair
            have ha₁ := g₁.2.1.choose_spec.1; have ha₂ := g₂.2.1.choose_spec.1
            have hs₁ := g₁.2.2.choose_spec.choose_spec.2.1; have hs₂ := g₂.2.2.choose_spec.choose_spec.2.1
            have h1r : ∀ x, g₁.1 (g₁.1⁻¹ x) = x := g₁.1.apply_symm_apply
            have h1l : ∀ x, g₁.1⁻¹ (g₁.1 x) = x := g₁.1.symm_apply_apply
            have h2r : ∀ x, g₂.1 (g₂.1⁻¹ x) = x := g₂.1.apply_symm_apply
            have h2l : ∀ x, g₂.1⁻¹ (g₂.1 x) = x := g₂.1.symm_apply_apply
            have hinv1_a : ∀ u v, g₁.1⁻¹ (u + v) = g₁.1⁻¹ u + g₁.1⁻¹ v := fun u v =>
              g₁.1.injective (by rw [ha₁, h1r, h1r, h1r])
            have hinv1_s : ∀ r u, g₁.1⁻¹ (r • u) = g₁.2.2.choose.symm r • g₁.1⁻¹ u := fun r u =>
              g₁.1.injective (by rw [hs₁, h1r, h1r, RingEquiv.apply_symm_apply])
            have hinv2_a : ∀ x y, g₂.1⁻¹ (x + y) = g₂.1⁻¹ x + g₂.1⁻¹ y := fun x y =>
              g₂.1.injective (by rw [ha₂, h2r, h2r, h2r])
            have hinv2_s : ∀ s x, g₂.1⁻¹ (s • x) = g₂.2.2.choose.symm s • g₂.1⁻¹ x := fun s x =>
              g₂.1.injective (by rw [hs₂, h2r, h2r, RingEquiv.apply_symm_apply])
            refine ⟨LinearEquiv.ofLinearMap
              { toFun := fun u => g₁.1⁻¹ (g₂.1 u)
                map_add' := fun u v => by rw [ha₂, hinv1_a]
                map_smul' := fun r u => by rw [hs₂, hinv1_s, ← hτ, RingEquiv.symm_apply_apply]; rfl }
              { toFun := fun u => g₂.1⁻¹ (g₁.1 u)
                map_add' := fun u v => by rw [ha₁, hinv2_a]
                map_smul' := fun r u => by rw [hs₁, hinv2_s, hτ, RingEquiv.symm_apply_apply]; rfl }
              (LinearMap.ext fun u => by change g₁.1⁻¹ (g₂.1 (g₂.1⁻¹ (g₁.1 u))) = u; rw [h2r, h1l])
              (LinearMap.ext fun u => by change g₂.1⁻¹ (g₁.1 (g₁.1⁻¹ (g₂.1 u))) = u; rw [h1r, h2l]),
              rfl, fun u v => ?_⟩
            have h1 := g₁.2.2.choose_spec.choose_spec.2.2 (g₁.1⁻¹ (g₂.1 u)) (g₁.1⁻¹ (g₂.1 v))
            have hu : g₁.1 (g₁.1⁻¹ (g₂.1 u)) = g₂.1 u := g₁.1.apply_symm_apply _
            have hv : g₁.1 (g₁.1⁻¹ (g₂.1 v)) = g₂.1 v := g₁.1.apply_symm_apply _
            rw [hu, hv, g₂.2.2.choose_spec.choose_spec.2.2, ← hc, ← hτ] at h1
            exact g₁.2.2.choose.injective (mul_left_cancel₀ g₁.2.2.choose_spec.choose_spec.1 h1.symm))
      have hcard1 : Nat.card ((K_Q ≃+* K_Q) × K_Qˣ) = dQ * (p ^ dQ - 1) := by
        rw [Nat.card_prod, card_ringAut_galoisField p (by omega), Nat.card_eq_fintype_card,
          Fintype.card_units, hKQ_card]
      rw [hcard1] at h1; exact h1.trans (Nat.mul_le_mul_left _ hGU_tri)
    exact ⟨(htri_bounds _ hG_le hMA_le).1, (htri_bounds _ hG_le hMA_le).2, hpres⟩
  · -- Case `Ω`
    intro Q hQnd hX_eq
    have hpres : ∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaOV K_Q A Q ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := fun g hg => by
      obtain ⟨σ, σB, gA, gB, _, haA, hsA, _, _, htm⟩ := hG''_split g hg
      exact ⟨gA, gB, c2_norm_OmegaV_le_GammaOV hTrans hdQ1 (by omega) Q hQnd ⟨σ, haA, hsA⟩
        (fun x hx => hX_eq ▸ hgA_norm_X g hg gA gB htm x (hX_eq.symm ▸ hx)), htm⟩
    have hG_le := hG''_le_mul (GammaOV K_Q A Q)
      (fun g hg => by
        obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG''_split g hg
        exact ⟨gA, gB, c2_norm_OmegaV_le_GammaOV hTrans hdQ1 (by omega) Q hQnd ⟨σ, haA, hsA⟩
          (fun x hx => hX_eq ▸ hgA_norm_X g hg gA gB htm x (hX_eq.symm ▸ hx)), ⟨σB, haB, hsB⟩, htm⟩)
      (fun gA ⟨⟨σ, haA, hsA⟩, τ, c_o, hc_o_nz, hτ_s, hQ_o⟩ c =>
        ⟨⟨σ, fun u₁ u₂ => by simp [haA, smul_add], fun r u => by
            change algebraMap K_q K_Q c.1 • gA (r • u) = σ r • (algebraMap K_q K_Q c.1 • gA u)
            rw [hsA, smul_comm]⟩,
          τ, (algebraMap K_q K_Q c.1) ^ 2 * c_o, mul_ne_zero (pow_ne_zero 2 ((map_ne_zero _).2 c.ne_zero)) hc_o_nz,
          fun r u => by
            change algebraMap K_q K_Q c.1 • gA (r • u) = τ r • (algebraMap K_q K_Q c.1 • gA u)
            rw [hτ_s, smul_comm],
          fun u => by change Q (algebraMap K_q K_Q c.1 • gA u) = _; rw [QuadraticMap.map_smul, smul_eq_mul, hQ_o]; ring⟩)
    have hGO_tri : Nat.card (GOV K_Q A Q) ≤ (p ^ dQ) ^ (a₀ * (a₀ + 1) / 2) := by
      rw [← hKQ_card]
      exact c2_card_isometry_le_pow_tri (RingEquiv.refl K_Q) rfl (fun u v => QuadraticMap.polarBilin Q u v)
        (fun _ _ _ => by simp) (fun _ _ _ => by simp [map_smul, LinearMap.smul_apply, smul_eq_mul])
        (fun _ _ _ => by simp) (fun _ _ _ => by simp [map_smul, smul_eq_mul])
        hQnd.1 (GOV K_Q A Q) (fun _ ⟨L, hL, _⟩ => ⟨L, hL.symm⟩) (fun g ⟨L, hL, hLQ⟩ u v => by
          have h1 : QuadraticMap.polarBilin Q (g u) (g v) = Q (g u + g v) - Q (g u) - Q (g v) :=
            QuadraticMap.polarBilin_apply_apply Q (g u) (g v)
          have h2 : QuadraticMap.polarBilin Q u v = Q (u + v) - Q u - Q v :=
            QuadraticMap.polarBilin_apply_apply Q u v
          have hg_add : g (u + v) = g u + g v := by rw [hL]; exact map_add L u v
          have hQ_g : ∀ x, Q (g x) = Q x := fun x => by rw [hL]; exact hLQ x
          rw [h1, ← hg_add, hQ_g (u + v), hQ_g u, hQ_g v, ← h2])
    have hMA_le : Nat.card (GammaOV K_Q A Q) ≤ dQ * (p ^ dQ - 1) * (p ^ dQ) ^ (a₀ * (a₀ + 1) / 2) := by
      have hGO_le : GOV K_Q A Q ≤ GammaOV K_Q A Q := by
        rintro _ ⟨L, rfl, hLQ⟩
        exact ⟨⟨RingEquiv.refl _, L.map_add, L.map_smul⟩, RingEquiv.refl _, 1, one_ne_zero, L.map_smul,
          fun u => by simpa using hLQ u⟩
      have h1 : Nat.card (GammaOV K_Q A Q) ≤ Nat.card ((K_Q ≃+* K_Q) × K_Qˣ) * Nat.card (GOV K_Q A Q) :=
        c2_card_le_mul_of_witness (GammaOV K_Q A Q) (GOV K_Q A Q) hGO_le
          (fun g => (g.2.2.choose, Units.mk0 g.2.2.choose_spec.choose g.2.2.choose_spec.choose_spec.1))
          (fun g₁ g₂ hpair => by
            have hτ : g₁.2.2.choose = g₂.2.2.choose := congrArg Prod.fst hpair
            have hc : g₁.2.2.choose_spec.choose = g₂.2.2.choose_spec.choose := congrArg (fun p => p.2.1) hpair
            have ha₁ := g₁.2.1.choose_spec.1; have ha₂ := g₂.2.1.choose_spec.1
            have hs₁ := g₁.2.2.choose_spec.choose_spec.2.1; have hs₂ := g₂.2.2.choose_spec.choose_spec.2.1
            have h1r : ∀ x, g₁.1 (g₁.1⁻¹ x) = x := g₁.1.apply_symm_apply
            have h1l : ∀ x, g₁.1⁻¹ (g₁.1 x) = x := g₁.1.symm_apply_apply
            have h2r : ∀ x, g₂.1 (g₂.1⁻¹ x) = x := g₂.1.apply_symm_apply
            have h2l : ∀ x, g₂.1⁻¹ (g₂.1 x) = x := g₂.1.symm_apply_apply
            have hinv1_a : ∀ u v, g₁.1⁻¹ (u + v) = g₁.1⁻¹ u + g₁.1⁻¹ v := fun u v =>
              g₁.1.injective (by rw [ha₁, h1r, h1r, h1r])
            have hinv1_s : ∀ r u, g₁.1⁻¹ (r • u) = g₁.2.2.choose.symm r • g₁.1⁻¹ u := fun r u =>
              g₁.1.injective (by rw [hs₁, h1r, h1r, RingEquiv.apply_symm_apply])
            have hinv2_a : ∀ x y, g₂.1⁻¹ (x + y) = g₂.1⁻¹ x + g₂.1⁻¹ y := fun x y =>
              g₂.1.injective (by rw [ha₂, h2r, h2r, h2r])
            have hinv2_s : ∀ s x, g₂.1⁻¹ (s • x) = g₂.2.2.choose.symm s • g₂.1⁻¹ x := fun s x =>
              g₂.1.injective (by rw [hs₂, h2r, h2r, RingEquiv.apply_symm_apply])
            refine ⟨LinearEquiv.ofLinearMap
              { toFun := fun u => g₁.1⁻¹ (g₂.1 u)
                map_add' := fun u v => by rw [ha₂, hinv1_a]
                map_smul' := fun r u => by rw [hs₂, hinv1_s, ← hτ, RingEquiv.symm_apply_apply]; rfl }
              { toFun := fun u => g₂.1⁻¹ (g₁.1 u)
                map_add' := fun u v => by rw [ha₁, hinv2_a]
                map_smul' := fun r u => by rw [hs₁, hinv2_s, hτ, RingEquiv.symm_apply_apply]; rfl }
              (LinearMap.ext fun u => by change g₁.1⁻¹ (g₂.1 (g₂.1⁻¹ (g₁.1 u))) = u; rw [h2r, h1l])
              (LinearMap.ext fun u => by change g₂.1⁻¹ (g₁.1 (g₁.1⁻¹ (g₂.1 u))) = u; rw [h1r, h2l]),
              rfl, fun u => ?_⟩
            have h1 := g₁.2.2.choose_spec.choose_spec.2.2 (g₁.1⁻¹ (g₂.1 u))
            have hu : g₁.1 (g₁.1⁻¹ (g₂.1 u)) = g₂.1 u := g₁.1.apply_symm_apply _
            rw [hu, g₂.2.2.choose_spec.choose_spec.2.2, ← hc, ← hτ] at h1
            exact g₁.2.2.choose.injective (mul_left_cancel₀ g₁.2.2.choose_spec.choose_spec.1 h1.symm))
      have hcard1 : Nat.card ((K_Q ≃+* K_Q) × K_Qˣ) = dQ * (p ^ dQ - 1) := by
        rw [Nat.card_prod, card_ringAut_galoisField p (by omega), Nat.card_eq_fintype_card,
          Fintype.card_units, hKQ_card]
      rw [hcard1] at h1; exact h1.trans (Nat.mul_le_mul_left _ hGO_tri)
    exact ⟨(htri_bounds _ hG_le hMA_le).1, (htri_bounds _ hG_le hMA_le).2, hpres⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

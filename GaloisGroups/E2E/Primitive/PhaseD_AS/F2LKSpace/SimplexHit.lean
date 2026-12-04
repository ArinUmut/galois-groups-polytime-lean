import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.SimplexInv
import GaloisGroups.E2E.Primitive.Omega2fSLP.RyserPSL

/-!
# Family `F2.L`: Theorem 23.6 Support Uniqueness and Vandermonde Box-Hitting (`SimplexHit`)

Proves the geometric separation and 4-parameter box-hitting theorem for `simplexP1SLP`:
1. `simplex_support_unique`: for `2 ≤ m ≤ q - 1`, the interior support `Int(C)` of an
   `m`-simplex `C ∈ enumSimplices S m` uniquely determines `C` (`[m - 1]_q > m * [m - 2]_q`).
2. `simplexCycMPoly_ne_mul`: for distinct roots `ζ₁ ≠ ζ₂` (or `ζ₁ = ζ₂, c ≠ 1`),
   `C c * F_{ζ₁}(u, w, t) ≠ F_{ζ₂}(u, w, t)` in `MvPolynomial (Fin 3) ℂ`.
3. `simplexP1_box_hit`: for any prime power `m = ℓ^r ≥ 3` dividing `gcd(d, q - 1)` and any
   injective root labelling `ℓv : Fin M → ℂ`, there exist `t₀ ≤ m ^ 3`, `u ≤ m ^ 3 * N_C * M`,
   `w ≤ m ^ 3 * N_C * M`, `t ≤ m ^ 3 * N_C` (proved via `Omega2fSLP.p1_curve_hitting_bound`)
   such that `simplexP1SLP S hM prim m simplices t₀ u w t` separates all `m` diagonal cosets
   `[1, δ, δ^2, …, δ^{m-1}]` on `ℓv`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section SimplexHitProofs

/-! ## 1. Support uniqueness of `m`-simplices for `2 ≤ m ≤ q - 1` -/

/-- Interior points of an `m`-simplex `C`: points `[∑ c_i cvec(C_i)]` with all `c_i ∈ Kˣ`. -/
def simplexInterior {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (C : List (Fin M)) : Set (Fin M) :=
  haveI := G.hp
  { P : Fin M | ∃ c : Fin C.length → (GaloisField S.p S.e)ˣ,
    ∃ hne : (∑ i : Fin C.length, (c i : GaloisField S.p S.e) • fun j => G.eK (S.cvec (C.get i) j)) ≠ 0,
      G.ι P = Projectivization.mk _ (∑ i : Fin C.length, (c i : GaloisField S.p S.e) •
        fun j => G.eK (S.cvec (C.get i) j)) hne }

/-- For `2 ≤ m ≤ q - 1`, two `m`-simplices in `enumSimplices S m` with the same interior are equal. -/
theorem simplex_support_unique {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) {m : ℕ} (hm2 : 2 ≤ m) (hmq : m ≤ S.q - 1)
    {C₁ C₂ : List (Fin M)} (hC₁ : C₁ ∈ enumSimplices S m) (hC₂ : C₂ ∈ enumSimplices S m)
    (hint : simplexInterior G C₁ = simplexInterior G C₂) :
    C₁ = C₂ := by
  classical
  have := G.hp
  let K := GaloisField S.p S.e
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = S.q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hq3 : 3 ≤ S.q := by omega
  obtain ⟨hC₁_len, hC₁_pw, hC₁_li⟩ := (enumSimplices_spec G m).2.2 C₁ |>.1 hC₁
  obtain ⟨hC₂_len, hC₂_pw, hC₂_li⟩ := (enumSimplices_spec G m).2.2 C₂ |>.1 hC₂
  let v₁ : Fin C₁.length → (Fin S.d → K) := fun i j => G.eK (S.cvec (C₁.get i) j)
  let v₂ : Fin C₂.length → (Fin S.d → K) := fun i j => G.eK (S.cvec (C₂.get i) j)
  let U₁ : Submodule K (Fin S.d → K) := Submodule.span K (Set.range v₁)
  let U₂ : Submodule K (Fin S.d → K) := Submodule.span K (Set.range v₂)
  -- Helper: `U_C` is the span of `{ cvec(P) | P ∈ simplexInterior G C }`.
  have hspan_int : ∀ (C : List (Fin M)) (hClen : C.length = m)
      (hCli : LinearIndependent K (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j))),
      Submodule.span K (Set.range (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j))) =
        Submodule.span K { w : Fin S.d → K | ∃ P ∈ simplexInterior G C, w = fun j => G.eK (S.cvec P j) } := by
    intro C hClen hCli
    let v : Fin C.length → (Fin S.d → K) := fun i j => G.eK (S.cvec (C.get i) j)
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i₀, rfl⟩
      -- Pick `a ∈ K` with `a ≠ 0` and `a ≠ 1` (since `|K| = q ≥ 3`).
      have hex_a : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
        have hlt : ({(0 : K), (1 : K)} : Finset K).card < (Finset.univ : Finset K).card := by
          have h1 : ({(0 : K), (1 : K)} : Finset K).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ, hcardK]; omega
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        exact ⟨a, ha.1, ha.2⟩
      obtain ⟨a, ha0, ha1⟩ := hex_a
      let cA : Fin C.length → Kˣ := fun _ => 1
      let cB : Fin C.length → Kˣ := fun i => if i = i₀ then Units.mk0 a ha0 else 1
      have hne_c : ∀ c : Fin C.length → Kˣ, (∑ i : Fin C.length, (c i : K) • v i) ≠ 0 := fun c h0 =>
        (c i₀).ne_zero (Fintype.linearIndependent_iff.1 hCli (fun i => (c i : K)) h0 i₀)
      let PA : Fin M := G.ι.symm (Projectivization.mk K (∑ i : Fin C.length, (cA i : K) • v i) (hne_c cA))
      let PB : Fin M := G.ι.symm (Projectivization.mk K (∑ i : Fin C.length, (cB i : K) • v i) (hne_c cB))
      have hPA_int : PA ∈ simplexInterior G C := ⟨cA, hne_c cA, G.ι.apply_symm_apply _⟩
      have hPB_int : PB ∈ simplexInterior G C := ⟨cB, hne_c cB, G.ι.apply_symm_apply _⟩
      have hmem_span : ∀ (P : Fin M) (c : Fin C.length → Kˣ),
          P ∈ simplexInterior G C → G.ι P = Projectivization.mk K (∑ i, (c i : K) • v i) (hne_c c) →
          (∑ i : Fin C.length, (c i : K) • v i) ∈
            Submodule.span K { w | ∃ Q ∈ simplexInterior G C, w = fun j => G.eK (S.cvec Q j) } := by
        intro P c hP hιP
        rw [G.hι_mk P, Projectivization.mk_eq_mk_iff] at hιP
        obtain ⟨lam, hlam⟩ := hιP
        have heq : (∑ i : Fin C.length, (c i : K) • v i) = (lam : K)⁻¹ • (fun j => G.eK (S.cvec P j)) := by
          rw [← hlam, Units.smul_def, inv_smul_smul₀ lam.ne_zero]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, hP, rfl⟩)
      have hA_in := hmem_span PA cA hPA_int (G.ι.apply_symm_apply _)
      have hB_in := hmem_span PB cB hPB_int (G.ι.apply_symm_apply _)
      have hdiff : (∑ i : Fin C.length, (cB i : K) • v i) - (∑ i : Fin C.length, (cA i : K) • v i) =
          (a - 1) • v i₀ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
        · simp [cA, cB, sub_smul]
        · intro i _ hi; simp [cA, cB, hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hsub_in : (a - 1) • v i₀ ∈
          Submodule.span K { w | ∃ Q ∈ simplexInterior G C, w = fun j => G.eK (S.cvec Q j) } := by
        rw [← hdiff]; exact Submodule.sub_mem _ hB_in hA_in
      have hvi : v i₀ = (a - 1)⁻¹ • ((a - 1) • v i₀) := by rw [inv_smul_smul₀ (sub_ne_zero.2 ha1)]
      change v i₀ ∈ _
      rw [hvi]; exact Submodule.smul_mem _ _ hsub_in
    · rw [Submodule.span_le]
      rintro w ⟨P, ⟨c, hne, hιP⟩, rfl⟩
      rw [G.hι_mk P, Projectivization.mk_eq_mk_iff] at hιP
      obtain ⟨lam, hlam⟩ := hιP
      rw [← hlam]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.2 ⟨i, rfl⟩)))
  have hU_eq : U₁ = U₂ :=
    (hspan_int C₁ hC₁_len hC₁_li).trans (by rw [hint]; exact (hspan_int C₂ hC₂_len hC₂_li).symm)
  -- Define the `m` coordinate hyperplanes `H₁ i ≤ U₁` and `H₂ j ≤ U₂`.
  let H₁ : Fin C₁.length → Submodule K (Fin S.d → K) := fun i =>
    Submodule.span K { w | ∃ r : Fin C₁.length, r ≠ i ∧ w = v₁ r }
  let H₂ : Fin C₂.length → Submodule K (Fin S.d → K) := fun j =>
    Submodule.span K { w | ∃ r : Fin C₂.length, r ≠ j ∧ w = v₂ r }
  -- Characterize `ptFinset U_C \ G.ι '' simplexInterior G C = ⋃_i ptFinset (H_i)`.
  have hbdry : ∀ (C : List (Fin M)) (hClen : C.length = m)
      (hCli : LinearIndependent K (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j))),
      let v : Fin C.length → (Fin S.d → K) := fun i j => G.eK (S.cvec (C.get i) j)
      let U := Submodule.span K (Set.range v)
      let H : Fin C.length → Submodule K (Fin S.d → K) := fun i =>
        Submodule.span K { w | ∃ r : Fin C.length, r ≠ i ∧ w = v r }
      ∀ p : ℙ K (Fin S.d → K), p ∈ ptFinset U →
        (G.ι.symm p ∉ simplexInterior G C ↔ ∃ i : Fin C.length, p ∈ ptFinset (H i)) := by
    intro C hClen hCli v U H p hpU
    have hp_span : p.rep ∈ U := (mem_ptFinset U p).1 hpU
    obtain ⟨l, hrep_eq⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hp_span
    constructor
    · intro hnot
      by_contra hall; push Not at hall
      have hl_ne : ∀ r : Fin C.length, l r ≠ 0 := fun r hr0 => by
        apply hall r
        rw [mem_ptFinset, ← hrep_eq]
        refine Submodule.sum_mem _ fun k _ => ?_
        by_cases hkr : k = r
        · subst hkr; rw [hr0, zero_smul]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hkr, rfl⟩)
      apply hnot
      refine ⟨fun r => Units.mk0 (l r) (hl_ne r), by change (∑ i, l i • v i) ≠ 0; rw [hrep_eq]; exact p.rep_ne_zero, ?_⟩
      rw [G.ι.apply_symm_apply]
      conv_lhs => rw [← Projectivization.mk_rep p]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul]; exact hrep_eq⟩
    · rintro ⟨i, hi⟩ ⟨c, hne, hιP⟩
      rw [G.ι.apply_symm_apply] at hιP
      obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 ((Projectivization.mk_rep p).trans hιP)
      have hHi_sub : H i = Submodule.span K (Set.range (fun r : { r : Fin C.length // r ≠ i } => v r.1)) := by
        change Submodule.span K _ = Submodule.span K _
        congr 1; ext w; constructor
        · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩
        · rintro ⟨⟨r, hr⟩, rfl⟩; exact ⟨r, hr, rfl⟩
      have hmemH' : p.rep ∈ Submodule.span K (Set.range (fun r : { r : Fin C.length // r ≠ i } => v r.1)) := by
        rw [← hHi_sub]; exact (mem_ptFinset (H i) p).1 hi
      obtain ⟨l', hl'⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmemH'
      let coeff : Fin C.length → K := fun r =>
        if hr : r = i then -(lam : K) * (c r : K)
        else l' ⟨r, hr⟩ - (lam : K) * (c r : K)
      have hsum0 : ∑ r : Fin C.length, coeff r • v r = 0 := by
        have h1 : (∑ r : Fin C.length, (if hr : r = i then (0 : K) else l' ⟨r, hr⟩) • v r) = p.rep := by
          have hbij : (∑ r ∈ Finset.univ.erase i, (if hr : r = i then (0 : K) else l' ⟨r, hr⟩) • v r) =
              ∑ r : { r : Fin C.length // r ≠ i }, l' r • v r.1 := by
            refine Finset.sum_bij (fun r hr => ⟨r, (Finset.mem_erase.1 hr).1⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun r _ => ⟨r.1, Finset.mem_erase.2 ⟨r.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
              (fun r hr => by simp [(Finset.mem_erase.1 hr).1])
          have hsp := Finset.add_sum_erase Finset.univ
            (fun r : Fin C.length => (if hr : r = i then (0 : K) else l' ⟨r, hr⟩) • v r) (Finset.mem_univ i)
          rw [← hsp, dite_eq_left rfl, zero_smul, zero_add, hbij]
          exact hl'
        have h2 : (∑ r : Fin C.length, ((lam : K) * (c r : K)) • v r) = p.rep := by
          have hlam' : (lam : K) • (∑ r : Fin C.length, (c r : K) • v r) = p.rep := hlam
          rw [← hlam', Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
        have hsplit : ∑ r : Fin C.length, coeff r • v r =
            (∑ r : Fin C.length, (if hr : r = i then (0 : K) else l' ⟨r, hr⟩) • v r) -
            (∑ r : Fin C.length, ((lam : K) * (c r : K)) • v r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r = i <;> simp [coeff, hr, sub_smul]
        rw [hsplit, h1, h2, sub_self]
      have hz := Fintype.linearIndependent_iff.1 hCli coeff hsum0 i
      simp only [coeff, dite_eq_left rfl, neg_mul, neg_eq_zero] at hz
      exact mul_ne_zero lam.ne_zero (c i).ne_zero hz
  -- Every hyperplane `H₂ j` has dimension `m - 1`, and `ptFinset (H₂ j) ⊆ ⋃ i, ptFinset (H₁ i)`.
  have hH_dim : ∀ (C : List (Fin M)) (hClen : C.length = m)
      (hCli : LinearIndependent K (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)))
      (i : Fin C.length),
      Module.finrank K (Submodule.span K { w | ∃ r : Fin C.length, r ≠ i ∧ w = fun j => G.eK (S.cvec (C.get r) j) }) = m - 1 := by
    intro C hClen hCli i
    have hset : { w | ∃ r : Fin C.length, r ≠ i ∧ w = fun j => G.eK (S.cvec (C.get r) j) } =
        Set.range ((fun k j => G.eK (S.cvec (C.get k) j)) ∘ (Subtype.val : { r : Fin C.length // r ≠ i } → Fin C.length)) := by
      ext w; constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩
      · rintro ⟨⟨r, hr⟩, rfl⟩; exact ⟨r, hr, rfl⟩
    rw [hset, finrank_span_eq_card (hCli.comp Subtype.val Subtype.val_injective), Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique, hClen]
  have hH2_in_H1 : ∀ j : Fin C₂.length, ∃ i : Fin C₁.length, H₂ j = H₁ i := by
    intro j
    by_contra hnone; push Not at hnone
    have hsub : ptFinset (H₂ j) ⊆ Finset.univ.biUnion fun i : Fin C₁.length => ptFinset (H₂ j) ∩ ptFinset (H₁ i) := by
      intro p hp
      have hpU2 : p ∈ ptFinset U₂ := by
        rw [mem_ptFinset] at hp ⊢
        refine (Submodule.span_le.2 ?_) hp
        rintro _ ⟨r, _, rfl⟩; exact Submodule.subset_span (Set.mem_range.2 ⟨r, rfl⟩)
      have hnot2 : G.ι.symm p ∉ simplexInterior G C₂ := (hbdry C₂ hC₂_len hC₂_li p hpU2).2 ⟨j, hp⟩
      have hnot1 : G.ι.symm p ∉ simplexInterior G C₁ := by rwa [hint]
      have hpU1 : p ∈ ptFinset U₁ := by rwa [hU_eq]
      obtain ⟨i, hi⟩ := (hbdry C₁ hC₁_len hC₁_li p hpU1).1 hnot1
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_inter.2 ⟨hp, hi⟩⟩
    have hcard_le := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcard_each : ∀ i : Fin C₁.length, (ptFinset (H₂ j) ∩ ptFinset (H₁ i)).card ≤ qBinom S.q (m - 2) 1 := fun i => by
      rw [← ptFinset_inter, card_ptFinset_eq_qBinom, hcardK]
      have hlt : Module.finrank K ↥(H₂ j ⊓ H₁ i) < m - 1 := by
        have hle : Module.finrank K ↥(H₂ j ⊓ H₁ i) ≤ Module.finrank K ↥(H₂ j) := Submodule.finrank_mono inf_le_left
        rw [hH_dim C₂ hC₂_len hC₂_li j] at hle
        refine lt_of_le_of_ne hle fun heq => hnone i ?_
        have h1 : H₂ j ⊓ H₁ i = H₂ j := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq, hH_dim C₂ hC₂_len hC₂_li j])
        have h2 : H₂ j ≤ H₁ i := inf_eq_left.1 h1
        exact Submodule.eq_of_le_of_finrank_eq h2 (by rw [hH_dim C₂ hC₂_len hC₂_li j, hH_dim C₁ hC₁_len hC₁_li i])
      exact (qBinom_one_strictMono (by omega : 2 ≤ S.q)).monotone (by omega)
    have hsum_le : (∑ i : Fin C₁.length, (ptFinset (H₂ j) ∩ ptFinset (H₁ i)).card) ≤ m * qBinom S.q (m - 2) 1 := by
      refine (Finset.sum_le_sum fun i _ => hcard_each i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hC₁_len, smul_eq_mul]
    have hLHS : (ptFinset (H₂ j)).card = qBinom S.q (m - 1) 1 := by
      rw [card_ptFinset_eq_qBinom, hcardK, hH_dim C₂ hC₂_len hC₂_li j]
    have hstrict : m * qBinom S.q (m - 2) 1 < qBinom S.q (m - 1) 1 := by
      have h1 : m * qBinom S.q (m - 2) 1 ≤ (S.q - 1) * qBinom S.q (m - 2) 1 := Nat.mul_le_mul_right _ hmq
      have h2 : (S.q - 1) * qBinom S.q (m - 2) 1 = S.q ^ (m - 2) - 1 := mul_qBinom_one S.q (m - 2) (by omega)
      have h3 : S.q ^ (m - 2) ≤ qBinom S.q (m - 1) 1 := by
        rw [qBinom_one_eq, show m - 1 = (m - 2) + 1 by omega, Finset.sum_range_succ]
        omega
      have hpow1 : 1 ≤ S.q ^ (m - 2) := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  -- `H₂` is injective (distinct coordinate hyperplanes), so `j ↦ i` is a bijection `Fin C₂.length ≃ Fin C₁.length`!
  have hH_inj : ∀ (C : List (Fin M)) (hCli : LinearIndependent K (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)))
      (a b : Fin C.length),
      Submodule.span K { w | ∃ r : Fin C.length, r ≠ a ∧ w = fun j => G.eK (S.cvec (C.get r) j) } =
      Submodule.span K { w | ∃ r : Fin C.length, r ≠ b ∧ w = fun j => G.eK (S.cvec (C.get r) j) } → a = b := by
    intro C hCli a b heq
    by_contra hne
    have ha_in : (fun j => G.eK (S.cvec (C.get a) j)) ∈
        Submodule.span K { w | ∃ r : Fin C.length, r ≠ a ∧ w = fun j => G.eK (S.cvec (C.get r) j) } := by
      rw [heq]; exact Submodule.subset_span ⟨a, hne, rfl⟩
    have hset : { w | ∃ r : Fin C.length, r ≠ a ∧ w = fun j => G.eK (S.cvec (C.get r) j) } =
        Set.range (fun r : { r : Fin C.length // r ≠ a } => fun j => G.eK (S.cvec (C.get r.1) j)) := by
      ext w; constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩
      · rintro ⟨⟨r, hr⟩, rfl⟩; exact ⟨r, hr, rfl⟩
    rw [hset] at ha_in
    obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 ha_in
    let coeff : Fin C.length → K := fun r => if hr : r = a then -1 else l ⟨r, hr⟩
    have hsum0 : ∑ r : Fin C.length, coeff r • (fun j => G.eK (S.cvec (C.get r) j)) = 0 := by
      have hsp := Finset.add_sum_erase Finset.univ
        (fun r : Fin C.length => coeff r • (fun j => G.eK (S.cvec (C.get r) j))) (Finset.mem_univ a)
      rw [← hsp]
      have hrest : ∑ r ∈ Finset.univ.erase a, coeff r • (fun j => G.eK (S.cvec (C.get r) j)) =
          fun j => G.eK (S.cvec (C.get a) j) := by
        have hbij : ∑ r ∈ Finset.univ.erase a, coeff r • (fun j => G.eK (S.cvec (C.get r) j)) =
            ∑ r : { r : Fin C.length // r ≠ a }, l r • (fun j => G.eK (S.cvec (C.get r.1) j)) :=
          Finset.sum_bij (fun r hr => ⟨r, (Finset.mem_erase.1 hr).1⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun r _ => ⟨r.1, Finset.mem_erase.2 ⟨r.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun r hr => by simp [coeff, (Finset.mem_erase.1 hr).1])
        rw [hbij]; exact hl
      rw [hrest]; simp [coeff]
    have hz := Fintype.linearIndependent_iff.1 hCli coeff hsum0 a
    simp [coeff] at hz
  let fH : Fin C₂.length → Fin C₁.length := fun j => Classical.choose (hH2_in_H1 j)
  have hfH_eq : ∀ j : Fin C₂.length, H₂ j = H₁ (fH j) := fun j => Classical.choose_spec (hH2_in_H1 j)
  have hfH_inj : Function.Injective fH := fun j₁ j₂ h =>
    hH_inj C₂ hC₂_li j₁ j₂ ((hfH_eq j₁).trans ((congrArg H₁ h).trans (hfH_eq j₂).symm))
  have hfH_bij : Function.Bijective fH :=
    (Fintype.bijective_iff_injective_and_card fH).2 ⟨hfH_inj, by simp [hC₁_len, hC₂_len]⟩
  let eH : Fin C₂.length ≃ Fin C₁.length := Equiv.ofBijective fH hfH_bij
  -- Vertex `C₂.get j` lies in `⋂_{r ≠ j} H₂ r = ⋂_{k ≠ eH j} H₁ k = K ∙ v₁ (eH j)`!
  have hv_match : ∀ j : Fin C₂.length, C₂.get j = C₁.get (eH j) := fun j => by
    have hmem_all : ∀ k : Fin C₁.length, k ≠ eH j → v₂ j ∈ H₁ k := fun k hk => by
      have hk_eq : H₁ k = H₂ (eH.symm k) := by
        rw [hfH_eq]; congr 1; exact (eH.apply_symm_apply k).symm
      rw [hk_eq]
      exact Submodule.subset_span ⟨j, fun h => hk ((eH.apply_symm_apply k).symm.trans (congrArg eH h.symm)), rfl⟩
    have hv2_in_U1 : v₂ j ∈ U₁ := by rw [hU_eq]; exact Submodule.subset_span (Set.mem_range.2 ⟨j, rfl⟩)
    obtain ⟨l, hrep⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hv2_in_U1
    have hl0 : ∀ k : Fin C₁.length, k ≠ eH j → l k = 0 := fun k hk => by
      have hmk := hmem_all k hk
      have hset : { w | ∃ r : Fin C₁.length, r ≠ k ∧ w = v₁ r } =
          Set.range (fun r : { r : Fin C₁.length // r ≠ k } => v₁ r.1) := by
        ext w; constructor
        · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩
        · rintro ⟨⟨r, hr⟩, rfl⟩; exact ⟨r, hr, rfl⟩
      change v₂ j ∈ Submodule.span K _ at hmk
      rw [hset] at hmk
      obtain ⟨l', hl'⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmk
      let coeff : Fin C₁.length → K := fun r => if hr : r = k then l k else l r - l' ⟨r, hr⟩
      have hsum0 : ∑ r : Fin C₁.length, coeff r • v₁ r = 0 := by
        have h1 : (∑ r : Fin C₁.length, (if hr : r = k then (0 : K) else l' ⟨r, hr⟩) • v₁ r) = v₂ j := by
          have hsp := Finset.add_sum_erase Finset.univ
            (fun r : Fin C₁.length => (if hr : r = k then (0 : K) else l' ⟨r, hr⟩) • v₁ r) (Finset.mem_univ k)
          rw [← hsp, dite_eq_left rfl, zero_smul, zero_add]
          have hbij : (∑ r ∈ Finset.univ.erase k, (if hr : r = k then (0 : K) else l' ⟨r, hr⟩) • v₁ r) =
              ∑ r : { r : Fin C₁.length // r ≠ k }, l' r • v₁ r.1 :=
            Finset.sum_bij (fun r hr => (⟨r, (Finset.mem_erase.1 hr).1⟩ : { r : Fin C₁.length // r ≠ k }))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun r _ => ⟨r.1, Finset.mem_erase.2 ⟨r.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
              (fun r hr => by simp [(Finset.mem_erase.1 hr).1])
          rw [hbij]; exact hl'
        have hsplit : ∑ r : Fin C₁.length, coeff r • v₁ r =
            (∑ r : Fin C₁.length, l r • v₁ r) - (∑ r : Fin C₁.length, (if hr : r = k then (0 : K) else l' ⟨r, hr⟩) • v₁ r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r = k <;> simp [coeff, hr, sub_smul]
        rw [hsplit, hrep, h1, sub_self]
      have hz := Fintype.linearIndependent_iff.1 hC₁_li coeff hsum0 k
      simpa [coeff] using hz
    have hprop : l (eH j) • v₁ (eH j) = v₂ j := by
      rw [← hrep, Finset.sum_eq_single (eH j)]
      · intro k _ hk; rw [hl0 k hk, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hl_ne : l (eH j) ≠ 0 := fun h0 => G.hcvec_ne (C₂.get j) (by change v₂ j = 0; rw [← hprop, h0, zero_smul])
    apply G.ι.injective
    rw [G.hι_mk, G.hι_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (l (eH j)) hl_ne, by simpa [Units.smul_def, v₁, v₂] using hprop⟩
  refine list_eq_of_pairwise_lt_of_mem_iff hC₁_pw hC₂_pw fun P => ?_
  constructor
  · intro hP; obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hP
    rw [← eH.apply_symm_apply i, ← hv_match (eH.symm i)]; exact List.get_mem _ _
  · intro hP; obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hP
    rw [hv_match j]; exact List.get_mem _ _

/-! ## 2. Multivariate polynomials `simplexCycMPoly` and non-proportionality -/

/-- Coefficient of `y P` in `simplexLinVal G θ m C y`. -/
def simplexPtCoeff {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime]
    (G : VerifiedProjGeom n Lb S) (θ : (GaloisField S.p S.e)ˣ →* ℂˣ)
    (m : ℕ) (C : List (Fin M)) (hC : C.length = m)
    (hli : LinearIndependent (GaloisField S.p S.e) (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)))
    (P : Fin M) : ℂ :=
  if hm : 0 < m then
    letI : DecidableEq (GaloisField S.p S.e) := Classical.decEq _
    letI : Fintype (GaloisField S.p S.e) := Fintype.ofFinite _
    ((S.q - 1 : ℂ)⁻¹) * ∑ c : Fin m → (GaloisField S.p S.e)ˣ,
      if G.ι.symm (Projectivization.mk _
          (∑ i : Fin m, (c i : GaloisField S.p S.e) • fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j))
          (by
            intro h0
            have hzero := Fintype.linearIndependent_iff.1 hli
              (fun i : Fin C.length => (c ⟨i.1, by omega⟩ : GaloisField S.p S.e)) (by
                convert h0 using 1
                refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin m)) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
                  (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun _ _ => rfl))
            exact (c ⟨0, hm⟩).ne_zero (hzero ⟨0, by omega⟩))) = P
      then (((θ (∏ i : Fin m, c i))⁻¹ : ℂˣ) : ℂ) else 0
  else 0

lemma simplexLinVal_eq_sum_ptCoeff {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime]
    (G : VerifiedProjGeom n Lb S) (θ : (GaloisField S.p S.e)ˣ →* ℂˣ)
    (m : ℕ) (C : List (Fin M)) (hC : C.length = m)
    (hli : LinearIndependent (GaloisField S.p S.e) (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)))
    (y : Fin M → ℂ) :
    simplexLinVal G θ m C hC hli y = ∑ P : Fin M, simplexPtCoeff G θ m C hC hli P * y P := by
  classical
  let K := GaloisField S.p S.e
  let _ : Fintype K := Fintype.ofFinite K
  unfold simplexLinVal simplexPtCoeff
  by_cases hm : 0 < m
  · simp only [dite_eq_left hm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    apply congrArg (((S.q - 1 : ℂ)⁻¹) * ·)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [ite_mul, zero_mul]
    let pt : Fin M := G.ι.symm (Projectivization.mk (GaloisField S.p S.e)
      (∑ i : Fin m, (c i : GaloisField S.p S.e) • fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j))
      (by
        intro h0
        have hz := Fintype.linearIndependent_iff.1 hli
          (fun i : Fin C.length => (c ⟨i.1, by omega⟩ : GaloisField S.p S.e)) (by
            convert h0 using 1; exact Fintype.sum_equiv (finCongr hC) _ _ fun _ => rfl) ⟨0, by omega⟩
        exact (c ⟨0, hm⟩).ne_zero hz))
    rw [Finset.sum_eq_single pt]
    · change _ = if pt = pt then _ else 0
      rw [ite_eq_left rfl]
    · intro P _ hne
      change (if pt = P then _ else 0) = 0
      exact ite_eq_right (Ne.symm hne)
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [dite_eq_right hm]

/-- Explicit value of `simplexPtCoeff` on interior points and zero outside the interior. -/
lemma simplexPtCoeff_eval {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime]
    (G : VerifiedProjGeom n Lb S) {m : ℕ} (hm : 1 ≤ m)
    (θ : (GaloisField S.p S.e)ˣ →* ℂˣ) (hθm : ∀ u, θ (u ^ m) = 1)
    (C : List (Fin M)) (hC : C.length = m)
    (hli : LinearIndependent (GaloisField S.p S.e) (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j))) :
    (∀ P : Fin M, P ∉ simplexInterior G C → simplexPtCoeff G θ m C hC hli P = 0) ∧
    (∀ (c₀ : Fin m → (GaloisField S.p S.e)ˣ) (hne : _),
      simplexPtCoeff G θ m C hC hli
        (G.ι.symm (Projectivization.mk _ (∑ i : Fin m, (c₀ i : GaloisField S.p S.e) •
          fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) hne)) =
        (((θ (∏ i : Fin m, c₀ i))⁻¹ : ℂˣ) : ℂ)) := by
  classical
  let K := GaloisField S.p S.e
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = S.q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hcardU : Fintype.card Kˣ = S.q - 1 := by
    rw [Fintype.card_eq_nat_card, Nat.card_units, ← Fintype.card_eq_nat_card, hcardK]
  have hq2 : 2 ≤ S.q := by
    have hp2 : 2 ≤ S.p := G.hp.out.two_le
    rw [← G.hq]; exact hp2.trans (Nat.le_self_pow (by have := G.he; omega) S.p)
  constructor
  · intro P hnot
    unfold simplexPtCoeff
    rw [dite_eq_left (by omega : 0 < m), mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun c _ => ?_
    refine ite_eq_right fun heq => absurd ?_ hnot
    refine ⟨fun i => c ⟨i.1, by omega⟩, ?_, ?_⟩
    · intro h0
      have hzero := Fintype.linearIndependent_iff.1 hli (fun i => (c ⟨i.1, by omega⟩ : K)) h0 ⟨0, by omega⟩
      exact (c ⟨0, by omega⟩).ne_zero hzero
    · rw [← heq, G.ι.apply_symm_apply]
      refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, ?_⟩
      rw [one_smul]
      exact (Fintype.sum_equiv (finCongr hC.symm) _ _ fun _ => rfl).symm
  · intro c₀ hne
    unfold simplexPtCoeff
    rw [dite_eq_left (by omega : 0 < m)]
    set P₀ := G.ι.symm (Projectivization.mk K (∑ i : Fin m, (c₀ i : K) • fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) hne)
    have hne_c : ∀ c : Fin m → Kˣ,
        (∑ i : Fin m, (c i : K) • fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) ≠ 0 := fun c h0 => by
      have hz := Fintype.linearIndependent_iff.1 hli (fun i : Fin C.length => (c ⟨i.1, by omega⟩ : K)) (by
        convert h0 using 1; exact Fintype.sum_equiv (finCongr hC) _ _ fun _ => rfl) ⟨0, by omega⟩
      exact (c ⟨0, by omega⟩).ne_zero hz
    have hiff : ∀ c : Fin m → Kˣ,
        (G.ι.symm (Projectivization.mk K (∑ i : Fin m, (c i : K) • fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) (hne_c c)) = P₀) ↔
        ∃ lam : Kˣ, c = fun i => lam * c₀ i := fun c => by
      constructor
      · intro heq
        have hι := congrArg G.ι heq
        simp only [P₀, G.ι.apply_symm_apply] at hι
        obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hι
        refine ⟨lam, funext fun i => Units.ext ?_⟩
        have hsum0 : (∑ r : Fin C.length, ((lam : K) * (c₀ ⟨r.1, by omega⟩ : K) - (c ⟨r.1, by omega⟩ : K)) •
            (fun j => G.eK (S.cvec (C.get r) j))) = 0 := by
          have h1 : (∑ r : Fin C.length, ((lam : K) * (c₀ ⟨r.1, by omega⟩ : K)) • (fun j => G.eK (S.cvec (C.get r) j))) =
              (lam : K) • ∑ r : Fin m, (c₀ r : K) • (fun j => G.eK (S.cvec (C.get ⟨r.1, by omega⟩) j)) := by
            rw [Finset.smul_sum]
            refine Fintype.sum_equiv (finCongr hC) _ _ fun r => by rw [smul_smul]; rfl
          have h2 : (∑ r : Fin C.length, (c ⟨r.1, by omega⟩ : K) • (fun j => G.eK (S.cvec (C.get r) j))) =
              ∑ r : Fin m, (c r : K) • (fun j => G.eK (S.cvec (C.get ⟨r.1, by omega⟩) j)) :=
            Fintype.sum_equiv (finCongr hC) _ _ fun _ => rfl
          simp_rw [sub_smul, Finset.sum_sub_distrib, h1, h2]
          exact sub_eq_zero.2 hlam
        have hz := Fintype.linearIndependent_iff.1 hli _ hsum0 ⟨i.1, by omega⟩
        exact (sub_eq_zero.1 hz).symm
      · rintro ⟨lam, rfl⟩
        apply G.ι.injective
        simp only [P₀, G.ι.apply_symm_apply]
        refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨lam, ?_⟩
        rw [Units.smul_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]
    have hsum : (∑ c : Fin m → Kˣ, if G.ι.symm (Projectivization.mk K
        (∑ i : Fin m, (c i : K) • fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) (hne_c c)) = P₀
        then (((θ (∏ i : Fin m, c i))⁻¹ : ℂˣ) : ℂ) else 0) =
        ∑ lam : Kˣ, (((θ (∏ i : Fin m, c₀ i))⁻¹ : ℂˣ) : ℂ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun c hc => Classical.choose ((hiff c).1 (Finset.mem_filter.1 hc).2))
        (fun _ _ => Finset.mem_univ _)
        (fun c₁ h1 c₂ h2 heq => by
          have hc1 := Classical.choose_spec ((hiff c₁).1 (Finset.mem_filter.1 h1).2)
          have hc2 := Classical.choose_spec ((hiff c₂).1 (Finset.mem_filter.1 h2).2)
          rw [hc1, hc2, heq])
        (fun lam _ => ⟨fun i => lam * c₀ i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff _).2 ⟨lam, rfl⟩⟩, by
          have hc := Classical.choose_spec ((hiff (fun i => lam * c₀ i)).1 ((hiff _).2 ⟨lam, rfl⟩))
          have h0 := congrFun hc ⟨0, by omega⟩
          exact mul_right_cancel h0.symm⟩)
        (fun c hc => by
          have hspec := Classical.choose_spec ((hiff c).1 (Finset.mem_filter.1 hc).2)
          set lam := Classical.choose ((hiff c).1 (Finset.mem_filter.1 hc).2)
          have hprod : ∏ i : Fin m, c i = lam ^ m * ∏ i : Fin m, c₀ i := by
            conv_lhs => rw [hspec]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hprod, map_mul, hθm lam, one_mul])
    rw [hsum, Finset.sum_const, Finset.card_univ, hcardU, nsmul_eq_mul, ← mul_assoc,
      Nat.cast_sub (by omega : 1 ≤ S.q), Nat.cast_one,
      inv_mul_cancel₀ (sub_ne_zero.2 (by exact_mod_cast (by omega : S.q ≠ 1))), one_mul]

/-- Vandermonde linear independence for distinct points `ℓv : Fin M → ℂ`. -/
lemma vandermonde_coeff_zero {M : ℕ} {ℓv : Fin M → ℂ} (hℓ : Function.Injective ℓv)
    {v : Fin M → ℂ} (hsum : ∀ d : Fin M, ∑ P : Fin M, v P * (ℓv P) ^ d.1 = 0) :
    ∀ P : Fin M, v P = 0 := by
  have hmul : Matrix.mulVec (Matrix.vandermonde ℓv)ᵀ v = 0 := by
    ext d; simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde, mul_comm] using hsum d
  have hdet : ((Matrix.vandermonde ℓv)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
    exact sub_ne_zero.2 fun heq => (ne_of_lt (Finset.mem_Ioi.1 hj)) (hℓ heq).symm
  have hinv := congrArg (Matrix.mulVec ((Matrix.vandermonde ℓv)ᵀ)⁻¹) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact fun P => congrFun hinv P

/-- Univariate Vandermonde polynomial `Q_C(ζ) ∈ ℂ[X]` of degree `< M` for a simplex `C`. -/
def simplexQPoly {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime]
    (G : VerifiedProjGeom n Lb S) (θ : (GaloisField S.p S.e)ˣ →* ℂˣ)
    (m : ℕ) (C : List (Fin M)) (hC : C.length = m)
    (hli : LinearIndependent (GaloisField S.p S.e) (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)))
    (ℓv : Fin M → ℂ) : Polynomial ℂ :=
  ∑ P : Fin M, Polynomial.C (simplexPtCoeff G θ m C hC hli P) *
    ∑ d : Fin M, Polynomial.C ((ℓv P) ^ d.1) * Polynomial.X ^ d.1

/-- 3-variable polynomial `F_ζ(u, w, t) ∈ MvPolynomial (Fin 3) ℂ` representing `simplexCycSLP` at root `ζ`. -/
def simplexCycMPoly {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime]
    (G : VerifiedProjGeom n Lb S) (m : ℕ) (θ : (GaloisField S.p S.e)ˣ →* ℂˣ)
    (ℓv : Fin M → ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∏ C ∈ (enumSimplices S m).toFinset.attach,
    let hsp := (enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)
    let Q := simplexQPoly G θ m C.1 hsp.1 hsp.2.2 ℓv
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) Q +
      MvPolynomial.X 2 * Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1) Q

/-- Evaluation of `simplexCycMPoly` at integer `(u, w, t)` matches `simplexCycSLP` at `ζ`. -/
lemma eval_simplexCycMPoly {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (m : ℕ) (hm : 1 ≤ m) (hmdvd : m ∣ S.q - 1)
    (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζm : ζ ^ m = 1) (ℓv : Fin M → ℂ) (u w t : ℤ) :
    haveI := G.hp
    let K := GaloisField S.p S.e
    let prim := findPrimElemFin S
    let hprim := findPrimElemFin_spec G
    let primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
    have hprim_gen : Subgroup.zpowers primU = ⊤ := by
      have hcardK : Nat.card K = S.q := by rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
      have hcardU : Nat.card Kˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
      exact Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) (by rw [Nat.card_zpowers, hprim.2, hcardU])
    have hζq : ζ ^ Nat.card Kˣ = 1 := by
      have hcardU : Nat.card Kˣ = S.q - 1 := by
        rw [Nat.card_units, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
      rw [hcardU]; obtain ⟨k, hk⟩ := hmdvd; rw [hk, pow_mul, hζm, one_pow]
    let θ := ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq
    MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ)] (simplexCycMPoly G m θ ℓv) =
      ∑ r : Fin m, ((simplexCycSLP S hM prim m (enumSimplices S m) u w t).getD r.1 ⟨[.const 0]⟩).eval ℓv * ζ ^ r.1 := by
  classical
  have := G.hp
  have : NeZero M := ⟨by omega⟩
  intro K prim hprim primU hprim_gen hζq θ
  set simplices := enumSimplices S m
  have hnd := (enumSimplices_spec G m).1
  unfold simplexCycSLP
  rw [ComplexA4Bridge.eval_cyclicPolyProdSLP_root (hm := (by omega : 0 < m)) _ ℓv hζm,
    List.map_map, ← List.prod_toFinset _ hnd, ← Finset.prod_attach simplices.toFinset]
  unfold simplexCycMPoly
  rw [map_prod]
  refine Finset.prod_congr rfl fun C _ => ?_
  have hCmem := List.mem_toFinset.1 C.2
  have hspC := (enumSimplices_spec G m).2.2 C.1 |>.1 hCmem
  dsimp only [Function.comp_apply]
  rw [eval_simplexFactorVdmSLP G hM m hm hmdvd ζ hζ0 hζm u w t C.1 hspC.1 hspC.2.2 ℓv,
    simplexLinVal_eq_sum_ptCoeff]
  have hev_p : ∀ (z : ℂ) (p : Polynomial ℂ) (i : Fin 3),
      MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ)] (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i) p) =
      p.eval (![(u : ℂ), (w : ℂ), (t : ℂ)] i) := fun z p i => by
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
      Polynomial.sum_def, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
  rw [map_add, map_mul, MvPolynomial.eval_X, hev_p 0 _ 0, hev_p 0 _ 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  unfold simplexQPoly
  have heval_s : ∀ (s : Finset (Fin M)) (f : Fin M → Polynomial ℂ) (z : ℂ),
      (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := fun s f z => by
    rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [heval_s, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [ComplexA4Bridge.eval_vdmCurveAt]
  have hlenP : (ComplexA4Bridge.powBase M P).length = M := by simp [ComplexA4Bridge.powBase]
  have hsumP : (∑ j : Fin (ComplexA4Bridge.powBase M P).length,
      ((u : ℂ) ^ j.1 + (t : ℂ) * (w : ℂ) ^ j.1) * ((ComplexA4Bridge.powBase M P).get j).eval ℓv) =
      ∑ d : Fin M, ((u : ℂ) ^ d.1 + (t : ℂ) * (w : ℂ) ^ d.1) * (ℓv P) ^ d.1 := by
    refine Fintype.sum_equiv (finCongr hlenP) _ _ fun j => ?_
    congr 1
    have hget : (ComplexA4Bridge.powBase M P).get j = ComplexA4Bridge.powVarSLP M P j.1 := by
      rw [List.get_eq_getElem]
      simp only [ComplexA4Bridge.powBase, List.getElem_map, List.getElem_range]
    rw [hget]
    exact ComplexA4Bridge.eval_powVarSLP P j.1 ℓv
  rw [hsumP, mul_left_comm (t : ℂ), ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply congrArg (simplexPtCoeff G θ m C.1 hspC.1 hspC.2.2 P * ·)
  refine Finset.sum_congr rfl fun d _ => by ring

/-- Non-proportionality of `simplexCycMPoly` for distinct roots `ζ₁ ≠ ζ₂` (or `ζ₁ = ζ₂, c ≠ 1`). -/
theorem simplexCycMPoly_ne_mul {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) {m : ℕ} (hm2 : 2 ≤ m) (hmd : m ≤ S.d) (hmq : m ≤ S.q - 1)
    (hmdvd : m ∣ S.q - 1) (ℓv : Fin M → ℂ) (hℓ : Function.Injective ℓv)
    {ζ₁ ζ₂ c : ℂ} (hζ₁0 : ζ₁ ≠ 0) (hζ₁m : ζ₁ ^ m = 1) (hζ₂0 : ζ₂ ≠ 0) (hζ₂m : ζ₂ ^ m = 1)
    (hne : ζ₁ = ζ₂ → c ≠ 1) :
    haveI := G.hp
    let K := GaloisField S.p S.e
    let prim := findPrimElemFin S
    let hprim := findPrimElemFin_spec G
    let primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
    have hprim_gen : Subgroup.zpowers primU = ⊤ := by
      have hcardK : Nat.card K = S.q := by rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
      have hcardU : Nat.card Kˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
      exact Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) (by rw [Nat.card_zpowers, hprim.2, hcardU])
    have hζ₁q : ζ₁ ^ Nat.card Kˣ = 1 := by
      have hcardU : Nat.card Kˣ = S.q - 1 := by
        rw [Nat.card_units, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
      rw [hcardU]; obtain ⟨k, hk⟩ := hmdvd; rw [hk, pow_mul, hζ₁m, one_pow]
    have hζ₂q : ζ₂ ^ Nat.card Kˣ = 1 := by
      have hcardU : Nat.card Kˣ = S.q - 1 := by
        rw [Nat.card_units, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
      rw [hcardU]; obtain ⟨k, hk⟩ := hmdvd; rw [hk, pow_mul, hζ₂m, one_pow]
    MvPolynomial.C c * simplexCycMPoly G m (ComplexA4Bridge.chiZeta primU hprim_gen ζ₁ hζ₁0 hζ₁q) ℓv ≠
      simplexCycMPoly G m (ComplexA4Bridge.chiZeta primU hprim_gen ζ₂ hζ₂0 hζ₂q) ℓv := by
  classical
  have := G.hp
  intro K prim hprim primU hprim_gen hζ₁q hζ₂q
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  let θ₁ := ComplexA4Bridge.chiZeta primU hprim_gen ζ₁ hζ₁0 hζ₁q
  let θ₂ := ComplexA4Bridge.chiZeta primU hprim_gen ζ₂ hζ₂0 hζ₂q
  have hθm : ∀ (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζm : ζ ^ m = 1) (hζq : ζ ^ Nat.card Kˣ = 1) (u : Kˣ),
      ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq (u ^ m) = 1 := fun ζ hζ0 hζm hζq u => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hprim_gen ▸ Subgroup.mem_top u)
    have hpow : (primU ^ k) ^ m = (primU ^ m) ^ k := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [← hk, hpow, map_zpow]
    have hm1 : ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq (primU ^ m) = 1 := Units.ext (by
      simpa using (ComplexA4Bridge.chiZeta_apply_pow primU hprim_gen ζ hζ0 hζq m).trans hζm)
    rw [hm1, one_zpow]
  set simplices := enumSimplices S m
  -- Existence of at least one `m`-simplex (from `card_simplices_containing_pt`!).
  have hsimp_ne : simplices.toFinset.Nonempty := by
    obtain ⟨N₁, hN₁_cnt, hN₁_eq⟩ := card_simplices_containing_pt G m (by omega) hmd
    have hq2 : 2 ≤ S.q := by
      have hp2 : 2 ≤ S.p := G.hp.out.two_le
      rw [← G.hq]; exact hp2.trans (Nat.le_self_pow (by have := G.he; omega) S.p)
    have hN₁_pos : 0 < N₁ := by
      have hprod_pos : 0 < ∏ i ∈ Finset.Ico 1 m, qBinom S.q (S.d - i) 1 := Finset.prod_pos fun i hi => by
        rw [Finset.mem_Ico] at hi; rw [qBinom_one_eq]
        exact Finset.sum_pos (fun j _ => Nat.pos_of_ne_zero (pow_ne_zero j (by omega))) (by simp; omega)
      have hrhs : 0 < S.q ^ ((m - 1) * m / 2) * ∏ i ∈ Finset.Ico 1 m, qBinom S.q (S.d - i) 1 :=
        Nat.mul_pos (pow_pos (by omega) _) hprod_pos
      rw [← hN₁_eq] at hrhs; exact Nat.pos_of_mul_pos_left hrhs
    have hMpos : 0 < M := by rw [G.hM_eq, qBinom_one_eq]; exact Finset.sum_pos (fun j _ => Nat.pos_of_ne_zero (pow_ne_zero j (by omega))) (by simp; have := G.hd9; omega)
    have hflt_pos : 0 < (simplices.filter fun C => decide ((⟨0, hMpos⟩ : Fin M) ∈ C)).length := by
      rw [hN₁_cnt]; exact hN₁_pos
    obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos hflt_pos
    exact ⟨C, List.mem_toFinset.2 (List.mem_filter.1 hC).1⟩
  -- Every `simplexQPoly` is nonzero (and its degree `< M`, coefficient `d` is `∑_P coeff(P) * ℓv(P)^d`).
  have hQ_coeff : ∀ (θ : Kˣ →* ℂˣ) (C : simplices.toFinset) (d : Fin M),
      let hsp := (enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)
      (simplexQPoly G θ m C.1 hsp.1 hsp.2.2 ℓv).coeff d.1 =
        ∑ P : Fin M, simplexPtCoeff G θ m C.1 hsp.1 hsp.2.2 P * (ℓv P) ^ d.1 := fun θ C d => by
    intro hsp
    unfold simplexQPoly
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    congr 1
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d]
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro k _ hk
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (fun h => hk (Fin.ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ d) h
  have hQ_ne : ∀ (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζm : ζ ^ m = 1) (hζq : ζ ^ Nat.card Kˣ = 1) (C : simplices.toFinset),
      let hsp := (enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)
      simplexQPoly G (ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq) m C.1 hsp.1 hsp.2.2 ℓv ≠ 0 := by
    intro ζ hζ0 hζm hζq C hsp h0
    have hcoeff0 : ∀ d : Fin M,
        ∑ P : Fin M, simplexPtCoeff G (ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq) m C.1 hsp.1 hsp.2.2 P * (ℓv P) ^ d.1 = 0 :=
      fun d => by rw [← hQ_coeff, h0, Polynomial.coeff_zero]
    have hall0 := vandermonde_coeff_zero hℓ hcoeff0
    have hne1 : (∑ i : Fin m, ((1 : Kˣ) : K) • fun j => G.eK (S.cvec (C.1.get ⟨i.1, by omega⟩) j)) ≠ 0 := by
      intro hz
      have hli0 := Fintype.linearIndependent_iff.1 hsp.2.2 (fun _ => (1 : K)) (by
        convert hz using 1; exact Fintype.sum_equiv (finCongr hsp.1) _ _ fun _ => rfl) ⟨0, by omega⟩
      exact one_ne_zero hli0
    have hval1 := (simplexPtCoeff_eval G (by omega) _ (hθm ζ hζ0 hζm hζq) C.1 hsp.1 hsp.2.2).2 (fun _ => 1) hne1
    rw [hall0] at hval1
    simp at hval1
  have hlift_cyc : ∀ (θ : Kˣ →* ℂˣ) (u w t : ℂ),
      MvPolynomial.eval ![u, w, t] (simplexCycMPoly G m θ ℓv) =
        ∏ C ∈ simplices.toFinset.attach,
          let hsp := (enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)
          ((simplexQPoly G θ m C.1 hsp.1 hsp.2.2 ℓv).eval u + t * (simplexQPoly G θ m C.1 hsp.1 hsp.2.2 ℓv).eval w) := by
    intro θ u w t
    unfold simplexCycMPoly
    rw [map_prod]
    refine Finset.prod_congr rfl fun C _ => ?_
    have hev_p : ∀ (p : Polynomial ℂ) (i : Fin 3),
        MvPolynomial.eval ![u, w, t] (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i) p) = p.eval (![u, w, t] i) := fun p i => by
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
        Polynomial.sum_def, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
    rw [map_add, map_mul, MvPolynomial.eval_X, hev_p _ 0, hev_p _ 1]
    simp
  intro hEq
  by_cases hzz : ζ₁ = ζ₂
  · subst hzz
    have hc1 : c - 1 ≠ 0 := sub_ne_zero.2 (hne rfl)
    have hmul0 : MvPolynomial.C (c - 1) * simplexCycMPoly G m θ₁ ℓv = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul, hEq, sub_self]
    let Pprod : Polynomial ℂ := ∏ C ∈ simplices.toFinset.attach,
      let hsp := (enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)
      simplexQPoly G θ₁ m C.1 hsp.1 hsp.2.2 ℓv
    have hP0 : Pprod ≠ 0 := Finset.prod_ne_zero_iff.2 fun C _ => hQ_ne ζ₁ hζ₁0 hζ₁m hζ₁q C
    have hex : ∃ u : ℂ, Pprod.eval u ≠ 0 := by
      by_contra hall; push Not at hall
      exact hP0 (Polynomial.funext fun u => by simp [hall u])
    obtain ⟨u, hu⟩ := hex
    have hev := congrArg (MvPolynomial.eval ![u, 0, 0]) hmul0
    rw [map_mul, MvPolynomial.eval_C, map_zero, hlift_cyc] at hev
    have hev' : (c - 1) * Pprod.eval u = 0 := by simpa [Pprod, Polynomial.eval_prod] using hev
    exact hu ((mul_eq_zero.1 hev').resolve_left hc1)
  -- `ζ₁ ≠ ζ₂`: cross-multiply against a fixed simplex `C₁ ∈ simplices`.
  obtain ⟨C₁_val, hC₁m⟩ := hsimp_ne
  let C₁ : simplices.toFinset := ⟨C₁_val, hC₁m⟩
  have hsp1 := (enumSimplices_spec G m).2.2 C₁.1 |>.1 (List.mem_toFinset.1 C₁.2)
  let Q₁ := simplexQPoly G θ₁ m C₁.1 hsp1.1 hsp1.2.2 ℓv
  let lift0 : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  let lift1 : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
  have hE0 : ∀ (u w : ℂ) (p : Polynomial ℂ), MvPolynomial.eval ![u, w] (lift0 p) = p.eval u := fun u w p => by
    simp only [lift0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
      Polynomial.sum_def, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero]
  have hE1 : ∀ (u w : ℂ) (p : Polynomial ℂ), MvPolynomial.eval ![u, w] (lift1 p) = p.eval w := fun u w p => by
    simp only [lift1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
      Polynomial.sum_def, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  let A₁ := lift0 Q₁
  let B₁ := lift1 Q₁
  have hB1_ne : B₁ ≠ 0 := by
    intro h0
    have hex : ∃ w : ℂ, Q₁.eval w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hQ_ne ζ₁ hζ₁0 hζ₁m hζ₁q C₁ (Polynomial.funext fun x => by rw [Polynomial.eval_zero]; exact hall x)
    obtain ⟨w, hw⟩ := hex
    have hev := congrArg (MvPolynomial.eval ![0, w]) h0
    rw [show MvPolynomial.eval ![0, w] B₁ = Q₁.eval w from hE1 0 w Q₁, map_zero] at hev
    exact hw hev
  let P2 : MvPolynomial (Fin 2) ℂ :=
    ∏ C ∈ simplices.toFinset.attach,
      let hsp := (enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)
      let QC := simplexQPoly G θ₂ m C.1 hsp.1 hsp.2.2 ℓv
      lift0 QC * B₁ - A₁ * lift1 QC
  have hvanish : ∀ u w : ℂ, MvPolynomial.eval ![u, w] (P2 * B₁) = 0 := by
    intro u w
    by_cases hw : Q₁.eval w = 0
    · rw [map_mul, show MvPolynomial.eval ![u, w] B₁ = Q₁.eval w from hE1 u w Q₁, hw, mul_zero]
    · let t := - Q₁.eval u / Q₁.eval w
      have hroot : Q₁.eval u + t * Q₁.eval w = 0 := by dsimp only [t]; field_simp [hw]; ring
      have hev := congrArg (MvPolynomial.eval ![u, w, t]) hEq
      rw [map_mul, MvPolynomial.eval_C, hlift_cyc, hlift_cyc] at hev
      have hLHS : (∏ C ∈ simplices.toFinset.attach,
          let hsp := (enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)
          ((simplexQPoly G θ₁ m C.1 hsp.1 hsp.2.2 ℓv).eval u + t * (simplexQPoly G θ₁ m C.1 hsp.1 hsp.2.2 ℓv).eval w)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_attach _ C₁) hroot
      rw [hLHS, mul_zero] at hev
      have hRHS : MvPolynomial.eval ![u, w] P2 =
          (Q₁.eval w) ^ simplices.toFinset.attach.card *
            ∏ C ∈ simplices.toFinset.attach,
              let hsp := (enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)
              ((simplexQPoly G θ₂ m C.1 hsp.1 hsp.2.2 ℓv).eval u + t * (simplexQPoly G θ₂ m C.1 hsp.1 hsp.2.2 ℓv).eval w) := by
        simp only [P2, map_prod, map_sub, map_mul, hE0, hE1, A₁, B₁]
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun C _ => by dsimp only [t]; field_simp [hw]; ring
      rw [map_mul, hRHS, ← hev, mul_zero, zero_mul]
  have hP2_0 : P2 = 0 := by
    have hPB0 : P2 * B₁ = 0 := by
      by_contra hnz
      let D := max ((P2 * B₁).degreeOf 0) ((P2 * B₁).degreeOf 1)
      obtain ⟨c2, _, hc2⟩ := ComplexA4Bridge.poly_ne_zero_of_box 2 D (P2 * B₁) hnz fun i => by
        fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
      apply hc2
      have hfun : (fun i : Fin 2 => (c2 i : ℂ)) = ![(c2 0 : ℂ), (c2 1 : ℂ)] := by ext i; fin_cases i <;> rfl
      rw [hfun]; exact hvanish (c2 0 : ℂ) (c2 1 : ℂ)
    exact (mul_eq_zero.1 hPB0).resolve_right hB1_ne
  obtain ⟨C₂, _, hC₂eq⟩ := Finset.prod_eq_zero_iff.1 hP2_0
  have hsp2 := (enumSimplices_spec G m).2.2 C₂.1 |>.1 (List.mem_toFinset.1 C₂.2)
  let Q₂ := simplexQPoly G θ₂ m C₂.1 hsp2.1 hsp2.2.2 ℓv
  have hcross : lift0 Q₂ * lift1 Q₁ = lift0 Q₁ * lift1 Q₂ := sub_eq_zero.1 hC₂eq
  have hcoeff_prod : ∀ d₁ d₂ : Fin M, Q₂.coeff d₁.1 * Q₁.coeff d₂.1 = Q₁.coeff d₁.1 * Q₂.coeff d₂.1 := by
    intro d₁ d₂
    have h01 : ∀ (p q : Polynomial ℂ) (a b : ℕ),
        (lift0 p * lift1 q).coeff (Finsupp.single 0 a + Finsupp.single 1 b) = p.coeff a * q.coeff b := fun p q a b => by
      have hterm : ∀ a' b' : ℕ,
          ((MvPolynomial.C (p.coeff a') * MvPolynomial.X 0 ^ a') *
            (MvPolynomial.C (q.coeff b') * MvPolynomial.X 1 ^ b') : MvPolynomial (Fin 2) ℂ).coeff
              (Finsupp.single 0 a + Finsupp.single 1 b) =
            if a' = a ∧ b' = b then p.coeff a' * q.coeff b' else 0 := fun a' b' => by
        have hmon : (MvPolynomial.C (p.coeff a') * MvPolynomial.X 0 ^ a') *
            (MvPolynomial.C (q.coeff b') * MvPolynomial.X 1 ^ b' : MvPolynomial (Fin 2) ℂ) =
            MvPolynomial.monomial (Finsupp.single 0 a' + Finsupp.single 1 b') (p.coeff a' * q.coeff b') := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial]
        have hiff : Finsupp.single (0 : Fin 2) a' + Finsupp.single (1 : Fin 2) b' =
            Finsupp.single 0 a + Finsupp.single 1 b ↔ a' = a ∧ b' = b := by
          constructor
          · intro h; exact ⟨by simpa using congrFun (congrArg DFunLike.coe h) 0,
              by simpa using congrFun (congrArg DFunLike.coe h) 1⟩
          · rintro ⟨rfl, rfl⟩; rfl
        by_cases h : a' = a ∧ b' = b <;> simp [hiff, h]
      simp only [lift0, lift1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum, hterm]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro hb
          by_cases hcb : q.coeff b = 0
          · simp [hcb]
          · exact absurd (Polynomial.mem_support_iff.2 hcb) hb
      · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [ha']
      · intro ha
        by_cases hca : p.coeff a = 0
        · simp [hca]
        · exact absurd (Polynomial.mem_support_iff.2 hca) ha
    have he := congrArg (fun M : MvPolynomial (Fin 2) ℂ => M.coeff (Finsupp.single 0 d₁.1 + Finsupp.single 1 d₂.1)) hcross
    rwa [h01, h01] at he
  have hd0 : ∃ d₀ : Fin M, Q₁.coeff d₀.1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hq0 : Q₁ = 0 := by
      ext k
      by_cases hk : k < M
      · exact hall ⟨k, hk⟩
      · have hdeg : Q₁.natDegree < M := by
          have hle : Q₁.natDegree ≤ M - 1 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun P _ => ?_
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            exact (Polynomial.natDegree_X_pow_le d.1).trans (by omega)
          have hMpos : 0 < M := by rw [G.hM_eq, qBinom_one_eq]; exact Finset.sum_pos (fun j _ => Nat.pos_of_ne_zero (pow_ne_zero j (by omega))) (by simp; have := G.hd9; omega)
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact hQ_ne ζ₁ hζ₁0 hζ₁m hζ₁q C₁ hq0
  obtain ⟨d₀, hd₀⟩ := hd0
  let lam : ℂ := Q₂.coeff d₀.1 / Q₁.coeff d₀.1
  have hrel_coeff : ∀ P : Fin M,
      simplexPtCoeff G θ₂ m C₂.1 hsp2.1 hsp2.2.2 P = lam * simplexPtCoeff G θ₁ m C₁.1 hsp1.1 hsp1.2.2 P := by
    have hsum0 : ∀ d : Fin M, ∑ P : Fin M,
        (simplexPtCoeff G θ₂ m C₂.1 hsp2.1 hsp2.2.2 P - lam * simplexPtCoeff G θ₁ m C₁.1 hsp1.1 hsp1.2.2 P) * (ℓv P) ^ d.1 = 0 := by
      intro d
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [← hQ_coeff θ₂ C₂ d, ← hQ_coeff θ₁ C₁ d]
      have := hcoeff_prod d d₀
      dsimp only [lam]; field_simp [hd₀]; linear_combination this
    exact fun P => sub_eq_zero.1 (vandermonde_coeff_zero hℓ hsum0 P)
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hq20 : Q₂ = 0 := by
      ext k; by_cases hk : k < M
      · rw [show k = (⟨k, hk⟩ : Fin M).1 from rfl, hQ_coeff θ₂ C₂ ⟨k, hk⟩]
        exact Finset.sum_eq_zero fun P _ => by rw [hrel_coeff P, h0, zero_mul, zero_mul]
      · have hdeg : Q₂.natDegree < M := by
          have hle : Q₂.natDegree ≤ M - 1 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun P _ => ?_
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            exact (Polynomial.natDegree_X_pow_le d.1).trans (by omega)
          have hMpos : 0 < M := by rw [G.hM_eq, qBinom_one_eq]; exact Finset.sum_pos (fun j _ => Nat.pos_of_ne_zero (pow_ne_zero j (by omega))) (by simp; have := G.hd9; omega)
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact hQ_ne ζ₂ hζ₂0 hζ₂m hζ₂q C₂ hq20
  -- Compare supports: `simplexInterior G C₁ = simplexInterior G C₂`, hence `C₁ = C₂`!
  have hint_eq : simplexInterior G C₁.1 = simplexInterior G C₂.1 := by
    have hsupp_iff : ∀ (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζm : ζ ^ m = 1) (hζq : ζ ^ Nat.card Kˣ = 1) (C : simplices.toFinset)
        (hClen : C.1.length = m)
        (hCli : LinearIndependent K (fun i : Fin C.1.length => fun j => G.eK (S.cvec (C.1.get i) j))) (P : Fin M),
        simplexPtCoeff G (ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq) m C.1 hClen hCli P ≠ 0 ↔
          P ∈ simplexInterior G C.1 := by
      intro ζ hζ0 hζm hζq C hClen hCli P
      have hev := simplexPtCoeff_eval G (by omega) (ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq)
        (hθm ζ hζ0 hζm hζq) C.1 hClen hCli
      constructor
      · intro hne; by_contra hnot; exact hne (hev.1 P hnot)
      · rintro ⟨c, hne, hιP⟩
        have hPeq : P = G.ι.symm (Projectivization.mk K
            (∑ i : Fin m, (c ⟨i.1, by omega⟩ : K) • fun j => G.eK (S.cvec (C.1.get ⟨i.1, by omega⟩) j))
            (by intro h0; apply hne; convert h0 using 1; exact Fintype.sum_equiv (finCongr hClen) _ _ fun _ => rfl)) := by
          apply G.ι.injective; rw [hιP, G.ι.apply_symm_apply]
          refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, ?_⟩
          rw [one_smul]
          exact (Fintype.sum_equiv (finCongr hClen) _ _ fun _ => rfl).symm
        rw [hPeq, hev.2 (fun i => c ⟨i.1, by omega⟩)]
        exact Units.ne_zero _
    ext P
    rw [← hsupp_iff ζ₁ hζ₁0 hζ₁m hζ₁q C₁ hsp1.1 hsp1.2.2 P,
      ← hsupp_iff ζ₂ hζ₂0 hζ₂m hζ₂q C₂ hsp2.1 hsp2.2.2 P, hrel_coeff P]
    exact ⟨fun h => mul_ne_zero hlam_ne h, fun h => (mul_ne_zero_iff.1 h).2⟩
  have hC12 : C₁.1 = C₂.1 :=
    simplex_support_unique G hm2 hmq (List.mem_toFinset.1 C₁.2) (List.mem_toFinset.1 C₂.2) hint_eq
  have hC12' : C₁ = C₂ := Subtype.ext hC12
  subst hC12'
  -- Compare at `c_0 = (1, 1, …, 1)` (`lam = 1`) and `c_1 = (primU, 1, …, 1)` (`ζ₂⁻¹ = ζ₁⁻¹`, contradiction!).
  have hne_c : ∀ c : Fin m → Kˣ, (∑ i : Fin m, (c i : K) • fun j => G.eK (S.cvec (C₁.1.get ⟨i.1, by omega⟩) j)) ≠ 0 := by
    intro c h0
    have hz := Fintype.linearIndependent_iff.1 hsp1.2.2 (fun i => (c ⟨i.1, by omega⟩ : K)) (by
      convert h0 using 1; exact Fintype.sum_equiv (finCongr hsp1.1) _ _ fun _ => rfl) ⟨0, by omega⟩
    exact (c ⟨0, by omega⟩).ne_zero hz
  have hlam1 : lam = 1 := by
    have h1 := hrel_coeff (G.ι.symm (Projectivization.mk K
      (∑ i : Fin m, ((1 : Kˣ) : K) • fun j => G.eK (S.cvec (C₁.1.get ⟨i.1, by omega⟩) j)) (hne_c (fun _ => 1))))
    rw [(simplexPtCoeff_eval G (by omega) θ₂ (hθm ζ₂ hζ₂0 hζ₂m hζ₂q) C₁.1 hsp1.1 hsp1.2.2).2 (fun _ => 1) _,
      (simplexPtCoeff_eval G (by omega) θ₁ (hθm ζ₁ hζ₁0 hζ₁m hζ₁q) C₁.1 hsp1.1 hsp1.2.2).2 (fun _ => 1) _] at h1
    simp only [Finset.prod_const_one, map_one, inv_one, Units.val_one, mul_one] at h1
    exact h1.symm
  let c1 : Fin m → Kˣ := fun i => if i.1 = 0 then primU else 1
  have hprod_c1 : ∏ i : Fin m, c1 i = primU := by
    rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin m)]
    · simp [c1]
    · intro i _ hi; have : i.1 ≠ 0 := fun h => hi (Fin.ext h); simp [c1, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 := hrel_coeff (G.ι.symm (Projectivization.mk K
    (∑ i : Fin m, (c1 i : K) • fun j => G.eK (S.cvec (C₁.1.get ⟨i.1, by omega⟩) j)) (hne_c c1)))
  rw [(simplexPtCoeff_eval G (by omega) θ₂ (hθm ζ₂ hζ₂0 hζ₂m hζ₂q) C₁.1 hsp1.1 hsp1.2.2).2 c1 _,
    (simplexPtCoeff_eval G (by omega) θ₁ (hθm ζ₁ hζ₁0 hζ₁m hζ₁q) C₁.1 hsp1.1 hsp1.2.2).2 c1 _,
    hlam1, one_mul, hprod_c1] at h2
  have hval_p : ∀ (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζq : ζ ^ Nat.card Kˣ = 1),
      (((ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq primU)⁻¹ : ℂˣ) : ℂ) = ζ⁻¹ := fun ζ hζ0 hζq => by
    rw [Units.val_inv_eq_inv_val]
    have := ComplexA4Bridge.chiZeta_apply_pow primU hprim_gen ζ hζ0 hζq 1
    simpa using congrArg Inv.inv this
  rw [hval_p ζ₂ hζ₂0 hζ₂q, hval_p ζ₁ hζ₁0 hζ₁q] at h2
  exact hzz (inv_injective h2.symm)

/-! ## 3. 4-Parameter box hitting via `Omega2fSLP.p1_curve_hitting_bound` -/

lemma mvPoly_le_degreeOf {σ R : Type*} [CommSemiring R] (i : σ) {P : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : m ∈ P.support) : m i ≤ P.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : σ →₀ ℕ => s i) hm

/-- Helper: bridge from a nonzero `MvPolynomial (Fin 3) ℂ` with coordinate degree bounds `(d₁, d₂, d₃)`
to an integer witness `(u, w, t) ∈ [0..d₁] × [0..d₂] × [0..d₃]` via `Omega2fSLP.p1_curve_hitting_bound`. -/
lemma mvPoly3_hit_box (d₁ d₂ d₃ : ℕ) (P : MvPolynomial (Fin 3) ℂ) (hP : P ≠ 0)
    (h0 : P.degreeOf 0 ≤ d₁) (h1 : P.degreeOf 1 ≤ d₂) (h2 : P.degreeOf 2 ≤ d₃) :
    ∃ u ≤ d₁, ∃ w ≤ d₂, ∃ t ≤ d₃, MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ)] P ≠ 0 := by
  let c : ℕ → ℕ → ℕ → ℂ := fun i j k =>
    P.coeff (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k)
  have hne : ∃ i ≤ d₁, ∃ j ≤ d₂, ∃ k ≤ d₃, c i j k ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hP
    have hm0 : m 0 ≤ d₁ := (mvPoly_le_degreeOf 0 hm).trans h0
    have hm1 : m 1 ≤ d₂ := (mvPoly_le_degreeOf 1 hm).trans h1
    have hm2 : m 2 ≤ d₃ := (mvPoly_le_degreeOf 2 hm).trans h2
    have hmeq : Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) = m := by
      ext r; fin_cases r <;> simp
    exact ⟨m 0, hm0, m 1, hm1, m 2, hm2, by simpa [c, hmeq] using MvPolynomial.mem_support_iff.1 hm⟩
  obtain ⟨u, hu, w, hw, t, ht, hsum⟩ := Omega2fSLP.p1_curve_hitting_bound d₁ d₂ d₃ c hne
  refine ⟨u, hu, w, hw, t, ht, ?_⟩
  convert hsum using 1
  rw [MvPolynomial.eval_eq']
  have hsub : P.support ⊆ ((Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)) ×ˢ Finset.range (d₃ + 1)).image
      (fun p => Finsupp.single (0 : Fin 3) p.1.1 + Finsupp.single 1 p.1.2 + Finsupp.single 2 p.2) := by
    intro m hm
    refine Finset.mem_image.2 ⟨((m 0, m 1), m 2), Finset.mem_product.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (by have := (mvPoly_le_degreeOf 0 hm).trans h0; dsimp only; omega),
       Finset.mem_range.2 (by have := (mvPoly_le_degreeOf 1 hm).trans h1; dsimp only; omega)⟩,
       Finset.mem_range.2 (by have := (mvPoly_le_degreeOf 2 hm).trans h2; dsimp only; omega)⟩, ?_⟩
    ext r; fin_cases r <;> simp
  rw [Finset.sum_subset hsub (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.1 hm])]
  rw [Finset.sum_image (by
    intro p₁ _ p₂ _ heq
    have e0 := congrFun (congrArg DFunLike.coe heq) 0
    have e1 := congrFun (congrArg DFunLike.coe heq) 1
    have e2 := congrFun (congrArg DFunLike.coe heq) 2
    simp at e0 e1 e2; exact Prod.ext (Prod.ext e0 e1) e2)]
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [c, Fin.prod_univ_three,
    Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp [mul_assoc]

def embed34 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.rename (fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin 4))

lemma degreeOf_embed34_le (P : MvPolynomial (Fin 3) ℂ) (i : Fin 4) :
    (embed34 P).degreeOf i ≤ if hi : i.1 < 3 then P.degreeOf ⟨i.1, hi⟩ else 0 := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun m0 hm0 => ?_)
  simp only [embed34, MvPolynomial.rename_monomial]
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun mon hmon => ?_
  have hme := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hmon)
  subst hme
  split_ifs with hi
  · have h1 : i = (⟨(⟨i.1, hi⟩ : Fin 3).1, by omega⟩ : Fin 4) := Fin.ext rfl
    conv_lhs => rw [h1]
    rw [Finsupp.mapDomain_apply_of_injective (f := fun j : Fin 3 => (⟨j.1, by omega⟩ : Fin 4))
      (fun a b h => Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))]
    exact mvPoly_le_degreeOf ⟨i.1, hi⟩ hm0
  · rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩; have := congrArg (Fin.val : Fin 4 → ℕ) hj; dsimp at this; omega

lemma mvPoly4_hit_box (d₀ d₁ d₂ d₃ : ℕ) (Δ : MvPolynomial (Fin 4) ℂ) (hΔ : Δ ≠ 0)
    (h0 : Δ.degreeOf 0 ≤ d₀) (h1 : Δ.degreeOf 1 ≤ d₁) (h2 : Δ.degreeOf 2 ≤ d₂) (h3 : Δ.degreeOf 3 ≤ d₃) :
    ∃ t₀ ≤ d₃, ∃ u ≤ d₀, ∃ w ≤ d₁, ∃ t ≤ d₂,
      MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] Δ ≠ 0 := by
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.2 hΔ
  let α3 : Fin 3 →₀ ℕ := Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) + Finsupp.single 2 (α 2)
  let cT : ℕ → ℕ → ℕ → ℂ := fun k _ _ =>
    Δ.coeff (Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) + Finsupp.single 2 (α 2) + Finsupp.single 3 k)
  have hα_eq : Finsupp.single (0 : Fin 4) (α 0) + Finsupp.single 1 (α 1) + Finsupp.single 2 (α 2) +
      Finsupp.single 3 (α 3) = α := by ext r; fin_cases r <;> simp
  have hcT_ne : ∃ i ≤ d₃, ∃ j ≤ 0, ∃ k ≤ 0, cT i j k ≠ 0 :=
    ⟨α 3, (mvPoly_le_degreeOf 3 hα).trans h3, 0, le_rfl, 0, le_rfl, by
      simpa [cT, hα_eq] using MvPolynomial.mem_support_iff.1 hα⟩
  obtain ⟨t₀, ht₀, _, _, _, _, ht₀_nz⟩ := Omega2fSLP.p1_curve_hitting_bound d₃ 0 0 cT hcT_ne
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at ht₀_nz
  let substT : MvPolynomial (Fin 4) ℂ →+* MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
      if hi : i.1 < 3 then MvPolynomial.X ⟨i.1, hi⟩ else MvPolynomial.C (t₀ : ℂ))
  let Δ3 : MvPolynomial (Fin 3) ℂ := substT Δ
  have hΔ3_exp : Δ3 = ∑ m' ∈ Δ.support,
      MvPolynomial.C (Δ.coeff m' * (t₀ : ℂ) ^ (m' 3)) *
        MvPolynomial.monomial (Finsupp.single (0 : Fin 3) (m' 0) + Finsupp.single 1 (m' 1) + Finsupp.single 2 (m' 2)) 1 := by
    change substT Δ = _
    conv_lhs => rw [Δ.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, map_finsuppProd]
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
    simp only [map_pow, substT, MvPolynomial.eval₂Hom_X', show (0 : Fin 4).1 < 3 by decide,
      show (1 : Fin 4).1 < 3 by decide, show (2 : Fin 4).1 < 3 by decide,
      show ¬ ((3 : Fin 4).1 < 3) by decide, ↓reduceDIte]
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [← map_pow, mul_comm (MvPolynomial.monomial _ 1), ← mul_assoc, ← map_mul]; rfl
  have hΔ3_coeff : Δ3.coeff α3 = ∑ k ∈ Finset.range (d₃ + 1), cT k 0 0 * (t₀ : ℂ) ^ k := by
    rw [hΔ3_exp, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    let mk4 : ℕ → Fin 4 →₀ ℕ := fun k =>
      Finsupp.single (0 : Fin 4) (α 0) + Finsupp.single 1 (α 1) + Finsupp.single 2 (α 2) + Finsupp.single 3 k
    have hRHS_filt : (∑ k ∈ Finset.range (d₃ + 1), cT k 0 0 * (t₀ : ℂ) ^ k) =
        ∑ k ∈ (Finset.range (d₃ + 1)).filter (fun k => mk4 k ∈ Δ.support), cT k 0 0 * (t₀ : ℂ) ^ k := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_).symm
      have hns : mk4 k ∉ Δ.support := fun h => hnot (Finset.mem_filter.2 ⟨hk, h⟩)
      simp [cT, mk4, MvPolynomial.notMem_support_iff.1 hns]
    rw [hRHS_filt]
    refine Finset.sum_bij (fun m' _ => m' 3)
      (fun m' hm' => by
        obtain ⟨hm's, hm'eq⟩ := Finset.mem_filter.1 hm'
        have hlt : m' 3 < d₃ + 1 := by have := (mvPoly_le_degreeOf 3 hm's).trans h3; omega
        have heq4 : mk4 (m' 3) = m' := by
          ext r; fin_cases r
          · simpa [mk4, α3] using (congrFun (congrArg DFunLike.coe hm'eq) 0).symm
          · simpa [mk4, α3] using (congrFun (congrArg DFunLike.coe hm'eq) 1).symm
          · simpa [mk4, α3] using (congrFun (congrArg DFunLike.coe hm'eq) 2).symm
          · simp [mk4]
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, by rw [heq4]; exact hm's⟩)
      (fun m₁ h1 m₂ h2 h3' => by
        have e1 := (Finset.mem_filter.1 h1).2
        have e2 := (Finset.mem_filter.1 h2).2
        ext r; fin_cases r
        · simpa [α3] using (congrFun (congrArg DFunLike.coe e1) 0).trans (congrFun (congrArg DFunLike.coe e2) 0).symm
        · simpa [α3] using (congrFun (congrArg DFunLike.coe e1) 1).trans (congrFun (congrArg DFunLike.coe e2) 1).symm
        · simpa [α3] using (congrFun (congrArg DFunLike.coe e1) 2).trans (congrFun (congrArg DFunLike.coe e2) 2).symm
        · exact h3')
      (fun k hk => by
        obtain ⟨_, hks⟩ := Finset.mem_filter.1 hk
        refine ⟨mk4 k, Finset.mem_filter.2 ⟨hks, ?_⟩, by simp [mk4]⟩
        ext r; fin_cases r <;> simp [mk4, α3])
      (fun m' hm' => by
        obtain ⟨_, hm'eq⟩ := Finset.mem_filter.1 hm'
        have heq4 : mk4 (m' 3) = m' := by
          ext r; fin_cases r
          · simpa [mk4, α3] using (congrFun (congrArg DFunLike.coe hm'eq) 0).symm
          · simpa [mk4, α3] using (congrFun (congrArg DFunLike.coe hm'eq) 1).symm
          · simpa [mk4, α3] using (congrFun (congrArg DFunLike.coe hm'eq) 2).symm
          · simp [mk4]
        simp [cT, mk4, heq4])
  have hΔ3_ne : Δ3 ≠ 0 := fun h0' => ht₀_nz (by rw [← hΔ3_coeff, h0']; simp)
  have hΔ3_deg : ∀ i : Fin 3, Δ3.degreeOf i ≤ Δ.degreeOf ⟨i.1, by omega⟩ := fun i => by
    rw [hΔ3_exp]
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun m' hm' => ?_)
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    have hmon : (MvPolynomial.monomial (Finsupp.single (0 : Fin 3) (m' 0) + Finsupp.single 1 (m' 1) +
        Finsupp.single 2 (m' 2)) (1 : ℂ)).degreeOf i ≤ m' ⟨i.1, by omega⟩ := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun mon hmon => ?_
      have hme := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hmon)
      subst hme; fin_cases i <;> simp
    exact hmon.trans (mvPoly_le_degreeOf ⟨i.1, by omega⟩ hm')
  obtain ⟨u, hu, w, hw, t, ht, hhit⟩ := mvPoly3_hit_box d₀ d₁ d₂ Δ3 hΔ3_ne
    ((hΔ3_deg 0).trans h0) ((hΔ3_deg 1).trans h1) ((hΔ3_deg 2).trans h2)
  refine ⟨t₀, ht₀, u, hu, w, hw, t, ht, ?_⟩
  have hev_subst : ∀ P : MvPolynomial (Fin 4) ℂ,
      MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ)] (substT P) =
        MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] P := fun P => by
    have hhom : (MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ)]).comp substT =
        MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [substT]
      · intro i; fin_cases i <;> simp [substT]
    exact RingHom.congr_fun hhom P
  rwa [← hev_subst Δ]

lemma simplexCycMPoly_deg_le {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime]
    (G : VerifiedProjGeom n Lb S) (m : ℕ) (θ : (GaloisField S.p S.e)ˣ →* ℂˣ) (ℓv : Fin M → ℂ) :
    let Nc := (enumSimplices S m).length
    (simplexCycMPoly G m θ ℓv).degreeOf 0 ≤ Nc * M ∧
    (simplexCycMPoly G m θ ℓv).degreeOf 1 ≤ Nc * M ∧
    (simplexCycMPoly G m θ ℓv).degreeOf 2 ≤ Nc := by
  intro Nc
  unfold simplexCycMPoly
  have hcard_att : (enumSimplices S m).toFinset.attach.card ≤ Nc := by
    rw [Finset.card_attach]; exact List.toFinset_card_le (enumSimplices S m)
  have hQ_deg : ∀ (C : (enumSimplices S m).toFinset),
      let hsp := (enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)
      (simplexQPoly G θ m C.1 hsp.1 hsp.2.2 ℓv).natDegree ≤ M := fun C => by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun P _ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le d.1).trans d.2.le)
  have hdeg_eval2 : ∀ (p : Polynomial ℂ) (k i : Fin 3),
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k) p).degreeOf i ≤ if i = k then p.natDegree else 0 := by
    intro p k i
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun r hr => ?_)
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    refine (MvPolynomial.degreeOf_pow_le i _ r).trans ?_
    rw [MvPolynomial.degreeOf_X]
    split_ifs with hik
    · rw [mul_one]; exact Polynomial.le_natDegree_of_mem_supp r hr
    · simp
  refine ⟨?_, ?_, ?_⟩
  · refine (MvPolynomial.degreeOf_prod_le 0 _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => M) fun C _ => (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le
      ((hdeg_eval2 _ 0 0).trans (by simpa using hQ_deg C))
      ((MvPolynomial.degreeOf_mul_le 0 _ _).trans (by
        rw [MvPolynomial.degreeOf_X]; simp only [show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, zero_add]
        exact (hdeg_eval2 _ 1 0).trans (by simp))))).trans ?_
    rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right M hcard_att
  · refine (MvPolynomial.degreeOf_prod_le 1 _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => M) fun C _ => (MvPolynomial.degreeOf_add_le 1 _ _).trans (max_le
      ((hdeg_eval2 _ 0 1).trans (by simp))
      ((MvPolynomial.degreeOf_mul_le 1 _ _).trans (by
        rw [MvPolynomial.degreeOf_X]; simp only [show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, zero_add]
        exact (hdeg_eval2 _ 1 1).trans (by simpa using hQ_deg C))))).trans ?_
    rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right M hcard_att
  · refine (MvPolynomial.degreeOf_prod_le 2 _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) fun C _ => ?_).trans ?_
    · set hsp := (enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)
      set Q := simplexQPoly G θ m C.1 hsp.1 hsp.2.2 ℓv
      refine (MvPolynomial.degreeOf_add_le 2 _ _).trans (max_le
        ((hdeg_eval2 Q 0 2).trans (by simp))
        ((MvPolynomial.degreeOf_mul_le 2 _ _).trans ?_))
      rw [MvPolynomial.degreeOf_X]; simp only [↓reduceIte]
      have h0 : (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1) Q).degreeOf (2 : Fin 3) ≤ 0 :=
        (hdeg_eval2 Q 1 2).trans (by simp)
      omega
    · rw [Finset.sum_const, smul_eq_mul, mul_one]; exact hcard_att

lemma degreeOf_prod_X3_sub_le (i : Fin 4) (Rset : Finset ℂ) (c : ℂ → ℂ)
    (F : ℂ → MvPolynomial (Fin 3) ℂ) (B : ℕ)
    (hF : ∀ ζ ∈ Rset, (if hi : i.1 < 3 then (F ζ).degreeOf ⟨i.1, hi⟩ else 0) ≤ B)
    (hX : (if i = 3 then 1 else 0) ≤ B) :
    (∏ ζ ∈ Rset, (MvPolynomial.X 3 - MvPolynomial.C (c ζ) * embed34 (F ζ))).degreeOf i ≤ Rset.card * B := by
  refine (MvPolynomial.degreeOf_prod_le i Rset _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B) fun ζ hζ =>
    (MvPolynomial.degreeOf_sub_le i _ _).trans (max_le
      (by rw [MvPolynomial.degreeOf_X]; exact hX)
      ((MvPolynomial.degreeOf_mul_le i _ _).trans (by
        rw [MvPolynomial.degreeOf_C, zero_add]
        exact (degreeOf_embed34_le (F ζ) i).trans (hF ζ hζ))))).trans ?_
  rw [Finset.sum_const, smul_eq_mul]

lemma degreeOf_prod_diff_le {ι : Type} (i : Fin 4) (pairs : Finset (ι × ι))
    (P : ι → MvPolynomial (Fin 4) ℂ) (B : ℕ) (hP : ∀ j, (P j).degreeOf i ≤ B) :
    (∏ p ∈ pairs, (P p.1 - P p.2)).degreeOf i ≤ pairs.card * B := by
  refine (MvPolynomial.degreeOf_prod_le i pairs (fun p => P p.1 - P p.2)).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B) fun p _ =>
    (MvPolynomial.degreeOf_sub_le i (P p.1) (P p.2)).trans (max_le (hP p.1) (hP p.2))).trans ?_
  rw [Finset.sum_const, smul_eq_mul]

/-- **Main Box-Hitting Theorem for `simplexP1SLP`**: for any prime power `m = ℓ^r ≥ 3` dividing
`gcd(d, q - 1)` and any injective `ℓv : Fin M → ℂ`, there exist `t₀ ≤ m^3`, `u ≤ m^3 * N_C * M`,
`w ≤ m^3 * N_C * M`, `t ≤ m^3 * N_C` such that `simplexP1SLP` separates all `m` diagonal cosets
`[1, δ, δ^2, …, δ^{m-1}]` on `ℓv`. -/
theorem simplexP1_box_hit {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) {ℓ r : ℕ} (hℓ : ℓ.Prime)
    (hm3 : 3 ≤ ℓ ^ r) (hmd : ℓ ^ r ∣ S.d) (hmq : ℓ ^ r ∣ S.q - 1)
    (ℓv : Fin M → ℂ) (hℓv : Function.Injective ℓv) :
    let m := ℓ ^ r
    let prim := findPrimElemFin S
    let δ := diagGenPerm S hM prim
    let simplices := enumSimplices S m
    let Nc := simplices.length
    ∃ (t₀ u w t : ℕ),
      t₀ ≤ m ^ 3 ∧ u ≤ m ^ 3 * Nc * M ∧ w ≤ m ^ 3 * Nc * M ∧ t ≤ m ^ 3 * Nc ∧
      Function.Injective (fun j : Fin m =>
        ((simplexP1SLP S hM prim m simplices (t₀ : ℤ) (u : ℤ) (w : ℤ) (t : ℤ)).relabel (δ ^ j.1)).eval ℓv) := by
  classical
  have := G.hp
  let K := GaloisField S.p S.e
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  set m := ℓ ^ r
  have hm2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hq2 : 2 ≤ S.q := by
    have hp2 : 2 ≤ S.p := G.hp.out.two_le
    rw [← G.hq]; exact hp2.trans (Nat.le_self_pow (by have := G.he; omega) S.p)
  have hd_ge : m ≤ S.d := Nat.le_of_dvd (by have := G.hd9; omega) hmd
  have hq_ge : m ≤ S.q - 1 := Nat.le_of_dvd (by omega) hmq
  set prim := findPrimElemFin S
  have hprim := findPrimElemFin_spec G
  set primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
  have hcardK : Nat.card K = S.q := by rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hcardU : Nat.card Kˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
  have hprim_gen : Subgroup.zpowers primU = ⊤ :=
    Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) (by rw [Nat.card_zpowers, hprim.2, hcardU])
  set simplices := enumSimplices S m
  set Nc := simplices.length
  set N₁ := (card_simplices_containing_pt G m (by omega) hd_ge).choose
  have hN₁_spec := (card_simplices_containing_pt G m (by omega) hd_ge).choose_spec
  have hcop_N1 : Nat.Coprime N₁ m := coprime_N1_m hℓ hq2 (by have := G.hd9; omega) hm3 hmd hmq hN₁_spec.2
  have : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.2 hm_pos.ne'⟩
  let Rset : Finset ℂ := ((Polynomial.cyclotomic m ℂ).rootSet ℂ).toFinset
  have hR_card : Rset.card ≤ m := by
    have hd : (Polynomial.cyclotomic m ℂ).natDegree ≤ m := by
      rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_le m
    exact (Polynomial.card_le_degree_of_subset_roots (p := Polynomial.cyclotomic m ℂ) (Z := Rset) fun z hz => by
      have hz' := Set.mem_toFinset.1 hz
      exact (Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero m ℂ)).2 (Polynomial.mem_rootSet.1 hz').2).trans hd
  have hR_prop : ∀ ζ ∈ Rset, ζ ≠ 0 ∧ ζ ^ m = 1 ∧ IsPrimitiveRoot ζ m := fun ζ hζ => by
    have hpr : IsPrimitiveRoot ζ m :=
      (Polynomial.isRoot_cyclotomic_iff (n := m)).1 (Polynomial.mem_rootSet.1 (Set.mem_toFinset.1 hζ)).2
    exact ⟨hpr.ne_zero hm_pos.ne', hpr.pow_eq_one, hpr⟩
  have hR_ne : Rset.Nonempty := by
    let ζ₀ := Complex.exp (2 * ↑Real.pi * Complex.I / (m : ℂ))
    exact ⟨ζ₀, Set.mem_toFinset.2 (Polynomial.mem_rootSet.2
      ⟨Polynomial.cyclotomic_ne_zero m ℂ, (Polynomial.isRoot_cyclotomic_iff).2 (Complex.isPrimitiveRoot_exp m hm_pos.ne')⟩)⟩
  let Fmp (ζ : ℂ) : MvPolynomial (Fin 3) ℂ :=
    if h : ζ ∈ Rset then
      have hζq : ζ ^ Nat.card Kˣ = 1 := by
        rw [hcardU]; obtain ⟨k, hk⟩ := hmq; rw [hk, pow_mul, (hR_prop ζ h).2.1, one_pow]
      simplexCycMPoly G m (ComplexA4Bridge.chiZeta primU hprim_gen ζ (hR_prop ζ h).1 hζq) ℓv
    else 0
  let P1mp (j : Fin m) : MvPolynomial (Fin 4) ℂ :=
    ∏ ζ ∈ Rset, (MvPolynomial.X 3 - MvPolynomial.C (ζ ^ (j.1 * N₁)) * embed34 (Fmp ζ))
  -- Step 1: For every `j₁ ≠ j₂ : Fin m`, `P1mp j₁ - P1mp j₂ ≠ 0`.
  have hdiff_ne : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → P1mp j₁ - P1mp j₂ ≠ 0 := by
    intro j₁ j₂ hne h0
    obtain ⟨ζ₁, hζ₁⟩ := hR_ne
    let evalSubst : MvPolynomial (Fin 4) ℂ →+* MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
        if hi : i.1 < 3 then MvPolynomial.X ⟨i.1, hi⟩
        else MvPolynomial.C (ζ₁ ^ (j₁.1 * N₁)) * Fmp ζ₁)
    have hC_ev : ∀ z : ℂ, evalSubst (MvPolynomial.C z) = MvPolynomial.C z := fun z => MvPolynomial.eval₂Hom_C _ _ z
    have hev_emb : ∀ P : MvPolynomial (Fin 3) ℂ, evalSubst (embed34 P) = P := by
      have hhom : evalSubst.comp embed34.toRingHom = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [evalSubst, embed34]
        · intro i; simp [evalSubst, embed34, i.2]
      exact fun P => RingHom.congr_fun hhom P
    have hev1 : evalSubst (P1mp j₁) = 0 := by
      simp only [P1mp, map_prod, map_sub, map_mul, hC_ev, hev_emb]
      exact Finset.prod_eq_zero hζ₁ (by simp [evalSubst])
    have hev := congrArg evalSubst h0
    rw [map_sub, map_zero, hev1, zero_sub, neg_eq_zero] at hev
    simp only [P1mp, map_prod, map_sub, map_mul, hC_ev, hev_emb] at hev
    obtain ⟨ζ₂, hζ₂, hζeq⟩ := Finset.prod_eq_zero_iff.1 hev
    have hX3 : evalSubst (MvPolynomial.X 3) = MvPolynomial.C (ζ₁ ^ (j₁.1 * N₁)) * Fmp ζ₁ := by simp [evalSubst]
    rw [hX3, sub_eq_zero] at hζeq
    have hζ₂_pow_ne : ζ₂ ^ (j₂.1 * N₁) ≠ 0 := pow_ne_zero _ (hR_prop ζ₂ hζ₂).1
    let c : ℂ := ζ₁ ^ (j₁.1 * N₁) * (ζ₂ ^ (j₂.1 * N₁))⁻¹
    have hmul_eq : MvPolynomial.C c * Fmp ζ₁ = Fmp ζ₂ := by
      have h1 := congrArg (MvPolynomial.C (ζ₂ ^ (j₂.1 * N₁))⁻¹ * ·) hζeq
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        inv_mul_cancel₀ hζ₂_pow_ne, map_one, one_mul, mul_comm (ζ₂ ^ (j₂.1 * N₁))⁻¹] at h1
      exact h1
    have hc_ne : ζ₁ = ζ₂ → c ≠ 1 := fun h12 => by
      subst h12; intro hc1
      have hpow_eq : ζ₁ ^ (j₁.1 * N₁) = ζ₁ ^ (j₂.1 * N₁) := (mul_inv_eq_one₀ hζ₂_pow_ne).1 hc1
      have hpr := (hR_prop ζ₁ hζ₁).2.2
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hsub : ζ₁ ^ ((j₂.1 - j₁.1) * N₁) = 1 := by
          apply mul_right_cancel₀ (pow_ne_zero (j₁.1 * N₁) (hR_prop ζ₁ hζ₁).1)
          rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hlt.le, one_mul, hpow_eq]
        have hdvd := hcop_N1.symm.dvd_of_dvd_mul_right (hpr.dvd_of_pow_eq_one _ hsub)
        have := Nat.le_of_dvd (by omega) hdvd; have := j₂.2; omega
      · have hsub : ζ₁ ^ ((j₁.1 - j₂.1) * N₁) = 1 := by
          apply mul_right_cancel₀ (pow_ne_zero (j₂.1 * N₁) (hR_prop ζ₁ hζ₁).1)
          rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hgt.le, one_mul, hpow_eq.symm]
        have hdvd := hcop_N1.symm.dvd_of_dvd_mul_right (hpr.dvd_of_pow_eq_one _ hsub)
        have := Nat.le_of_dvd (by omega) hdvd; have := j₁.2; omega
    simp only [Fmp, dite_eq_left hζ₁, dite_eq_left hζ₂] at hmul_eq
    exact simplexCycMPoly_ne_mul G hm2 hd_ge hq_ge hmq ℓv hℓv
      (hR_prop ζ₁ hζ₁).1 (hR_prop ζ₁ hζ₁).2.1 (hR_prop ζ₂ hζ₂).1 (hR_prop ζ₂ hζ₂).2.1 hc_ne hmul_eq
  -- Step 2: Multiply over all `pairs = { (j₁, j₂) | j₁ < j₂ }` (`≤ m^2` pairs) and bound degrees!
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1.1 < p.2.1
  have hpairs_card : pairs.card ≤ m ^ 2 :=
    (Finset.card_le_univ _).trans_eq (by simp [sq])
  let Δ : MvPolynomial (Fin 4) ℂ := ∏ p ∈ pairs, (P1mp p.1 - P1mp p.2)
  have hΔ_ne : Δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
    hdiff_ne p.1 p.2 (fun h => by have := (Finset.mem_filter.1 hp).2; rw [h] at this; exact lt_irrefl _ this)
  have hF_deg : ∀ ζ ∈ Rset, (Fmp ζ).degreeOf 0 ≤ Nc * M ∧ (Fmp ζ).degreeOf 1 ≤ Nc * M ∧ (Fmp ζ).degreeOf 2 ≤ Nc := by
    intro ζ hζ
    simp only [Fmp, dite_eq_left hζ]
    exact simplexCycMPoly_deg_le G m _ ℓv
  have hP1_deg : ∀ j : Fin m,
      (P1mp j).degreeOf 0 ≤ m * Nc * M ∧ (P1mp j).degreeOf 1 ≤ m * Nc * M ∧
      (P1mp j).degreeOf 2 ≤ m * Nc ∧ (P1mp j).degreeOf 3 ≤ m := by
    intro j
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (degreeOf_prod_X3_sub_le 0 Rset (fun ζ => ζ ^ (j.1 * N₁)) Fmp (Nc * M)
        (fun ζ hζ => by simpa using (hF_deg ζ hζ).1) (by simp)).trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hR_card)
    · exact (degreeOf_prod_X3_sub_le 1 Rset (fun ζ => ζ ^ (j.1 * N₁)) Fmp (Nc * M)
        (fun ζ hζ => by simpa using (hF_deg ζ hζ).2.1) (by simp)).trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hR_card)
    · exact (degreeOf_prod_X3_sub_le 2 Rset (fun ζ => ζ ^ (j.1 * N₁)) Fmp Nc
        (fun ζ hζ => by simpa using (hF_deg ζ hζ).2.2) (by simp)).trans
        (Nat.mul_le_mul_right _ hR_card)
    · exact (degreeOf_prod_X3_sub_le 3 Rset (fun ζ => ζ ^ (j.1 * N₁)) Fmp 1
        (fun _ _ => by simp) (by simp)).trans (by rw [mul_one]; exact hR_card)
  have hΔ_deg : Δ.degreeOf 0 ≤ m ^ 3 * Nc * M ∧ Δ.degreeOf 1 ≤ m ^ 3 * Nc * M ∧
      Δ.degreeOf 2 ≤ m ^ 3 * Nc ∧ Δ.degreeOf 3 ≤ m ^ 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (degreeOf_prod_diff_le 0 pairs P1mp (m * Nc * M) (fun j => (hP1_deg j).1)).trans
        (calc pairs.card * (m * Nc * M) ≤ m ^ 2 * (m * Nc * M) := Nat.mul_le_mul_right _ hpairs_card
          _ = m ^ 3 * Nc * M := by ring)
    · exact (degreeOf_prod_diff_le 1 pairs P1mp (m * Nc * M) (fun j => (hP1_deg j).2.1)).trans
        (calc pairs.card * (m * Nc * M) ≤ m ^ 2 * (m * Nc * M) := Nat.mul_le_mul_right _ hpairs_card
          _ = m ^ 3 * Nc * M := by ring)
    · exact (degreeOf_prod_diff_le 2 pairs P1mp (m * Nc) (fun j => (hP1_deg j).2.2.1)).trans
        (calc pairs.card * (m * Nc) ≤ m ^ 2 * (m * Nc) := Nat.mul_le_mul_right _ hpairs_card
          _ = m ^ 3 * Nc := by ring)
    · exact (degreeOf_prod_diff_le 3 pairs P1mp m (fun j => (hP1_deg j).2.2.2)).trans
        (calc pairs.card * m ≤ m ^ 2 * m := Nat.mul_le_mul_right _ hpairs_card
          _ = m ^ 3 := by ring)
  -- Step 3: Hit `(t₀, u, w, t)` in the 4D box via `mvPoly4_hit_box`!
  obtain ⟨t₀, ht₀, u, hu, w, hw, t, ht, hev_Δ⟩ := mvPoly4_hit_box
    (m ^ 3 * Nc * M) (m ^ 3 * Nc * M) (m ^ 3 * Nc) (m ^ 3) Δ hΔ_ne
    hΔ_deg.1 hΔ_deg.2.1 hΔ_deg.2.2.1 hΔ_deg.2.2.2
  refine ⟨t₀, u, w, t, ht₀, hu, hw, ht, ?_⟩
  have hP1_eval : ∀ j : Fin m,
      MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] (P1mp j) =
        ((simplexP1SLP S hM prim m simplices (t₀ : ℤ) (u : ℤ) (w : ℤ) (t : ℤ)).relabel
          ((diagGenPerm S hM prim) ^ j.1)).eval ℓv := fun j => by
    rw [simplexP1_diag_pow_eval G hM m hm2 hd_ge hmq (t₀ : ℤ) (u : ℤ) (w : ℤ) (t : ℤ) j.1 ℓv]
    have hcyc_len : (simplexCycSLP S hM prim m simplices (u : ℤ) (w : ℤ) (t : ℤ)).length = m :=
      ComplexA4Bridge.cyclicPolyProdSLP_length (by omega) _
    simp only [P1mp, map_prod, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have hX3 : (![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] : Fin 4 → ℂ) 3 = (t₀ : ℂ) := rfl
    simp_rw [hX3]
    refine Finset.prod_congr rfl fun ζ hζ => ?_
    congr 2
    have hev_e : MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] (embed34 (Fmp ζ)) =
        MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ)] (Fmp ζ) := by
      simp only [embed34, MvPolynomial.eval_rename]
      congr 2; funext i; fin_cases i <;> rfl
    rw [hev_e]
    have hζR : ζ ∈ Rset := hζ
    simp only [Fmp, dite_eq_left hζR]
    have hevF := eval_simplexCycMPoly G hM m (by omega) hmq ζ (hR_prop ζ hζ).1 (hR_prop ζ hζ).2.1 ℓv
      (u : ℤ) (w : ℤ) (t : ℤ)
    rw [Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at hevF
    dsimp only [primU, prim]
    rw [hevF]
    refine (Fintype.sum_equiv (finCongr hcyc_len) _ _ fun i => ?_).symm
    simp only [finCongr_apply, Fin.val_cast]
    rw [List.getD_eq_getElem _ _ i.2]; rfl
  intro j₁ j₂ heq
  dsimp only at heq
  change ((simplexP1SLP S hM prim m simplices (t₀ : ℤ) (u : ℤ) (w : ℤ) (t : ℤ)).relabel
      ((diagGenPerm S hM prim) ^ j₁.1)).eval ℓv =
    ((simplexP1SLP S hM prim m simplices (t₀ : ℤ) (u : ℤ) (w : ℤ) (t : ℤ)).relabel
      ((diagGenPerm S hM prim) ^ j₂.1)).eval ℓv at heq
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have hmem : (j₁, j₂) ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
    rw [show MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] Δ =
        ∏ p ∈ pairs, (MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] (P1mp p.1) -
          MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] (P1mp p.2)) by
      simp [Δ, map_prod, map_sub]] at hev_Δ
    exact hev_Δ (Finset.prod_eq_zero hmem (by rw [hP1_eval j₁, hP1_eval j₂, heq, sub_self]))
  · have hmem : (j₂, j₁) ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩
    rw [show MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] Δ =
        ∏ p ∈ pairs, (MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] (P1mp p.1) -
          MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ), (t₀ : ℂ)] (P1mp p.2)) by
      simp [Δ, map_prod, map_sub]] at hev_Δ
    exact hev_Δ (Finset.prod_eq_zero hmem (by rw [hP1_eval j₂, hP1_eval j₁, heq, sub_self]))

end SimplexHitProofs

end GaloisGroups.E2E.Primitive

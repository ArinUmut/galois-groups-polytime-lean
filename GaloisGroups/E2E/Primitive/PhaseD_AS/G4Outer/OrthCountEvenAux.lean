import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.OrthCount

/-!
# Even-Dimensional Odd-`q` Orthogonal Counting and `-Id ∈ Ω` (`PhaseD_AS.G4Outer.OrthCountEven`)

Exact projective non-singular class counts (`N_+`, `N_-`, `N_± ∩ w^⊥`), reflection sign parities on
`N_+`, `N_-`, and `ℙ K V`, `-Id ∈ Ω(V, Q)` characterization via Witt basis and
`ClassicalPolarGeneration`, and complete `PGO / PΩ` coset decomposition for `O^ε_{2m₀}(q)`
(`q` odd, `2m₀ ≥ 10`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
open scoped LinearAlgebra.Projectivization

noncomputable section

section FieldAndQuotientHelpers

lemma isSquare_neg_one_iff_mod_four {K : Type*} [Field K] [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    IsSquare (-1 : K) ↔ Fintype.card K % 4 = 1 := by
  let q := Fintype.card K
  have hcardU : Fintype.card Kˣ = q - 1 := by simp only [q, Fintype.card_units]
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hneg_ne : (-1 : Kˣ) ≠ 1 := fun h => h2 (by
    have := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at this
    linear_combination -this)
  have hord_neg : orderOf (-1 : Kˣ) = 2 := by
    refine orderOf_eq_prime ?_ hneg_ne
    ext; simp
  have h2dvd : 2 ∣ q - 1 := by
    rw [← hcardU, ← hord_neg]
    exact orderOf_dvd_card
  constructor
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := fun h0 => by
      have : (-1 : K) = 0 := by rw [hx, h0, mul_zero]
      exact one_ne_zero (neg_eq_zero.1 this)
    let xU : Kˣ := Units.mk0 x hx0
    have hx2 : xU ^ 2 = -1 := by
      ext; simpa [xU, sq] using hx.symm
    have h4 : orderOf xU = 4 := by
      have h1 : xU ^ 4 = 1 := by
        calc xU ^ 4 = (xU ^ 2) ^ 2 := by rw [← pow_mul]
          _ = (-1 : Kˣ) ^ 2 := by rw [hx2]
          _ = 1 := by simp
      refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h1) ?_
      have hne1 : orderOf xU ≠ 1 := fun h => hneg_ne (by
        have := orderOf_eq_one_iff.1 h
        rw [this, one_pow] at hx2; exact hx2.symm)
      have hne2 : orderOf xU ≠ 2 := fun h => hneg_ne (by
        have hsq : xU ^ 2 = 1 := by rw [← h]; exact pow_orderOf_eq_one xU
        rw [hsq] at hx2; exact hx2.symm)
      have hdvd4 := orderOf_dvd_of_pow_eq_one h1
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num] at hdvd4
      rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).1 hdvd4 with ⟨k, hk, hord_eq⟩
      rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl <;> simp_all
    have h4dvd : 4 ∣ q - 1 := by
      rw [← hcardU, ← h4]; exact orderOf_dvd_card
    omega
  · intro hq4
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord : orderOf g = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
    let m : ℕ := (q - 1) / 4
    have hm4 : 4 * m = q - 1 := by omega
    let yU : Kˣ := g ^ m
    have hy2_ne : yU ^ 2 ≠ 1 := by
      intro h1
      have hdvd := orderOf_dvd_of_pow_eq_one (by
        show g ^ (2 * m) = 1
        rw [mul_comm 2 m, pow_mul]; exact h1)
      rw [hord] at hdvd
      have h2m_pos : 0 < 2 * m := by omega
      have hle := Nat.le_of_dvd h2m_pos hdvd
      omega
    have hy4 : (yU ^ 2) ^ 2 = 1 := by
      calc (yU ^ 2) ^ 2 = g ^ (4 * m) := by
            dsimp only [yU]; rw [← pow_mul, ← pow_mul, show m * (2 * 2) = 4 * m by ring]
        _ = g ^ (q - 1) := by rw [hm4]
        _ = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
    have hy2_neg : (yU ^ 2 : Kˣ) = -1 := by
      have hsq : ((yU ^ 2 : Kˣ) : K) ^ 2 = 1 := by simpa using congrArg Units.val hy4
      rcases sq_eq_one_iff.1 hsq with h | h
      · exact absurd (Units.ext (by simpa using h)) hy2_ne
      · exact Units.ext (by simpa using h)
    refine ⟨(yU : K), ?_⟩
    have hval := congrArg Units.val hy2_neg
    simpa [sq] using hval.symm

lemma isSquare_div_nonsq_iff {p e q : ℕ} [Fact p.Prime] (hf : 1 ≤ e) (hq : p ^ e = q)
    (hp2 : p ≠ 2) {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p e)
    (pK : GaloisField p e) (hpK_nsq : ¬ IsSquare pK) (hpK_nz : pK ≠ 0)
    (x : GaloisField p e) (hx : x ≠ 0) :
    IsSquare (x / pK) ↔ ¬ IsSquare x := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  constructor
  · rintro ⟨r, hr⟩ ⟨s, hs⟩
    apply hpK_nsq
    have hr0 : r ≠ 0 := fun h0 => hx (by
      have : x / pK = 0 := by rw [hr, h0, mul_zero]
      exact (div_eq_zero_iff.1 this).resolve_right hpK_nz)
    refine ⟨s / r, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hr0 hr0)]
    have h1 : x = r * r * pK := (div_eq_iff hpK_nz).1 hr
    calc pK * (r * r) = r * r * pK := by ring
      _ = x := h1.symm
      _ = s * s := hs
  · intro hns
    obtain ⟨a₁, b₁, hb₁⟩ := g4_square_or_nonsq_mul_square hf hq hp2 hOps eF x hx
    cases b₁
    · exfalso; apply hns; exact ⟨a₁, by simpa using hb₁⟩
    · obtain ⟨a₂, b₂, hb₂⟩ := g4_square_or_nonsq_mul_square hf hq hp2 hOps eF pK hpK_nz
      cases b₂
      · exfalso; apply hpK_nsq; exact ⟨a₂, by simpa using hb₂⟩
      · simp at hb₁ hb₂
        refine ⟨(a₁ : GaloisField p e) / a₂, ?_⟩
        rw [div_mul_div_comm, div_eq_div_iff hpK_nz (mul_ne_zero a₂.ne_zero a₂.ne_zero), hb₁, hb₂]
        ring

lemma index_two_mul_mem_iff {G : Type*} [Group G] (H : Subgroup G)
    (hidx : H.index = 2) (a b : G) :
    a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := by
  classical
  have : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have hcard : Nat.card (G ⧸ H) = 2 := by simpa [Subgroup.index] using hidx
  have hfin : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hfc : Fintype.card (G ⧸ H) = 2 := by rwa [Nat.card_eq_fintype_card] at hcard
  have hsq : ∀ q : G ⧸ H, q * q = 1 := fun q => by
    have hord : orderOf q ∣ 2 := by rw [← hfc]; exact orderOf_dvd_card
    rcases (Nat.dvd_prime Nat.prime_two).1 hord with h1 | h2
    · rw [orderOf_eq_one_iff.1 h1, one_mul]
    · rw [← sq, ← h2, pow_orderOf_eq_one]
  have hne : ∀ q₁ q₂ : G ⧸ H, q₁ ≠ 1 → q₂ ≠ 1 → q₁ = q₂ := fun q₁ q₂ h1 h2 => by
    by_contra hne
    have hcard3 : 3 ≤ Fintype.card (G ⧸ H) := by
      have hsub : ({1, q₁, q₂} : Finset (G ⧸ H)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [h1.symm, h2.symm]
      rw [← hsub]
      exact Finset.card_le_univ _
    omega
  rw [← QuotientGroup.eq_one_iff (N := H), QuotientGroup.mk_mul,
    ← QuotientGroup.eq_one_iff (N := H), ← QuotientGroup.eq_one_iff (N := H)]
  by_cases ha : (a : G ⧸ H) = 1 <;> by_cases hb : (b : G ⧸ H) = 1
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · have heq := hne _ _ ha hb
    simp [ha, hb, heq, hsq]

end FieldAndQuotientHelpers

section EvenDimAux

open Classical in
lemma nplus_nminus_cards_of_hV_all {p e q d : ℕ} [Fact p.Prime] (hf : 1 ≤ e) (hq_pow : p ^ e = q)
    (hp2 : p ≠ 2) {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p e)
    (h2K : (2 : GaloisField p e) ≠ 0) (hd_pos : 0 < d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (pK : GaloisField p e) (hpK_nsq : ¬ IsSquare pK) (hpK_nz : pK ≠ 0)
    (m₀ : ℕ) (ε : ℤ)
    (hV_all : ∀ t : GaloisField p e, t ≠ 0 →
      letI : Fintype (GaloisField p e) := Fintype.ofFinite _
      letI : Fintype (Fin d → GaloisField p e) := Fintype.ofFinite _
      ((Finset.univ.filter (fun v : Fin d → GaloisField p e => Q v = t)).card : ℤ) =
        (Fintype.card (GaloisField p e) : ℤ) ^ (m₀ - 1) *
          ((Fintype.card (GaloisField p e) : ℤ) ^ m₀ - ε)) :
    let K := GaloisField p e
    letI : Fintype K := Fintype.ofFinite K
    let V := Fin d → K
    letI : Fintype V := Fintype.ofFinite V
    letI : Fintype (ℙ K V) := Fintype.ofFinite _
    let NPlus := Finset.univ.filter (fun P : ℙ K V => Q P.rep ≠ 0 ∧ IsSquare (Q P.rep))
    let NMinus := Finset.univ.filter (fun P : ℙ K V => Q P.rep ≠ 0 ∧ ¬ IsSquare (Q P.rep))
    (2 * (NPlus.card : ℤ) = (Fintype.card K : ℤ) ^ (m₀ - 1) * ((Fintype.card K : ℤ) ^ m₀ - ε)) ∧
    (2 * (NMinus.card : ℤ) = (Fintype.card K : ℤ) ^ (m₀ - 1) * ((Fintype.card K : ℤ) ^ m₀ - ε)) := by
  classical
  let K := GaloisField p e
  letI : Fintype K := Fintype.ofFinite K
  let V := Fin d → K
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype (ℙ K V) := Fintype.ofFinite _
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd_pos⟩)⟩⟩
  let NPlus := Finset.univ.filter (fun P : ℙ K V => Q P.rep ≠ 0 ∧ IsSquare (Q P.rep))
  let NMinus := Finset.univ.filter (fun P : ℙ K V => Q P.rep ≠ 0 ∧ ¬ IsSquare (Q P.rep))
  constructor
  · have hrel := nonSing_target_card_rel h2K Q ⊤ 1 one_ne_zero
    have heq_P : NPlus.card = (Finset.univ.filter (fun P : ℙ K V =>
        P.rep ∈ (⊤ : Submodule K V) ∧ Q P.rep ≠ 0 ∧ IsSquare (Q P.rep / 1))).card := by
      congr 1; ext P; simp [NPlus]
    have heq_V : (Finset.univ.filter (fun v : V => v ∈ (⊤ : Submodule K V) ∧ Q v = 1)).card =
        (Finset.univ.filter (fun v : V => Q v = 1)).card := by
      congr 1; ext v; simp
    rw [← heq_P, heq_V] at hrel
    have hz : (2 * NPlus.card : ℤ) = ((Finset.univ.filter (fun v : V => Q v = 1)).card : ℤ) := by
      exact_mod_cast hrel
    rw [hV_all 1 one_ne_zero] at hz
    simpa [mul_comm] using hz
  · have hrel := nonSing_target_card_rel h2K Q ⊤ pK hpK_nz
    have heq_P : NMinus.card = (Finset.univ.filter (fun P : ℙ K V =>
        P.rep ∈ (⊤ : Submodule K V) ∧ Q P.rep ≠ 0 ∧ IsSquare (Q P.rep / pK))).card := by
      congr 1; ext P; simp only [NMinus, Finset.mem_filter, Finset.mem_univ, true_and,
        Submodule.mem_top]
      exact ⟨fun ⟨hnz, hns⟩ => ⟨hnz, (isSquare_div_nonsq_iff hf hq_pow hp2 hOps eF
          pK hpK_nsq hpK_nz _ hnz).2 hns⟩,
        fun ⟨hnz, hs⟩ => ⟨hnz, fun hsq => (isSquare_div_nonsq_iff hf hq_pow hp2 hOps eF
          pK hpK_nsq hpK_nz _ hnz).1 hs hsq⟩⟩
    have heq_V : (Finset.univ.filter (fun v : V => v ∈ (⊤ : Submodule K V) ∧ Q v = pK)).card =
        (Finset.univ.filter (fun v : V => Q v = pK)).card := by
      congr 1; ext v; simp
    rw [← heq_P, heq_V] at hrel
    have hz : (2 * NMinus.card : ℤ) = ((Finset.univ.filter (fun v : V => Q v = pK)).card : ℤ) := by
      exact_mod_cast hrel
    rw [hV_all pK hpK_nz] at hz
    simpa [mul_comm] using hz

open Classical in
lemma proj_refl_fix_card_on_class {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [Nontrivial V] [Fintype (ℙ K V)]
    (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0)
    (C : Finset (ℙ K V))
    (σ : Equiv.Perm {P : ℙ K V // P ∈ C})
    (hσ : ∀ P : {P : ℙ K V // P ∈ C},
      (σ P).1 = projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ P.1)
    (hw0 : w ≠ 0 := fun h => hw (by rw [h, QuadraticMap.map_zero])) :
    ((Finset.univ.filter (fun P : {P : ℙ K V // P ∈ C} => σ P = P)).card : ℤ) =
      (if Projectivization.mk K w hw0 ∈ C then 1 else 0) +
        ((Finset.univ.filter (fun P : ℙ K V =>
          P ∈ C ∧ QuadraticMap.polarBilin Q P.rep w = 0)).card : ℤ) := by
  classical
  let g := projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
  let Pw := Projectivization.mk K w hw0
  have hPw_fix : g Pw = Pw := proj_reflEquiv_self h2 Q w hw hw0
  have hPw_not_perp : QuadraticMap.polarBilin Q Pw.rep w ≠ 0 := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K w Pw.rep hw0 Pw.rep_ne_zero).1
      (Projectivization.mk_rep Pw).symm
    have hBww : QuadraticMap.polarBilin Q w w = 2 * Q w := by
      have := QuadraticMap.map_add Q w w
      rw [show w + w = (2 : K) • w by module, QuadraticMap.map_smul Q, smul_eq_mul,
        ← QuadraticMap.polarBilin_apply_apply Q] at this
      linear_combination -this
    rw [show Pw.rep = (c⁻¹ : Kˣ) • w from by rw [← hc, inv_smul_smul],
      Units.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul, hBww]
    exact mul_ne_zero c⁻¹.ne_zero (mul_ne_zero h2 hw)
  have hfix_sub : (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ C} => σ P = P)).card =
      (Finset.univ.filter (fun P : ℙ K V => P ∈ C ∧ g P = P)).card :=
    Finset.card_bij (fun P _ => P.1)
      (fun P hP => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        exact ⟨P.2, by rw [← hσ P, hP]⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun P hP => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
        exact ⟨⟨P, hP.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext (by dsimp only; rw [hσ]; exact hP.2)⟩, rfl⟩)
  rw [hfix_sub]
  have hsplit : Finset.univ.filter (fun P : ℙ K V => P ∈ C ∧ g P = P) =
      (if Pw ∈ C then {Pw} else ∅) ∪
      Finset.univ.filter (fun P : ℙ K V => P ∈ C ∧ QuadraticMap.polarBilin Q P.rep w = 0) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hPwC : Pw ∈ C
    · rw [ite_eq_left hPwC, Finset.mem_singleton]
      by_cases hPPw : P = Pw
      · subst hPPw; simp [hPwC, hPw_fix]
      · simp only [hPPw, false_or]
        exact and_congr_right fun _ => proj_reflEquiv_fixed_iff Q w hw hw0 P hPPw
    · rw [ite_eq_right hPwC]
      simp only [Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨hPC, hPg⟩
        have hne : P ≠ Pw := fun h => hPwC (h ▸ hPC)
        exact ⟨hPC, (proj_reflEquiv_fixed_iff Q w hw hw0 P hne).1 hPg⟩
      · rintro ⟨hPC, hPB⟩
        have hne : P ≠ Pw := fun h => hPwC (h ▸ hPC)
        exact ⟨hPC, (proj_reflEquiv_fixed_iff Q w hw hw0 P hne).2 hPB⟩
  have hdisj : Disjoint (if Pw ∈ C then ({Pw} : Finset (ℙ K V)) else ∅)
      (Finset.univ.filter (fun P : ℙ K V => P ∈ C ∧ QuadraticMap.polarBilin Q P.rep w = 0)) := by
    by_cases hPwC : Pw ∈ C
    · rw [ite_eq_left hPwC, Finset.disjoint_singleton_left]
      intro hmem
      exact hPw_not_perp (Finset.mem_filter.1 hmem).2.2
    · rw [ite_eq_right hPwC]; exact Finset.disjoint_empty_left _
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  by_cases hPwC : Pw ∈ C
  · rw [ite_eq_left hPwC, ite_eq_left hPwC, Finset.card_singleton]; push_cast; ring
  · rw [ite_eq_right hPwC, ite_eq_right hPwC, Finset.card_empty]; push_cast; ring

open Classical in
lemma proj_refl_PG_sign_eq_neg_one {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [Nontrivial V]
    (d : ℕ) (hd_pos : 0 < d) (hd_even : d % 2 = 0)
    (eV : V ≃ₗ[K] (Fin d → K)) (h2 : (2 : K) ≠ 0)
    (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0)
    (hq4 : Fintype.card K % 4 = 3) :
    letI : Fintype (ℙ K V) := Fintype.ofFinite _
    Equiv.Perm.sign (projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩) = -1 := by
  classical
  letI : Fintype (ℙ K V) := Fintype.ofFinite _
  let q := Fintype.card K
  let g := projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
  have hinv : g * g = 1 := by
    ext P
    have hr2 : (⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ : GammaL K V) *
        ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ = 1 := by
      ext v; exact (reflEquiv Q w hw).left_inv v
    have hmap := map_mul (projHom K V) ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
      ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
    rw [hr2, map_one] at hmap
    exact (congrArg (· P) hmap).symm
  obtain ⟨_, hsgn⟩ := perm_sign_involution_eq g hinv
  rw [hsgn]
  have hw0 : w ≠ 0 := fun h => hw (by rw [h, QuadraticMap.map_zero])
  let W : Submodule K V :=
    { carrier := {v | QuadraticMap.polarBilin Q v w = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy => by change QuadraticMap.polarBilin Q (_ + _) _ = 0; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      smul_mem' := fun a _ hx => by change QuadraticMap.polarBilin Q (_ • _) _ = 0; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero] }
  let σ_univ : Equiv.Perm {P : ℙ K V // P ∈ (Finset.univ : Finset (ℙ K V))} :=
    { toFun := fun P => ⟨g P.1, Finset.mem_univ _⟩
      invFun := fun P => ⟨g⁻¹ P.1, Finset.mem_univ _⟩
      left_inv := fun P => Subtype.ext (g.left_inv P.1)
      right_inv := fun P => Subtype.ext (g.right_inv P.1) }
  have hfix_card := proj_refl_fix_card_on_class h2 Q w hw Finset.univ σ_univ (fun _ => rfl) hw0
  have hfix_univ : (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ (Finset.univ : Finset (ℙ K V))} =>
      σ_univ P = P)).card = (Finset.univ.filter (fun P : ℙ K V => g P = P)).card :=
    Finset.card_bij (fun P _ => P.1)
      (fun P hP => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        exact congrArg Subtype.val hP)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun P hP => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
        exact ⟨⟨P, Finset.mem_univ _⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext hP⟩, rfl⟩)
  rw [hfix_univ] at hfix_card
  simp only [Finset.mem_univ, ite_true, true_and] at hfix_card
  have hproj_rel : ∀ U : Submodule K V,
      ((Finset.univ.filter (fun P : ℙ K V => P.rep ∈ U)).card : ℤ) * ((q : ℤ) - 1) + 1 =
        ((Finset.univ.filter (fun v : V => v ∈ U)).card : ℤ) := fun U => by
    let S_P := Finset.univ.filter (fun P : ℙ K V => P.rep ∈ U)
    let S_V := (Finset.univ.filter (fun v : V => v ∈ U)).erase 0
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hfib : S_V.card = S_P.card * (q - 1) := by
      let f : V → ℙ K V := fun v => if hv : v = 0 then Classical.arbitrary _ else Projectivization.mk K v hv
      have hmap : ∀ v ∈ S_V, f v ∈ S_P := fun v hv => by
        have hv0 := (Finset.mem_erase.1 hv).1
        have hvU := (Finset.mem_filter.1 (Finset.mem_erase.1 hv).2).2
        simp only [f, dite_eq_right hv0, S_P, Finset.mem_filter, Finset.mem_univ, true_and]
        let P0 := Projectivization.mk K v hv0
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v P0.rep hv0 P0.rep_ne_zero).1
          (Projectivization.mk_rep P0).symm
        rw [show P0.rep = (c⁻¹ : Kˣ) • v from by rw [← hc, inv_smul_smul], Units.smul_def]
        exact U.smul_mem _ hvU
      have hcf : ∀ P ∈ S_P, (S_V.filter (fun v => f v = P)).card = q - 1 := fun P hP => by
        have hPU := (Finset.mem_filter.1 hP).2
        have heq : S_V.filter (fun v => f v = P) = (Finset.univ : Finset Kˣ).image (fun c : Kˣ => (c : K) • P.rep) := by
          ext v
          simp only [Finset.mem_filter, S_V, Finset.mem_erase, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨⟨hv0, _⟩, hfv⟩
            simp only [f, dite_eq_right hv0] at hfv
            obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K P.rep v P.rep_ne_zero hv0).1
              (P.mk_rep.trans hfv.symm)
            exact ⟨c⁻¹, by rw [← hc, ← Units.smul_def c⁻¹, inv_smul_smul]⟩
          · rintro ⟨c, rfl⟩
            have hnz : (c : K) • P.rep ≠ 0 := smul_ne_zero c.ne_zero P.rep_ne_zero
            refine ⟨⟨hnz, U.smul_mem _ hPU⟩, ?_⟩
            simp only [f, dite_eq_right hnz]
            conv_rhs => rw [← P.mk_rep]
            exact (Projectivization.mk_eq_mk_iff K _ _ hnz P.rep_ne_zero).2 ⟨c, by rw [Units.smul_def]⟩
        rw [heq, Finset.card_image_of_injective _ (fun c₁ c₂ h => Units.ext (smul_left_injective K P.rep_ne_zero h)),
          Finset.card_univ, Fintype.card_units]
      rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_congr rfl hcf, Finset.sum_const, smul_eq_mul]
    have h0 : (0 : V) ∈ Finset.univ.filter (fun v : V => v ∈ U) := by simp
    have hV : (Finset.univ.filter (fun v : V => v ∈ U)).card = S_V.card + 1 := (Finset.card_erase_add_one h0).symm
    rw [hV, hfib]; zify [show 1 ≤ q by omega]; ring
  have htop_P := hproj_rel ⊤
  have hW_P := hproj_rel W
  have htop_card : (Finset.univ.filter (fun P : ℙ K V => P.rep ∈ (⊤ : Submodule K V))).card =
      (Finset.univ : Finset (ℙ K V)).card := by congr 1; ext P; simp
  have hW_card_P : (Finset.univ.filter (fun P : ℙ K V => P.rep ∈ W)).card =
      (Finset.univ.filter (fun P : ℙ K V => QuadraticMap.polarBilin Q P.rep w = 0)).card := by
    congr 1
  have htop_V : (Finset.univ.filter (fun v : V => v ∈ (⊤ : Submodule K V))).card = q ^ d := by
    have : Finset.univ.filter (fun v : V => v ∈ (⊤ : Submodule K V)) = Finset.univ := by ext; simp
    rw [this, Finset.card_univ, Fintype.card_congr eV.toEquiv, Fintype.card_fun, Fintype.card_fin]
  have hW_V : (Finset.univ.filter (fun v : V => v ∈ W)).card = q ^ (d - 1) := by
    have heq : (Finset.univ.filter (fun v : V => v ∈ W)).card = Fintype.card W :=
      (Fintype.card_subtype (fun v : V => v ∈ W)).symm.trans (Fintype.card_congr (Equiv.refl _))
    have hfrW : Module.finrank K W = d - 1 := by
      let φ : V →ₗ[K] K :=
        { toFun := fun v => QuadraticMap.polarBilin Q v w
          map_add' := fun x y => by rw [map_add, LinearMap.add_apply]
          map_smul' := fun a x => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl }
      have hker : LinearMap.ker φ = W := by ext v; rfl
      have hsurj : Function.Surjective φ := fun c => by
        have hBww : QuadraticMap.polarBilin Q w w = 2 * Q w := by
          have := QuadraticMap.map_add Q w w
          rw [show w + w = (2 : K) • w by module, QuadraticMap.map_smul Q, smul_eq_mul,
            ← QuadraticMap.polarBilin_apply_apply Q] at this
          linear_combination -this
        refine ⟨(c / (2 * Q w)) • w, ?_⟩
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBww]
        field_simp [h2, hw]
      have hrank := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hker,
        LinearEquiv.finrank_eq eV, Module.finrank_fin_fun] at hrank
      omega
    rw [heq, Module.card_eq_pow_finrank (K := K) (V := W), hfrW]
  have htop_P' : ((Finset.univ : Finset (ℙ K V)).card : ℤ) * ((q : ℤ) - 1) + 1 = (q : ℤ) ^ d := by
    rw [← htop_card]
    have hV2 : ((Finset.univ.filter (fun v : V => v ∈ (⊤ : Submodule K V))).card : ℤ) = (q : ℤ) ^ d := by
      exact_mod_cast htop_V
    have htop_P2 := htop_P
    rw [hV2] at htop_P2
    exact htop_P2
  have hW_P' : ((Finset.univ.filter (fun P : ℙ K V => QuadraticMap.polarBilin Q P.rep w = 0)).card : ℤ) *
      ((q : ℤ) - 1) + 1 = (q : ℤ) ^ (d - 1) := by
    have hV2 : ((Finset.univ.filter (fun v : V => v ∈ W)).card : ℤ) = (q : ℤ) ^ (d - 1) := by
      exact_mod_cast hW_V
    rw [← hV2]
    convert hW_P
  clear htop_P hW_P; rename' htop_P' => htop_P; rename' hW_P' => hW_P
  have hq1_nz : (q : ℤ) - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); omega
  have hdiff_mul : (((Finset.univ (α := ℙ K V)).card : ℤ) -
      ((Finset.univ.filter (fun P : ℙ K V => g P = P)).card : ℤ)) * ((q : ℤ) - 1) =
      ((q : ℤ) ^ (d - 1) - 1) * ((q : ℤ) - 1) := by
    have hd_split : (q : ℤ) ^ d = (q : ℤ) ^ (d - 1) * (q : ℤ) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    linear_combination htop_P - hW_P - ((q : ℤ) - 1) * hfix_card + hd_split
  have hdiff_eq : ((Finset.univ (α := ℙ K V)).card : ℤ) -
      ((Finset.univ.filter (fun P : ℙ K V => g P = P)).card : ℤ) = (q : ℤ) ^ (d - 1) - 1 :=
    mul_right_cancel₀ hq1_nz hdiff_mul
  have hqpow_mod4 : (q ^ (d - 1)) % 4 = 3 := by
    have hq2_mod4 : (q * q) % 4 = 1 := by rw [Nat.mul_mod, hq4]
    have hpow_even : ∀ k : ℕ, (q ^ (2 * k)) % 4 = 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two, Nat.mul_mod, ih, hq2_mod4]
    have hd_split : d - 1 = 2 * ((d - 1) / 2) + 1 := by omega
    rw [hd_split, pow_add, pow_one, Nat.mul_mod, hpow_even ((d - 1) / 2), hq4]
  have hnat_eq : (Finset.univ (α := ℙ K V)).card -
      (Finset.univ.filter (fun P : ℙ K V => g P = P)).card = q ^ (d - 1) - 1 := by
    have hle1 : (Finset.univ.filter (fun P : ℙ K V => g P = P)).card ≤ (Finset.univ (α := ℙ K V)).card :=
      Finset.card_le_univ _
    have hle2 : 1 ≤ q ^ (d - 1) := Nat.one_le_pow _ _ (by have := Fintype.card_pos (α := K); omega)
    rw [← Nat.cast_pow] at hdiff_eq
    omega
  rw [hnat_eq]
  have ⟨k, hk⟩ : ∃ k, q ^ (d - 1) = 4 * k + 3 := ⟨(q ^ (d - 1)) / 4, by omega⟩
  rw [hk, show (4 * k + 3 - 1) / 2 = 2 * k + 1 by omega]
  exact (odd_two_mul_add_one k).neg_one_pow

open Classical in
lemma evenDim_minus_counts_aux {p e q d : ℕ} [Fact p.Prime] (hf : 1 ≤ e) (hq_pow : p ^ e = q)
    (hp2 : p ≠ 2) {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p e)
    (h2K : (2 : GaloisField p e) ≠ 0) (m₀ : ℕ) (hm₀ : 5 ≤ m₀) (hd_eq : d = 2 * m₀)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (LB : (Fin d → GaloisField p e) ≃ₗ[GaloisField p e] (Fin d → GaloisField p e))
    (q0 q1 : GaloisField p e) (hq0 : q0 ≠ 0) (hq1 : q1 ≠ 0)
    (han : ∀ y : GaloisField p e, y * y * q0 ≠ -q1)
    (hQ_u : ∀ u : Fin d → GaloisField p e,
      Q (LB u) = (∑ r : Fin (m₀ - 1), u ⟨2 * r.1, by omega⟩ * u ⟨2 * r.1 + 1, by omega⟩) +
        u ⟨2 * (m₀ - 1), by omega⟩ * u ⟨2 * (m₀ - 1), by omega⟩ * q0 +
        u ⟨2 * (m₀ - 1) + 1, by omega⟩ * u ⟨2 * (m₀ - 1) + 1, by omega⟩ * q1)
    (hB_u : ∀ u v : Fin d → GaloisField p e,
      QuadraticMap.polarBilin Q (LB u) (LB v) =
        (∑ r : Fin (m₀ - 1), (u ⟨2 * r.1, by omega⟩ * v ⟨2 * r.1 + 1, by omega⟩ +
          u ⟨2 * r.1 + 1, by omega⟩ * v ⟨2 * r.1, by omega⟩)) +
        2 * u ⟨2 * (m₀ - 1), by omega⟩ * v ⟨2 * (m₀ - 1), by omega⟩ * q0 +
        2 * u ⟨2 * (m₀ - 1) + 1, by omega⟩ * v ⟨2 * (m₀ - 1) + 1, by omega⟩ * q1) :
    let K := GaloisField p e
    letI : Fintype K := Fintype.ofFinite K
    let V := Fin d → K
    letI : Fintype V := Fintype.ofFinite V
    (∀ t : K, t ≠ 0 →
      ((Finset.univ.filter (fun v : V => Q v = t)).card : ℤ) =
        (Fintype.card K : ℤ) ^ (m₀ - 1) * ((Fintype.card K : ℤ) ^ m₀ + 1)) ∧
    (∀ c : K, c ≠ 0 → ∀ t : K, t ≠ 0 →
      let w : V := LB (Pi.single (M := fun _ => K) ⟨0, by omega⟩ (1 : K) +
        c • Pi.single (M := fun _ => K) ⟨1, by omega⟩ (1 : K))
      ((Finset.univ.filter (fun v : V => QuadraticMap.polarBilin Q v w = 0 ∧ Q v = t)).card : ℤ) =
        (Fintype.card K : ℤ) ^ (m₀ - 1) *
          ((Fintype.card K : ℤ) ^ (m₀ - 1) - ((if IsSquare (-t / c) then (2 : ℤ) else 0) - 1))) := by
  classical
  let K := GaloisField p e
  letI : Fintype K := Fintype.ofFinite K
  let V := Fin d → K
  letI : Fintype V := Fintype.ofFinite V
  let qK := Fintype.card K
  have hq2 : 2 ≤ qK := Fintype.one_lt_card
  have hm1_eq : m₀ - 1 = (m₀ - 2) + 1 := by omega
  have hm2_eq : m₀ - 2 = (m₀ - 3) + 1 := by omega
  constructor
  · intro t ht
    let toPair : V → (K × K) × (Fin (m₀ - 1) → K × K) := fun v =>
      let u := LB.symm v
      ((u ⟨2 * (m₀ - 1), by omega⟩, u ⟨2 * (m₀ - 1) + 1, by omega⟩),
       fun r => (u ⟨2 * r.1, by omega⟩, u ⟨2 * r.1 + 1, by omega⟩))
    let fromPair : (K × K) × (Fin (m₀ - 1) → K × K) → V := fun p =>
      LB fun i =>
        if hi0 : i.1 = 2 * (m₀ - 1) then p.1.1
        else if hi1 : i.1 = 2 * (m₀ - 1) + 1 then p.1.2
        else if i.1 % 2 = 0 then (p.2 ⟨i.1 / 2, by omega⟩).1
        else (p.2 ⟨i.1 / 2, by omega⟩).2
    have hcard_eq : (Finset.univ.filter (fun v : V => Q v = t)).card =
        ∑ az : K × K, (Finset.univ.filter (fun rest : Fin (m₀ - 1) → K × K =>
          (∑ r : Fin (m₀ - 1), (rest r).1 * (rest r).2) = t - q0 * az.1 * az.1 - q1 * az.2 * az.2)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun v _ => ⟨(toPair v).1, (toPair v).2⟩) ?_ ?_ ?_
      · intro v hv
        have hQv := hQ_u (LB.symm v)
        rw [LB.apply_symm_apply, (Finset.mem_filter.1 hv).2] at hQv
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, toPair]
        linear_combination -hQv
      · intro v₁ _ v₂ _ h
        have h1 : (toPair v₁).1 = (toPair v₂).1 := Sigma.ext_iff.1 h |>.1
        have h2 : (toPair v₁).2 = (toPair v₂).2 := eq_of_heq (Sigma.ext_iff.1 h).2
        apply LB.symm.injective; ext i
        by_cases hi0 : i.1 = 2 * (m₀ - 1)
        · rw [show i = ⟨2 * (m₀ - 1), by omega⟩ from Fin.ext hi0]; exact congrArg Prod.fst h1
        · by_cases hi1 : i.1 = 2 * (m₀ - 1) + 1
          · rw [show i = ⟨2 * (m₀ - 1) + 1, by omega⟩ from Fin.ext hi1]; exact congrArg Prod.snd h1
          · have hrest := congrFun h2 ⟨i.1 / 2, by omega⟩
            by_cases hev : i.1 % 2 = 0
            · have := congrArg Prod.fst hrest; dsimp only [toPair] at this
              rwa [show (⟨2 * (i.1 / 2), _⟩ : Fin d) = i from Fin.ext (by dsimp; omega)] at this
            · have := congrArg Prod.snd hrest; dsimp only [toPair] at this
              rwa [show (⟨2 * (i.1 / 2) + 1, _⟩ : Fin d) = i from Fin.ext (by dsimp; omega)] at this
      · rintro ⟨az, rest⟩ hrest
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hrest
        refine ⟨fromPair (az, rest), ?_, ?_⟩
        · let fn : Fin d → K := fun i =>
            if hi0 : i.1 = 2 * (m₀ - 1) then az.1
            else if hi1 : i.1 = 2 * (m₀ - 1) + 1 then az.2
            else if i.1 % 2 = 0 then (rest ⟨i.1 / 2, by omega⟩).1
            else (rest ⟨i.1 / 2, by omega⟩).2
          have hQ_eq : Q (fromPair (az, rest)) = t := by
            change Q (LB fn) = t; rw [hQ_u]
            have hsum_r : (∑ r : Fin (m₀ - 1), fn ⟨2 * r.1, by omega⟩ * fn ⟨2 * r.1 + 1, by omega⟩) =
                ∑ r : Fin (m₀ - 1), (rest r).1 * (rest r).2 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have h0a : ¬ (2 * r.1 = 2 * (m₀ - 1)) := by omega
              have h1a : ¬ (2 * r.1 = 2 * (m₀ - 1) + 1) := by omega
              have h2a : (2 * r.1) % 2 = 0 := by omega
              have h0b : ¬ (2 * r.1 + 1 = 2 * (m₀ - 1)) := by omega
              have h1b : ¬ (2 * r.1 + 1 = 2 * (m₀ - 1) + 1) := by omega
              have h2b : ¬ ((2 * r.1 + 1) % 2 = 0) := by omega
              dsimp only [fn]
              rw [dite_eq_right h0a, dite_eq_right h1a, ite_eq_left h2a,
                dite_eq_right h0b, dite_eq_right h1b, ite_eq_right h2b]
              exact congrArg₂ (· * ·)
                (congrArg (fun k => (rest k).1) (Fin.ext (by dsimp; omega)))
                (congrArg (fun k => (rest k).2) (Fin.ext (by dsimp; omega)))
            have h0v : fn ⟨2 * (m₀ - 1), by omega⟩ = az.1 := by
              dsimp only [fn]; exact dite_eq_left rfl
            have h1v : fn ⟨2 * (m₀ - 1) + 1, by omega⟩ = az.2 := by
              dsimp only [fn]; rw [dite_eq_right (by omega), dite_eq_left rfl]
            rw [hsum_r, h0v, h1v, hrest]; ring
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ_eq⟩
        · ext
          · dsimp only [toPair, fromPair]; rw [LB.symm_apply_apply]; exact dite_eq_left rfl
          · dsimp only [toPair, fromPair]; rw [LB.symm_apply_apply]
            dsimp only; rw [dite_eq_right (by omega), dite_eq_left rfl]
          · refine heq_of_eq (funext fun r => ?_)
            dsimp only [toPair, fromPair]; rw [LB.symm_apply_apply]
            have h0a : ¬ (2 * r.1 = 2 * (m₀ - 1)) := by omega
            have h1a : ¬ (2 * r.1 = 2 * (m₀ - 1) + 1) := by omega
            have h2a : (2 * r.1) % 2 = 0 := by omega
            have h0b : ¬ (2 * r.1 + 1 = 2 * (m₀ - 1)) := by omega
            have h1b : ¬ (2 * r.1 + 1 = 2 * (m₀ - 1) + 1) := by omega
            have h2b : ¬ ((2 * r.1 + 1) % 2 = 0) := by omega
            dsimp only
            rw [dite_eq_right h0a, dite_eq_right h1a, ite_eq_left h2a,
              dite_eq_right h0b, dite_eq_right h1b, ite_eq_right h2b]
            exact Prod.ext
              (congrArg (fun k => (rest k).1) (Fin.ext (by dsimp; omega)))
              (congrArg (fun k => (rest k).2) (Fin.ext (by dsimp; omega)))
    rw [hcard_eq, Nat.cast_sum]
    have hconst : ∀ az : K × K,
        ((Finset.univ.filter (fun rest : Fin (m₀ - 1) → K × K =>
          (∑ r : Fin (m₀ - 1), (rest r).1 * (rest r).2) = t - q0 * az.1 * az.1 - q1 * az.2 * az.2)).card : ℤ) =
        (qK : ℤ) ^ (m₀ - 2) *
          ((qK : ℤ) ^ (m₀ - 1) + if q0 * az.1 * az.1 + q1 * az.2 * az.2 = t then (qK : ℤ) - 1 else -1) := fun az => by
      have heq_m1 : (Finset.univ.filter (fun rest : Fin (m₀ - 1) → K × K =>
          (∑ r : Fin (m₀ - 1), (rest r).1 * (rest r).2) = t - q0 * az.1 * az.1 - q1 * az.2 * az.2)).card =
          (Finset.univ.filter (fun rest : Fin ((m₀ - 2) + 1) → K × K =>
          (∑ r : Fin ((m₀ - 2) + 1), (rest r).1 * (rest r).2) = t - q0 * az.1 * az.1 - q1 * az.2 * az.2)).card :=
        Finset.card_bij (fun r _ => r ∘ (finCongr hm1_eq).symm)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
            rwa [Equiv.sum_comp (finCongr hm1_eq).symm (fun i => (r i).1 * (r i).2)])
          (fun _ _ _ _ h => funext fun i => by simpa using congrFun h (finCongr hm1_eq i))
          (fun r hr => ⟨r ∘ finCongr hm1_eq, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
            rwa [Equiv.sum_comp (finCongr hm1_eq) (fun i => (r i).1 * (r i).2)],
            funext fun i => by simp⟩)
      rw [heq_m1]
      have hiff : t - q0 * az.1 * az.1 - q1 * az.2 * az.2 = 0 ↔ q0 * az.1 * az.1 + q1 * az.2 * az.2 = t :=
        ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
      dsimp only [qK]
      rw [hypQuadSum_card (m₀ - 2) (t - q0 * az.1 * az.1 - q1 * az.2 * az.2),
        show m₀ - 2 + 1 = m₀ - 1 from by omega, hiff]
    rw [Finset.sum_congr rfl fun az _ => hconst az,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun az : K × K => q0 * az.1 * az.1 + q1 * az.2 * az.2 = t)]
    rw [Finset.sum_congr rfl (fun _ hz => by rw [ite_eq_left (Finset.mem_filter.1 hz).2]), Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun _ hz => by rw [ite_eq_right (Finset.mem_filter.1 hz).2]), Finset.sum_const, nsmul_eq_mul]
    have han_cnt := aniso2_pair_card hq0 hq1 han t
    rw [ite_eq_right ht] at han_cnt
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (K × K)))
      (p := fun az : K × K => q0 * az.1 * az.1 + q1 * az.2 * az.2 = t)
    have hprod : (Finset.univ (α := K × K)).card = qK * qK := by simp [qK]
    rw [hprod] at hadd
    have hcomp : ((Finset.univ.filter (fun az : K × K => ¬ q0 * az.1 * az.1 + q1 * az.2 * az.2 = t)).card : ℤ) =
        (qK : ℤ) * (qK : ℤ) - ((Finset.univ.filter (fun az : K × K => q0 * az.1 * az.1 + q1 * az.2 * az.2 = t)).card : ℤ) := by
      omega
    rw [hcomp, han_cnt]
    have hpow_split : (qK : ℤ) ^ (m₀ - 1) = (qK : ℤ) * (qK : ℤ) ^ (m₀ - 2) := by
      conv_lhs => rw [hm1_eq, pow_succ']
    have hpow_m : (qK : ℤ) ^ m₀ = (qK : ℤ) * (qK : ℤ) ^ (m₀ - 1) := by
      have : m₀ = (m₀ - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hcast_q : ((qK + 1 : ℕ) : ℤ) = (qK : ℤ) + 1 := by push_cast; ring
    rw [hcast_q]
    dsimp only [qK] at hpow_split hpow_m ⊢
    rw [hpow_m, hpow_split]; ring
  · intro c hc t ht w
    have hBw : ∀ u : Fin d → K,
        QuadraticMap.polarBilin Q (LB u) w = 0 ↔ u ⟨1, by omega⟩ = -c * u ⟨0, by omega⟩ := fun u => by
      dsimp only [w]; rw [hB_u, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff,
          show 2 * (m₀ - 1) ≠ 0 by omega, show 2 * (m₀ - 1) ≠ 1 by omega,
          show 2 * (m₀ - 1) + 1 ≠ 0 by omega, show 2 * (m₀ - 1) + 1 ≠ 1 by omega,
          show (0 + 1 : ℕ) ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero, zero_ne_one, mul_one]
        exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      · intro r _ hr; have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
        simp [Fin.ext_iff, show 2 * r.1 ≠ 0 by omega, show 2 * r.1 ≠ 1 by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    let toTriple : V → (K × (K × K)) × (Fin (m₀ - 2) → K × K) := fun v =>
      let u := LB.symm v
      ((u ⟨0, by omega⟩, (u ⟨2 * (m₀ - 1), by omega⟩, u ⟨2 * (m₀ - 1) + 1, by omega⟩)),
       fun r => (u ⟨2 * (r.1 + 1), by omega⟩, u ⟨2 * (r.1 + 1) + 1, by omega⟩))
    let fromTriple : (K × (K × K)) × (Fin (m₀ - 2) → K × K) → V := fun p =>
      LB fun i =>
        if hi0 : i.1 = 0 then p.1.1
        else if hi1 : i.1 = 1 then -c * p.1.1
        else if him0 : i.1 = 2 * (m₀ - 1) then p.1.2.1
        else if him1 : i.1 = 2 * (m₀ - 1) + 1 then p.1.2.2
        else if i.1 % 2 = 0 then (p.2 ⟨i.1 / 2 - 1, by omega⟩).1
        else (p.2 ⟨i.1 / 2 - 1, by omega⟩).2
    have hsum_fn : ∀ fn : Fin d → K,
        (∑ r : Fin (m₀ - 1), fn ⟨2 * r.1, by omega⟩ * fn ⟨2 * r.1 + 1, by omega⟩) =
        fn ⟨0, by omega⟩ * fn ⟨1, by omega⟩ +
        ∑ r : Fin (m₀ - 2), fn ⟨2 * (r.1 + 1), by omega⟩ * fn ⟨2 * (r.1 + 1) + 1, by omega⟩ := fun fn => by
      rw [← Equiv.sum_comp (finCongr hm1_eq).symm, Fin.sum_univ_succ]
      congr 1
    have hcard_eq : (Finset.univ.filter (fun v : V => QuadraticMap.polarBilin Q v w = 0 ∧ Q v = t)).card =
        ∑ uaz : K × (K × K), (Finset.univ.filter (fun rest : Fin (m₀ - 2) → K × K =>
          (∑ r : Fin (m₀ - 2), (rest r).1 * (rest r).2) =
            t + c * uaz.1 * uaz.1 - q0 * uaz.2.1 * uaz.2.1 - q1 * uaz.2.2 * uaz.2.2)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun v _ => ⟨(toTriple v).1, (toTriple v).2⟩) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvB, hvQ⟩ := (Finset.mem_filter.1 hv).2
        have hu1 := (hBw (LB.symm v)).1 (by rw [LB.apply_symm_apply]; exact hvB)
        have hQv := hQ_u (LB.symm v); rw [LB.apply_symm_apply, hvQ] at hQv
        rw [hsum_fn, hu1] at hQv
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, toTriple]
        linear_combination -hQv
      · intro v₁ hv₁ v₂ hv₂ h
        have hu1 := (hBw _).1 (by rw [LB.apply_symm_apply]; exact (Finset.mem_filter.1 hv₁).2.1)
        have hu2 := (hBw _).1 (by rw [LB.apply_symm_apply]; exact (Finset.mem_filter.1 hv₂).2.1)
        have h1 : (toTriple v₁).1 = (toTriple v₂).1 := Sigma.ext_iff.1 h |>.1
        have h2 : (toTriple v₁).2 = (toTriple v₂).2 := eq_of_heq (Sigma.ext_iff.1 h).2
        apply LB.symm.injective; ext i
        by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact congrArg Prod.fst h1
        · by_cases hi1 : i.1 = 1
          · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, hu1, hu2,
              congrArg (fun x => -c * x) (congrArg Prod.fst h1)]
          · by_cases him0 : i.1 = 2 * (m₀ - 1)
            · rw [show i = ⟨2 * (m₀ - 1), by omega⟩ from Fin.ext him0]
              exact congrArg (Prod.fst ∘ Prod.snd) h1
            · by_cases him1 : i.1 = 2 * (m₀ - 1) + 1
              · rw [show i = ⟨2 * (m₀ - 1) + 1, by omega⟩ from Fin.ext him1]
                exact congrArg (Prod.snd ∘ Prod.snd) h1
              · have hrest := congrFun h2 ⟨i.1 / 2 - 1, by omega⟩
                by_cases hev : i.1 % 2 = 0
                · have := congrArg Prod.fst hrest; dsimp only [toTriple] at this
                  rwa [show (⟨2 * (i.1 / 2 - 1 + 1), _⟩ : Fin d) = i from Fin.ext (by dsimp; omega)] at this
                · have := congrArg Prod.snd hrest; dsimp only [toTriple] at this
                  rwa [show (⟨2 * (i.1 / 2 - 1 + 1) + 1, _⟩ : Fin d) = i from Fin.ext (by dsimp; omega)] at this
      · rintro ⟨uaz, rest⟩ hrest
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hrest
        refine ⟨fromTriple (uaz, rest), ?_, ?_⟩
        · have hB_eq : QuadraticMap.polarBilin Q (fromTriple (uaz, rest)) w = 0 := by
            dsimp only [fromTriple]; rw [hBw]; dsimp only
            rw [dite_eq_right (by decide : ¬ (1 : ℕ) = 0), dite_eq_left (rfl : (1 : ℕ) = 1),
              dite_eq_left (rfl : (0 : ℕ) = 0)]
          have hQ_eq : Q (fromTriple (uaz, rest)) = t := by
            let fn : Fin d → K := fun i =>
              if hi0 : i.1 = 0 then uaz.1
              else if hi1 : i.1 = 1 then -c * uaz.1
              else if him0 : i.1 = 2 * (m₀ - 1) then uaz.2.1
              else if him1 : i.1 = 2 * (m₀ - 1) + 1 then uaz.2.2
              else if i.1 % 2 = 0 then (rest ⟨i.1 / 2 - 1, by omega⟩).1
              else (rest ⟨i.1 / 2 - 1, by omega⟩).2
            change Q (LB fn) = t; rw [hQ_u, hsum_fn]
            have h0term : fn ⟨0, by omega⟩ * fn ⟨1, by omega⟩ = uaz.1 * (-c * uaz.1) := by
              dsimp only [fn]; rw [dite_eq_left rfl, dite_eq_right (by omega), dite_eq_left rfl]
            have hm0v : fn ⟨2 * (m₀ - 1), by omega⟩ = uaz.2.1 := by
              dsimp only [fn]
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
            have hm1v : fn ⟨2 * (m₀ - 1) + 1, by omega⟩ = uaz.2.2 := by
              dsimp only [fn]
              rw [dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_left rfl]
            have hrest_sum : (∑ r : Fin (m₀ - 2), fn ⟨2 * (r.1 + 1), by omega⟩ * fn ⟨2 * (r.1 + 1) + 1, by omega⟩) =
                ∑ r : Fin (m₀ - 2), (rest r).1 * (rest r).2 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have h0a : ¬ (2 * (r.1 + 1) = 0) := by omega
              have h1a : ¬ (2 * (r.1 + 1) = 1) := by omega
              have h2a : ¬ (2 * (r.1 + 1) = 2 * (m₀ - 1)) := by omega
              have h3a : ¬ (2 * (r.1 + 1) = 2 * (m₀ - 1) + 1) := by omega
              have h4a : (2 * (r.1 + 1)) % 2 = 0 := by omega
              have h0b : ¬ (2 * (r.1 + 1) + 1 = 0) := by omega
              have h1b : ¬ (2 * (r.1 + 1) + 1 = 1) := by omega
              have h2b : ¬ (2 * (r.1 + 1) + 1 = 2 * (m₀ - 1)) := by omega
              have h3b : ¬ (2 * (r.1 + 1) + 1 = 2 * (m₀ - 1) + 1) := by omega
              have h4b : ¬ ((2 * (r.1 + 1) + 1) % 2 = 0) := by omega
              dsimp only [fn]
              rw [dite_eq_right h0a, dite_eq_right h1a, dite_eq_right h2a, dite_eq_right h3a, ite_eq_left h4a,
                dite_eq_right h0b, dite_eq_right h1b, dite_eq_right h2b, dite_eq_right h3b, ite_eq_right h4b]
              exact congrArg₂ (· * ·)
                (congrArg (fun k => (rest k).1) (Fin.ext (by dsimp; omega)))
                (congrArg (fun k => (rest k).2) (Fin.ext (by dsimp; omega)))
            rw [h0term, hm0v, hm1v, hrest_sum, hrest]; ring
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hB_eq, hQ_eq⟩
        · ext
          · dsimp only [toTriple, fromTriple]; rw [LB.symm_apply_apply]; exact dite_eq_left rfl
          · dsimp only [toTriple, fromTriple]; rw [LB.symm_apply_apply]
            dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
          · dsimp only [toTriple, fromTriple]; rw [LB.symm_apply_apply]
            dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left rfl]
          · refine heq_of_eq (funext fun r => ?_)
            dsimp only [toTriple, fromTriple]; rw [LB.symm_apply_apply]
            have h0a : ¬ (2 * (r.1 + 1) = 0) := by omega
            have h1a : ¬ (2 * (r.1 + 1) = 1) := by omega
            have h2a : ¬ (2 * (r.1 + 1) = 2 * (m₀ - 1)) := by omega
            have h3a : ¬ (2 * (r.1 + 1) = 2 * (m₀ - 1) + 1) := by omega
            have h4a : (2 * (r.1 + 1)) % 2 = 0 := by omega
            have h0b : ¬ (2 * (r.1 + 1) + 1 = 0) := by omega
            have h1b : ¬ (2 * (r.1 + 1) + 1 = 1) := by omega
            have h2b : ¬ (2 * (r.1 + 1) + 1 = 2 * (m₀ - 1)) := by omega
            have h3b : ¬ (2 * (r.1 + 1) + 1 = 2 * (m₀ - 1) + 1) := by omega
            have h4b : ¬ ((2 * (r.1 + 1) + 1) % 2 = 0) := by omega
            dsimp only
            rw [dite_eq_right h0a, dite_eq_right h1a, dite_eq_right h2a, dite_eq_right h3a, ite_eq_left h4a,
              dite_eq_right h0b, dite_eq_right h1b, dite_eq_right h2b, dite_eq_right h3b, ite_eq_right h4b]
            exact Prod.ext
              (congrArg (fun k => (rest k).1) (Fin.ext (by dsimp; omega)))
              (congrArg (fun k => (rest k).2) (Fin.ext (by dsimp; omega)))
    rw [hcard_eq, Nat.cast_sum]
    have hconst : ∀ uaz : K × (K × K),
        ((Finset.univ.filter (fun rest : Fin (m₀ - 2) → K × K =>
          (∑ r : Fin (m₀ - 2), (rest r).1 * (rest r).2) =
            t + c * uaz.1 * uaz.1 - q0 * uaz.2.1 * uaz.2.1 - q1 * uaz.2.2 * uaz.2.2)).card : ℤ) =
        (qK : ℤ) ^ (m₀ - 3) *
          ((qK : ℤ) ^ (m₀ - 2) +
            if q0 * uaz.2.1 * uaz.2.1 + q1 * uaz.2.2 * uaz.2.2 = t + c * uaz.1 * uaz.1
            then (qK : ℤ) - 1 else -1) := fun uaz => by
      have heq_m2 : (Finset.univ.filter (fun rest : Fin (m₀ - 2) → K × K =>
          (∑ r : Fin (m₀ - 2), (rest r).1 * (rest r).2) =
            t + c * uaz.1 * uaz.1 - q0 * uaz.2.1 * uaz.2.1 - q1 * uaz.2.2 * uaz.2.2)).card =
          (Finset.univ.filter (fun rest : Fin ((m₀ - 3) + 1) → K × K =>
          (∑ r : Fin ((m₀ - 3) + 1), (rest r).1 * (rest r).2) =
            t + c * uaz.1 * uaz.1 - q0 * uaz.2.1 * uaz.2.1 - q1 * uaz.2.2 * uaz.2.2)).card :=
        Finset.card_bij (fun r _ => r ∘ (finCongr hm2_eq).symm)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
            rwa [Equiv.sum_comp (finCongr hm2_eq).symm (fun i => (r i).1 * (r i).2)])
          (fun _ _ _ _ h => funext fun i => by simpa using congrFun h (finCongr hm2_eq i))
          (fun r hr => ⟨r ∘ finCongr hm2_eq, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
            rwa [Equiv.sum_comp (finCongr hm2_eq) (fun i => (r i).1 * (r i).2)],
            funext fun i => by simp⟩)
      rw [heq_m2]
      have hiff : t + c * uaz.1 * uaz.1 - q0 * uaz.2.1 * uaz.2.1 - q1 * uaz.2.2 * uaz.2.2 = 0 ↔
          q0 * uaz.2.1 * uaz.2.1 + q1 * uaz.2.2 * uaz.2.2 = t + c * uaz.1 * uaz.1 :=
        ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
      dsimp only [qK]
      rw [hypQuadSum_card (m₀ - 3) (t + c * uaz.1 * uaz.1 - q0 * uaz.2.1 * uaz.2.1 - q1 * uaz.2.2 * uaz.2.2),
        show m₀ - 3 + 1 = m₀ - 2 from by omega, hiff]
    rw [Finset.sum_congr rfl fun uaz _ => hconst uaz,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun uaz : K × (K × K) => q0 * uaz.2.1 * uaz.2.1 + q1 * uaz.2.2 * uaz.2.2 = t + c * uaz.1 * uaz.1)]
    rw [Finset.sum_congr rfl (fun _ hu => by rw [ite_eq_left (Finset.mem_filter.1 hu).2]), Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun _ hu => by rw [ite_eq_right (Finset.mem_filter.1 hu).2]), Finset.sum_const, nsmul_eq_mul]
    -- Count solutions in `(u0, az)` to `q0 z0^2 + q1 z1^2 = t + c u0^2`
    have hsol3 : ((Finset.univ.filter (fun uaz : K × (K × K) =>
        q0 * uaz.2.1 * uaz.2.1 + q1 * uaz.2.2 * uaz.2.2 = t + c * uaz.1 * uaz.1)).card : ℤ) =
        (qK : ℤ) ^ 2 + (qK : ℤ) - (if IsSquare (-t / c) then (2 : ℤ) else 0) * (qK : ℤ) := by
      have hfib : (Finset.univ.filter (fun uaz : K × (K × K) =>
          q0 * uaz.2.1 * uaz.2.1 + q1 * uaz.2.2 * uaz.2.2 = t + c * uaz.1 * uaz.1)).card =
          ∑ u0 : K, (Finset.univ.filter (fun az : K × K =>
            q0 * az.1 * az.1 + q1 * az.2 * az.2 = t + c * u0 * u0)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun uaz _ => ⟨uaz.1, uaz.2⟩)
          (fun _ h => by simpa using h) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by
            cases h; rfl) (fun ⟨u0, az⟩ h => ⟨(u0, az), by simpa using h, rfl⟩)
      rw [hfib, Nat.cast_sum]
      have hterm : ∀ u0 : K,
          ((Finset.univ.filter (fun az : K × K => q0 * az.1 * az.1 + q1 * az.2 * az.2 = t + c * u0 * u0)).card : ℤ) =
          if (-c) * u0 * u0 = t then 1 else (qK : ℤ) + 1 := fun u0 => by
        rw [aniso2_pair_card hq0 hq1 han (t + c * u0 * u0)]
        have hiff : t + c * u0 * u0 = 0 ↔ (-c) * u0 * u0 = t :=
          ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
        by_cases h0 : (-c) * u0 * u0 = t
        · rw [ite_eq_left (hiff.2 h0), ite_eq_left h0]; rfl
        · rw [ite_eq_right (fun h => h0 (hiff.1 h)), ite_eq_right h0]; push_cast; ring
      rw [Finset.sum_congr rfl fun u0 _ => hterm u0,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u0 : K => (-c) * u0 * u0 = t)]
      rw [Finset.sum_congr rfl (fun _ hu => by rw [ite_eq_left (Finset.mem_filter.1 hu).2]), Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun _ hu => by rw [ite_eq_right (Finset.mem_filter.1 hu).2]), Finset.sum_const, nsmul_eq_mul]
      have hsq_cnt := sq_eq_pair_card h2K (neg_ne_zero.2 hc) t
      rw [ite_eq_right ht, show t / -c = -t / c by ring] at hsq_cnt
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
        (p := fun u0 : K => (-c) * u0 * u0 = t)
      have hcomp : ((Finset.univ.filter (fun u0 : K => ¬ (-c) * u0 * u0 = t)).card : ℤ) =
          (qK : ℤ) - ((Finset.univ.filter (fun u0 : K => (-c) * u0 * u0 = t)).card : ℤ) := by
        change _ = (Fintype.card K : ℤ) - _; rw [Finset.card_univ] at hadd; omega
      rw [hcomp, hsq_cnt]
      by_cases hsq_tc : IsSquare (-t / c)
      · rw [ite_eq_left hsq_tc, ite_eq_left hsq_tc]; push_cast; ring
      · rw [ite_eq_right hsq_tc, ite_eq_right hsq_tc]; push_cast; ring
    have hadd3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (K × (K × K))))
      (p := fun uaz : K × (K × K) => q0 * uaz.2.1 * uaz.2.1 + q1 * uaz.2.2 * uaz.2.2 = t + c * uaz.1 * uaz.1)
    have hprod3 : (Finset.univ (α := K × (K × K))).card = qK * qK * qK := by simp [qK]; ring
    rw [hprod3] at hadd3
    have hcomp3 : ((Finset.univ.filter (fun uaz : K × (K × K) =>
        ¬ q0 * uaz.2.1 * uaz.2.1 + q1 * uaz.2.2 * uaz.2.2 = t + c * uaz.1 * uaz.1)).card : ℤ) =
        (qK : ℤ) ^ 3 - ((Finset.univ.filter (fun uaz : K × (K × K) =>
          q0 * uaz.2.1 * uaz.2.1 + q1 * uaz.2.2 * uaz.2.2 = t + c * uaz.1 * uaz.1)).card : ℤ) := by
      have : ((qK * qK * qK : ℕ) : ℤ) = (qK : ℤ) ^ 3 := by push_cast; ring
      omega
    rw [hcomp3, hsol3]
    have hpow_split1 : (qK : ℤ) ^ (m₀ - 1) = (qK : ℤ) * (qK : ℤ) * (qK : ℤ) ^ (m₀ - 3) := by
      have h1 : (qK : ℤ) ^ (m₀ - 1) = (qK : ℤ) * (qK : ℤ) ^ (m₀ - 2) := by
        conv_lhs => rw [hm1_eq, pow_succ']
      have h2 : (qK : ℤ) ^ (m₀ - 2) = (qK : ℤ) * (qK : ℤ) ^ (m₀ - 3) := by
        conv_lhs => rw [hm2_eq, pow_succ']
      rw [h1, h2]; ring
    have hpow_split2 : (qK : ℤ) ^ (m₀ - 2) = (qK : ℤ) * (qK : ℤ) ^ (m₀ - 3) := by
      conv_lhs => rw [hm2_eq, pow_succ']
    dsimp only [qK] at hpow_split1 hpow_split2 ⊢
    rw [hpow_split1, hpow_split2]; ring

open Classical in
lemma evenDim_sign_parity_aux (q m₀ : ℕ) (hm₀ : 5 ≤ m₀) (hq_mod : q % 4 = 1 ∨ q % 4 = 3)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hcond : (ε = 1 ∧ (m₀ % 2 = 0 ∨ q % 4 = 1)) ∨ (ε = -1 ∧ m₀ % 2 = 1 ∧ q % 4 = 3))
    {K : Type*} [Field K] [Fintype K] (hcard : Fintype.card K = q) (h2K : (2 : K) ≠ 0)
    (pK : K) (hpK_nsq : ¬ IsSquare pK) (hpK_nz : pK ≠ 0)
    (nP nM w1P w1M w2P w2M x1 y1 x2 y2 : ℕ)
    (hnP : 2 * (nP : ℤ) = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - ε))
    (hnM : 2 * (nM : ℤ) = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - ε))
    (hw1P : 2 * (w1P : ℤ) = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-1 : K) then (2 : ℤ) else 0) - 1)))
    (hw1M : 2 * (w1M : ℤ) = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-pK / 1) then (2 : ℤ) else 0) - 1)))
    (hw2P : 2 * (w2P : ℤ) = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-(1 : K) / pK) then (2 : ℤ) else 0) - 1)))
    (hw2M : 2 * (w2M : ℤ) = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-pK / pK) then (2 : ℤ) else 0) - 1)))
    (hx1 : (nP - (1 + w1P)) % 2 = 0 ∧ x1 = (nP - (1 + w1P)) / 2)
    (hy1 : (nM - w1M) % 2 = 0 ∧ y1 = (nM - w1M) / 2)
    (hx2 : (nP - w2P) % 2 = 0 ∧ x2 = (nP - w2P) / 2)
    (hy2 : (nM - (1 + w2M)) % 2 = 0 ∧ y2 = (nM - (1 + w2M)) / 2)
    (hle1P : 1 + w1P ≤ nP) (hle1M : w1M ≤ nM) (hle2P : w2P ≤ nP) (hle2M : 1 + w2M ≤ nM)
    (hdiv_nsq : IsSquare (-pK / 1) ↔ ¬ IsSquare (-1 : K))
    (hdiv_nsq2 : IsSquare (-(1 : K) / pK) ↔ ¬ IsSquare (-1 : K)) :
    (-1 : ℤˣ) ^ x1 * (-1 : ℤˣ) ^ y1 = -1 ∧
    (-1 : ℤˣ) ^ x2 * (-1 : ℤˣ) ^ y2 = -1 ∧
    (-1 : ℤˣ) ^ x1 ≠ (-1 : ℤˣ) ^ x2 := by
  have hsq_neg1 : IsSquare (-1 : K) ↔ q % 4 = 1 := by
    rw [← hcard]; exact isSquare_neg_one_iff_mod_four h2K
  have hneg_pp : -pK / pK = -1 := by field_simp [hpK_nz]
  have h4x1 : 4 * (x1 : ℤ) = (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) -
      ε * (if IsSquare (-1 : K) then (2 : ℤ) else 0) * (q : ℤ) ^ (m₀ - 1) - 2 := by
    have hz1 : 2 * (x1 : ℕ) = nP - (1 + w1P) := by omega
    have hz2 : (4 * (x1 : ℤ)) = 2 * (nP : ℤ) - 2 - 2 * (w1P : ℤ) := by omega
    have hpow : (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - (q : ℤ) ^ (m₀ - 1)) = (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) := by
      have h2m : (q : ℤ) ^ (2 * m₀ - 2) = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) ^ (m₀ - 1) := by
        rw [← pow_add]; congr 1; omega
      have hm : (q : ℤ) ^ m₀ = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) := by
        have : m₀ = (m₀ - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [h2m, hm]; ring
    rw [hz2, hnP, hw1P]; linear_combination hpow
  have h4y1 : 4 * (y1 : ℤ) = (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) -
      ε * (if IsSquare (-pK / 1) then (2 : ℤ) else 0) * (q : ℤ) ^ (m₀ - 1) := by
    have hz1 : 2 * (y1 : ℕ) = nM - w1M := by omega
    have hz2 : (4 * (y1 : ℤ)) = 2 * (nM : ℤ) - 2 * (w1M : ℤ) := by omega
    have hpow : (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - (q : ℤ) ^ (m₀ - 1)) = (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) := by
      have h2m : (q : ℤ) ^ (2 * m₀ - 2) = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) ^ (m₀ - 1) := by
        rw [← pow_add]; congr 1; omega
      have hm : (q : ℤ) ^ m₀ = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) := by
        have : m₀ = (m₀ - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [h2m, hm]; ring
    rw [hz2, hnM, hw1M]; linear_combination hpow
  have h4x2 : 4 * (x2 : ℤ) = (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) -
      ε * (if IsSquare (-(1 : K) / pK) then (2 : ℤ) else 0) * (q : ℤ) ^ (m₀ - 1) := by
    have hz1 : 2 * (x2 : ℕ) = nP - w2P := by omega
    have hz2 : (4 * (x2 : ℤ)) = 2 * (nP : ℤ) - 2 * (w2P : ℤ) := by omega
    have hpow : (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - (q : ℤ) ^ (m₀ - 1)) = (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) := by
      have h2m : (q : ℤ) ^ (2 * m₀ - 2) = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) ^ (m₀ - 1) := by
        rw [← pow_add]; congr 1; omega
      have hm : (q : ℤ) ^ m₀ = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) := by
        have : m₀ = (m₀ - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [h2m, hm]; ring
    rw [hz2, hnP, hw2P]; linear_combination hpow
  have h4y2 : 4 * (y2 : ℤ) = (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) -
      ε * (if IsSquare (-1 : K) then (2 : ℤ) else 0) * (q : ℤ) ^ (m₀ - 1) - 2 := by
    have hz1 : 2 * (y2 : ℕ) = nM - (1 + w2M) := by omega
    have hz2 : (4 * (y2 : ℤ)) = 2 * (nM : ℤ) - 2 - 2 * (w2M : ℤ) := by omega
    have hpow : (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - (q : ℤ) ^ (m₀ - 1)) = (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) := by
      have h2m : (q : ℤ) ^ (2 * m₀ - 2) = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) ^ (m₀ - 1) := by
        rw [← pow_add]; congr 1; omega
      have hm : (q : ℤ) ^ m₀ = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) := by
        have : m₀ = (m₀ - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [h2m, hm]; ring
    rw [hz2, hnM, hw2M, hneg_pp]; linear_combination hpow
  have hq2_8 : ((q : ℤ) * (q : ℤ)) % 8 = 1 := by
    have hq8 : (q : ℤ) % 8 = 1 ∨ (q : ℤ) % 8 = 3 ∨ (q : ℤ) % 8 = 5 ∨ (q : ℤ) % 8 = 7 := by omega
    rcases hq8 with h | h | h | h <;>
      calc ((q : ℤ) * (q : ℤ)) % 8 = (((q : ℤ) % 8) * ((q : ℤ) % 8)) % 8 := Int.mul_emod _ _ _
        _ = 1 := by rw [h]; norm_num
  have hpow_even_8 : ∀ k : ℕ, ((q : ℤ) ^ (2 * k)) % 8 = 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two, Int.mul_emod, ih, hq2_8]
      norm_num
  have hpow_even_4 : ∀ k : ℕ, ((q : ℤ) ^ (2 * k)) % 4 = 1 := fun k => by
    have := hpow_even_8 k; omega
  have hq_2m2 : ((q : ℤ) ^ (2 * m₀ - 2)) % 8 = 1 := by
    rw [show 2 * m₀ - 2 = 2 * (m₀ - 1) by omega]; exact hpow_even_8 (m₀ - 1)
  have hq_m1_4 : (q : ℤ) ^ (m₀ - 1) % 4 = if q % 4 = 1 ∨ m₀ % 2 = 1 then 1 else 3 := by
    by_cases hm_odd : m₀ % 2 = 1
    · have : (q : ℤ) ^ (m₀ - 1) % 8 = 1 := by
        rw [show m₀ - 1 = 2 * ((m₀ - 1) / 2) by omega]; exact hpow_even_8 ((m₀ - 1) / 2)
      rw [ite_eq_left (Or.inr hm_odd)]; omega
    · have hm_even : m₀ % 2 = 0 := by omega
      have hsplit : m₀ - 1 = 2 * ((m₀ - 2) / 2) + 1 := by omega
      rw [hsplit, pow_add, pow_one, Int.mul_emod, hpow_even_4 ((m₀ - 2) / 2)]
      rcases hq_mod with hq1 | hq3
      · rw [ite_eq_left (Or.inl hq1)]; omega
      · rw [ite_eq_right (by omega)]; omega
  have hsum_k : (if IsSquare (-1 : K) then (2 : ℤ) else 0) +
      (if IsSquare (-pK / 1) then (2 : ℤ) else 0) = 2 := by
    by_cases h1 : IsSquare (-1 : K)
    · rw [ite_eq_left h1, ite_eq_right (fun h => (hdiv_nsq.1 h) h1)]; norm_num
    · rw [ite_eq_right h1, ite_eq_left (hdiv_nsq.2 h1)]; norm_num
  have hdiff_k : (if IsSquare (-(1 : K) / pK) then (2 : ℤ) else 0) -
      (if IsSquare (-1 : K) then (2 : ℤ) else 0) = if q % 4 = 1 then -2 else 2 := by
    by_cases h1 : IsSquare (-1 : K)
    · have hq1 := hsq_neg1.1 h1
      rw [ite_eq_left hq1, ite_eq_left h1, ite_eq_right (fun h => (hdiv_nsq2.1 h) h1)]; norm_num
    · have hq3 : q % 4 ≠ 1 := fun h => h1 (hsq_neg1.2 h)
      rw [ite_eq_right hq3, ite_eq_right h1, ite_eq_left (hdiv_nsq2.2 h1)]; norm_num
  have hsum_k2 : (if IsSquare (-(1 : K) / pK) then (2 : ℤ) else 0) +
      (if IsSquare (-1 : K) then (2 : ℤ) else 0) = 2 := by
    by_cases h1 : IsSquare (-1 : K)
    · rw [ite_eq_left h1, ite_eq_right (fun h => (hdiv_nsq2.1 h) h1)]; norm_num
    · rw [ite_eq_right h1, ite_eq_left (hdiv_nsq2.2 h1)]; norm_num
  have hcore_mod4 : ((q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) - ε * (q : ℤ) ^ (m₀ - 1) - 1) % 4 = 2 := by
    have h2m2_4 : ((q : ℤ) ^ (2 * m₀ - 2)) % 4 = 1 := by omega
    have hmod_step : ∀ a b c : ℤ,
        (a * b - c - 1) % 4 = ((a % 4) * (b % 4) - (c % 4) - 1) % 4 := fun a b c => by
      simp only [Int.sub_emod, Int.mul_emod, Int.emod_emod]
    rw [hmod_step, h2m2_4]
    rcases hcond with ⟨rfl, hm_even | hq1⟩ | ⟨rfl, hm_odd, hq3⟩
    · by_cases hq1 : q % 4 = 1
      · have hm1_4 : (q : ℤ) ^ (m₀ - 1) % 4 = 1 := by rw [hq_m1_4, ite_eq_left (Or.inl hq1)]
        have hq_4 : (q : ℤ) % 4 = 1 := by omega
        have hqm1_4 : ((q : ℤ) - 1) % 4 = 0 := by omega
        have hεm1_4 : ((1 : ℤ) * (q : ℤ) ^ (m₀ - 1)) % 4 = 1 := by rw [one_mul, hm1_4]
        rw [hqm1_4, hεm1_4]; norm_num
      · have hq3 : q % 4 = 3 := by omega
        have hm1_4 : (q : ℤ) ^ (m₀ - 1) % 4 = 3 := by rw [hq_m1_4, ite_eq_right (by omega)]
        have hqm1_4 : ((q : ℤ) - 1) % 4 = 2 := by omega
        have hεm1_4 : ((1 : ℤ) * (q : ℤ) ^ (m₀ - 1)) % 4 = 3 := by rw [one_mul, hm1_4]
        rw [hqm1_4, hεm1_4]; norm_num
    · have hm1_4 : (q : ℤ) ^ (m₀ - 1) % 4 = 1 := by rw [hq_m1_4, ite_eq_left (Or.inl hq1)]
      have hqm1_4 : ((q : ℤ) - 1) % 4 = 0 := by omega
      have hεm1_4 : ((1 : ℤ) * (q : ℤ) ^ (m₀ - 1)) % 4 = 1 := by rw [one_mul, hm1_4]
      rw [hqm1_4, hεm1_4]; norm_num
    · have hm1_4 : (q : ℤ) ^ (m₀ - 1) % 4 = 1 := by rw [hq_m1_4, ite_eq_left (Or.inr hm_odd)]
      have hqm1_4 : ((q : ℤ) - 1) % 4 = 2 := by omega
      have hεm1_4 : ((-1 : ℤ) * (q : ℤ) ^ (m₀ - 1)) % 4 = 3 := by
        have hqm1_eq : (q : ℤ) ^ (m₀ - 1) = 4 * ((q : ℤ) ^ (m₀ - 1) / 4) + 1 := by omega
        rw [hqm1_eq]; omega
      rw [hqm1_4, hεm1_4]; norm_num
  have h4_12 : (4 * ((x1 : ℤ) + y1)) % 8 = 4 ∧ (4 * ((x2 : ℤ) + y2)) % 8 = 4 := by
    have hsum1 : 4 * ((x1 : ℤ) + y1) =
        2 * ((q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) - ε * (q : ℤ) ^ (m₀ - 1) - 1) := by
      have hfac : (ε * (if IsSquare (-1 : K) then (2 : ℤ) else 0)) * (q : ℤ) ^ (m₀ - 1) +
          (ε * (if IsSquare (-pK / 1) then (2 : ℤ) else 0)) * (q : ℤ) ^ (m₀ - 1) =
          ε * (q : ℤ) ^ (m₀ - 1) * ((if IsSquare (-1 : K) then (2 : ℤ) else 0) +
            (if IsSquare (-pK / 1) then (2 : ℤ) else 0)) := by ring
      rw [hsum_k] at hfac
      linear_combination h4x1 + h4y1 - hfac
    have hsum2 : 4 * ((x2 : ℤ) + y2) =
        2 * ((q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) - ε * (q : ℤ) ^ (m₀ - 1) - 1) := by
      have hfac : (ε * (if IsSquare (-(1 : K) / pK) then (2 : ℤ) else 0)) * (q : ℤ) ^ (m₀ - 1) +
          (ε * (if IsSquare (-1 : K) then (2 : ℤ) else 0)) * (q : ℤ) ^ (m₀ - 1) =
          ε * (q : ℤ) ^ (m₀ - 1) * ((if IsSquare (-(1 : K) / pK) then (2 : ℤ) else 0) +
            (if IsSquare (-1 : K) then (2 : ℤ) else 0)) := by ring
      rw [hsum_k2] at hfac
      linear_combination h4x2 + h4y2 - hfac
    rw [hsum1, hsum2]; constructor <;> omega
  have h4_diff : (4 * ((x1 : ℤ) - x2)) % 8 = 4 := by
    have hdiff_eq : 4 * ((x1 : ℤ) - x2) =
        ε * (q : ℤ) ^ (m₀ - 1) * (if q % 4 = 1 then -2 else 2) - 2 := by
      have hfac : (ε * (if IsSquare (-(1 : K) / pK) then (2 : ℤ) else 0)) * (q : ℤ) ^ (m₀ - 1) -
          (ε * (if IsSquare (-1 : K) then (2 : ℤ) else 0)) * (q : ℤ) ^ (m₀ - 1) =
          ε * (q : ℤ) ^ (m₀ - 1) * ((if IsSquare (-(1 : K) / pK) then (2 : ℤ) else 0) -
            (if IsSquare (-1 : K) then (2 : ℤ) else 0)) := by ring
      rw [hdiff_k] at hfac
      linear_combination h4x1 - h4x2 + hfac
    rw [hdiff_eq]
    rcases hcond with ⟨rfl, hm_even | hq1⟩ | ⟨rfl, hm_odd, hq3⟩
    · by_cases hq1 : q % 4 = 1
      · have hm1_4 : (q : ℤ) ^ (m₀ - 1) % 4 = 1 := by rw [hq_m1_4, ite_eq_left (Or.inl hq1)]
        rw [ite_eq_left hq1]; omega
      · have hq3 : q % 4 = 3 := by omega
        have hm1_4 : (q : ℤ) ^ (m₀ - 1) % 4 = 3 := by rw [hq_m1_4, ite_eq_right (by omega)]
        rw [ite_eq_right hq1]; omega
    · have hm1_4 : (q : ℤ) ^ (m₀ - 1) % 4 = 1 := by rw [hq_m1_4, ite_eq_left (Or.inl hq1)]
      rw [ite_eq_left hq1]; omega
    · have hm1_4 : (q : ℤ) ^ (m₀ - 1) % 4 = 1 := by rw [hq_m1_4, ite_eq_left (Or.inr hm_odd)]
      rw [ite_eq_right (by omega : ¬ q % 4 = 1)]; omega
  have hodd1 : Odd (x1 + y1) := by rw [Nat.odd_iff]; omega
  have hodd2 : Odd (x2 + y2) := by rw [Nat.odd_iff]; omega
  have hpar_diff : x1 % 2 ≠ x2 % 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_add]; exact hodd1.neg_one_pow
  · rw [← pow_add]; exact hodd2.neg_one_pow
  · intro heq
    have hpar_eq : ∀ a b : ℕ, (-1 : ℤ) ^ a = (-1 : ℤ) ^ b → a % 2 = b % 2 := fun a b h => by
      rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
      · have ha0 := Nat.even_iff.1 ha; have hb0 := Nat.even_iff.1 hb; omega
      · simp [ha.neg_one_pow, hb.neg_one_pow] at h
      · simp [ha.neg_one_pow, hb.neg_one_pow] at h
      · have ha1 := Nat.odd_iff.1 ha; have hb1 := Nat.odd_iff.1 hb; omega
    exact hpar_diff (hpar_eq x1 x2 (by simpa using congrArg Units.val heq))

open Classical in
lemma evenDim_plus_counts_aux {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2K : (2 : K) ≠ 0) (m₀ : ℕ) (hm₀ : 5 ≤ m₀) (d : ℕ) (hd_eq : d = 2 * m₀)
    (Q : QuadraticForm K (Fin d → K))
    (LB : (Fin d → K) ≃ₗ[K] (Fin d → K))
    (hQ_u : ∀ u : Fin d → K, Q (LB u) = ∑ r : Fin m₀, u ⟨2 * r.1, by omega⟩ * u ⟨2 * r.1 + 1, by omega⟩)
    (hB_u : ∀ u v : Fin d → K, QuadraticMap.polarBilin Q (LB u) (LB v) =
      ∑ r : Fin m₀, (u ⟨2 * r.1, by omega⟩ * v ⟨2 * r.1 + 1, by omega⟩ +
        u ⟨2 * r.1 + 1, by omega⟩ * v ⟨2 * r.1, by omega⟩)) :
    (∀ t : K, t ≠ 0 →
      ((Finset.univ.filter (fun v : Fin d → K => Q v = t)).card : ℤ) =
        (Fintype.card K : ℤ) ^ (m₀ - 1) * ((Fintype.card K : ℤ) ^ m₀ - 1)) ∧
    (∀ c : K, c ≠ 0 → ∀ t : K, t ≠ 0 →
      let w := LB (Pi.single ⟨0, by omega⟩ (1 : K) + c • Pi.single ⟨1, by omega⟩ (1 : K))
      ((Finset.univ.filter (fun v : Fin d → K => QuadraticMap.polarBilin Q v w = 0 ∧ Q v = t)).card : ℤ) =
        (Fintype.card K : ℤ) ^ (m₀ - 1) *
          ((Fintype.card K : ℤ) ^ (m₀ - 1) + ((if IsSquare (-t / c) then (2 : ℤ) else 0) - 1))) := by
  classical
  let V := Fin d → K
  let qK := Fintype.card K
  have hq2 : 2 ≤ qK := Fintype.one_lt_card
  have hm1_eq : m₀ - 1 = (m₀ - 2) + 1 := by omega
  constructor
  · intro t ht
    let e : V ≃ (Fin ((m₀ - 1) + 1) → K × K) :=
      { toFun := fun v r => (LB.symm v ⟨2 * r.1, by omega⟩, LB.symm v ⟨2 * r.1 + 1, by omega⟩)
        invFun := fun p => LB fun i =>
          if h : i.1 % 2 = 0 then (p ⟨i.1 / 2, by omega⟩).1 else (p ⟨i.1 / 2, by omega⟩).2
        left_inv := fun v => by
          apply LB.symm.injective; rw [LB.symm_apply_apply]; ext i
          by_cases hev : i.1 % 2 = 0
          · rw [dite_eq_left hev]; exact congrArg (LB.symm v) (Fin.ext (by dsimp; omega))
          · rw [dite_eq_right hev]; exact congrArg (LB.symm v) (Fin.ext (by dsimp; omega))
        right_inv := fun p => funext fun r => by
          dsimp only
          rw [LB.symm_apply_apply]
          have h0 : (2 * r.1) % 2 = 0 := by omega
          have h1 : ¬ (2 * r.1 + 1) % 2 = 0 := by omega
          rw [dite_eq_left h0, dite_eq_right h1]
          exact Prod.ext
            (congrArg (fun k => (p k).1) (Fin.ext (by dsimp; omega)))
            (congrArg (fun k => (p k).2) (Fin.ext (by dsimp; omega))) }
    have hbij : (Finset.univ.filter (fun v : V => Q v = t)).card =
        (Finset.univ.filter (fun p : Fin ((m₀ - 1) + 1) → K × K =>
          (∑ r, (p r).1 * (p r).2) = t)).card := by
      refine Finset.card_bij (fun v _ => e v) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hQv := hQ_u (LB.symm v); rw [LB.apply_symm_apply, hv] at hQv
        change (∑ r : Fin ((m₀ - 1) + 1),
          LB.symm v ⟨2 * r.1, by omega⟩ * LB.symm v ⟨2 * r.1 + 1, by omega⟩) = t
        rw [← Equiv.sum_comp (finCongr (show m₀ = (m₀ - 1) + 1 by omega))
          (fun r : Fin ((m₀ - 1) + 1) => LB.symm v ⟨2 * r.1, by omega⟩ * LB.symm v ⟨2 * r.1 + 1, by omega⟩)]
        exact (hQv.trans (Finset.sum_congr rfl fun _ _ => rfl)).symm
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hp, show e.symm p = LB _ from rfl, hQ_u]
        rw [← Equiv.sum_comp (finCongr (show m₀ = (m₀ - 1) + 1 by omega)).symm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h0 : (2 * ((finCongr (show m₀ = (m₀ - 1) + 1 by omega)).symm r).1) % 2 = 0 := by omega
        have h1 : ¬ (2 * ((finCongr (show m₀ = (m₀ - 1) + 1 by omega)).symm r).1 + 1) % 2 = 0 := by omega
        dsimp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk]
        rw [dite_eq_left h0, dite_eq_right h1]
        exact congrArg₂ (· * ·)
          (congrArg (fun k => (p k).1) (Fin.ext (by dsimp; omega)))
          (congrArg (fun k => (p k).2) (Fin.ext (by dsimp; omega)))
    rw [hbij, hypQuadSum_card (m₀ - 1) t, ite_eq_right ht, show m₀ - 1 + 1 = m₀ by omega]; rfl
  · intro c hc t ht w
    have hBw : ∀ u : Fin d → K, QuadraticMap.polarBilin Q (LB u) w = 0 ↔
        u ⟨1, by omega⟩ = -c * u ⟨0, by omega⟩ := fun u => by
      dsimp only [w]; rw [hB_u, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff,
          show (0 + 1 : ℕ) ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero, zero_ne_one, mul_one]
        exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      · intro r _ hr; have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
        simp [Fin.ext_iff, show 2 * r.1 ≠ 0 by omega, show 2 * r.1 ≠ 1 by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    let toPair : V → K × (Fin (m₀ - 1) → K × K) := fun v =>
      let u := LB.symm v
      (u ⟨0, by omega⟩, fun r => (u ⟨2 * (r.1 + 1), by omega⟩, u ⟨2 * (r.1 + 1) + 1, by omega⟩))
    let fromPair : K × (Fin (m₀ - 1) → K × K) → V := fun p =>
      LB fun i =>
        if hi0 : i.1 = 0 then p.1
        else if hi1 : i.1 = 1 then -c * p.1
        else if i.1 % 2 = 0 then (p.2 ⟨i.1 / 2 - 1, by omega⟩).1
        else (p.2 ⟨i.1 / 2 - 1, by omega⟩).2
    have hsum_fn : ∀ fn : Fin d → K,
        (∑ r : Fin m₀, fn ⟨2 * r.1, by omega⟩ * fn ⟨2 * r.1 + 1, by omega⟩) =
        fn ⟨0, by omega⟩ * fn ⟨1, by omega⟩ +
        ∑ r : Fin (m₀ - 1), fn ⟨2 * (r.1 + 1), by omega⟩ * fn ⟨2 * (r.1 + 1) + 1, by omega⟩ := fun fn => by
      rw [← Equiv.sum_comp (finCongr (show m₀ = (m₀ - 1) + 1 by omega)).symm, Fin.sum_univ_succ]; rfl
    have hcard_eq : (Finset.univ.filter (fun v : V => QuadraticMap.polarBilin Q v w = 0 ∧ Q v = t)).card =
        ∑ u0 : K, (Finset.univ.filter (fun rest : Fin (m₀ - 1) → K × K =>
          (∑ r : Fin (m₀ - 1), (rest r).1 * (rest r).2) = t + c * u0 * u0)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun v _ => ⟨(toPair v).1, (toPair v).2⟩) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvB, hvQ⟩ := (Finset.mem_filter.1 hv).2
        have hu1 := (hBw (LB.symm v)).1 (by rw [LB.apply_symm_apply]; exact hvB)
        have hQv := hQ_u (LB.symm v); rw [LB.apply_symm_apply, hvQ] at hQv
        rw [hsum_fn, hu1] at hQv
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, toPair]
        linear_combination -hQv
      · intro v₁ hv₁ v₂ hv₂ h
        have hu1 := (hBw _).1 (by rw [LB.apply_symm_apply]; exact (Finset.mem_filter.1 hv₁).2.1)
        have hu2 := (hBw _).1 (by rw [LB.apply_symm_apply]; exact (Finset.mem_filter.1 hv₂).2.1)
        have h1 : (toPair v₁).1 = (toPair v₂).1 := Sigma.ext_iff.1 h |>.1
        have h2 : (toPair v₁).2 = (toPair v₂).2 := eq_of_heq (Sigma.ext_iff.1 h).2
        apply LB.symm.injective; ext i
        by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact h1
        · by_cases hi1 : i.1 = 1
          · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, hu1, hu2]
            dsimp only [toPair] at h1
            rw [h1]
          · have hrest := congrFun h2 ⟨i.1 / 2 - 1, by omega⟩
            by_cases hev : i.1 % 2 = 0
            · have := congrArg Prod.fst hrest; dsimp only [toPair] at this
              rwa [show (⟨2 * (i.1 / 2 - 1 + 1), _⟩ : Fin d) = i from Fin.ext (by dsimp; omega)] at this
            · have := congrArg Prod.snd hrest; dsimp only [toPair] at this
              rwa [show (⟨2 * (i.1 / 2 - 1 + 1) + 1, _⟩ : Fin d) = i from Fin.ext (by dsimp; omega)] at this
      · rintro ⟨u0, rest⟩ hrest
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hrest
        refine ⟨fromPair (u0, rest), ?_, ?_⟩
        · have hB_eq : QuadraticMap.polarBilin Q (fromPair (u0, rest)) w = 0 := by
            dsimp only [fromPair]; rw [hBw]; dsimp only
            rw [dite_eq_right (by decide : ¬ (1 : ℕ) = 0), dite_eq_left (rfl : (1 : ℕ) = 1),
              dite_eq_left (rfl : (0 : ℕ) = 0)]
          have hQ_eq : Q (fromPair (u0, rest)) = t := by
            let fn : Fin d → K := fun i =>
              if hi0 : i.1 = 0 then u0
              else if hi1 : i.1 = 1 then -c * u0
              else if i.1 % 2 = 0 then (rest ⟨i.1 / 2 - 1, by omega⟩).1
              else (rest ⟨i.1 / 2 - 1, by omega⟩).2
            change Q (LB fn) = t; rw [hQ_u, hsum_fn]
            have h0term : fn ⟨0, by omega⟩ * fn ⟨1, by omega⟩ = u0 * (-c * u0) := by
              dsimp only [fn]; rw [dite_eq_left rfl, dite_eq_right (by omega), dite_eq_left rfl]
            have hrest_sum : (∑ r : Fin (m₀ - 1), fn ⟨2 * (r.1 + 1), by omega⟩ * fn ⟨2 * (r.1 + 1) + 1, by omega⟩) =
                ∑ r : Fin (m₀ - 1), (rest r).1 * (rest r).2 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have h0a : ¬ (2 * (r.1 + 1) = 0) := by omega
              have h1a : ¬ (2 * (r.1 + 1) = 1) := by omega
              have h2a : (2 * (r.1 + 1)) % 2 = 0 := by omega
              have h0b : ¬ (2 * (r.1 + 1) + 1 = 0) := by omega
              have h1b : ¬ (2 * (r.1 + 1) + 1 = 1) := by omega
              have h2b : ¬ ((2 * (r.1 + 1) + 1) % 2 = 0) := by omega
              dsimp only [fn]
              rw [dite_eq_right h0a, dite_eq_right h1a, ite_eq_left h2a,
                dite_eq_right h0b, dite_eq_right h1b, ite_eq_right h2b]
              exact congrArg₂ (· * ·)
                (congrArg (fun k => (rest k).1) (Fin.ext (by dsimp; omega)))
                (congrArg (fun k => (rest k).2) (Fin.ext (by dsimp; omega)))
            rw [h0term, hrest_sum, hrest]; ring
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hB_eq, hQ_eq⟩
        · ext
          · dsimp only [toPair, fromPair]; rw [LB.symm_apply_apply]; exact dite_eq_left rfl
          · refine heq_of_eq (funext fun r => ?_)
            dsimp only [toPair, fromPair]; rw [LB.symm_apply_apply]
            have h0a : ¬ (2 * (r.1 + 1) = 0) := by omega
            have h1a : ¬ (2 * (r.1 + 1) = 1) := by omega
            have h2a : (2 * (r.1 + 1)) % 2 = 0 := by omega
            have h0b : ¬ (2 * (r.1 + 1) + 1 = 0) := by omega
            have h1b : ¬ (2 * (r.1 + 1) + 1 = 1) := by omega
            have h2b : ¬ ((2 * (r.1 + 1) + 1) % 2 = 0) := by omega
            dsimp only
            rw [dite_eq_right h0a, dite_eq_right h1a, ite_eq_left h2a,
              dite_eq_right h0b, dite_eq_right h1b, ite_eq_right h2b]
            exact Prod.ext
              (congrArg (fun k => (rest k).1) (Fin.ext (by dsimp; omega)))
              (congrArg (fun k => (rest k).2) (Fin.ext (by dsimp; omega)))
    rw [hcard_eq, Nat.cast_sum]
    have hconst : ∀ u0 : K,
        ((Finset.univ.filter (fun rest : Fin (m₀ - 1) → K × K =>
          (∑ r : Fin (m₀ - 1), (rest r).1 * (rest r).2) = t + c * u0 * u0)).card : ℤ) =
        (qK : ℤ) ^ (m₀ - 2) *
          ((qK : ℤ) ^ (m₀ - 1) + if (-c) * u0 * u0 = t then (qK : ℤ) - 1 else -1) := fun u0 => by
      have heq_m1 : (Finset.univ.filter (fun rest : Fin (m₀ - 1) → K × K =>
          (∑ r : Fin (m₀ - 1), (rest r).1 * (rest r).2) = t + c * u0 * u0)).card =
          (Finset.univ.filter (fun rest : Fin ((m₀ - 2) + 1) → K × K =>
          (∑ r : Fin ((m₀ - 2) + 1), (rest r).1 * (rest r).2) = t + c * u0 * u0)).card :=
        Finset.card_bij (fun r _ => r ∘ (finCongr hm1_eq).symm)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
            rwa [Equiv.sum_comp (finCongr hm1_eq).symm (fun i => (r i).1 * (r i).2)])
          (fun _ _ _ _ h => funext fun i => by simpa using congrFun h (finCongr hm1_eq i))
          (fun r hr => ⟨r ∘ finCongr hm1_eq, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
            rwa [Equiv.sum_comp (finCongr hm1_eq) (fun i => (r i).1 * (r i).2)],
            funext fun i => by simp⟩)
      rw [heq_m1]
      have hiff : t + c * u0 * u0 = 0 ↔ (-c) * u0 * u0 = t :=
        ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
      convert hypQuadSum_card (m₀ - 2) (t + c * u0 * u0) using 2 <;>
        simp [qK, show m₀ - 2 + 1 = m₀ - 1 from by omega, hiff]
    rw [Finset.sum_congr rfl fun u0 _ => hconst u0,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u0 : K => (-c) * u0 * u0 = t)]
    rw [Finset.sum_congr rfl (fun _ hu => by rw [ite_eq_left (Finset.mem_filter.1 hu).2]), Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun _ hu => by rw [ite_eq_right (Finset.mem_filter.1 hu).2]), Finset.sum_const, nsmul_eq_mul]
    have hsq_cnt := sq_eq_pair_card h2K (neg_ne_zero.2 hc) t
    rw [ite_eq_right ht, show t / -c = -t / c by ring] at hsq_cnt
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
      (p := fun u0 : K => (-c) * u0 * u0 = t)
    have hcomp : ((Finset.univ.filter (fun u0 : K => ¬ (-c) * u0 * u0 = t)).card : ℤ) =
        (qK : ℤ) - ((Finset.univ.filter (fun u0 : K => (-c) * u0 * u0 = t)).card : ℤ) := by
      change _ = (Fintype.card K : ℤ) - _; rw [Finset.card_univ] at hadd; omega
    rw [hcomp, hsq_cnt]
    have hpow_split : (qK : ℤ) ^ (m₀ - 1) = (qK : ℤ) * (qK : ℤ) ^ (m₀ - 2) := by
      conv_lhs => rw [hm1_eq, pow_succ']
    dsimp only [qK] at hpow_split ⊢
    by_cases hsq_tc : IsSquare (-t / c)
    · rw [ite_eq_left hsq_tc, ite_eq_left hsq_tc]; rw [hpow_split]; ring
    · rw [ite_eq_right hsq_tc, ite_eq_right hsq_tc]; rw [hpow_split]; ring

end EvenDimAux

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

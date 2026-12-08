import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.SepBase

/-!
# Nonempty Hyperbolic Pairs & Pairwise Distinctness (`PhaseC_HA/F3ClBGe2Outer/SepPairs.lean`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section
section SepPairs

variable {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}

/-! ### Section 3: Nonempty Hyperbolic Pairs and `c2OuterSepPairs` Distinctness -/

lemma c2_ofA_joint_inj [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {w₁ w₂ : Fin M.b → Fin (M.p ^ M.dQ)}
    (hw₁ : w₁ ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b)
    (hw₂ : w₂ ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b)
    {u₁ u₂ : Fin M.a₀ → Fin (M.p ^ M.dQ)}
    (hu₁ : ∃ i, u₁ i ≠ C.ops.zero)
    (heq : c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₁ m) (u₁ i)) =
           c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₂ m) (u₂ i))) :
    w₁ = w₂ ∧ u₁ = u₂ := by
  let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
  letI := C.alg
  have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
  have h1_sub : C.ops.one ∈ subElems := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
  have h0_sub : C.ops.zero ∈ subElems := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
  have hw1_all : ∀ m, w₁ m ∈ subElems :=
    let ⟨_, _, _, hm⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w₁).1 hw₁; hm
  have hw2_all : ∀ m, w₂ m ∈ subElems :=
    let ⟨_, _, _, hm⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w₂).1 hw₂; hm
  let wB₁ : Fin M.b → GaloisField M.p M.f₀ := fun m => Classical.choose ((hsub _).1 (hw1_all m))
  let wB₂ : Fin M.b → GaloisField M.p M.f₀ := fun m => Classical.choose ((hsub _).1 (hw2_all m))
  have hwb1 : ∀ m, C.ρ (w₁ m) = @algebraMap _ _ _ _ C.alg (wB₁ m) := fun m =>
    (Classical.choose_spec ((hsub _).1 (hw1_all m))).symm
  have hwb2 : ∀ m, C.ρ (w₂ m) = @algebraMap _ _ _ _ C.alg (wB₂ m) := fun m =>
    (Classical.choose_spec ((hsub _).1 (hw2_all m))).symm
  have ht := congrArg (c2ToTensorQ M) heq
  rw [C.eT_spec.2.2, C.eT_spec.2.2] at ht
  rcases hu₁ with ⟨i₀, hi₀⟩
  have hi₀_ne : C.ρ (u₁ i₀) ≠ 0 := fun h => hi₀ (C.ρ.injective (h.trans C.hT.1.symm))
  have hm_eq : ∀ m, C.ρ (w₁ m) * C.ρ (u₁ i₀) = C.ρ (w₂ m) * C.ρ (u₂ i₀) := fun m => by
    have h := congrArg C.ρ (congrFun (congrFun ht i₀) m)
    rwa [C.hT.2.2.2.2.1, C.hT.2.2.2.2.1] at h
  have hu2_ne : C.ρ (u₂ i₀) ≠ 0 := by
    intro h0
    obtain ⟨j₁, _, hj₁, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w₁).1 hw₁
    have h := hm_eq j₁
    rw [hj₁, C.hT.2.1, one_mul, h0, mul_zero] at h
    exact hi₀_ne h
  let kQ : GaloisField M.p M.dQ := C.ρ (u₂ i₀) * (C.ρ (u₁ i₀))⁻¹
  have hkQ_mem : kQ ∈ Set.range (@algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) _ _ C.alg) := by
    obtain ⟨j₂, _, hj₂, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w₂).1 hw₂
    have h := hm_eq j₂
    rw [hj₂, C.hT.2.1, one_mul] at h
    have hk_eq : C.ρ (w₁ j₂) = kQ := by
      dsimp only [kQ]; rw [← h, mul_assoc, mul_inv_cancel₀ hi₀_ne, mul_one]
    rw [← hk_eq]; exact (hsub _).1 (hw1_all j₂)
  obtain ⟨k₀, hk₀⟩ := hkQ_mem
  have hk₀_ne : k₀ ≠ 0 := fun h =>
    mul_ne_zero hu2_ne (inv_ne_zero hi₀_ne) (by change kQ = 0; rw [← hk₀, h, map_zero])
  let k : (GaloisField M.p M.f₀)ˣ := Units.mk0 k₀ hk₀_ne
  have hwB_eq : wB₁ = (k : GaloisField M.p M.f₀) • wB₂ := funext fun m => by
    apply RingHom.injective (@algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) _ _ C.alg)
    rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hwb1, ← hwb2, Units.val_mk0, hk₀]
    calc C.ρ (w₁ m) = (C.ρ (w₁ m) * C.ρ (u₁ i₀)) * (C.ρ (u₁ i₀))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hi₀_ne, mul_one]
      _ = (C.ρ (w₂ m) * C.ρ (u₂ i₀)) * (C.ρ (u₁ i₀))⁻¹ := by rw [hm_eq m]
      _ = kQ * C.ρ (w₂ m) := by dsimp only [kQ]; ring
  have hw_eq : w₁ = w₂ := c2_normVecsB_uniq C hw₁ hw₂ hwb1 hwb2 hwB_eq
  subst hw_eq
  refine ⟨rfl, ?_⟩
  obtain ⟨j₁, _, hj₁, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w₁).1 hw₁
  exact c2_ofA_inj C ⟨j₁, by rw [hj₁, C.hT.2.1]; exact one_ne_zero⟩ heq

lemma c2_su_norm_trace_surj {p dQ fu : ℕ} [Fact p.Prime] (hdQ : 1 ≤ dQ)
    (hdu : dQ = 2 * fu) (σu : GaloisField p dQ ≃+* GaloisField p dQ)
    (hσ : ∀ x, σu x = x ^ (p ^ fu)) :
    (∀ z : GaloisField p dQ, z ≠ 0 → σu z = z → ∃ x : GaloisField p dQ, x * σu x = z) ∧
    (∀ z : GaloisField p dQ, σu z = z → ∃ x : GaloisField p dQ, x + σu x = z) := by
  classical
  let K := GaloisField p dQ; let q_u := p ^ fu
  haveI : Fintype K := Fintype.ofFinite K
  have hp2 : 2 ≤ p := Fact.out (p := p.Prime) |>.two_le
  have hfu : 1 ≤ fu := by omega
  have hq_u2 : 2 ≤ q_u := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hcardK : Fintype.card K = q_u * q_u := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p dQ (by omega), hdu, two_mul, pow_add]
  let powN : Kˣ →* Kˣ := { toFun := fun x => x ^ (q_u + 1), map_one' := by simp, map_mul' := fun _ _ => mul_pow _ _ _ }
  have hkerN : Fintype.card powN.ker ≤ q_u + 1 := by
    let P : Polynomial K := Polynomial.X ^ (q_u + 1) - 1
    have hPne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < q_u + 1) 1
    have himg : Finset.univ.image (fun x : powN.ker => (x.1 : K)) ⊆ P.roots.toFinset := by
      intro z hz; rcases Finset.mem_image.1 hz with ⟨x, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      have hx : (x.1 : Kˣ) ^ (q_u + 1) = 1 := x.2
      simp [P, ← Units.val_pow_eq_pow_val, hx]
    calc Fintype.card powN.ker = (Finset.univ.image (fun x : powN.ker => (x.1 : K))).card :=
          (Finset.card_image_of_injective _ fun _ _ h => Subtype.ext (Units.ext h)).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
      _ ≤ q_u + 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  let fixU : Subgroup Kˣ :=
    { carrier := {y : Kˣ | σu y = y}
      one_mem' := map_one σu
      mul_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, Units.val_mul, map_mul] at ha hb ⊢; rw [ha, hb]
      inv_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val, map_inv₀] at ha ⊢; rw [ha] }
  have hfixU_le : Fintype.card fixU ≤ q_u - 1 := by
    let P : Polynomial K := Polynomial.X ^ (q_u - 1) - 1
    have hPne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < q_u - 1) 1
    have himg : Finset.univ.image (fun y : fixU => (y.1 : K)) ⊆ P.roots.toFinset := by
      intro z hz; rcases Finset.mem_image.1 hz with ⟨y, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      have hy : (y.1 : K) ^ q_u = y.1 := (hσ _).symm.trans y.2
      have hy1 : (y.1 : K) ^ (q_u - 1) = 1 := mul_right_cancel₀ y.1.ne_zero (by
        rw [← pow_succ, show q_u - 1 + 1 = q_u by omega, hy, one_mul])
      simp [P, hy1]
    calc Fintype.card fixU = (Finset.univ.image (fun y : fixU => (y.1 : K))).card :=
          (Finset.card_image_of_injective _ fun _ _ h => Subtype.ext (Units.ext h)).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
      _ ≤ q_u - 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hrng_sub : ∀ y ∈ powN.range, y ∈ fixU := by
    rintro _ ⟨x, rfl⟩
    change σu ((x : K) ^ (q_u + 1)) = (x : K) ^ (q_u + 1)
    rw [hσ, ← pow_mul, show (q_u + 1) * q_u = (q_u * q_u - 1) + (q_u + 1) by
      zify [show 1 ≤ q_u by omega, show 1 ≤ q_u * q_u by nlinarith]; ring]
    rw [pow_add, ← hcardK, FiniteField.pow_card_sub_one_eq_one _ x.ne_zero, one_mul]
  have hrng_le : Fintype.card powN.range ≤ Fintype.card fixU :=
    Fintype.card_le_of_injective (fun y : powN.range => (⟨y.1, hrng_sub y.1 y.2⟩ : fixU))
      fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have hcard_mul : Fintype.card powN.range * Fintype.card powN.ker = q_u * q_u - 1 := by
    have h1 := Fintype.card_congr (QuotientGroup.quotientKerEquivRange powN).toEquiv
    have h2 : Fintype.card (Kˣ ⧸ powN.ker) * Fintype.card powN.ker = Fintype.card Kˣ := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (Subgroup.card_eq_card_quotient_mul_card_subgroup powN.ker).symm
    rw [Fintype.card_units, hcardK] at h2; rw [← h1, h2]
  have hrng_eq_fixU : Fintype.card powN.range = Fintype.card fixU := by
    have hmul : (q_u - 1) * (q_u + 1) = q_u * q_u - 1 := by
      zify [show 1 ≤ q_u by omega, show 1 ≤ q_u * q_u by nlinarith]; ring
    have hle1 : Fintype.card powN.range * Fintype.card powN.ker ≤ Fintype.card fixU * (q_u + 1) :=
      Nat.mul_le_mul hrng_le hkerN
    rw [hcard_mul, ← hmul] at hle1
    have hge : q_u - 1 ≤ Fintype.card fixU := Nat.le_of_mul_le_mul_right hle1 (by omega)
    have hfix_eq : Fintype.card fixU = q_u - 1 := le_antisymm hfixU_le hge
    have hle2 : Fintype.card powN.range * (q_u + 1) ≥ q_u * q_u - 1 := by
      rw [← hcard_mul]; exact Nat.mul_le_mul_left _ hkerN
    rw [← hmul] at hle2
    have hrng_ge : q_u - 1 ≤ Fintype.card powN.range := Nat.le_of_mul_le_mul_right hle2 (by omega)
    omega
  have hrng_surj : Function.Surjective (fun y : powN.range => (⟨y.1, hrng_sub y.1 y.2⟩ : fixU)) :=
    (Fintype.bijective_iff_injective_and_card (fun y : powN.range => (⟨y.1, hrng_sub y.1 y.2⟩ : fixU))).2
      ⟨fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h), hrng_eq_fixU⟩ |>.2
  have hnorm_res : ∀ z : K, z ≠ 0 → σu z = z → ∃ x : K, x * σu x = z := fun z hz0 hzf => by
    obtain ⟨⟨y, x, hxy⟩, hyz⟩ := hrng_surj ⟨Units.mk0 z hz0, hzf⟩
    refine ⟨(x : K), ?_⟩
    have h1 : (x : K) * σu (x : K) = ((powN x : Kˣ) : K) := by
      change (x : K) * σu x = (x : K) ^ (q_u + 1); rw [hσ, pow_succ']
    rw [h1, hxy]; exact congrArg Units.val (congrArg Subtype.val hyz)
  let trAdd : K →+ K :=
    { toFun := fun x => x + σu x, map_zero' := by simp, map_add' := fun a b => by simp only [map_add]; ring }
  have hkerT : Fintype.card trAdd.ker ≤ q_u := by
    let P : Polynomial K := Polynomial.X ^ q_u + Polynomial.X
    have hq1 : (1 : ℕ) ≠ q_u := by omega
    have hPne : P ≠ 0 := fun h0 => by
      have hc := congrArg (fun p : Polynomial K => p.coeff 1) h0
      simp [P, hq1] at hc
    have himg : Finset.univ.image (fun x : trAdd.ker => (x.1 : K)) ⊆ P.roots.toFinset := by
      intro z hz; rcases Finset.mem_image.1 hz with ⟨x, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      have hx : (x : K) + σu (x : K) = 0 := x.2
      simpa [P, hσ, add_comm] using hx
    calc Fintype.card trAdd.ker = (Finset.univ.image (fun x : trAdd.ker => (x.1 : K))).card :=
          (Finset.card_image_of_injective _ fun _ _ h => Subtype.ext h).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
      _ ≤ q_u := (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp; omega))
  let fixA : AddSubgroup K :=
    { carrier := {z : K | σu z = z}, zero_mem' := map_zero σu
      add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, map_add] at ha hb ⊢; rw [ha, hb]
      neg_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq, map_neg] at ha ⊢; rw [ha] }
  have hfixA_le : Fintype.card fixA ≤ q_u := by
    let P : Polynomial K := Polynomial.X ^ q_u - Polynomial.X
    have hq1 : (1 : ℕ) ≠ q_u := by omega
    have hPne : P ≠ 0 := fun h0 => by
      have hc := congrArg (fun p : Polynomial K => p.coeff 1) h0
      simp [P, hq1] at hc
    have himg : Finset.univ.image (fun z : fixA => (z.1 : K)) ⊆ P.roots.toFinset := by
      intro w hw; rcases Finset.mem_image.1 hw with ⟨z, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      have hz : (z : K) ^ q_u = (z : K) := (hσ _).symm.trans z.2
      simpa [P, sub_eq_zero] using hz
    calc Fintype.card fixA = (Finset.univ.image (fun z : fixA => (z.1 : K))).card :=
          (Finset.card_image_of_injective _ fun _ _ h => Subtype.ext h).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
      _ ≤ q_u := (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp; omega))
  have htr_sub : ∀ z ∈ trAdd.range, z ∈ fixA := by
    rintro _ ⟨x, rfl⟩
    change σu (x + σu x) = x + σu x
    have h2 : σu (σu x) = x := by
      rw [hσ, hσ, ← pow_mul, ← hcardK, FiniteField.pow_card]
    rw [map_add, h2, add_comm]
  have htr_card_mul : Fintype.card trAdd.range * Fintype.card trAdd.ker = q_u * q_u := by
    have h1 := Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange trAdd).toEquiv
    have h2 : Fintype.card (K ⧸ trAdd.ker) * Fintype.card trAdd.ker = Fintype.card K := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup trAdd.ker).symm
    rw [hcardK] at h2; rw [← h1, h2]
  have htr_le : Fintype.card trAdd.range ≤ Fintype.card fixA :=
    Fintype.card_le_of_injective (fun z : trAdd.range => (⟨z.1, htr_sub z.1 z.2⟩ : fixA))
      fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have htr_eq_fixA : Fintype.card trAdd.range = Fintype.card fixA := by
    have h1 : q_u * q_u ≤ Fintype.card trAdd.range * q_u := by
      rw [← htr_card_mul]; exact Nat.mul_le_mul_left _ hkerT
    have hge : q_u ≤ Fintype.card trAdd.range := Nat.le_of_mul_le_mul_right h1 (by omega)
    omega
  have htr_surj : Function.Surjective (fun z : trAdd.range => (⟨z.1, htr_sub z.1 z.2⟩ : fixA)) :=
    (Fintype.bijective_iff_injective_and_card (fun z : trAdd.range => (⟨z.1, htr_sub z.1 z.2⟩ : fixA))).2
      ⟨fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h), htr_eq_fixA⟩ |>.2
  refine ⟨hnorm_res, fun z hz => ?_⟩
  obtain ⟨⟨y, x, hxy⟩, hyz⟩ := htr_surj ⟨z, hz⟩
  exact ⟨x, hxy.trans (congrArg Subtype.val hyz)⟩

lemma c2_hyp_pair_su [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {fu : ℕ} (hdu : M.dQ = 2 * fu) (σu : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ)
    (hσne : σu ≠ RingEquiv.refl _) (hσ : ∀ x, σu x = x ^ (M.p ^ fu))
    (H : (Fin M.a₀ → GaloisField M.p M.dQ) → (Fin M.a₀ → GaloisField M.p M.dQ) → GaloisField M.p M.dQ)
    (hH : IsHermitianForm σu H) :
    ∃ u₀ v₀ : Fin M.a₀ → GaloisField M.p M.dQ,
      u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ H u₀ u₀ = 0 ∧ H v₀ v₀ = 0 ∧ H u₀ v₀ = 1 := by
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  obtain ⟨hNorm, hTr⟩ := c2_su_norm_trace_surj C.hdQ1 hdu σu hσ
  have ha2 : 2 ≤ M.a₀ := by have := C.hV.2.2.2.2.1; omega
  have ha0 : 0 < M.a₀ := by omega
  have hex_nz : ∃ e₀ : V, H e₀ e₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hα : ∃ α : K, σu α ≠ α := by by_contra h; push Not at h; exact hσne (RingEquiv.ext h)
    obtain ⟨α, hαne⟩ := hα
    have hlin : ∀ u v : V, H u v = 0 := fun u v => by
      have h1 := hall (u + v)
      rw [hH.1, herm_add_left hH, herm_add_left hH, hall u, hall v, zero_add, add_zero] at h1
      have h2 := hall (α • u + v)
      have h_au_v : H (α • u) v = σu α * H u v := herm_smul_left hH α u v
      have h_v_au : H v (α • u) = α * H v u := hH.2.1 α v u
      have h_au_au : H (α • u) (α • u) = σu α * (α * H u u) := by
        rw [herm_smul_left hH, hH.2.1]
      rw [hH.1, herm_add_left hH, herm_add_left hH, h_au_au, h_au_v, h_v_au,
        hall u, hall v, mul_zero, mul_zero, add_zero, zero_add] at h2
      have hv_eq : H v u = - H u v := eq_neg_of_add_eq_zero_left h1
      rw [hv_eq, show α * -H u v + σu α * H u v = (σu α - α) * H u v by ring] at h2
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hαne)
    let e : V := Pi.single ⟨0, ha0⟩ 1
    have he : e ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by
      have h0 : e ⟨0, ha0⟩ = (0 : K) := congrFun h ⟨0, ha0⟩
      simpa [e] using h0)
    exact he (hH.2.2.2 e (fun v => hlin e v))
  obtain ⟨e₀, he₀⟩ := hex_nz
  let φ : V →ₗ[K] K :=
    { toFun := fun v => H e₀ v
      map_add' := fun u v => hH.1 e₀ u v
      map_smul' := fun c v => hH.2.1 c e₀ v }
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro hker
    have h1 := φ.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_fin_fun] at h1
    rw [Module.finrank_self] at h2
    omega
  obtain ⟨e₁, he₁_ker, he₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have he01 : H e₀ e₁ = 0 := LinearMap.mem_ker.1 he₁_ker
  have he10 : H e₁ e₀ = 0 := by rw [hH.2.2.1 e₁ e₀, he01, map_zero]
  obtain ⟨u₀, hu₀_ne, hu₀_iso⟩ : ∃ u₀ : V, u₀ ≠ 0 ∧ H u₀ u₀ = 0 := by
    by_cases h1 : H e₁ e₁ = 0
    · exact ⟨e₁, he₁_ne, h1⟩
    · have hfix : σu (-(H e₀ e₀) * (H e₁ e₁)⁻¹) = -(H e₀ e₀) * (H e₁ e₁)⁻¹ := by
        rw [map_mul, map_neg, map_inv₀, ← hH.2.2.1 e₀ e₀, ← hH.2.2.1 e₁ e₁]
      obtain ⟨c, hc⟩ := hNorm _ (mul_ne_zero (neg_ne_zero.2 he₀) (inv_ne_zero h1)) hfix
      refine ⟨e₀ + c • e₁, fun h0 => he₀ ?_, ?_⟩
      · have h2 := congrArg (H e₀) h0
        have hz : H e₀ 0 = 0 := by simpa using hH.2.1 (0 : K) e₀ 0
        rw [hH.1, hH.2.1, he01, mul_zero, add_zero, hz] at h2
        exact h2
      · rw [hH.1, herm_add_left hH, herm_add_left hH, herm_smul_left hH, herm_smul_left hH,
          hH.2.1, hH.2.1, he01, he10, mul_zero, mul_zero, add_zero, zero_add,
          show σu c * (c * H e₁ e₁) = (c * σu c) * H e₁ e₁ by ring, hc,
          mul_assoc, inv_mul_cancel₀ h1, mul_one, add_neg_cancel]
  have hw0 : ∃ w₀ : V, H u₀ w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu₀_ne (hH.2.2.2 u₀ hall)
  obtain ⟨w₀, hw₀⟩ := hw0
  let w : V := (H u₀ w₀)⁻¹ • w₀
  have huw : H u₀ w = 1 := by rw [hH.2.1, inv_mul_cancel₀ hw₀]
  have hwu : H w u₀ = 1 := by rw [hH.2.2.1 w u₀, huw, map_one]
  have hfixw : σu (-H w w) = -H w w := by rw [map_neg, ← hH.2.2.1 w w]
  obtain ⟨α, hα⟩ := hTr _ hfixw
  let v₀ : V := α • u₀ + w
  have huv : H u₀ v₀ = 1 := by
    rw [hH.1, hH.2.1, hu₀_iso, mul_zero, zero_add, huw]
  refine ⟨u₀, v₀, hu₀_ne, fun h => one_ne_zero (by
    have hz : H u₀ 0 = 0 := by
      have := hH.2.1 (0 : K) u₀ 0; simpa using this
    rw [← huv, h, hz]), hu₀_iso, ?_, huv⟩
  have h_au_w : H (α • u₀) w = σu α * H u₀ w := herm_smul_left hH α u₀ w
  have h_w_au : H w (α • u₀) = α * H w u₀ := hH.2.1 α w u₀
  have h_au_au : H (α • u₀) (α • u₀) = σu α * (α * H u₀ u₀) := by rw [herm_smul_left hH, hH.2.1]
  rw [hH.1, herm_add_left hH, herm_add_left hH, h_au_au, h_au_w, h_w_au,
    hu₀_iso, huw, hwu, mul_zero, mul_zero, mul_one, mul_one, zero_add]
  rw [← add_assoc, hα, neg_add_cancel]

lemma c2_hyp_pair_orth [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) (hp2 : M.p ≠ 2)
    {Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (e₀ e₁ e₂ : Fin M.a₀ → GaloisField M.p M.dQ)
    (hle : LinearIndependent (GaloisField M.p M.dQ) ![e₀, e₁, e₂])
    (hq0 : Q e₀ ≠ 0) (hq1 : Q e₁ ≠ 0) (hq2 : Q e₂ ≠ 0)
    (hb01 : QuadraticMap.polarBilin Q e₀ e₁ = 0)
    (hb02 : QuadraticMap.polarBilin Q e₀ e₂ = 0)
    (hb12 : QuadraticMap.polarBilin Q e₁ e₂ = 0) :
    ∃ u₀ v₀ : Fin M.a₀ → GaloisField M.p M.dQ,
      u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ Q u₀ = 0 ∧ Q v₀ = 0 ∧ QuadraticMap.polarBilin Q u₀ v₀ = 1 := by
  classical
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K; let B := QuadraticMap.polarBilin Q
  haveI : Fintype K := Fintype.ofFinite K
  haveI : CharP K M.p := inferInstance
  have h2ne : (2 : K) ≠ 0 := by
    intro h; exact hp2 (by
      have hd : M.p ∣ 2 := (CharP.cast_eq_zero_iff K M.p 2).1 (by simpa using h)
      have := Nat.le_of_dvd (by decide) hd
      have := (Fact.out : M.p.Prime).two_le
      omega)
  let sqHom : Kˣ →* Kˣ :=
    { toFun := fun x => x * x
      map_one' := by simp
      map_mul' := fun _ _ => by ext; simp [mul_comm, mul_assoc, mul_left_comm] }
  have hker_card : Fintype.card sqHom.ker ≤ 2 := by
    let P : Polynomial K := Polynomial.X ^ 2 - 1
    have hPne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide : 0 < 2) 1
    have himg : Finset.univ.image (fun x : sqHom.ker => (x.1 : K)) ⊆ P.roots.toFinset := by
      intro z hz; rcases Finset.mem_image.1 hz with ⟨x, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      have hx : (x.1 : Kˣ) * x.1 = 1 := x.2
      simp [P, sq, show (x.1 : K) * x.1 = 1 from congrArg Units.val hx]
    calc Fintype.card sqHom.ker = (Finset.univ.image (fun x : sqHom.ker => (x.1 : K))).card :=
          (Finset.card_image_of_injective _ fun _ _ h => Subtype.ext (Units.ext h)).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
      _ ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hcardK_eq : Fintype.card K = M.p ^ M.dQ := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card M.p M.dQ (by have := C.hdQ1; omega)]
  have hcardK_odd : Fintype.card K % 2 = 1 := by
    rw [hcardK_eq]
    have hp_odd : Odd M.p := (Fact.out : M.p.Prime).eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.2
    exact Nat.odd_iff.1 (hp_odd.pow (n := M.dQ))
  have hsq_card : (Finset.univ.image (fun x : K => x * x)).card ≥ (Fintype.card K + 1) / 2 := by
    have hcard_mul : Fintype.card sqHom.range * Fintype.card sqHom.ker = Fintype.card K - 1 := by
      have h1 := Fintype.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
      have h2 : Fintype.card (Kˣ ⧸ sqHom.ker) * Fintype.card sqHom.ker = Fintype.card Kˣ := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact (Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.ker).symm
      rw [Fintype.card_units] at h2; rw [← h1, h2]
    have hrng_ge : (Fintype.card K - 1) / 2 ≤ Fintype.card sqHom.range := by
      have h1 : Fintype.card K - 1 ≤ Fintype.card sqHom.range * 2 := by
        rw [← hcard_mul]; exact Nat.mul_le_mul_left _ hker_card
      omega
    let S := Finset.univ.image (fun x : K => x * x)
    have h0S : (0 : K) ∈ S := Finset.mem_image.2 ⟨0, Finset.mem_univ _, mul_zero 0⟩
    have himg_sub : (Finset.univ.image (fun y : sqHom.range => (y.1 : K))) ⊆ S.erase 0 := by
      intro z hz; rcases Finset.mem_image.1 hz with ⟨⟨y, x, rfl⟩, _, rfl⟩
      exact Finset.mem_erase.2 ⟨(sqHom x).ne_zero, Finset.mem_image.2 ⟨(x : K), Finset.mem_univ _, rfl⟩⟩
    have hse : Fintype.card sqHom.range ≤ (S.erase 0).card := by
      calc Fintype.card sqHom.range = (Finset.univ.image (fun y : sqHom.range => (y.1 : K))).card :=
            (Finset.card_image_of_injective _ fun _ _ h => Subtype.ext (Units.ext h)).symm
        _ ≤ (S.erase 0).card := Finset.card_le_card himg_sub
    have hScard : S.card = (S.erase 0).card + 1 := (Finset.card_erase_add_one h0S).symm
    have h1pos : 1 ≤ Fintype.card K := Fintype.card_pos
    change (Fintype.card K + 1) / 2 ≤ S.card
    omega
  let S1 := Finset.univ.image (fun x : K => Q e₀ * (x * x))
  let S2 := Finset.univ.image (fun x : K => -(Q e₁ * (x * x)) - Q e₂)
  have hS1 : S1.card = (Finset.univ.image (fun x : K => x * x)).card := by
    rw [show S1 = (Finset.univ.image fun x : K => x * x).image (fun y => Q e₀ * y) by ext; simp [S1]]
    exact Finset.card_image_of_injective _ fun a b h => mul_left_cancel₀ hq0 h
  have hS2 : S2.card = (Finset.univ.image (fun x : K => x * x)).card := by
    rw [show S2 = (Finset.univ.image fun x : K => x * x).image (fun y => -(Q e₁ * y) - Q e₂) by ext; simp [S2]]
    refine Finset.card_image_of_injective _ fun a b h => ?_
    have h' := congrArg (· + Q e₂) h
    simp only [sub_add_cancel] at h'
    exact mul_left_cancel₀ hq1 (neg_inj.1 h')
  have hinter : (S1 ∩ S2).Nonempty := by
    rw [← Finset.card_pos]
    have hu := Finset.card_union_le S1 S2
    have huniv : (S1 ∪ S2).card ≤ Fintype.card K := Finset.card_le_univ _
    have hadd := Finset.card_union_add_card_inter S1 S2
    omega
  obtain ⟨val, hval⟩ := hinter
  obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hval).1
  obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hval).2
  let u₀ : V := x₀ • e₀ + x₁ • e₁ + e₂
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hsum : x₀ • ![e₀, e₁, e₂] 0 + x₁ • ![e₀, e₁, e₂] 1 + (1 : K) • ![e₀, e₁, e₂] 2 = 0 := by
      simpa [u₀] using h0
    have hsum' : (∑ i : Fin 3, ![x₀, x₁, (1 : K)] i • ![e₀, e₁, e₂] i) = 0 := by
      rw [Fin.sum_univ_three]; exact hsum
    have hcoeff := Fintype.linearIndependent_iff.1 hle ![x₀, x₁, 1] hsum' 2
    exact one_ne_zero hcoeff
  have hu₀_Q : Q u₀ = 0 := by
    have hQadd : ∀ a b : V, Q (a + b) = Q a + Q b + B a b := fun a b => by
      dsimp only [B]; rw [QuadraticMap.polarBilin_apply_apply]; change _ = Q a + Q b + QuadraticMap.polar Q a b
      rw [QuadraticMap.polar]; ring
    have hb_smul_l : ∀ (c : K) x y, B (c • x) y = c * B x y := fun c x y => by rw [map_smul]; rfl
    have hb_smul_r : ∀ (c : K) x y, B x (c • y) = c * B x y := fun c x y => by rw [(B x).map_smul]; rfl
    rw [show u₀ = (x₀ • e₀ + x₁ • e₁) + e₂ from rfl, hQadd, hQadd]
    simp only [map_add, LinearMap.add_apply, hb_smul_l, hb_smul_r, Q.map_smul, smul_eq_mul]
    rw [show (B e₀) e₁ = 0 from hb01, show (B e₀) e₂ = 0 from hb02, show (B e₁) e₂ = 0 from hb12]
    have hxy : Q e₀ * (x₀ * x₀) = -(Q e₁ * (x₁ * x₁)) - Q e₂ := hx₀.trans hx₁.symm
    rw [mul_comm (x₀ * x₀) (Q e₀), mul_comm (x₁ * x₁) (Q e₁), hxy]
    ring
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, B u₀ w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu₀_ne (hQnd.1 u₀ hall)
  let w : V := (B u₀ w₀)⁻¹ • w₀
  have huw : B u₀ w = 1 := by rw [(B u₀).map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
  have huu : B u₀ u₀ = 0 := by
    dsimp only [B]; rw [QuadraticMap.polarBilin_apply_apply]
    change QuadraticMap.polar Q u₀ u₀ = 0
    rw [QuadraticMap.polar, show u₀ + u₀ = (2 : K) • u₀ by rw [two_smul], Q.map_smul, smul_eq_mul, hu₀_Q]
    ring
  let v₀ : V := (-Q w) • u₀ + w
  have huv : B u₀ v₀ = 1 := by
    rw [(B u₀).map_add, (B u₀).map_smul, smul_eq_mul, huu, mul_zero, zero_add, huw]
  refine ⟨u₀, v₀, hu₀_ne, fun h => one_ne_zero (by rw [← huv, h, (B u₀).map_zero]), hu₀_Q, ?_, huv⟩
  have hQadd : ∀ a b : V, Q (a + b) = Q a + Q b + B a b := fun a b => by
    dsimp only [B]; rw [QuadraticMap.polarBilin_apply_apply]; change _ = Q a + Q b + QuadraticMap.polar Q a b
    rw [QuadraticMap.polar]; ring
  rw [hQadd, Q.map_smul, smul_eq_mul, hu₀_Q, mul_zero, zero_add,
    LinearMap.map_smul B (-Q w) u₀, LinearMap.smul_apply, smul_eq_mul, huw, mul_one]
  ring

lemma c2_outerPairs_hne [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hp2 : M.polar.xType = .orth → M.p ≠ 2)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x) :
    ∀ p ∈ c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ,
      p.1.toFinset ≠ p.2.toFinset := by
  let Q := M.p ^ M.dQ
  let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
  let normVecsB := allNormVecsListQ C.ops subElems M.b
  let nzA := (allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
    (List.finRange M.a₀).any fun i => u i != C.ops.zero
  have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
  let u₀_nz : Fin M.a₀ → Fin Q := stdBasisVecQ C.ops M.a₀ ⟨0, ha0⟩
  have hu₀_mem : u₀_nz ∈ nzA := by
    simp only [nzA, List.mem_filter, mem_allVecsListQ, List.mem_finRange, implies_true, true_and,
      List.any_eq_true, bne_iff_ne]
    exact ⟨⟨0, ha0⟩, fun h => C.h01 (by simpa [u₀_nz, stdBasisVecQ] using h.symm)⟩
  intro p hp
  dsimp only [c2OuterSepPairs] at hp
  simp only [List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨w₁, hw1, hw₁'⟩ := List.mem_flatMap.1 hp
    obtain ⟨w₂, hw2, hif⟩ := List.mem_filterMap.1 hw₁'
    split_ifs at hif with heq <;> cases hif
    intro hfin
    have ht1 : ![⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩,
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₁ m) (u₀_nz i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₁ m) (u₀_nz i))] ∈
        (nzA.map fun u => ![⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩,
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₂ m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₂ m) (u i))]).toFinset := by
      rw [← hfin, List.mem_toFinset]
      exact List.mem_map.2 ⟨u₀_nz, hu₀_mem, rfl⟩
    rw [List.mem_toFinset] at ht1
    obtain ⟨u₂, _, hu₂_eq⟩ := List.mem_map.1 ht1
    have h1 : c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₁ m) (u₀_nz i)) =
        c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₂ m) (u₂ i)) := by
      simpa using (congrFun hu₂_eq 1).symm
    have hw_eq := (c2_ofA_joint_inj C hw1 hw2 ⟨⟨0, ha0⟩, fun h => C.h01 (by simpa [u₀_nz, stdBasisVecQ] using h.symm)⟩ h1).1
    subst hw_eq; simp at heq
  · obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.1 hp
    obtain ⟨r₁, hr1, hr₁'⟩ := List.mem_flatMap.1 hw'
    obtain ⟨r₂, hr2, hif⟩ := List.mem_filterMap.1 hr₁'
    split_ifs at hif with heq <;> cases hif
    have hr1_lt : r₁ < M.dQ := List.mem_range.1 hr1
    have hr2_lt : r₂ < M.dQ := List.mem_range.1 hr2
    have hpow_ne : C.ops.pow ζ (M.p ^ r₁) ≠ C.ops.pow ζ (M.p ^ r₂) := by
      have hne12 : r₁ ≠ r₂ := by simpa [beq_iff_eq] using heq
      have haux : ∀ a b, a < M.dQ → b < M.dQ → a < b →
          C.ρ ζ ^ (M.p ^ a) ≠ C.ρ ζ ^ (M.p ^ b) := by
        intro a b ha hb hlt h1
        have hp2 : 2 ≤ M.p := Fact.out (p := M.p.Prime) |>.two_le
        have hpow_le : M.p ^ a < M.p ^ b := Nat.pow_lt_pow_right (by omega) hlt
        have h1' : (Units.mk0 (C.ρ ζ) hζ0) ^ (M.p ^ b - M.p ^ a) = 1 := Units.ext (by
          simpa [Units.val_pow_eq_pow_val] using
            mul_left_cancel₀ (pow_ne_zero (M.p ^ a) hζ0) (by
              rw [← pow_add, Nat.add_sub_cancel' hpow_le.le, mul_one, h1]))
        have hdvd := primGen_dvd_of_pow_eq_one C.hdQ1 rfl hζ0 hζ h1'
        have hpos : 0 < M.p ^ b - M.p ^ a := Nat.sub_pos_of_lt hpow_le
        have hle := Nat.le_of_dvd hpos hdvd
        have hltQ : M.p ^ b < M.p ^ M.dQ := Nat.pow_lt_pow_right (by omega) hb
        have h1pos : 1 ≤ M.p ^ a := Nat.pow_pos (by omega)
        omega
      intro hpeq
      have h1 := congrArg C.ρ hpeq
      rw [ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1] at h1
      rcases lt_trichotomy r₁ r₂ with hlt | he | hgt
      · exact haux r₁ r₂ hr1_lt hr2_lt hlt h1
      · exact hne12 he
      · exact haux r₂ r₁ hr2_lt hr1_lt hgt h1.symm
    have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
    have h1_sub : C.ops.one ∈ subElems := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
    have h0_sub : C.ops.zero ∈ subElems := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
    obtain ⟨j₀, _, hj₀, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w).1 hw
    have hofA_inj := c2_ofA_inj C (w := w) ⟨j₀, by rw [hj₀, C.hT.2.1]; exact one_ne_zero⟩
    intro hfin
    have ht1 : ![⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩,
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u₀_nz i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (vScale C.ops (C.ops.pow ζ (M.p ^ r₁)) u₀_nz i))] ∈
        (nzA.map fun u => ![⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩,
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (vScale C.ops (C.ops.pow ζ (M.p ^ r₂)) u i))]).toFinset := by
      rw [← hfin, List.mem_toFinset]; exact List.mem_map.2 ⟨u₀_nz, hu₀_mem, rfl⟩
    rw [List.mem_toFinset] at ht1
    obtain ⟨u₂, _, hu₂⟩ := List.mem_map.1 ht1
    have h1 := hofA_inj (by simpa using congrFun hu₂ 1)
    subst h1
    have h2 := hofA_inj (by simpa using congrFun hu₂ 2)
    have h0' := congrArg C.ρ (congrFun h2 ⟨0, ha0⟩)
    simp only [vScale, C.hT.2.2.2.2.1, u₀_nz, stdBasisVecQ, beq_self_eq_true, ↓reduceIte,
      C.hT.2.1, mul_one] at h0'
    exact hpow_ne (C.ρ.injective h0'.symm)
  · have hbuck_ne : ∀ (w : Fin M.b → Fin Q) (hw : w ∈ normVecsB)
        (sing : List (Fin M.a₀ → Fin Q)) (hs_nd : sing.Nodup)
        (bil : (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q) → Fin Q)
        (hne_all : ∀ c : Fin Q, c ≠ C.ops.zero → ∃ u ∈ sing, ∃ v ∈ sing, bil u v = c)
        {q : List (Fin 3 → Fin f.natDegree) × List (Fin 3 → Fin f.natDegree)},
        q ∈ c2FormBucketPairs C.ops C.src0 (fun u => c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) sing bil →
        q.1.toFinset ≠ q.2.toFinset := by
      intro w hw sing hs_nd bil hne_all q hq hfin
      have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
      have h1_sub : C.ops.one ∈ subElems := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
      have h0_sub : C.ops.zero ∈ subElems := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
      obtain ⟨j₀, _, hj₀, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w).1 hw
      have hofA_inj := c2_ofA_inj C (w := w) ⟨j₀, by rw [hj₀, C.hT.2.1]; exact one_ne_zero⟩
      have hinv := (c2_formBucketPairs_inv C.ops C.src0 _ hofA_inj sing hs_nd bil
        (Nat.pow_pos (Fact.out : M.p.Prime).pos)).2.2.2
      unfold c2FormBucketPairs at hq
      obtain ⟨c₁, hc1, hc2⟩ := List.mem_flatMap.1 hq
      obtain ⟨c₂, hc2', hqeq⟩ := List.mem_map.1 hc2
      have hc1_nz : c₁ ≠ C.ops.zero := bne_iff_ne.1 (List.mem_filter.1 hc1).2
      have hc12 : c₂ ≠ c₁ := bne_iff_ne.1 (List.mem_filter.1 hc2').2
      obtain ⟨u, hu, v, hv, huv⟩ := hne_all c₁ hc1_nz
      let buckets := sing.foldl (fun arr u => sing.foldl (fun arr2 v =>
        have val := bil u v
        if (val == C.ops.zero) = true then arr2
        else arr2.set! val.1 (arr2.getD val.1 [] ++
          [![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i)),
              c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (v i))]])) arr) (Array.replicate Q [])
      have hq1 : q.1 = buckets.getD c₁.1 [] := by rw [← hqeq]
      have hq2 : q.2 = buckets.getD c₂.1 [] := by rw [← hqeq]
      have hmem1 : ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (v i))] ∈
          buckets.getD c₁.1 [] :=
        (hinv c₁ _).2 ⟨hc1_nz, u, hu, v, hv, huv, rfl⟩
      have hmem2 : ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (v i))] ∈
          buckets.getD c₂.1 [] := by
        rw [← hq2, ← List.mem_toFinset, ← hfin, List.mem_toFinset, hq1]; exact hmem1
      obtain ⟨_, u', _, v', _, huv', heq⟩ := (hinv c₂ _).1 hmem2
      have hu' := hofA_inj (by simpa using (congrFun heq 1).symm)
      have hv' := hofA_inj (by simpa using (congrFun heq 2).symm)
      subst hu'; subst hv'
      exact hc12 (huv'.symm.trans huv)
    have hnd_nzA : nzA.Nodup := (allVecsListQ_nodup (List.nodup_finRange Q) M.a₀).filter _
    have hmem_nzA : ∀ u : Fin M.a₀ → Fin Q, (∃ i, C.ρ (u i) ≠ 0) → u ∈ nzA := fun u ⟨i, hi⟩ => by
      simp only [nzA, List.mem_filter, mem_allVecsListQ, List.mem_finRange, implies_true, true_and,
        List.any_eq_true, bne_iff_ne]
      exact ⟨i, fun h => hi (by rw [h, C.hT.1])⟩
    have hpol := C.hXpol
    cases hxt : M.polar.xType <;> rw [hxt] at hp hpol <;> dsimp only at hp hpol
    · simp at hp
    · obtain ⟨Bmat, hB_some, Bform, _, hBnd, hBeq, _⟩ := hpol
      rw [hB_some] at hp; dsimp only at hp
      obtain ⟨w, hw, hp'⟩ := List.mem_flatMap.1 hp
      refine hbuck_ne w hw nzA hnd_nzA _ (fun c hc0 => ?_) hp'
      let e₀ : Fin M.a₀ → GaloisField M.p M.dQ := Pi.single ⟨0, ha0⟩ 1
      have he0 : e₀ ≠ 0 := fun h => by have h0 := congrFun h ⟨0, ha0⟩; simp [e₀] at h0
      obtain ⟨v₀, hv₀⟩ : ∃ v₀, Bform e₀ v₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact he0 (hBnd.1 e₀ hall)
      let u_q := fun i => C.ρ.symm (e₀ i)
      let v_q := fun i => C.ρ.symm ((C.ρ c * (Bform e₀ v₀)⁻¹) * v₀ i)
      have hvq_nz : ∃ i, C.ρ (v_q i) ≠ 0 := by
        have hne : (C.ρ c * (Bform e₀ v₀)⁻¹) • v₀ ≠ 0 :=
          smul_ne_zero (mul_ne_zero (fun h => hc0 (C.ρ.injective (h.trans C.hT.1.symm))) (inv_ne_zero hv₀))
            (fun h => hv₀ (by rw [h, Bform.zero_right]))
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
        exact ⟨i, by simpa [v_q] using hi⟩
      refine ⟨u_q, hmem_nzA _ ⟨⟨0, ha0⟩, by simp [u_q, e₀]⟩,
        v_q, hmem_nzA _ hvq_nz, C.ρ.injective ?_⟩
      · rw [ffMatBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1]
        have h1 : (fun i => C.ρ (u_q i)) = e₀ := funext fun i => Equiv.apply_symm_apply _ _
        have h2 : (fun i => C.ρ (v_q i)) = (C.ρ c * (Bform e₀ v₀)⁻¹) • v₀ := funext fun i => by
          simp [v_q]
        have hmat : ∀ i j, C.ρ (zvecEquivFin M.p M.dQ M.hp (Bmat i j)) = C.eF (Bmat i j) := fun i j => by
          simp [C2Ctx.ρ]
        simp_rw [hmat]
        have hsum : (∑ i : Fin M.a₀, ∑ j : Fin M.a₀, C.ρ (u_q i) * C.eF (Bmat i j) * C.ρ (v_q j)) =
            Bform e₀ ((C.ρ c * (Bform e₀ v₀)⁻¹) • v₀) := by
          rw [hBeq]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [congrFun h1 i, congrFun h2 j]
        rw [hsum, Bform.smul_right, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
    · obtain ⟨Hmat, hH_some, fu, σu, hdu, _, hσne, hpow, hHm, _⟩ := hpol
      rw [hH_some] at hp; dsimp only at hp
      obtain ⟨w, hw, hp'⟩ := List.mem_flatMap.1 hp
      let frobSU : Fin Q → Fin Q := fun x => C.ops.pow x (M.p ^ (M.dQ / 2))
      have hfrob_su : ∀ x, C.ρ (frobSU x) = σu (C.ρ x) := fun x => by
        dsimp only [frobSU]; rw [ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, hpow,
          show M.dQ / 2 = fu by omega]
      let H := fun u v : Fin M.a₀ → GaloisField M.p M.dQ =>
        ∑ i, ∑ j, σu (u i) * C.eF (Hmat i j) * v j
      obtain ⟨u₀, v₀, hu₀, hv₀, huQ, hvQ, huv⟩ := c2_hyp_pair_su C hdu σu hσne hpow H hHm
      let hMatQ : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => zvecEquivFin M.p M.dQ M.hp (Hmat i j)
      refine hbuck_ne w hw (nzA.filter fun u => ffHermBilin C.ops frobSU hMatQ u u == C.ops.zero)
        (hnd_nzA.filter _) (ffHermBilin C.ops frobSU hMatQ) (fun c hc0 => ?_) hp'
      have hc0' : C.ρ c ≠ 0 := fun h => hc0 (C.ρ.injective (h.trans C.hT.1.symm))
      let u_q : Fin M.a₀ → Fin Q := fun i => C.ρ.symm (u₀ i)
      let v_q : Fin M.a₀ → Fin Q := fun i => C.ρ.symm ((C.ρ c) * v₀ i)
      have hB_eq : ∀ a b, C.ρ (ffHermBilin C.ops frobSU hMatQ a b) =
          H (vecOf C.ρ a) (vecOf C.ρ b) := fun a b => by
        rw [ffHermBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 (fun x => (hfrob_su x).symm)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [hMatQ, C2Ctx.ρ, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      have hu_mem : u_q ∈ nzA.filter fun u => ffHermBilin C.ops frobSU hMatQ u u == C.ops.zero := by
        rw [List.mem_filter]; refine ⟨hmem_nzA _ (by obtain ⟨i, hi⟩ := Function.ne_iff.1 hu₀; exact ⟨i, by simpa [u_q] using hi⟩), ?_⟩
        rw [beq_iff_eq]; apply C.ρ.injective; rw [hB_eq, C.hT.1]
        have hu' : vecOf C.ρ u_q = u₀ := funext fun i => by simp [vecOf, u_q]
        rw [hu', huQ]
      have hH_smul : ∀ (k : GaloisField M.p M.dQ) x y, H x (k • y) = k * H x y := hHm.2.1
      have hH_smul_l : ∀ (k : GaloisField M.p M.dQ) x y, H (k • x) y = σu k * H x y := herm_smul_left hHm
      have hv_mem : v_q ∈ nzA.filter fun u => ffHermBilin C.ops frobSU hMatQ u u == C.ops.zero := by
        rw [List.mem_filter]; refine ⟨hmem_nzA _ (by obtain ⟨i, hi⟩ := Function.ne_iff.1 (smul_ne_zero hc0' hv₀); exact ⟨i, by simpa [v_q] using hi⟩), ?_⟩
        rw [beq_iff_eq]; apply C.ρ.injective; rw [hB_eq, C.hT.1]
        have hv' : vecOf C.ρ v_q = C.ρ c • v₀ := funext fun i => by simp [vecOf, v_q]
        rw [hv', hH_smul_l, hH_smul, hvQ, mul_zero, mul_zero]
      refine ⟨u_q, hu_mem, v_q, hv_mem, C.ρ.injective ?_⟩
      rw [hB_eq]
      have hu' : vecOf C.ρ u_q = u₀ := funext fun i => by simp [vecOf, u_q]
      have hv' : vecOf C.ρ v_q = C.ρ c • v₀ := funext fun i => by simp [vecOf, v_q]
      rw [hu', hv', hH_smul, huv, mul_one]
    · obtain ⟨Qmat, hQ_some, Qform, hQnd, hQeq, _⟩ := hpol
      rw [hQ_some] at hp; dsimp only at hp
      obtain ⟨w, hw, hp'⟩ := List.mem_flatMap.1 hp
      have hp2' := hp2 hxt
      obtain ⟨δ₀, _, hδ0, hδ_nsq⟩ := ffNonSq?_exists C.hdQ1 rfl hp2' C.ρ C.hT.1 C.hT.2.2.2.2.1
      obtain ⟨⟨⟨es, d0⟩, hes_some⟩, hes_spec⟩ :=
        c2OrthOddBasis?_spec C hp2' Qform hQnd hQeq (ζ := ζ) ⟨hδ0, hδ_nsq⟩
      obtain ⟨hes_len, hd_or, hes_orth, hQ_last⟩ := hes_spec es d0 hes_some
      let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)
      have hQ_qm : Qform = quadFormOfMat C.ρ qMatQ := QuadraticMap.ext fun u => by
        rw [hQeq, quadFormOfMat]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · simp only [qMatQ, C2Ctx.ρ, Equiv.trans_apply, Equiv.symm_apply_apply]; ring
        · rfl
      have hQ_eval : ∀ u, Qform (vecOf C.ρ u) = C.ρ (evalQuadMat C.ops M.a₀ qMatQ u) := fun u => by
        rw [hQ_qm]; exact (evalQuadMat_eq_Q C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMatQ u).symm
      have hB_eq : ∀ u v, QuadraticMap.polarBilin Qform (vecOf C.ρ u) (vecOf C.ρ v) =
          C.ρ (ffPolarBilin C.ops qMatQ u v) := fun u v => by
        rw [hQ_qm]; exact (ffPolarBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMatQ u v).symm
      have ha3 : 3 ≤ M.a₀ := by have := C.hV.2.2.2.2.1; omega
      let e0V := vecOf C.ρ (es[0]'(by omega))
      let e1V := vecOf C.ρ (es[1]'(by omega))
      let e2V := vecOf C.ρ (es[2]'(by omega))
      have hd0_ne : C.ρ d0 ≠ 0 := by
        rcases hd_or with rfl | rfl
        · rw [C.hT.2.1]; exact one_ne_zero
        · exact hδ0
      have htwoNe : (2 : GaloisField M.p M.dQ) ≠ 0 := fun h => hp2' ((Nat.Prime.dvd_iff_eq
        (by decide : Nat.Prime 2) (Fact.out : M.p.Prime).ne_one).1
        ((CharP.cast_eq_zero_iff _ M.p 2).1 h)).symm
      have hQ_nz : ∀ i : Fin es.length, Qform (vecOf C.ρ es[i.1]) ≠ 0 := fun i => by
        rw [hQ_last i]; split_ifs; exact hd0_ne; exact one_ne_zero
      have hb01 : QuadraticMap.polarBilin Qform e0V e1V = 0 := by
        have h := hes_orth ⟨0, by omega⟩ ⟨1, by omega⟩
        rw [if_neg (by simp [Fin.ext_iff])] at h; exact h
      have hb02 : QuadraticMap.polarBilin Qform e0V e2V = 0 := by
        have h := hes_orth ⟨0, by omega⟩ ⟨2, by omega⟩
        rw [if_neg (by simp [Fin.ext_iff])] at h; exact h
      have hb12 : QuadraticMap.polarBilin Qform e1V e2V = 0 := by
        have h := hes_orth ⟨1, by omega⟩ ⟨2, by omega⟩
        rw [if_neg (by simp [Fin.ext_iff])] at h; exact h
      have hb10 : QuadraticMap.polarBilin Qform e1V e0V = 0 := by
        have h := hes_orth ⟨1, by omega⟩ ⟨0, by omega⟩
        rw [if_neg (by simp [Fin.ext_iff])] at h; exact h
      have hb20 : QuadraticMap.polarBilin Qform e2V e0V = 0 := by
        have h := hes_orth ⟨2, by omega⟩ ⟨0, by omega⟩
        rw [if_neg (by simp [Fin.ext_iff])] at h; exact h
      have hb21 : QuadraticMap.polarBilin Qform e2V e1V = 0 := by
        have h := hes_orth ⟨2, by omega⟩ ⟨1, by omega⟩
        rw [if_neg (by simp [Fin.ext_iff])] at h; exact h
      have hle' : LinearIndependent (GaloisField M.p M.dQ) ![e0V, e1V, e2V] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hpair : ∀ v, QuadraticMap.polarBilin Qform (g 0 • e0V + g 1 • e1V + g 2 • e2V) v = 0 := fun v => by
          have h0 : g 0 • e0V + g 1 • e1V + g 2 • e2V = 0 := by simpa [Fin.sum_univ_three] using hg
          rw [h0, map_zero, LinearMap.zero_apply]
        fin_cases i
        · have hp0 := hpair e0V
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hb10, hb20, mul_zero, add_zero] at hp0
          have hdiag : QuadraticMap.polarBilin Qform e0V e0V = 2 * Qform e0V := by
            have h := hes_orth ⟨0, by omega⟩ ⟨0, by omega⟩; rw [if_pos rfl] at h; exact h
          rw [hdiag] at hp0
          exact (mul_eq_zero.1 hp0).resolve_right (mul_ne_zero htwoNe (hQ_nz ⟨0, by omega⟩))
        · have hp1 := hpair e1V
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hb01, hb21, mul_zero, zero_add, add_zero] at hp1
          have hdiag : QuadraticMap.polarBilin Qform e1V e1V = 2 * Qform e1V := by
            have h := hes_orth ⟨1, by omega⟩ ⟨1, by omega⟩; rw [if_pos rfl] at h; exact h
          rw [hdiag] at hp1
          exact (mul_eq_zero.1 hp1).resolve_right (mul_ne_zero htwoNe (hQ_nz ⟨1, by omega⟩))
        · have hp2v := hpair e2V
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hb02, hb12, mul_zero, zero_add] at hp2v
          have hdiag : QuadraticMap.polarBilin Qform e2V e2V = 2 * Qform e2V := by
            have h := hes_orth ⟨2, by omega⟩ ⟨2, by omega⟩; rw [if_pos rfl] at h; exact h
          rw [hdiag] at hp2v
          exact (mul_eq_zero.1 hp2v).resolve_right (mul_ne_zero htwoNe (hQ_nz ⟨2, by omega⟩))
      obtain ⟨u₀, v₀, hu₀, hv₀, huQ, hvQ, huv⟩ := c2_hyp_pair_orth C hp2' hQnd e0V e1V e2V hle'
        (hQ_nz ⟨0, by omega⟩) (hQ_nz ⟨1, by omega⟩) (hQ_nz ⟨2, by omega⟩)
        hb01 hb02 hb12
      refine hbuck_ne w hw _ (hnd_nzA.filter _) _ (fun c hc0 => ?_) hp'
      have hc0' : C.ρ c ≠ 0 := fun h => hc0 (C.ρ.injective (h.trans C.hT.1.symm))
      let u_q : Fin M.a₀ → Fin Q := fun i => C.ρ.symm (u₀ i)
      let v_q : Fin M.a₀ → Fin Q := fun i => C.ρ.symm (C.ρ c * v₀ i)
      have hu_mem : u_q ∈ nzA.filter fun u => evalQuadMat C.ops M.a₀ qMatQ u == C.ops.zero := by
        rw [List.mem_filter]; refine ⟨hmem_nzA _ (by obtain ⟨i, hi⟩ := Function.ne_iff.1 hu₀; exact ⟨i, by simpa [u_q] using hi⟩), ?_⟩
        rw [beq_iff_eq]; apply C.ρ.injective; rw [← hQ_eval, C.hT.1]
        have hu' : vecOf C.ρ u_q = u₀ := funext fun i => by simp [vecOf, u_q]
        rw [hu', huQ]
      have hv_mem : v_q ∈ nzA.filter fun u => evalQuadMat C.ops M.a₀ qMatQ u == C.ops.zero := by
        rw [List.mem_filter]; refine ⟨hmem_nzA _ (by obtain ⟨i, hi⟩ := Function.ne_iff.1 (smul_ne_zero hc0' hv₀); exact ⟨i, by simpa [v_q] using hi⟩), ?_⟩
        rw [beq_iff_eq]; apply C.ρ.injective; rw [← hQ_eval, C.hT.1]
        have hv' : vecOf C.ρ v_q = C.ρ c • v₀ := funext fun i => by simp [vecOf, v_q]
        rw [hv', Qform.map_smul, smul_eq_mul, hvQ, mul_zero]
      refine ⟨u_q, hu_mem, v_q, hv_mem, C.ρ.injective ?_⟩
      rw [← hB_eq]
      have hu' : vecOf C.ρ u_q = u₀ := funext fun i => by simp [vecOf, u_q]
      have hv' : vecOf C.ρ v_q = C.ρ c • v₀ := funext fun i => by simp [vecOf, v_q]
      rw [hu', hv', (QuadraticMap.polarBilin Qform u₀).map_smul, smul_eq_mul, huv, mul_one]


end SepPairs
end
end GaloisGroups.E2E.Primitive.PhaseC_HA

import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F1
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebra

/-!
# Algebraic Foundations for `PA` with `F1` Partition Components (`Theorem B.2`)

Tier 0 algebraic core for `PhaseB_PA_Cameron_F1`:
1. `IsPAF1Comp`: `IsPAType` predicate specialized to `PhaseD_AS.F1.IsF1PartitionAS`.
2. Exact equipartition cardinality `m * (a!^b * b!) = (a * b)!` and `f1_a_eq_two_card_le_pow_eight`.
3. Quantitative bounds `f1_d_ge_eight_and_four_pow_lt` (`8 ≤ d`, `d ≤ Nat.sqrt (2 * m)`, `4^d < m^4`).
4. QRH-free giant certification `f1_giant_cert_of_irred` via `PraegerSaxl1980`.
5. Reducible `b = 2` (`1 + (d - 1)`) Cameron bridge `f1_b2_reducible_is_cameron`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open scoped Pointwise Polynomial commutatorElement

noncomputable section

/-! ## Section 1: `IsPAF1Comp` Predicate -/

/-- `GalLab f ℓ` is of O'Nan–Scott type `PA` whose primitive almost simple component `H` on
`Fin m` belongs to family `F1` (`PhaseD_AS.F1.IsF1PartitionAS`). -/
def IsPAF1Comp (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (m r : ℕ) (H S : Subgroup (Perm (Fin m))),
    2 ≤ r ∧ IsPreprimitive H (Fin m) ∧ IsAlmostSimple H ∧ IsF1PartitionAS H ∧
    S ≤ H ∧ (S.subgroupOf H).Normal ∧ IsSimpleGroup S ∧ (∃ x y : S, x * y ≠ y * x) ∧
    ∃ ι : Fin f.natDegree ≃ (Fin r → Fin m),
      let G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
      baseGroup S r ≤ G' ∧ G' ≤ productGroup H r ∧
      (∀ i j : Fin r, ∃ g ∈ G', ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm (Fin m),
        (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j)

theorem isPAType_of_isPAF1Comp {f : ℤ[X]} {ℓ : Labelling f} (h : IsPAF1Comp f ℓ) :
    IsPAType (GalLab f ℓ) := by
  obtain ⟨m, r, H, S, hr, hprim, hAS, -, hSH, hSn, hSsimp, hSnonab, ι, hBase, hTop, hTrans⟩ := h
  exact ⟨Fin m, inferInstance, inferInstance, r, H, S, hr, hprim, hAS,
    hSH, hSn, hSsimp, hSnonab, ι, hBase, hTop, hTrans⟩

/-! ## Section 2: Equipartition Cardinality and `f1_a_eq_two_card_le_pow_eight` -/

section EquipartitionCard

/-- Canonical `(a^b)`-equipartition of `Fin (a * b)` into residue blocks `i / a = j`. -/
def baseEquipartitionAB (a b : ℕ) (ha : 1 ≤ a) (_hb : 1 ≤ b) : Equipartition a b (a * b) :=
  ⟨(Finset.univ : Finset (Fin b)).image fun j =>
      (Finset.univ : Finset (Fin (a * b))).filter fun i => i.1 / a = j.1, by
    have ha0 : 0 < a := by omega
    have hinjB : Function.Injective fun j : Fin b =>
        (Finset.univ : Finset (Fin (a * b))).filter fun i => i.1 / a = j.1 := fun j₁ j₂ hj => by
      let x₁ : Fin (a * b) := ⟨j₁.1 * a, by nlinarith [j₁.2]⟩
      have hx1 : x₁ ∈ (Finset.univ : Finset (Fin (a * b))).filter fun i => i.1 / a = j₁.1 := by simp [x₁, Nat.mul_div_left _ ha0]
      have hx2 := (congrArg (x₁ ∈ ·) hj).mp hx1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₁, Nat.mul_div_left _ ha0] at hx2
      exact Fin.ext hx2
    refine ⟨by rw [Finset.card_image_of_injective _ hinjB, Finset.card_fin], fun B hB => ?_, fun B₁ hB₁ B₂ hB₂ hne => ?_, ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hB
      let f : Fin a ↪ Fin (a * b) := ⟨fun t => ⟨j.1 * a + t.1, by nlinarith [j.2, t.2]⟩,
        fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
      have himg : (Finset.univ : Finset (Fin (a * b))).filter (fun i => i.1 / a = j.1) = Finset.univ.map f := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff, f]
        refine ⟨fun hdiv => ⟨⟨i.1 % a, Nat.mod_lt _ ha0⟩, by have := Nat.div_add_mod i.1 a; rw [hdiv, Nat.mul_comm] at this; exact this⟩,
          fun ⟨t, ht⟩ => by change j.1 * a + t.1 = i.1 at ht; rw [← ht, Nat.add_comm, Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt t.2, zero_add]⟩
      rw [himg, Finset.card_map, Finset.card_fin]
    · obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.1 hB₁; obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.1 hB₂
      refine Finset.disjoint_left.2 fun i hi1 hi2 => hne ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; rw [Fin.ext (hi1.symm.trans hi2)]
    · ext i; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨_, ⟨⟨i.1 / a, Nat.div_lt_of_lt_mul i.2⟩, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩⟩

/-- Product bijection `Fin (a * b) ≃ Fin b × Fin a` matching the blocks of `baseEquipartitionAB`. -/
def finMulEquiv (a b : ℕ) (ha : 1 ≤ a) : Fin (a * b) ≃ Fin b × Fin a where
  toFun i := (⟨i.1 / a, Nat.div_lt_of_lt_mul i.2⟩, ⟨i.1 % a, Nat.mod_lt _ (by omega)⟩)
  invFun p := ⟨p.1.1 * a + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
  left_inv i := Fin.ext (by have := Nat.div_add_mod i.1 a; rw [Nat.mul_comm] at this; exact this)
  right_inv p := by
    have ha0 : 0 < a := by omega
    ext
    · simp only [Nat.add_comm (p.1.1 * a), Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt p.2.2, zero_add]
    · simp only [Nat.add_comm (p.1.1 * a), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]

/-- `Perm (Fin (a * b))` acts transitively on `Equipartition a b (a * b)`. -/
theorem partAct_transitive {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (P : Equipartition a b (a * b)) :
    ∃ σ : Perm (Fin (a * b)), partAct σ (baseEquipartitionAB a b ha hb) = P := by
  classical
  obtain ⟨hcard, hsz, hdisj, -⟩ := P.2
  let eB : Fin b ≃ P.1 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let eA : ∀ j : Fin b, Fin a ≃ (eB j).1 := fun j => (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsz _ (eB j).2])).symm
  let f : Fin (a * b) → Fin (a * b) := fun i => let p := finMulEquiv a b ha i; (eA p.1 p.2).1
  have hf_inj : Function.Injective f := fun i₁ i₂ h => by
    let p₁ := finMulEquiv a b ha i₁; let p₂ := finMulEquiv a b ha i₂
    have h' : (eA p₁.1 p₁.2).1 = (eA p₂.1 p₂.2).1 := h
    have hp1 : p₁.1 = p₂.1 := by
      by_contra hne
      have hmem2 : (eA p₁.1 p₁.2).1 ∈ (eB p₂.1).1 := by rw [h']; exact (eA p₂.1 p₂.2).2
      exact Finset.disjoint_left.1 (hdisj _ (eB p₁.1).2 _ (eB p₂.1).2 fun e => hne (eB.injective (Subtype.ext e)))
        (eA p₁.1 p₁.2).2 hmem2
    have h'' : (eA p₁.1 p₁.2).1 = (eA p₁.1 p₂.2).1 := h'.trans (congrArg (fun j => (eA j p₂.2).1) hp1.symm)
    have hp2 : p₁.2 = p₂.2 := (eA p₁.1).injective (Subtype.ext h'')
    exact (finMulEquiv a b ha).injective (Prod.ext hp1 hp2)
  let σ : Perm (Fin (a * b)) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
  have hblk_eq : ∀ j : Fin b, ((Finset.univ : Finset (Fin (a * b))).filter fun i => i.1 / a = j.1).map σ.toEmbedding = (eB j).1 := fun j => by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨i, hi, hix⟩ => by rw [← hix]; change (eA (finMulEquiv a b ha i).1 _).1 ∈ (eB j).1; rw [show (finMulEquiv a b ha i).1 = j from Fin.ext hi]; exact (eA j _).2,
      fun hx => ⟨(finMulEquiv a b ha).symm (j, (eA j).symm ⟨x, hx⟩),
        congrArg Fin.val (congrArg Prod.fst ((finMulEquiv a b ha).apply_symm_apply _)),
        by show f ((finMulEquiv a b ha).symm (j, (eA j).symm ⟨x, hx⟩)) = x
           dsimp only [f]; rw [(finMulEquiv a b ha).apply_symm_apply]
           exact congrArg Subtype.val ((eA j).apply_symm_apply ⟨x, hx⟩)⟩⟩
  refine ⟨σ, Subtype.ext (Finset.ext fun B => by rw [partAct_swap_mem_iff]; exact ⟨fun ⟨_, hB₀, h⟩ => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hB₀; rw [h, hblk_eq j]; exact (eB j).2,
    fun hB => ⟨_, Finset.mem_image.2 ⟨eB.symm ⟨B, hB⟩, Finset.mem_univ _, rfl⟩,
      ((hblk_eq _).trans (congrArg Subtype.val (eB.apply_symm_apply ⟨B, hB⟩))).symm⟩⟩)⟩

/-- Exact cardinality of `(a^b)`-equipartitions:
`|Equipartition a b (a * b)| * (a! ^ b * b!) = (a * b)!`. -/
theorem card_equipartition_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.card (Equipartition a b (a * b)) * (Nat.factorial a ^ b * Nat.factorial b) = Nat.factorial (a * b) := by
  classical
  let P₀ := baseEquipartitionAB a b ha hb
  let act := partActHom a b (a * b)
  let Stab : Subgroup (Perm (Fin (a * b))) :=
    { carrier := {σ | act σ P₀ = P₀}
      one_mem' := by simp
      mul_mem' := fun {σ₁ σ₂} h₁ h₂ => by change act (σ₁ * σ₂) P₀ = P₀; rw [map_mul, Perm.mul_apply, h₂, h₁]
      inv_mem' := fun {σ} h => by
        change act σ⁻¹ P₀ = P₀
        have h1 : act (σ⁻¹ * σ) P₀ = P₀ := by rw [inv_mul_cancel, map_one, Perm.one_apply]
        rwa [map_mul, Perm.mul_apply, h] at h1 }
  let qEquiv : (Perm (Fin (a * b)) ⧸ Stab) ≃ Equipartition a b (a * b) :=
    Equiv.ofBijective (Quotient.lift (fun σ => act σ P₀) fun σ₁ σ₂ h => by
      have h1 : act (σ₁⁻¹ * σ₂) P₀ = P₀ := QuotientGroup.leftRel_apply.1 h
      have h2 := congrArg (act σ₁) h1; rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel_left] at h2; exact h2.symm)
      ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun σ₁ σ₂ hEq => Quotient.sound (by
        have hEq' : act σ₁ P₀ = act σ₂ P₀ := hEq
        change QuotientGroup.leftRel Stab σ₁ σ₂
        rw [QuotientGroup.leftRel_apply]; change act (σ₁⁻¹ * σ₂) P₀ = P₀
        rw [map_mul, Perm.mul_apply, ← hEq', ← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.one_apply])) h,
       fun P => let ⟨σ, hσ⟩ := partAct_transitive ha hb P; ⟨QuotientGroup.mk σ, hσ⟩⟩
  let eM := finMulEquiv a b ha
  let blk : Fin b → Finset (Fin (a * b)) := fun j => (Finset.univ : Finset (Fin (a * b))).filter fun i => i.1 / a = j.1
  have hblk_mem : ∀ j, blk j ∈ P₀.1 := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
  have hblk_iff : ∀ j i, i ∈ blk j ↔ (eM i).1 = j := fun j i => by simp [blk, eM, finMulEquiv, Fin.ext_iff]
  let fromPair : Perm (Fin b) × (Fin b → Perm (Fin a)) → Stab := fun p =>
    let σ : Perm (Fin (a * b)) := eM.symm.permCongr
      ⟨fun q => (p.1 q.1, p.2 q.1 q.2), fun q => (p.1⁻¹ q.1, (p.2 (p.1⁻¹ q.1))⁻¹ q.2), fun ⟨_, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩
    have hmap : ∀ j, (blk j).map σ.toEmbedding = blk (p.1 j) := fun j => by
      ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, hblk_iff]
      refine ⟨fun ⟨i, hi, hix⟩ => by rw [← hix]; change (eM (eM.symm (p.1 (eM i).1, _))).1 = _; rw [eM.apply_symm_apply, hi],
        fun hx => ⟨eM.symm (j, (p.2 j)⁻¹ (eM x).2), by simp, by
          change eM.symm (p.1 (eM (eM.symm _)).1, p.2 (eM (eM.symm _)).1 (eM (eM.symm _)).2) = x
          rw [eM.apply_symm_apply]; dsimp only; rw [PhaseA_TW_HC_CD.perm_inv_apply_self (p.2 j) (eM x).2, ← hx]; exact eM.symm_apply_apply x⟩⟩
    ⟨σ, Subtype.ext (Finset.ext fun B => by
      change B ∈ (partAct σ P₀).1 ↔ B ∈ P₀.1
      rw [partAct_swap_mem_iff]
      exact ⟨fun ⟨_, hB₀, h⟩ => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hB₀; rw [h, hmap j]; exact hblk_mem (p.1 j),
        fun hB => by obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hB; exact ⟨blk (p.1⁻¹ j'), hblk_mem _, ((hmap _).trans (by rw [PhaseA_TW_HC_CD.perm_inv_apply_self])).symm⟩⟩)⟩
  have hfrom_bij : Function.Bijective fromPair := ⟨fun ⟨τ₁, π₁⟩ ⟨τ₂, π₂⟩ h => by
    have hpt : ∀ j t, (τ₁ j, π₁ j t) = (τ₂ j, π₂ j t) := fun j t => by
      have h1 := congrArg (fun g : Perm (Fin (a * b)) => eM (g (eM.symm (j, t)))) (congrArg Subtype.val h)
      simpa [fromPair, Equiv.permCongr_apply] using h1
    exact Prod.ext (Equiv.ext fun j => congrArg Prod.fst (hpt j ⟨0, by omega⟩)) (funext fun j => Equiv.ext fun t => congrArg Prod.snd (hpt j t)),
   fun ⟨σ, hσ⟩ => by
    have hexτ : ∀ j : Fin b, ∃ j' : Fin b, (blk j).map σ.toEmbedding = blk j' := fun j => by
      have hmem : (blk j).map σ.toEmbedding ∈ P₀.1 := by rw [← hσ]; exact (partAct_swap_mem_iff P₀ σ _).2 ⟨blk j, hblk_mem j, rfl⟩
      obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 hmem; exact ⟨j', hj'.symm⟩
    choose τFun hτFun using hexτ
    have hτ_inj : Function.Injective τFun := fun j₁ j₂ h => by
      have hblk_eq := Finset.map_injective σ.toEmbedding ((hτFun j₁).trans (h ▸ (hτFun j₂).symm))
      have h0 : eM.symm (j₁, ⟨0, by omega⟩) ∈ blk j₂ := by rw [← hblk_eq, hblk_iff]; simp
      simpa [hblk_iff] using h0
    let τ : Perm (Fin b) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.1 hτ_inj)
    have hfst : ∀ j t, (eM (σ (eM.symm (j, t)))).1 = τ j := fun j t => (hblk_iff (τ j) _).1 <|
      (hτFun j) ▸ Finset.mem_map.2 ⟨eM.symm (j, t), (hblk_iff j _).2 (by simp), rfl⟩
    let πFun : Fin b → Fin a → Fin a := fun j t => (eM (σ (eM.symm (j, t)))).2
    have hπ_inj : ∀ j, Function.Injective (πFun j) := fun j t₁ t₂ h =>
      congrArg Prod.snd (eM.symm.injective (σ.injective (eM.injective (Prod.ext ((hfst j t₁).trans (hfst j t₂).symm) h))))
    refine ⟨(τ, fun j => Equiv.ofBijective (πFun j) (Finite.injective_iff_bijective.1 (hπ_inj j))), Subtype.ext (Equiv.ext fun i => eM.injective ?_)⟩
    have hi : eM.symm (eM i) = i := eM.symm_apply_apply i
    dsimp only [fromPair]; rw [Equiv.permCongr_apply, Equiv.symm_symm, eM.apply_symm_apply, Equiv.coe_fn_mk]
    exact Prod.ext (by rw [← hfst (eM i).1 (eM i).2, hi]) (by simp [πFun, hi])⟩
  have hcardStab : Nat.card Stab = Nat.factorial a ^ b * Nat.factorial b := by
    rw [← Nat.card_congr (Equiv.ofBijective fromPair hfrom_bij), Nat.card_prod, Nat.card_perm, Nat.card_fun,
      Nat.card_perm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Stab
  rw [Nat.card_congr qEquiv, hcardStab, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at hmul
  exact hmul.symm

/-- Recurrence in `b`: `m(a, b + 1) = m(a, b) * C(a * b + a - 1, a - 1)`. -/
theorem card_equipartition_succ_b {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.card (Equipartition a (b + 1) (a * (b + 1))) =
      Nat.card (Equipartition a b (a * b)) * Nat.choose (a * b + a - 1) (a - 1) := by
  have h1 := card_equipartition_mul ha hb; have h2 := card_equipartition_mul ha (by omega : 1 ≤ b + 1)
  have hchoose := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ a * b + a - 1 by omega)
  rw [show a * b + a - 1 - (a - 1) = a * b by omega] at hchoose
  have hfac_ab : Nat.factorial (a * (b + 1)) = a * (b + 1) * Nat.factorial (a * b + a - 1) := by
    have h1ab : 1 ≤ a * b + a := by nlinarith
    have heq : a * (b + 1) = (a * b + a - 1) + 1 := by rw [Nat.sub_add_cancel h1ab]; ring
    conv_lhs => rw [heq, Nat.factorial_succ]
    rw [← heq]
  have hfac_a : a * Nat.factorial (a - 1) = Nat.factorial a := by
    conv_rhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ]
    rw [show a - 1 + 1 = a by omega]
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos a)) (Nat.factorial_pos (b + 1)))
  rw [h2, hfac_ab, ← hchoose]
  calc a * (b + 1) * (Nat.choose (a * b + a - 1) (a - 1) * Nat.factorial (a - 1) * Nat.factorial (a * b))
      = (a * Nat.factorial (a - 1)) * (b + 1) * Nat.choose (a * b + a - 1) (a - 1) *
          (Nat.card (Equipartition a b (a * b)) * (Nat.factorial a ^ b * Nat.factorial b)) := by rw [← h1]; ring
    _ = Nat.card (Equipartition a b (a * b)) * Nat.choose (a * b + a - 1) (a - 1) *
          (Nat.factorial a ^ (b + 1) * Nat.factorial (b + 1)) := by rw [hfac_a, pow_succ, Nat.factorial_succ]; ring

theorem card_equipartition_one_b {a : ℕ} (ha : 1 ≤ a) : Nat.card (Equipartition a 1 (a * 1)) = 1 :=
  Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos a) (by simpa using card_equipartition_mul ha le_rfl)

theorem card_equipartition_b_two {a : ℕ} (ha : 1 ≤ a) :
    Nat.card (Equipartition a 2 (a * 2)) = Nat.choose (2 * a - 1) (a - 1) := by
  have h := card_equipartition_succ_b ha (b := 1) le_rfl
  rw [card_equipartition_one_b ha, one_mul, show a * 1 + a - 1 = 2 * a - 1 by omega] at h; exact h

/-- When `a = 2` and `b ≥ 2`, `|S_{2b}| ≤ m^8` (dispatched to `PolyOrder`). -/
theorem f1_a_eq_two_card_le_pow_eight {b : ℕ} (hb : 2 ≤ b) :
    let m := Nat.card (Equipartition 2 b (2 * b))
    Nat.card (Perm (Fin (2 * b))) ≤ m ^ 8 ∧ Nat.factorial (2 * b) ≤ m ^ 8 := by
  intro m
  have hrec : ∀ k : ℕ, 1 ≤ k → Nat.card (Equipartition 2 (k + 1) (2 * (k + 1))) =
      Nat.card (Equipartition 2 k (2 * k)) * (2 * k + 1) := fun k hk => by
    simpa [Nat.choose_one_right, show 2 * k + 2 - 1 = 2 * k + 1 by omega] using card_equipartition_succ_b (a := 2) (b := k) (by omega) hk
  have hstep1 : ∀ k : ℕ, 1 ≤ k → 2 ^ k * Nat.factorial k ≤ 2 * k * Nat.card (Equipartition 2 k (2 * k)) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => rw [card_equipartition_one_b (a := 2) (by omega)]; norm_num
    | succ k hk ih =>
      rw [hrec k hk, pow_succ, Nat.factorial_succ]
      calc 2 ^ k * 2 * ((k + 1) * Nat.factorial k) = 2 * (k + 1) * (2 ^ k * Nat.factorial k) := by ring
        _ ≤ 2 * (k + 1) * (2 * k * Nat.card (Equipartition 2 k (2 * k))) := Nat.mul_le_mul_left _ ih
        _ ≤ 2 * (k + 1) * ((2 * k + 1) * Nat.card (Equipartition 2 k (2 * k))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = 2 * (k + 1) * (Nat.card (Equipartition 2 k (2 * k)) * (2 * k + 1)) := by ring
  have hstep2 : ∀ k : ℕ, 2 ≤ k → 2 * k ≤ Nat.card (Equipartition 2 k (2 * k)) ^ 2 := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have h2 := hrec 1 le_rfl; rw [card_equipartition_one_b (a := 2) (by omega)] at h2; rw [h2]; norm_num
    | succ k hk ih =>
      rw [hrec k (by omega)]
      have hsq : 4 * (2 * k) ≤ (Nat.card (Equipartition 2 k (2 * k)) * (2 * k + 1)) ^ 2 := by
        calc 4 * (2 * k) ≤ 4 * Nat.card (Equipartition 2 k (2 * k)) ^ 2 := Nat.mul_le_mul_left 4 ih
          _ ≤ (2 * k + 1) ^ 2 * Nat.card (Equipartition 2 k (2 * k)) ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
          _ = (Nat.card (Equipartition 2 k (2 * k)) * (2 * k + 1)) ^ 2 := by ring
      omega
  have hfac_eq := card_equipartition_mul (a := 2) (b := b) (by omega) (by omega)
  rw [show Nat.factorial 2 = 2 by decide] at hfac_eq
  have hm_pos : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    have h1 : 2 * b ≤ m ^ 2 := hstep2 b hb; rw [hm0] at h1; omega
  have hle8 : Nat.factorial (2 * b) ≤ m ^ 8 :=
    (calc Nat.factorial (2 * b) = m * (2 ^ b * Nat.factorial b) := hfac_eq.symm
      _ ≤ m * (2 * b * m) := Nat.mul_le_mul_left m (hstep1 b (by omega))
      _ = 2 * b * m ^ 2 := by ring
      _ ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ (hstep2 b hb)
      _ = m ^ 4 := by ring).trans (Nat.pow_le_pow_right hm_pos (by omega))
  exact ⟨by rwa [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin], hle8⟩

end EquipartitionCard

/-! ## Section 3: Degree Bounds and `4 ^ d < m ^ 4` (`f1_d_ge_eight_and_four_pow_lt`) -/

section DegreeBounds

private theorem three_mul_choose_le_choose_succ {a : ℕ} (ha : 1 ≤ a) :
    3 * Nat.choose (2 * a - 1) (a - 1) ≤ Nat.choose (2 * (a + 1) - 1) a := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ 2 * a - 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * (a + 1) - 1 by omega)
  rw [show 2 * a - 1 - (a - 1) = a by omega] at h1; rw [show 2 * (a + 1) - 1 - a = a + 1 by omega] at h2
  have hfac_top : Nat.factorial (2 * (a + 1) - 1) = (2 * a + 1) * (2 * a) * Nat.factorial (2 * a - 1) := by
    have e1 : 2 * (a + 1) - 1 = (2 * a) + 1 := by omega
    have e2 : 2 * a = (2 * a - 1) + 1 := by omega
    rw [e1, Nat.factorial_succ]; conv_lhs => rw [e2, Nat.factorial_succ]
    rw [← e2]; ring
  have hfac_a : Nat.factorial a = a * Nat.factorial (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ]
    rw [show a - 1 + 1 = a by omega]
  have hident : (a + 1) * Nat.choose (2 * (a + 1) - 1) a = 2 * (2 * a + 1) * Nat.choose (2 * a - 1) (a - 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos a))
    calc (a + 1) * Nat.choose (2 * (a + 1) - 1) a * (Nat.factorial a * Nat.factorial a)
        = Nat.choose (2 * (a + 1) - 1) a * Nat.factorial a * ((a + 1) * Nat.factorial a) := by ring
      _ = Nat.choose (2 * (a + 1) - 1) a * Nat.factorial a * Nat.factorial (a + 1) := by rw [Nat.factorial_succ]
      _ = Nat.factorial (2 * (a + 1) - 1) := h2
      _ = (2 * a + 1) * (2 * a) * (Nat.choose (2 * a - 1) (a - 1) * Nat.factorial (a - 1) * Nat.factorial a) := by rw [hfac_top, ← h1]
      _ = 2 * (2 * a + 1) * Nat.choose (2 * a - 1) (a - 1) * ((a * Nat.factorial (a - 1)) * Nat.factorial a) := by ring
      _ = 2 * (2 * a + 1) * Nat.choose (2 * a - 1) (a - 1) * (Nat.factorial a * Nat.factorial a) := by rw [← hfac_a]
  nlinarith

private theorem two_pow_lt_choose_three {a : ℕ} (ha : 3 ≤ a) :
    2 ^ a < Nat.choose (3 * a - 1) (a - 1) := by
  induction a, ha using Nat.le_induction with
  | base => norm_num [show Nat.choose 8 2 = 28 by decide]
  | succ a ha ih =>
    have h1 := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ 3 * a - 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show a ≤ 3 * (a + 1) - 1 by omega)
    rw [show 3 * a - 1 - (a - 1) = 2 * a by omega] at h1; rw [show 3 * (a + 1) - 1 - a = 2 * a + 2 by omega] at h2
    have hfac_top : Nat.factorial (3 * (a + 1) - 1) = (3 * a + 2) * (3 * a + 1) * (3 * a) * Nat.factorial (3 * a - 1) := by
      have e1 : 3 * (a + 1) - 1 = (3 * a + 1) + 1 := by omega
      have e2 : 3 * a + 1 = (3 * a) + 1 := by omega
      have e3 : 3 * a = (3 * a - 1) + 1 := by omega
      rw [e1, Nat.factorial_succ]; conv_lhs => rw [e2, Nat.factorial_succ]
      conv_lhs => rw [e3, Nat.factorial_succ]
      rw [← e3]; ring
    have hfac_a : Nat.factorial a = a * Nat.factorial (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ]
      rw [show a - 1 + 1 = a by omega]
    have hfac_2a : Nat.factorial (2 * a + 2) = (2 * a + 2) * (2 * a + 1) * Nat.factorial (2 * a) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    have hident : (2 * a + 2) * (2 * a + 1) * Nat.choose (3 * (a + 1) - 1) a =
        3 * (3 * a + 2) * (3 * a + 1) * Nat.choose (3 * a - 1) (a - 1) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos (2 * a)))
      calc (2 * a + 2) * (2 * a + 1) * Nat.choose (3 * (a + 1) - 1) a * (Nat.factorial a * Nat.factorial (2 * a))
          = Nat.choose (3 * (a + 1) - 1) a * Nat.factorial a * ((2 * a + 2) * (2 * a + 1) * Nat.factorial (2 * a)) := by ring
        _ = Nat.factorial (3 * (a + 1) - 1) := by rw [← hfac_2a]; exact h2
        _ = (3 * a + 2) * (3 * a + 1) * (3 * a) * (Nat.choose (3 * a - 1) (a - 1) * Nat.factorial (a - 1) * Nat.factorial (2 * a)) := by rw [hfac_top, ← h1]
        _ = 3 * (3 * a + 2) * (3 * a + 1) * Nat.choose (3 * a - 1) (a - 1) * ((a * Nat.factorial (a - 1)) * Nat.factorial (2 * a)) := by ring
        _ = 3 * (3 * a + 2) * (3 * a + 1) * Nat.choose (3 * a - 1) (a - 1) * (Nat.factorial a * Nat.factorial (2 * a)) := by rw [← hfac_a]
    have hcoeff : 2 * ((2 * a + 2) * (2 * a + 1)) ≤ 3 * (3 * a + 2) * (3 * a + 1) := by nlinarith
    have hmul : (2 * a + 2) * (2 * a + 1) * 2 ^ (a + 1) < (2 * a + 2) * (2 * a + 1) * Nat.choose (3 * (a + 1) - 1) a := by
      rw [hident, pow_succ']
      calc (2 * a + 2) * (2 * a + 1) * (2 * 2 ^ a)
          = 2 * ((2 * a + 2) * (2 * a + 1)) * 2 ^ a := by ring
        _ ≤ 3 * (3 * a + 2) * (3 * a + 1) * 2 ^ a := Nat.mul_le_mul_right _ hcoeff
        _ < 3 * (3 * a + 2) * (3 * a + 1) * Nat.choose (3 * a - 1) (a - 1) := Nat.mul_lt_mul_of_pos_left ih (by positivity)
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- Core quantitative bounds for all `a ≥ 3, b ≥ 2` with `d = a * b ≥ 8`:
`d * d ≤ 2 * m`, `2 ^ d < m ^ 2`, and `4 ^ d < m ^ 4`. -/
theorem f1_bounds_of_d_ge_eight {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hd8 : 8 ≤ a * b) :
    let d := a * b; let m := Nat.card (Equipartition a b d)
    d * d ≤ 2 * m ∧ 2 ^ d < m ^ 2 ∧ 4 ^ d < m ^ 4 := by
  have hbase_b2 : ∀ a' : ℕ, 4 ≤ a' →
      (a' * 2) * (a' * 2) ≤ 2 * Nat.card (Equipartition a' 2 (a' * 2)) ∧
      2 ^ (a' * 2) < Nat.card (Equipartition a' 2 (a' * 2)) ^ 2 := fun a' ha' => by
    induction a', ha' using Nat.le_induction with
    | base => rw [card_equipartition_b_two (by omega)]; norm_num [show Nat.choose 7 3 = 35 by decide]
    | succ a' ha' ih =>
      rw [card_equipartition_b_two (by omega)] at ih ⊢
      rw [Nat.add_sub_cancel]
      have h3 := three_mul_choose_le_choose_succ (by omega : 1 ≤ a')
      refine ⟨by nlinarith, ?_⟩
      rw [show 2 ^ ((a' + 1) * 2) = 4 * 2 ^ (a' * 2) by rw [show (a' + 1) * 2 = a' * 2 + 2 by ring, pow_add]; ring]
      nlinarith
  have hmain : (a * b) * (a * b) ≤ 2 * Nat.card (Equipartition a b (a * b)) ∧
      2 ^ (a * b) < Nat.card (Equipartition a b (a * b)) ^ 2 := by
    by_cases ha3 : a = 3
    · subst ha3; have hb3 : 3 ≤ b := by omega
      induction b, hb3 using Nat.le_induction with
      | base =>
        have h1 := card_equipartition_succ_b (a := 3) (b := 2) (by omega) (by omega)
        rw [card_equipartition_b_two (by omega)] at h1
        norm_num [show Nat.choose 5 2 = 10 by decide, show Nat.choose 8 2 = 28 by decide] at h1
        rw [h1]; norm_num
      | succ b hb3 ih =>
        have ih' := ih (by omega) (by omega)
        rw [card_equipartition_succ_b (by omega) (by omega)]
        have hch : 55 ≤ Nat.choose (3 * b + 3 - 1) (3 - 1) :=
          (show 55 = Nat.choose 11 2 by decide).trans_le (Nat.choose_le_choose 2 (by omega))
        refine ⟨?_, ?_⟩
        · calc 3 * (b + 1) * (3 * (b + 1)) ≤ 4 * (3 * b * (3 * b)) := by nlinarith
            _ ≤ 4 * (2 * Nat.card (Equipartition 3 b (3 * b))) := Nat.mul_le_mul_left 4 ih'.1
            _ ≤ 55 * (2 * Nat.card (Equipartition 3 b (3 * b))) := Nat.mul_le_mul_right _ (by norm_num)
            _ ≤ Nat.choose (3 * b + 3 - 1) (3 - 1) * (2 * Nat.card (Equipartition 3 b (3 * b))) := Nat.mul_le_mul_right _ hch
            _ = 2 * (Nat.card (Equipartition 3 b (3 * b)) * Nat.choose (3 * b + 3 - 1) (3 - 1)) := by ring
        · rw [show 2 ^ (3 * (b + 1)) = 8 * 2 ^ (3 * b) by rw [show 3 * (b + 1) = 3 * b + 3 by ring, pow_add]; ring]
          have h8 : 8 ≤ Nat.choose (3 * b + 3 - 1) (3 - 1) ^ 2 := by nlinarith
          calc 8 * 2 ^ (3 * b) < 8 * Nat.card (Equipartition 3 b (3 * b)) ^ 2 := Nat.mul_lt_mul_of_pos_left ih'.2 (by norm_num)
            _ ≤ Nat.choose (3 * b + 3 - 1) (3 - 1) ^ 2 * Nat.card (Equipartition 3 b (3 * b)) ^ 2 := Nat.mul_le_mul_right _ h8
            _ = (Nat.card (Equipartition 3 b (3 * b)) * Nat.choose (3 * b + 3 - 1) (3 - 1)) ^ 2 := by ring
    · have ha4 : 4 ≤ a := by omega
      induction b, hb using Nat.le_induction with
      | base => exact hbase_b2 a ha4
      | succ b hb ih =>
        have ih' := ih (by nlinarith)
        rw [card_equipartition_succ_b (by omega) (by omega)]
        have h3a_le : 3 * a ≤ a * b + a := by nlinarith
        have hch : 2 ^ a < Nat.choose (a * b + a - 1) (a - 1) :=
          (two_pow_lt_choose_three ha).trans_le (Nat.choose_le_choose (a - 1) (Nat.sub_le_sub_right h3a_le 1))
        have h2a16 : 16 ≤ 2 ^ a := (by norm_num : 16 = 2 ^ 4).trans_le (Nat.pow_le_pow_right (by norm_num) ha4)
        have h4C : 4 ≤ Nat.choose (a * b + a - 1) (a - 1) := by omega
        refine ⟨?_, ?_⟩
        · calc a * (b + 1) * (a * (b + 1)) ≤ 4 * (a * b * (a * b)) := by nlinarith
            _ ≤ 4 * (2 * Nat.card (Equipartition a b (a * b))) := Nat.mul_le_mul_left 4 ih'.1
            _ ≤ Nat.choose (a * b + a - 1) (a - 1) * (2 * Nat.card (Equipartition a b (a * b))) := Nat.mul_le_mul_right _ h4C
            _ = 2 * (Nat.card (Equipartition a b (a * b)) * Nat.choose (a * b + a - 1) (a - 1)) := by ring
        · rw [show 2 ^ (a * (b + 1)) = 2 ^ a * 2 ^ (a * b) by rw [mul_add, mul_one, pow_add, mul_comm]]
          have hsq_le : 2 ^ a ≤ Nat.choose (a * b + a - 1) (a - 1) ^ 2 :=
            hch.le.trans (Nat.le_self_pow (by norm_num) _)
          calc 2 ^ a * 2 ^ (a * b)
              < 2 ^ a * Nat.card (Equipartition a b (a * b)) ^ 2 := Nat.mul_lt_mul_of_pos_left ih'.2 (Nat.pow_pos (by norm_num))
            _ ≤ Nat.choose (a * b + a - 1) (a - 1) ^ 2 * Nat.card (Equipartition a b (a * b)) ^ 2 := Nat.mul_le_mul_right _ hsq_le
            _ = (Nat.card (Equipartition a b (a * b)) * Nat.choose (a * b + a - 1) (a - 1)) ^ 2 := by ring
  refine ⟨hmain.1, hmain.2, ?_⟩
  rw [show 4 ^ (a * b) = (2 ^ (a * b)) ^ 2 by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm],
    show Nat.card (Equipartition a b (a * b)) ^ 4 = (Nat.card (Equipartition a b (a * b)) ^ 2) ^ 2 by ring]
  exact Nat.pow_lt_pow_left hmain.2 (by norm_num)

/-- For `a ≥ 3, b ≥ 2`, `d = a * b`, `m = |Equipartition a b d|`, and `H₁ ≤ (partActHom a b d).range`
with `m ^ 8 < |H₁|`, proves `8 ≤ d`, `d ≤ Nat.sqrt (2 * m)`, and `4 ^ d < m ^ 4`. -/
theorem f1_d_ge_eight_and_four_pow_lt {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    {H₁ : Subgroup (Perm (Equipartition a b (a * b)))}
    (hH₁ : H₁ ≤ (partActHom a b (a * b)).range)
    (hord : Nat.card (Equipartition a b (a * b)) ^ 8 < Nat.card H₁) :
    let d := a * b; let m := Nat.card (Equipartition a b d)
    8 ≤ d ∧ d ≤ Nat.sqrt (2 * m) ∧ 4 ^ d < m ^ 4 := by
  have hcardH : Nat.card H₁ ≤ Nat.factorial (a * b) :=
    ((Subgroup.card_le_of_le hH₁).trans (Nat.card_le_card_of_surjective _ (partActHom a b (a * b)).rangeRestrict_surjective)).trans_eq
      (by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin])
  have hd8 : 8 ≤ a * b := by
    by_contra hlt; have ha3 : a = 3 := by nlinarith
    have hb2 : b = 2 := by nlinarith
    subst ha3; subst hb2
    have hm10 : Nat.card (Equipartition 3 2 (3 * 2)) = 10 := by rw [card_equipartition_b_two (by omega)]; decide
    have hfac6 : Nat.factorial (3 * 2) = 720 := by decide
    rw [hm10] at hord; omega
  obtain ⟨hsq, -, h4⟩ := f1_bounds_of_d_ge_eight ha hb hd8
  exact ⟨hd8, Nat.le_sqrt.2 hsq, h4⟩

end DegreeBounds

/-! ## Section 4: Shared Block-Grid Helper and QRH-Free Giant Certification (`f1_giant_cert_of_irred`) -/

section GiantCert

/-- Any nontrivial block `B₀` of a transitive group `H ≤ Perm (Fin n)` partitions `Fin n` into an
`s × t` grid (`s, t ≥ 2`, `s * t = n`) whose rows are the `H`-translates of `B₀`. -/
private theorem nontrivialBlock_grid {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (htransPt : IsPretransitive H (Fin n)) {B₀ : Set (Fin n)} (hB₀ : IsBlock H B₀)
    (hnt : ¬ IsTrivialBlock B₀) :
    ∃ (s t : ℕ) (blkSet : Finset (Finset (Fin n))) (eS : Fin s ≃ blkSet) (eGrid : Fin s × Fin t ≃ Fin n),
      s * t = n ∧ 2 ≤ s ∧ 2 ≤ t ∧
      (∀ r c, eGrid (r, c) ∈ (eS r).1) ∧
      (∀ C₁ ∈ blkSet, ∀ C₂ ∈ blkSet, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      (∀ h : H, ∀ C ∈ blkSet, C.map h.1.toEmbedding ∈ blkSet) := by
  classical
  obtain ⟨u₀, hu₀, u₁, hu₁, hune⟩ := Set.not_subsingleton_iff.1 (fun h => hnt (Or.inl h))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin n, v₀ ∉ B₀ := by by_contra hall; push Not at hall; exact hnt (Or.inr (Set.eq_univ_iff_forall.2 hall))
  let blkSet : Finset (Finset (Fin n)) := (Finset.univ : Finset H).image fun h => Finset.univ.filter fun x => x ∈ h • B₀
  let t := (Finset.univ.filter fun x => x ∈ B₀).card; let s := blkSet.card
  have hcard_blk : ∀ C ∈ blkSet, C.card = t := fun C hC => by
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hC
    have heq : (Finset.univ.filter fun x => x ∈ B₀).map h.1.toEmbedding = Finset.univ.filter fun x => x ∈ h • B₀ := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding, Set.mem_smul_set]; rfl
    rw [← heq, Finset.card_map]
  have hdisj_blk : ∀ C₁ ∈ blkSet, ∀ C₂ ∈ blkSet, C₁ ≠ C₂ → Disjoint C₁ C₂ := fun C₁ hC₁ C₂ hC₂ hne => by
    obtain ⟨h₁, -, rfl⟩ := Finset.mem_image.1 hC₁; obtain ⟨h₂, -, rfl⟩ := Finset.mem_image.1 hC₂
    refine Finset.disjoint_left.2 fun x hx1 hx2 => hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have heq := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hB₀) ⟨x, hx1, hx2⟩
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]
  have hst : s * t = n := by
    have hsum : ∑ C ∈ blkSet, C.card = (Finset.univ : Finset (Fin n)).card := by
      rw [← Finset.card_biUnion fun C₁ hC₁ C₂ hC₂ hne => hdisj_blk C₁ hC₁ C₂ hC₂ hne]
      congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨h, hh⟩ := htransPt.exists_smul_eq u₀ x
      exact ⟨Finset.univ.filter fun y => y ∈ h • B₀, Finset.mem_image.2 ⟨h, Finset.mem_univ h, rfl⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hh ▸ Set.smul_mem_smul_set hu₀⟩⟩
    rwa [Finset.sum_congr rfl fun C hC => hcard_blk C hC, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
  have ht2 : 2 ≤ t := Finset.one_lt_card.2 ⟨u₀, by simp [hu₀], u₁, by simp [hu₁], hune⟩
  have hs2 : 2 ≤ s := by
    have hlt : t < n := by
      have h1 : (Finset.univ.filter fun x => x ∈ B₀).card < (Finset.univ : Finset (Fin n)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,
          fun heq => hv₀ (Finset.mem_filter.1 (heq.symm ▸ Finset.mem_univ v₀)).2⟩)
      rwa [Finset.card_univ, Fintype.card_fin] at h1
    nlinarith
  have hblk_inv : ∀ h : H, ∀ C ∈ blkSet, C.map h.1.toEmbedding ∈ blkSet := fun h C hC => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hC
    refine Finset.mem_image.2 ⟨h * k, Finset.mem_univ _, Finset.ext fun x => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    rw [mul_smul, Set.mem_smul_set]; rfl
  let eS : Fin s ≃ blkSet := (Fintype.equivFinOfCardEq (Fintype.card_coe blkSet)).symm
  let eT : ∀ r : Fin s, Fin t ≃ (eS r).1 := fun r => (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_blk _ (eS r).2])).symm
  let eGrid : Fin s × Fin t ≃ Fin n := Equiv.ofBijective (fun p => (eT p.1 p.2).1)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h => by
      dsimp only at h
      have hr : r₁ = r₂ := by
        by_contra hne
        have hm2 : (eT r₁ c₁).1 ∈ (eS r₂).1 := by rw [h]; exact (eT r₂ c₂).2
        exact Finset.disjoint_left.1 (hdisj_blk _ (eS r₁).2 _ (eS r₂).2 fun e => hne (eS.injective (Subtype.ext e)))
          (eT r₁ c₁).2 hm2
      subst hr; exact Prod.ext rfl ((eT r₁).injective (Subtype.ext h)), by simp [Fintype.card_prod, hst]⟩)
  exact ⟨s, t, blkSet, eS, eGrid, hst, hs2, ht2, fun r c => (eT r c).2, hdisj_blk, hblk_inv⟩

/-- If `H ≤ Perm (Fin (a * b))` (`a ≥ 3, b ≥ 2`) is transitive on `Fin (a * b)` and transitive on
`Equipartition a b (a * b)`, then `H` is primitive on `Fin (a * b)`. -/
theorem isPreprimitive_of_transitive_equipartition {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    {H : Subgroup (Perm (Fin (a * b)))}
    (htransPt : IsPretransitive H (Fin (a * b)))
    (htransPart : IsPretransitive (H.map (partActHom a b (a * b))) (Equipartition a b (a * b))) :
    IsPreprimitive H (Fin (a * b)) := by
  classical
  refine { toIsPretransitive := htransPt, isTrivialBlock_of_isBlock := fun {B₀} hB₀ => ?_ }
  by_contra hnt
  obtain ⟨s, t, blkSet, eS, eGrid, hst, hs2, ht2, hgrid_mem, hdisj_blk, hblk_inv⟩ :=
    nontrivialBlock_grid htransPt hB₀ hnt
  let rowOrder : Fin (a * b) ≃ Fin (a * b) :=
    (finCongr (by rw [← hst, mul_comm] : a * b = t * s)).trans ((finMulEquiv t s (by omega)).trans eGrid)
  let P₁ : Equipartition a b (a * b) := partAct rowOrder (baseEquipartitionAB a b (by omega) (by omega))
  have hP₁_big : ∃ A ∈ P₁.1, ∃ C ∈ blkSet, min a t ≤ (A ∩ C).card := by
    let A₀_base : Finset (Fin (a * b)) := (Finset.univ : Finset (Fin (a * b))).filter fun i => i.1 / a = 0
    let r₀ : Fin s := ⟨0, by omega⟩
    refine ⟨A₀_base.map rowOrder.toEmbedding,
      (partAct_swap_mem_iff _ _ _).2 ⟨A₀_base, Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, rfl⟩,
      (eS r₀).1, (eS r₀).2, ?_⟩
    let f : Fin (min a t) ↪ Fin (a * b) :=
      ⟨fun k => rowOrder ⟨k.1, by have := k.2; have := min_le_left a t; nlinarith⟩,
       fun _ _ h => Fin.ext (Fin.mk.inj (rowOrder.injective h))⟩
    have hsub : Finset.univ.map f ⊆ A₀_base.map rowOrder.toEmbedding ∩ (eS r₀).1 := fun x hx => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
      have hka : k.1 < a := lt_of_lt_of_le k.2 (min_le_left a t)
      have hkt : k.1 < t := lt_of_lt_of_le k.2 (min_le_right a t)
      refine Finset.mem_inter.2 ⟨Finset.mem_map.2 ⟨⟨k.1, by nlinarith⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.div_eq_of_lt hka⟩, rfl⟩, ?_⟩
      simp only [f, rowOrder, finMulEquiv, Function.Embedding.coeFn_mk, Equiv.trans_apply, finCongr_apply, Fin.cast_mk, Equiv.coe_fn_mk]
      rw [show (⟨k.1 / t, Nat.div_lt_of_lt_mul (by nlinarith)⟩ : Fin s) = r₀ from Fin.ext (Nat.div_eq_of_lt hkt)]
      exact hgrid_mem r₀ _
    simpa using Finset.card_le_card hsub
  let colOrder : Fin (a * b) ≃ Fin (a * b) :=
    (finCongr hst.symm).trans ((finMulEquiv s t (by omega)).trans ((Equiv.prodComm (Fin t) (Fin s)).trans eGrid))
  let P₂ : Equipartition a b (a * b) := partAct colOrder (baseEquipartitionAB a b (by omega) (by omega))
  have hP₂_small : ∀ A ∈ P₂.1, ∀ C ∈ blkSet, (A ∩ C).card < min a t := fun A hA C hC => by
    obtain ⟨Bbase, hBbase, rfl⟩ := (partAct_swap_mem_iff _ _ _).1 hA
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hBbase
    let r : Fin s := eS.symm ⟨C, hC⟩; have hC_eq : C = (eS r).1 := by simp [r]
    let cols : Finset (Fin t) := Finset.univ.filter fun c => (c.1 * s + r.1) / a = j.1
    have hcard_le : (((Finset.univ : Finset (Fin (a * b))).filter fun i => i.1 / a = j.1).map colOrder.toEmbedding ∩ C).card ≤ cols.card := by
      let emb : Fin t ↪ Fin (a * b) := ⟨fun c => eGrid (r, c), fun _ _ h => congrArg Prod.snd (eGrid.injective h)⟩
      have hsub : ((Finset.univ : Finset (Fin (a * b))).filter fun i => i.1 / a = j.1).map colOrder.toEmbedding ∩ C ⊆ cols.map emb := fun x hx => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx1
        let p := finMulEquiv s t (by omega) (finCongr hst.symm i)
        have hp2_r : p.2 = r := by
          rw [hC_eq] at hx2; by_contra hne
          exact Finset.disjoint_left.1 (hdisj_blk _ (eS p.2).2 _ (eS r).2 fun e => hne (eS.injective (Subtype.ext e))) (hgrid_mem p.2 p.1) hx2
        refine Finset.mem_map.2 ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by change eGrid (r, p.1) = eGrid (p.2, p.1); rw [hp2_r]⟩
        have hi_eq : p.1.1 * s + p.2.1 = i.1 := by have := Nat.div_add_mod i.1 s; rw [Nat.mul_comm] at this; exact this
        rw [← hp2_r, hi_eq]; exact (Finset.mem_filter.1 hi).2
      simpa using Finset.card_le_card hsub
    have hcols_bound : cols.card < min a t := by
      by_cases hce : cols = ∅; · rw [hce, Finset.card_empty]; omega
      have hne : cols.Nonempty := Finset.nonempty_iff_ne_empty.2 hce
      let cmin := cols.min' hne; let cmax := cols.max' hne
      have hspan : cols.card - 1 ≤ cmax.1 - cmin.1 := by
        have h1 := Finset.card_le_card (show cols.image Fin.val ⊆ Finset.Icc cmin.1 cmax.1 from fun v hv => by
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hv; exact Finset.mem_Icc.2 ⟨Finset.min'_le cols c hc, Finset.le_max' cols c hc⟩)
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at h1
        have := Finset.card_pos.2 hne; omega
      have hmin_lo : j.1 * a ≤ cmin.1 * s + r.1 := by
        have := Nat.div_mul_le_self (cmin.1 * s + r.1) a
        rw [(Finset.mem_filter.1 (Finset.min'_mem cols hne)).2] at this; exact this
      have hmax_hi : cmax.1 * s + r.1 < (j.1 + 1) * a := by
        have hdiv := (Finset.mem_filter.1 (Finset.max'_mem cols hne)).2
        have hmod := Nat.mod_lt (cmax.1 * s + r.1) (by omega : 0 < a)
        have hdm := Nat.div_add_mod (cmax.1 * s + r.1) a; rw [hdiv] at hdm; nlinarith
      have hdiff : (cmax.1 - cmin.1) * s < a := by
        have hle : cmin.1 ≤ cmax.1 := Finset.min'_le cols cmax (Finset.max'_mem cols hne)
        have hmul_le : cmin.1 * s ≤ cmax.1 * s := Nat.mul_le_mul_right s hle
        have hja : (j.1 + 1) * a = j.1 * a + a := by ring
        rw [Nat.sub_mul]; omega
      have hcard_mul : (cols.card - 1) * s < a := lt_of_le_of_lt (Nat.mul_le_mul_right s hspan) hdiff
      have hlt_a : cols.card < a := by
        by_contra hge; have : (a - 1) * 2 ≤ (cols.card - 1) * s := Nat.mul_le_mul (by omega) hs2; omega
      have hlt_t : cols.card < t := by
        have hst_bound : a ≤ s * (t - 1) := by
          have h2s : 2 * s ≤ s * t := by nlinarith
          have h2a : 2 * a ≤ a * b := by nlinarith
          have hsub : s * (t - 1) = a * b - s := by rw [Nat.mul_sub_left_distrib, mul_one, hst]
          omega
        by_contra hge
        have : s * (t - 1) ≤ (cols.card - 1) * s := by rw [mul_comm]; exact Nat.mul_le_mul_right s (by omega)
        omega
      exact lt_min hlt_a hlt_t
    exact lt_of_le_of_lt hcard_le hcols_bound
  obtain ⟨⟨_, ⟨h, hhH, rfl⟩⟩, hmap⟩ := htransPart.exists_smul_eq P₁ P₂
  obtain ⟨A, hA, C, hC, hbig⟩ := hP₁_big
  have hsmall := hP₂_small (A.map h.toEmbedding) (hmap ▸ (partAct_swap_mem_iff P₁ h _).2 ⟨A, hA, rfl⟩)
    (C.map h.toEmbedding) (hblk_inv ⟨h, hhH⟩ C hC)
  rw [← Finset.map_inter, Finset.card_map] at hsmall; omega

/-- **QRH-free `F1` giant certification (`f1_giant_cert_of_irred`)**: if `a ≥ 3, b ≥ 2`, `d = a * b`,
`H ≤ Perm (Fin d)` acts transitively on `Fin d` and on `Equipartition a b d` with
`|Equipartition a b d|^8 < |H|`, then `8 ≤ d` and `A_d ≤ H` (no QRH). -/
theorem f1_giant_cert_of_irred (hPrimLit : PrimitiveLiterature) {a b : ℕ}
    (ha : 3 ≤ a) (hb : 2 ≤ b) {H : Subgroup (Perm (Fin (a * b)))}
    (htransPt : IsPretransitive H (Fin (a * b)))
    (htransPart : IsPretransitive (H.map (partActHom a b (a * b))) (Equipartition a b (a * b)))
    (hord : Nat.card (Equipartition a b (a * b)) ^ 8 < Nat.card (H.map (partActHom a b (a * b)))) :
    8 ≤ a * b ∧ IsGiant H := by
  obtain ⟨hd8, -, h4lt⟩ := f1_d_ge_eight_and_four_pow_lt ha hb (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩) hord
  have hprimH := isPreprimitive_of_transitive_equipartition ha hb htransPt htransPart
  have hcardH := Subgroup.card_map_of_injective (K := H) (partActHom_injective ha hb rfl)
  have hm1 : 1 ≤ Nat.card (Equipartition a b (a * b)) := by
    by_contra h0; rw [show Nat.card (Equipartition a b (a * b)) = 0 by omega] at h4lt; simp at h4lt
  have h4ltH : 4 ^ (a * b) < Nat.card H :=
    (h4lt.trans_le (Nat.pow_le_pow_right hm1 (by omega))).trans (hcardH ▸ hord)
  refine ⟨hd8, ?_⟩; by_contra hnot
  have hps := hPrimLit.praegerSaxl (Fin (a * b)) H (by rw [Fintype.card_fin]; omega) hprimH hnot
  rw [Fintype.card_fin] at hps; omega

end GiantCert

/-! ## Section 5: Reducible `b = 2` (`1 + (d - 1)`) Cameron Bridge (`f1_b2_reducible_is_cameron`) -/

section CameronBridge

/-- Bijection `{u : Fin d // u ≠ x₀} ≃ Fin (d - 1)` for any `x₀ : Fin d`. -/
def deletePtEquiv {d : ℕ} (x₀ : Fin d) : {u : Fin d // u ≠ x₀} ≃ Fin (d - 1) where
  toFun u := if h : u.1.1 < x₀.1 then ⟨u.1.1, by have := x₀.2; omega⟩
    else ⟨u.1.1 - 1, by have : u.1.1 ≠ x₀.1 := fun e => u.2 (Fin.ext e); have := u.1.2; omega⟩
  invFun k := if h : k.1 < x₀.1 then ⟨⟨k.1, by have := x₀.2; omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    else ⟨⟨k.1 + 1, by have := k.2; have := x₀.2; omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  left_inv u := Subtype.ext <| Fin.ext <| by
    have hne : u.1.1 ≠ x₀.1 := fun e => u.2 (Fin.ext e)
    by_cases h : u.1.1 < x₀.1; · simp [h]
    · simp [h, show ¬ u.1.1 - 1 < x₀.1 by omega]; omega
  right_inv k := Fin.ext <| by
    by_cases h : k.1 < x₀.1; · simp [h]
    · simp [h, show ¬ k.1 + 1 < x₀.1 by omega]

private def blkOf {a : ℕ} (x₀ : Fin (a * 2)) (P : Equipartition a 2 (a * 2)) : Finset (Fin (a * 2)) :=
  (P.1.filter fun B => x₀ ∈ B).sup id

private theorem blkOf_eq {a : ℕ} (x₀ : Fin (a * 2)) (P : Equipartition a 2 (a * 2))
    {B : Finset (Fin (a * 2))} (hBP : B ∈ P.1) (hxB : x₀ ∈ B) : blkOf x₀ P = B := by
  have hfilt : P.1.filter (fun B' => x₀ ∈ B') = {B} := by
    ext B'; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hB', hxB'⟩ => by by_contra hne; exact Finset.disjoint_left.1 (P.2.2.2.1 _ hB' _ hBP hne) hxB' hxB,
      fun h => h ▸ ⟨hBP, hxB⟩⟩
  simp [blkOf, hfilt]

private theorem blkOf_spec {a : ℕ} (x₀ : Fin (a * 2)) (P : Equipartition a 2 (a * 2)) :
    blkOf x₀ P ∈ P.1 ∧ x₀ ∈ blkOf x₀ P ∧ (blkOf x₀ P).card = a := by
  obtain ⟨B, hBP, hxB⟩ := Finset.mem_sup.1 (P.2.2.2.2 ▸ Finset.mem_univ x₀)
  rw [blkOf_eq x₀ P hBP hxB]; exact ⟨hBP, hxB, P.2.2.1 B hBP⟩

/-- For `b = 2`, `Equipartition a 2 (a * 2) ≃ KSet (a * 2 - 1) (a - 1)` by sending a bisection `P`
to the `(a - 1)`-subset of points paired with `x₀` in `P`. -/
def equipartitionB2EquivKSet (a : ℕ) (ha : 2 ≤ a) (x₀ : Fin (a * 2)) :
    Equipartition a 2 (a * 2) ≃ KSet (a * 2 - 1) (a - 1) := by
  classical
  let eR := deletePtEquiv x₀
  let emb : Fin (a * 2 - 1) ↪ Fin (a * 2) := ⟨fun k => (eR.symm k).1, fun _ _ h => eR.symm.injective (Subtype.ext h)⟩
  let toKSet : Equipartition a 2 (a * 2) → KSet (a * 2 - 1) (a - 1) := fun P =>
    ⟨((blkOf x₀ P).erase x₀).attach.map
      ⟨fun u : {x // x ∈ (blkOf x₀ P).erase x₀} => eR ⟨u.1, (Finset.mem_erase.1 u.2).1⟩,
       fun _ _ h => Subtype.ext (Subtype.mk.inj (eR.injective h))⟩,
      by rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem (blkOf_spec x₀ P).2.1, (blkOf_spec x₀ P).2.2]⟩
  let fromKSet : KSet (a * 2 - 1) (a - 1) → Equipartition a 2 (a * 2) := fun S =>
    let B₀ := insert x₀ (S.1.map emb); let B₁ := Finset.univ \ B₀
    have hx₀_not : x₀ ∉ S.1.map emb := fun hm => let ⟨k, _, hk⟩ := Finset.mem_map.1 hm; (eR.symm k).2 hk
    have hB₀_card : B₀.card = a := by rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_map, S.2]; omega
    have hB₁_card : B₁.card = a := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB₀_card]; omega
    have hne : B₀ ≠ B₁ := fun h => by
      have hm : x₀ ∈ B₁ := h ▸ Finset.mem_insert_self x₀ (S.1.map emb)
      exact (Finset.mem_sdiff.1 hm).2 (Finset.mem_insert_self x₀ _)
    ⟨{B₀, B₁}, ⟨Finset.card_pair hne, fun B hB => by
        rcases Finset.mem_insert.1 hB with rfl | hB; · exact hB₀_card
        · rw [Finset.mem_singleton.1 hB]; exact hB₁_card,
      fun C₁ hC₁ C₂ hC₂ hCne => by
        rcases Finset.mem_insert.1 hC₁ with rfl | hC₁ <;> rcases Finset.mem_insert.1 hC₂ with rfl | hC₂
        · exact absurd rfl hCne
        · rw [Finset.mem_singleton.1 hC₂]; exact Finset.disjoint_sdiff
        · rw [Finset.mem_singleton.1 hC₁]; exact Finset.disjoint_sdiff.symm
        · rw [Finset.mem_singleton.1 hC₁, Finset.mem_singleton.1 hC₂] at hCne; exact absurd rfl hCne,
      Finset.ext fun x => by
        simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        by_cases hx : x ∈ B₀; · exact ⟨B₀, Or.inl rfl, hx⟩
        · exact ⟨B₁, Or.inr rfl, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩⟩⟩⟩
  refine ⟨toKSet, fromKSet, fun P => Subtype.ext ?_, fun S => Subtype.ext ?_⟩
  · have hB₀_eq : insert x₀ ((toKSet P).1.map emb) = blkOf x₀ P := by
      ext x; simp only [toKSet, emb, Finset.mem_insert, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro (hxx | ⟨k, ⟨u, ⟨hu0, hu2⟩, rfl⟩, rfl⟩)
        · rw [hxx]; exact (blkOf_spec x₀ P).2.1
        · change (eR.symm (eR ⟨u, hu0⟩)).1 ∈ blkOf x₀ P; rw [eR.symm_apply_apply]; exact hu2
      · intro hx; by_cases hxx : x = x₀
        · exact Or.inl hxx
        · exact Or.inr ⟨eR ⟨x, hxx⟩, ⟨x, ⟨hxx, hx⟩, rfl⟩, by change (eR.symm (eR ⟨x, hxx⟩)).1 = x; rw [eR.symm_apply_apply]⟩
    obtain ⟨hB0P, -, -⟩ := blkOf_spec x₀ P
    obtain ⟨B₁, hB₁P, hB₁ne⟩ : ∃ B₁ ∈ P.1, B₁ ≠ blkOf x₀ P := by
      obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.1 (show 1 < P.1.card by have := P.2.1; omega)
      by_cases h1 : C₁ = blkOf x₀ P; exact ⟨C₂, hC₂, fun e => hne (h1.trans e.symm)⟩; exact ⟨C₁, hC₁, h1⟩
    have hPeq : P.1 = {blkOf x₀ P, B₁} := (Finset.eq_of_subset_of_card_le
      (fun C hC => by rcases Finset.mem_insert.1 hC with rfl | hC; exact hB0P; rwa [Finset.mem_singleton.1 hC])
      (by rw [Finset.card_pair (Ne.symm hB₁ne), P.2.1])).symm
    have hB₁_eq : B₁ = Finset.univ \ blkOf x₀ P := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      refine ⟨fun hx => Finset.disjoint_left.1 (P.2.2.2.1 _ hB₁P _ hB0P hB₁ne) hx, fun hnot => ?_⟩
      obtain ⟨C, hCP, hxC⟩ := Finset.mem_sup.1 (P.2.2.2.2 ▸ Finset.mem_univ x)
      rw [hPeq] at hCP; rcases Finset.mem_insert.1 hCP with rfl | hCP; exact absurd hxC hnot; rwa [Finset.mem_singleton.1 hCP] at hxC
    change ({insert x₀ ((toKSet P).1.map emb), Finset.univ \ insert x₀ ((toKSet P).1.map emb)} : Finset (Finset (Fin (a * 2)))) = P.1
    rw [hB₀_eq, ← hB₁_eq, hPeq]
  · have hblk_from : blkOf x₀ (fromKSet S) = insert x₀ (S.1.map emb) :=
      blkOf_eq x₀ (fromKSet S) (Finset.mem_insert_self _ _) (Finset.mem_insert_self x₀ _)
    ext k; simp only [toKSet, hblk_from, emb, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_erase, Finset.mem_insert]
    exact ⟨by rintro ⟨u, ⟨hu0, hmem⟩, rfl⟩; rcases hmem with rfl | ⟨k', hk', rfl⟩; exact absurd rfl hu0; change eR ⟨(eR.symm k').1, _⟩ ∈ S.1; rw [eR.apply_symm_apply]; exact hk',
      fun hk => ⟨(eR.symm k).1, ⟨(eR.symm k).2, Or.inr ⟨k, hk, rfl⟩⟩, by change eR ⟨(eR.symm k).1, _⟩ = k; exact eR.apply_symm_apply k⟩⟩

/-- Restriction homomorphism `Stab_{S_d}(x₀) →* S_{d-1}` along `deletePtEquiv x₀`. -/
def stabPtRestrict {d : ℕ} (x₀ : Fin d) : MulAction.stabilizer (Perm (Fin d)) x₀ →* Perm (Fin (d - 1)) where
  toFun σ := (deletePtEquiv x₀).permCongr
    (Equiv.Perm.subtypePerm σ.1 fun u =>
      let hσx : σ.1 x₀ = x₀ := σ.2
      ⟨fun h e => h (by rw [e, hσx]), fun h e => h (σ.1.injective (e.trans hσx.symm))⟩)
  map_one' := Equiv.ext fun _ => by simp
  map_mul' _ _ := Equiv.ext fun _ => by simp [Equiv.permCongr_apply]

theorem stabPtRestrict_injective {d : ℕ} (x₀ : Fin d) : Function.Injective (stabPtRestrict x₀) := fun σ₁ σ₂ h =>
  Subtype.ext <| Equiv.ext fun u => by
    by_cases hu : u = x₀; · subst hu; exact σ₁.2.trans σ₂.2.symm
    · simpa [stabPtRestrict, Equiv.permCongr_apply] using congrArg (fun p : Perm (Fin (d - 1)) => p (deletePtEquiv x₀ ⟨u, hu⟩)) h

/-- Equivariance of `equipartitionB2EquivKSet` with `partActHom` and `ksetHom`. -/
theorem equipartitionB2EquivKSet_equivar {a : ℕ} (ha : 2 ≤ a) (x₀ : Fin (a * 2))
    (σ : MulAction.stabilizer (Perm (Fin (a * 2))) x₀) (P : Equipartition a 2 (a * 2)) :
    equipartitionB2EquivKSet a ha x₀ (partActHom a 2 (a * 2) σ.1 P) =
      ksetHom (Fin (a * 2 - 1)) (a - 1) (stabPtRestrict x₀ σ) (equipartitionB2EquivKSet a ha x₀ P) := by
  classical
  apply Subtype.ext; let eR := deletePtEquiv x₀
  obtain ⟨hBP, hxB, -⟩ := blkOf_spec x₀ P
  have hσx : σ.1 x₀ = x₀ := σ.2
  have hblkσP : blkOf x₀ (partAct σ.1 P) = (blkOf x₀ P).map σ.1.toEmbedding :=
    blkOf_eq x₀ (partAct σ.1 P) ((partAct_swap_mem_iff P σ.1 _).2 ⟨blkOf x₀ P, hBP, rfl⟩) (Finset.mem_map.2 ⟨x₀, hxB, hσx⟩)
  ext k; simp only [equipartitionB2EquivKSet, ksetHom_apply_val, Equiv.coe_fn_mk, Finset.mem_map,
    Finset.mem_attach, true_and, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_erase]
  change (∃ u, ∃ h : u ≠ x₀ ∧ u ∈ blkOf x₀ (partAct σ.1 P), eR ⟨u, h.1⟩ = k) ↔
    ∃ k', (∃ v, ∃ h : v ≠ x₀ ∧ v ∈ blkOf x₀ P, eR ⟨v, h.1⟩ = k') ∧ stabPtRestrict x₀ σ k' = k
  rw [hblkσP]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨hu0, huB⟩, rfl⟩; obtain ⟨v, hvB, rfl⟩ := Finset.mem_map.1 huB
    have hv0 : v ≠ x₀ := fun e => hu0 (by rw [e]; exact hσx)
    exact ⟨eR ⟨v, hv0⟩, ⟨v, ⟨hv0, hvB⟩, rfl⟩, by simp [stabPtRestrict, Equiv.permCongr_apply, eR]⟩
  · rintro ⟨k', ⟨v, ⟨hv0, hvB⟩, rfl⟩, rfl⟩
    exact ⟨σ.1 v, ⟨fun e => hv0 (σ.1.injective (e.trans hσx.symm)), Finset.mem_map.2 ⟨v, hvB, rfl⟩⟩,
      by simp [stabPtRestrict, Equiv.permCongr_apply, eR]⟩

/-- `ksetHom (Fin n) k` is injective whenever `1 ≤ k < n`. -/
theorem ksetHom_injective {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    Function.Injective (ksetHom (Fin n) k) := (injective_iff_map_eq_one _).2 fun σ hσ => Equiv.ext fun x => by
  by_contra hx; rw [Perm.one_apply] at hx
  have hcard : k - 1 ≤ ((Finset.univ.erase x).erase (σ x)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hxT : x ∉ T := fun hm => (Finset.mem_erase.1 (Finset.mem_erase.1 (hTsub hm)).2).1 rfl
  have hσxT : σ x ∉ T := fun hm => (Finset.mem_erase.1 (hTsub hm)).1 rfl
  let S : KSet n k := ⟨insert x T, by rw [Finset.card_insert_of_notMem hxT, hTcard]; omega⟩
  have hS : ksetHom (Fin n) k σ S = S := by rw [hσ]; rfl
  have hmem : σ x ∈ S.1 := by
    rw [← congrArg Subtype.val hS, ksetHom_apply_val]
    exact Finset.mem_map.2 ⟨x, Finset.mem_insert_self x T, rfl⟩
  rcases Finset.mem_insert.1 hmem with heq | hm; · exact hx heq
  · exact hσxT hm

/-- If `H ≤ Perm (Fin (2 * k + 1))` (`k ≥ 2`) is transitive on `Fin (2 * k + 1)` and on
`KSet (2 * k + 1) k`, then `H` is primitive on `Fin (2 * k + 1)`. -/
theorem isPreprimitive_of_transitive_kset {k : ℕ} (hk : 2 ≤ k) {H : Subgroup (Perm (Fin (2 * k + 1)))}
    (htransPt : IsPretransitive H (Fin (2 * k + 1)))
    (htransK : IsPretransitive (H.map (ksetHom (Fin (2 * k + 1)) k)) (KSet (2 * k + 1) k)) :
    IsPreprimitive H (Fin (2 * k + 1)) := by
  classical
  refine { toIsPretransitive := htransPt, isTrivialBlock_of_isBlock := fun {B₀} hB₀ => ?_ }
  by_contra hnt
  obtain ⟨s, t, blkSet, eS, eGrid, hst, hs2, ht2, hgrid_mem, hdisj_blk, hblk_inv⟩ :=
    nontrivialBlock_grid htransPt hB₀ hnt
  have hs3 : 3 ≤ s := by by_contra h; rw [show s = 2 by omega] at hst; omega
  have ht3 : 3 ≤ t := by by_contra h; rw [show t = 2 by omega] at hst; omega
  let rowOrd : Fin (2 * k + 1) ≃ Fin (2 * k + 1) :=
    (finCongr (by rw [← hst, mul_comm] : 2 * k + 1 = t * s)).trans ((finMulEquiv t s (by omega)).trans eGrid)
  let S₁ : KSet (2 * k + 1) k := ⟨Finset.univ.map ⟨fun i : Fin k => rowOrd ⟨i.1, by have := i.2; omega⟩,
    fun _ _ h => Fin.ext (Fin.mk.inj (rowOrd.injective h))⟩, by simp⟩
  have hS₁_big : ∃ C ∈ blkSet, min k t ≤ (S₁.1 ∩ C).card := by
    let r₀ : Fin s := ⟨0, by omega⟩; refine ⟨(eS r₀).1, (eS r₀).2, ?_⟩
    let f : Fin (min k t) ↪ Fin (2 * k + 1) :=
      ⟨fun i => rowOrd ⟨i.1, by have := i.2; have := min_le_left k t; omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj (rowOrd.injective h))⟩
    have hsub : Finset.univ.map f ⊆ S₁.1 ∩ (eS r₀).1 := fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
      refine Finset.mem_inter.2 ⟨Finset.mem_map.2 ⟨⟨i.1, lt_of_lt_of_le i.2 (min_le_left k t)⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      have hi_lt : i.1 < t := lt_of_lt_of_le i.2 (min_le_right k t)
      simp only [f, rowOrd, finMulEquiv, Function.Embedding.coeFn_mk, Equiv.trans_apply, finCongr_apply, Fin.cast_mk, Equiv.coe_fn_mk]
      rw [show (⟨i.1 / t, Nat.div_lt_of_lt_mul (by nlinarith)⟩ : Fin s) = r₀ from Fin.ext (Nat.div_eq_of_lt hi_lt)]
      exact hgrid_mem r₀ _
    simpa using Finset.card_le_card hsub
  let colOrd : Fin (2 * k + 1) ≃ Fin (2 * k + 1) :=
    (finCongr hst.symm).trans ((finMulEquiv s t (by omega)).trans ((Equiv.prodComm (Fin t) (Fin s)).trans eGrid))
  let S₂ : KSet (2 * k + 1) k := ⟨Finset.univ.map ⟨fun i : Fin k => colOrd ⟨i.1, by have := i.2; omega⟩,
    fun _ _ h => Fin.ext (Fin.mk.inj (colOrd.injective h))⟩, by simp⟩
  have hS₂_small : ∀ C ∈ blkSet, (S₂.1 ∩ C).card < min k t := fun C hC => by
    let r : Fin s := eS.symm ⟨C, hC⟩; have hC_eq : C = (eS r).1 := by simp [r]
    let cols : Finset (Fin t) := Finset.univ.filter fun c => c.1 * s + r.1 < k
    have hcard_le : (S₂.1 ∩ C).card ≤ cols.card := by
      let emb : Fin t ↪ Fin (2 * k + 1) := ⟨fun c => eGrid (r, c), fun _ _ h => congrArg Prod.snd (eGrid.injective h)⟩
      have hsub : S₂.1 ∩ C ⊆ cols.map emb := fun x hx => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx; obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx1
        let p := finMulEquiv s t (by omega) (finCongr hst.symm ⟨i.1, by have := i.2; omega⟩)
        have hp2_r : p.2 = r := by
          rw [hC_eq] at hx2; by_contra hne
          exact Finset.disjoint_left.1 (hdisj_blk _ (eS p.2).2 _ (eS r).2 fun e => hne (eS.injective (Subtype.ext e))) (hgrid_mem p.2 p.1) hx2
        refine Finset.mem_map.2 ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by change eGrid (r, p.1) = eGrid (p.2, p.1); rw [hp2_r]⟩
        have hi_eq : p.1.1 * s + p.2.1 = i.1 := by have := Nat.div_add_mod i.1 s; rw [Nat.mul_comm] at this; exact this
        rw [← hp2_r, hi_eq]; exact i.2
      simpa using Finset.card_le_card hsub
    have hcols_lt : cols.card < min k t := by
      by_cases hce : cols = ∅; · rw [hce, Finset.card_empty]; omega
      have hne : cols.Nonempty := Finset.nonempty_iff_ne_empty.2 hce; let cmax := cols.max' hne
      have hmax_lt : cmax.1 * s + r.1 < k := (Finset.mem_filter.1 (Finset.max'_mem cols hne)).2
      have hle_max : cols.card - 1 ≤ cmax.1 := by
        have h1 := Finset.card_le_card (show cols.image Fin.val ⊆ Finset.range (cmax.1 + 1) from fun v hv => by
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hv; exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' cols c hc)))
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h1; omega
      have hmul : (cols.card - 1) * s < k := (Nat.mul_le_mul_right s hle_max).trans_lt (by omega)
      have hlt_k : cols.card < k := by
        by_contra hge; have : (k - 1) * 3 ≤ (cols.card - 1) * s := Nat.mul_le_mul (by omega) hs3; omega
      have hlt_t : cols.card < t := by
        have hks : k ≤ s * (t - 1) := by
          have : 3 * s ≤ 2 * k + 1 := by nlinarith
          have : s * (t - 1) = 2 * k + 1 - s := by rw [Nat.mul_sub_left_distrib, mul_one, hst]
          omega
        by_contra hge
        have : s * (t - 1) ≤ (cols.card - 1) * s := by rw [mul_comm]; exact Nat.mul_le_mul_right s (by omega)
        omega
      exact lt_min hlt_k hlt_t
    exact lt_of_le_of_lt hcard_le hcols_lt
  obtain ⟨⟨_, ⟨h, hhH, rfl⟩⟩, hmap⟩ := htransK.exists_smul_eq S₁ S₂
  obtain ⟨C, hC, hbig⟩ := hS₁_big
  have hsmall := hS₂_small _ (hblk_inv ⟨h, hhH⟩ C hC)
  have hSmap : S₁.1.map h.toEmbedding = S₂.1 := congrArg Subtype.val hmap
  rw [← hSmap, ← Finset.map_inter, Finset.card_map] at hsmall; omega

/-- **Reducible `b = 2` (`1 + (d - 1)`) Cameron bridge (`f1_b2_reducible_is_cameron`)**:
for primitive `GalLab f ℓ` in `PA` form on `Fin l → Equipartition a 2 (a * 2)` (`a ≥ 3, l ≥ 2`)
where the component degree-`d` action fixes `x₀` and acts transitively on the remaining `d - 1`
points with `|H₁| > m^8`, certifies `IsCameron (GalLab f ℓ) (d - 1) (a - 1) l` and
`IsCameronGroup (GalLab f ℓ)` without QRH. -/
theorem f1_b2_reducible_is_cameron (hAut : AutAlternating) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {ℓ : Labelling f} (hprim : IsPrimitiveGal f)
    {a l : ℕ} (ha : 3 ≤ a) (hl : 2 ≤ l) (x₀ : Fin (a * 2))
    (ι : Fin f.natDegree ≃ (Fin l → Equipartition a 2 (a * 2)))
    (hTop : (GalLab f ℓ).map (permCongrHom ι).toMonoidHom ≤
      productGroup ((MulAction.stabilizer (Perm (Fin (a * 2))) x₀).map (partActHom a 2 (a * 2))) l)
    (c₀ : Fin l)
    (hord : Nat.card (Equipartition a 2 (a * 2)) ^ 8 <
      Nat.card (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c₀))
    (htransRest : IsPretransitive
      (((prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c₀).comap
        ((partActHom a 2 (a * 2)).comp (MulAction.stabilizer (Perm (Fin (a * 2))) x₀).subtype)).map
        (stabPtRestrict x₀)) (Fin (a * 2 - 1))) :
    IsCameron (GalLab f ℓ) (a * 2 - 1) (a - 1) l ∧ IsCameronGroup (GalLab f ℓ) := by
  classical
  let d := a * 2; let m := Nat.card (Equipartition a 2 d)
  let stabX := MulAction.stabilizer (Perm (Fin d)) x₀
  let partStab : stabX →* Perm (Equipartition a 2 d) := (partActHom a 2 d).comp stabX.subtype
  have hpartStab_inj : Function.Injective partStab := (partActHom_injective ha (by omega : 2 ≤ 2) rfl).comp Subtype.val_injective
  set G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
  have hntE : Nontrivial (Equipartition a 2 d) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [card_equipartition_b_two (by omega)]
    have h10 : ∀ a' : ℕ, 3 ≤ a' → 10 ≤ Nat.choose (2 * a' - 1) (a' - 1) := fun a' ha' => by
      induction a', ha' using Nat.le_induction with
      | base => exact (show Nat.choose 5 2 = 10 by decide).ge
      | succ a' ha' ih =>
        rw [Nat.add_sub_cancel]
        exact ih.trans ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (three_mul_choose_le_choose_succ (by omega)))
    have := h10 a ha; omega)
  have hcomp_le : prodCompGroup G' c₀ ≤ (partActHom a 2 d).range := fun _ hx =>
    let ⟨σ, _, hσ⟩ := prodCompGroup_le_of_le_productGroup hTop c₀ hx; ⟨σ, hσ⟩
  obtain ⟨hd8, -, h4lt⟩ := f1_d_ge_eight_and_four_pow_lt ha (by omega : 2 ≤ 2) hcomp_le hord
  have ha4 : 4 ≤ a := by omega
  have hd1_eq : 2 * (a - 1) + 1 = d - 1 := by omega
  let eK : Equipartition a 2 d ≃ KSet (d - 1) (a - 1) := equipartitionB2EquivKSet a (by omega) x₀
  let eAll : Fin f.natDegree ≃ (Fin l → KSet (d - 1) (a - 1)) := ι.trans (Equiv.piCongrRight fun _ => eK)
  set G'' := (GalLab f ℓ).map (permCongrHom eAll).toMonoidHom
  have hntK : Nontrivial (KSet (d - 1) (a - 1)) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [← Nat.card_congr eK]; exact Finite.one_lt_card_iff_nontrivial.2 hntE)
  have hconj_eK : ∀ σ : stabX, permCongrHom eK (partStab σ) = ksetHom (Fin (d - 1)) (a - 1) (stabPtRestrict x₀ σ) := fun σ =>
    Equiv.ext fun S => by
      change eK (partActHom a 2 d σ.1 (eK.symm S)) = _
      rw [equipartitionB2EquivKSet_equivar (by omega) x₀ σ (eK.symm S), eK.apply_symm_apply]
  have hG''_top : G'' ≤ cameronTop (d - 1) (a - 1) l := by
    rintro _ ⟨g, hgG, rfl⟩; obtain ⟨τ, σ, hσ, hf⟩ := hTop ⟨g, hgG, rfl⟩; choose s hs hseq using hσ
    refine ⟨τ, fun i => ksetHom (Fin (d - 1)) (a - 1) (stabPtRestrict x₀ ⟨s i, hs i⟩), fun i => ⟨_, rfl⟩, fun z i => ?_⟩
    have h1 := hf (fun j => eK.symm (z j)) i
    change eK (ι (g (ι.symm (fun j => eK.symm (z j)))) (τ i)) = ksetHom (Fin (d - 1)) (a - 1) (stabPtRestrict x₀ ⟨s i, hs i⟩) (z i)
    rw [show ι (g (ι.symm (fun j => eK.symm (z j)))) (τ i) = σ i (eK.symm (z i)) from h1, ← hseq i,
      show partActHom a 2 d (s i) = partStab ⟨s i, hs i⟩ from rfl, ← hconj_eK ⟨s i, hs i⟩]
    simp [permCongrHom, Equiv.permCongr_apply]
  have hprim'' : IsPreprimitive G'' (Fin l → KSet (d - 1) (a - 1)) :=
    isPreprimitive_map_permCongr eAll ((isPrimitiveGal_iff ℓ).1 hprim)
  -- Step 3: `H_rest ≤ Perm (Fin (d - 1))` is primitive with `|H_rest| > 4^(d - 1)`, so `A_{d-1} ≤ H_rest`.
  let H_rest : Subgroup (Perm (Fin (d - 1))) := ((prodCompGroup G' c₀).comap partStab).map (stabPtRestrict x₀)
  have hH_rest_map : H_rest.map (ksetHom (Fin (d - 1)) (a - 1)) = prodCompGroup G'' c₀ := by
    ext h; constructor
    · rintro ⟨_, ⟨σ, ⟨_, ⟨g₀, hg₀, rfl⟩, τ, ρ, hf, hτc, hρc⟩, rfl⟩, rfl⟩
      refine ⟨permCongrHom eAll g₀, ⟨g₀, hg₀, rfl⟩, τ, fun i => permCongrHom eK (ρ i), fun z i => ?_, hτc, ?_⟩
      · change eK (ι (g₀ (ι.symm (fun j => eK.symm (z j)))) (τ i)) = eK (ρ i (eK.symm (z i)))
        exact congrArg eK (hf (fun j => eK.symm (z j)) i)
      · dsimp only; rw [hρc, hconj_eK σ]
    · rintro ⟨_, ⟨g₀, hg₀, rfl⟩, τ, ρ, hf, hτc, rfl⟩
      obtain ⟨τ', ρ', hρ', hf'⟩ := hTop ⟨g₀, hg₀, rfl⟩
      have hform' : ∀ z i, (permCongrHom eAll g₀) z (τ' i) = permCongrHom eK (ρ' i) (z i) := fun z i => by
        change eK (ι (g₀ (ι.symm (fun j => eK.symm (z j)))) (τ' i)) = eK (ρ' i (eK.symm (z i)))
        exact congrArg eK (hf' (fun j => eK.symm (z j)) i)
      obtain ⟨rfl, hρeq⟩ := PhaseA_TW_HC_CD.productForm_unique hf hform'
      obtain ⟨σ, hσm, hσeq⟩ := hρ' c₀
      exact ⟨stabPtRestrict x₀ ⟨σ, hσm⟩, ⟨⟨σ, hσm⟩, ⟨permCongrHom ι g₀, ⟨g₀, hg₀, rfl⟩, τ, ρ', hf', hτc, hσeq.symm⟩, rfl⟩,
        (hconj_eK ⟨σ, hσm⟩).symm.trans (by rw [show partStab ⟨σ, hσm⟩ = partActHom a 2 d σ from rfl, hσeq, ← congrFun hρeq c₀])⟩
  have hH_rest_primK := hH_rest_map ▸ prodCompGroup_isPreprimitive_of_global hprim'' (hG''_top.trans (productGroup_mono le_top l)) c₀
  have hH_rest_prim : IsPreprimitive H_rest (Fin (d - 1)) := by
    let eD : Fin (2 * (a - 1) + 1) ≃ Fin (d - 1) := finCongr hd1_eq
    let H_d := H_rest.map (permCongrHom eD.symm).toMonoidHom
    have htrPt : IsPretransitive H_d (Fin (2 * (a - 1) + 1)) := ⟨fun u v => by
      obtain ⟨⟨h, hh⟩, huv⟩ := htransRest.exists_smul_eq (eD u) (eD v)
      exact ⟨⟨permCongrHom eD.symm h, ⟨h, hh, rfl⟩⟩, by change eD.symm (h (eD u)) = v; rw [show h (eD u) = eD v from huv, eD.symm_apply_apply]⟩⟩
    have htrK : IsPretransitive (H_d.map (ksetHom (Fin (2 * (a - 1) + 1)) (a - 1))) (KSet (2 * (a - 1) + 1) (a - 1)) := ⟨fun S₁ S₂ => by
      let S₁' : KSet (d - 1) (a - 1) := ⟨S₁.1.map eD.toEmbedding, by simp [S₁.2]⟩
      let S₂' : KSet (d - 1) (a - 1) := ⟨S₂.1.map eD.toEmbedding, by simp [S₂.2]⟩
      obtain ⟨⟨_, ⟨h, hh, rfl⟩⟩, hS⟩ := hH_rest_primK.toIsPretransitive.exists_smul_eq S₁' S₂'
      refine ⟨⟨ksetHom _ (a - 1) ((permCongrHom eD.symm).toMonoidHom h),
          Subgroup.mem_map.2 ⟨(permCongrHom eD.symm).toMonoidHom h, Subgroup.mem_map.2 ⟨h, hh, rfl⟩, rfl⟩⟩,
        Subtype.ext (Finset.ext fun x => ?_)⟩
      have hx : eD x ∈ S₂'.1 ↔ x ∈ S₂.1 := by simp [S₂']
      have hS' : S₁'.1.map h.toEmbedding = S₂'.1 := congrArg Subtype.val hS
      change x ∈ S₁.1.map (permCongrHom eD.symm h).toEmbedding ↔ x ∈ S₂.1
      rw [← hx, ← hS']; simp only [S₁', Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, hy, hyx⟩ => ⟨eD y, ⟨y, hy, rfl⟩, by simpa [permCongrHom, Equiv.permCongr_apply] using congrArg eD hyx⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ => ⟨y, hy, eD.injective (by simpa [permCongrHom, Equiv.permCongr_apply] using hyx)⟩⟩⟩
    have hprim_d := isPreprimitive_map_permCongr eD (isPreprimitive_of_transitive_kset (by omega : 2 ≤ a - 1) htrPt htrK)
    have hmap_eq : H_d.map (permCongrHom eD).toMonoidHom = H_rest := by
      ext h; exact ⟨fun ⟨_, ⟨h₀, hh₀, rfl⟩, hEq⟩ => by
        rw [← hEq]; change permCongrHom eD (permCongrHom eD.symm h₀) ∈ H_rest
        rwa [show permCongrHom eD (permCongrHom eD.symm h₀) = h₀ from Equiv.ext fun x => by simp [permCongrHom, Equiv.permCongr_apply]],
        fun hh => ⟨permCongrHom eD.symm h, ⟨h, hh, rfl⟩, Equiv.ext fun x => by simp [permCongrHom, Equiv.permCongr_apply]⟩⟩
    rwa [hmap_eq] at hprim_d
  have hcard_Hrest : Nat.card H_rest = Nat.card (prodCompGroup G' c₀) :=
    (Subgroup.card_map_of_injective (K := (prodCompGroup G' c₀).comap partStab) (stabPtRestrict_injective x₀)).trans <|
      Nat.card_congr (Equiv.ofBijective (fun x : (prodCompGroup G' c₀).comap partStab => (⟨partStab x.1, x.2⟩ : prodCompGroup G' c₀))
        ⟨fun _ _ h => Subtype.ext (hpartStab_inj (congrArg Subtype.val h)),
         fun ⟨y, hy⟩ => let ⟨σ, hσm, hσ⟩ := prodCompGroup_le_of_le_productGroup hTop c₀ hy
           ⟨⟨⟨σ, hσm⟩, show partActHom a 2 d σ ∈ prodCompGroup G' c₀ by rw [hσ]; exact hy⟩, Subtype.ext hσ⟩⟩)
  have hA_le_Hrest : alternatingGroup (Fin (d - 1)) ≤ H_rest := by
    have hm1 : 1 ≤ m := by have := Finite.one_lt_card_iff_nontrivial.2 hntE; omega
    have h4lt' : 4 ^ (d - 1) < Nat.card H_rest :=
      ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans_lt h4lt |>.trans_le (Nat.pow_le_pow_right hm1 (by omega))).trans (hcard_Hrest.symm ▸ hord)
    by_contra hng
    have hps := hPrimLit.praegerSaxl (Fin (d - 1)) H_rest (by rw [Fintype.card_fin]; omega) hH_rest_prim hng
    rw [Fintype.card_fin] at hps; omega
  -- Step 4: Certify `cameronBase (d - 1) (a - 1) l ≤ G''` via `bpsSocleInBase` + `AutAlternating`.
  have hkh_inj := ksetHom_injective (n := d - 1) (k := a - 1) (by omega) (by omega)
  have hA_le_comp : ∀ c : Fin l, (alternatingGroup (Fin (d - 1))).map (ksetHom (Fin (d - 1)) (a - 1)) ≤ prodCompGroup G'' c := by
    have hA_c₀ : (alternatingGroup (Fin (d - 1))).map (ksetHom (Fin (d - 1)) (a - 1)) ≤ prodCompGroup G'' c₀ :=
      hH_rest_map ▸ Subgroup.map_mono hA_le_Hrest
    have htop_tr := top_transitive_of_isPreprimitive (G := G'') (fun g hg => mem_wreathProd.1 ((hG''_top.trans (productGroup_mono le_top l)) hg))
    intro c; obtain ⟨g, hgG, τ, σ, hf, hτ⟩ := htop_tr c₀ c
    obtain ⟨τ', σ', hσ', hf'⟩ := hG''_top hgG; obtain ⟨rfl, hσeq⟩ := PhaseA_TW_HC_CD.productForm_unique hf hf'; obtain ⟨π, hπ⟩ := hσ' c₀
    have hσc₀ : σ c₀ = ksetHom (Fin (d - 1)) (a - 1) π := (congrFun hσeq c₀).trans hπ.symm
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨g₁, hg₁, τ₁, σ₁, hf₁, hτ₁, hσ₁⟩ := hA_c₀ ⟨π⁻¹ * x * π, (inferInstance : (alternatingGroup _).Normal).conj_mem x hxA π⁻¹, rfl⟩
    have hinv : τ⁻¹ c = c₀ := by rw [← hτ]; exact τ.left_inv c₀
    exact ⟨g * g₁ * g⁻¹, G''.mul_mem (G''.mul_mem hgG hg₁) (G''.inv_mem hgG), τ * τ₁ * τ⁻¹, _,
      productForm_mul (productForm_mul hf hf₁) (productForm_inv hf), by simp [Perm.mul_apply, hinv, hτ₁, hτ], by
        simp only [hinv, hτ₁, hσ₁, hσc₀, ← map_inv, ← map_mul]; congr 1; group⟩
  have hG''_nt : Nontrivial G'' := by
    obtain ⟨a₁, a₂, ha12⟩ := alternatingGroup_nonabelian (k := d - 1) (by omega)
    have ha1ne : a₁ ≠ 1 := fun h => ha12 (by simp [h])
    obtain ⟨g, hgG, τ, σ, hf, _, hσc⟩ := hA_le_comp c₀ ⟨a₁.1, a₁.2, rfl⟩
    refine ⟨⟨⟨g, hgG⟩, 1, fun h => ha1ne (Subtype.ext ?_)⟩⟩
    have hg1 : g = 1 := congrArg Subtype.val h; rw [hg1] at hf
    have ⟨_, hσ1⟩ := PhaseA_TW_HC_CD.productForm_unique hf (τ₂ := 1) (σ₂ := 1) (fun _ _ => rfl)
    exact hkh_inj ((hσc.symm.trans (congrFun hσ1 c₀)).trans (map_one _).symm)
  obtain ⟨N₀, hN₀_min⟩ := exists_minimalNormal_of_nontrivial (G := G'')
  have hN₀_trans := isPretransitive_of_minimalNormal hprim'' hN₀_min
  have hN₀_baseTop : N₀.map G''.subtype ≤ baseGroup (ksetHom (Fin (d - 1)) (a - 1)).range l :=
    hPrimLit.bpsSocleInBase (KSet (d - 1) (a - 1)) (ksetHom (Fin (d - 1)) (a - 1)).range l G''
      (Fintype.one_lt_card_iff_nontrivial.2 hntK) hl hG''_top N₀ hN₀_min hN₀_trans
  let eKH : Perm (Fin (d - 1)) ≃* (ksetHom (Fin (d - 1)) (a - 1)).range :=
    MulEquiv.ofBijective (ksetHom (Fin (d - 1)) (a - 1)).rangeRestrict
      ⟨fun _ _ h => hkh_inj (congrArg Subtype.val h), (ksetHom (Fin (d - 1)) (a - 1)).rangeRestrict_surjective⟩
  let toPerm : N₀ →* (Fin l → Perm (Fin (d - 1))) :=
    (MulEquiv.piCongrRight fun _ => eKH.symm).toMonoidHom.comp
      ((baseGroupEquivPi (ksetHom (Fin (d - 1)) (a - 1)).range).toMonoidHom.comp
        (MonoidHom.codRestrict (G''.subtype.comp N₀.subtype) _ fun x => hN₀_baseTop ⟨x.1, x.2, rfl⟩))
  have htoPerm_eval : ∀ x : N₀, baseHom _ l (fun j => ksetHom (Fin (d - 1)) (a - 1) (toPerm x j)) = x.1.1 := fun x => by
    have h1 := congrArg Subtype.val ((baseGroupEquivPi (ksetHom (Fin (d - 1)) (a - 1)).range).symm_apply_apply ⟨x.1.1, hN₀_baseTop ⟨x.1, x.2, rfl⟩⟩)
    rw [← h1]; congr 1; funext j; exact congrArg Subtype.val (eKH.apply_symm_apply _)
  have hN₀_projA : ∀ c : Fin l, ∀ x ∈ alternatingGroup (Fin (d - 1)), ∃ g : N₀, toPerm g c = x := fun c => by
    let πc : Subgroup (Perm (Fin (d - 1))) := ((Pi.evalMonoidHom (fun _ : Fin l => Perm (Fin (d - 1))) c).comp toPerm).range
    have hπc_norm : ∀ h ∈ alternatingGroup (Fin (d - 1)), ∀ x ∈ πc, h * x * h⁻¹ ∈ πc := by
      rintro h hhA _ ⟨x, rfl⟩
      obtain ⟨g, hgG, τ, ρ, hf, hτc, hρc⟩ := hA_le_comp c ⟨h, hhA, rfl⟩
      let gx : G'' := ⟨g, hgG⟩ * x.1 * ⟨g, hgG⟩⁻¹
      have hconj : gx ∈ N₀ := hN₀_min.1.conj_mem x.1 x.2 ⟨g, hgG⟩
      refine ⟨⟨gx, hconj⟩, hkh_inj ?_⟩
      have hinv : τ⁻¹ c = c := by rw [Perm.inv_eq_iff_eq]; exact hτc.symm
      have hbe : baseHom (KSet (d - 1) (a - 1)) l
          (fun j => ρ (τ⁻¹ j) * ksetHom (Fin (d - 1)) (a - 1) (toPerm x (τ⁻¹ j)) * (ρ (τ⁻¹ j))⁻¹) = gx.1 := by
        rw [← baseHom_conj_productForm (σ := fun j => ksetHom (Fin (d - 1)) (a - 1) (toPerm x j)) hf, htoPerm_eval x]; rfl
      have heq := baseGroupEquivPi_eval (ksetHom (Fin (d - 1)) (a - 1)).range
        ⟨gx.1, hN₀_baseTop ⟨gx, hconj, rfl⟩⟩ _ hbe c
      have hlhs : ((baseGroupEquivPi (ksetHom (Fin (d - 1)) (a - 1)).range
          ⟨gx.1, hN₀_baseTop ⟨gx, hconj, rfl⟩⟩) c).1 =
          ksetHom (Fin (d - 1)) (a - 1) (toPerm ⟨gx, hconj⟩ c) := (congrArg Subtype.val (eKH.apply_symm_apply _)).symm
      rw [hlhs, hinv, hρc] at heq; simpa [map_mul, map_inv] using heq
    have hπc_ne : πc ≠ ⊥ := fun hbot => by
      obtain ⟨u, v, huv⟩ := exists_pair_ne (KSet (d - 1) (a - 1))
      obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, hguv⟩ := hN₀_trans.exists_smul_eq (fun _ : Fin l => u) (fun _ : Fin l => v)
      have h1 : toPerm ⟨x, hx⟩ c = 1 := Subgroup.mem_bot.1 (hbot ▸ (⟨⟨x, hx⟩, rfl⟩ : _ ∈ πc))
      have h2 := congrFun hguv c; change x.1 (fun _ => u) c = v at h2
      rw [← htoPerm_eval ⟨x, hx⟩, baseHom_apply, h1, map_one, Perm.one_apply] at h2; exact huv h2
    intro x hx; exact alternating_le_of_normal (by rw [Fintype.card_fin]; omega) le_rfl hπc_norm hπc_ne hx
  have hN₀_baseA : N₀.map G''.subtype ≤ cameronBase (d - 1) (a - 1) l := by
    let K₀ : Subgroup G'' := (N₀.map G''.subtype ⊓ cameronBase (d - 1) (a - 1) l).subgroupOf G''
    have hK₀_norm : K₀.Normal := ⟨fun n ⟨⟨n₀, hn₀, hneq⟩, hnA⟩ g =>
      ⟨⟨g * n₀ * g⁻¹, hN₀_min.1.conj_mem n₀ hn₀ g, by rw [show n₀ = n from Subtype.ext hneq]⟩, by
        obtain ⟨σ, hσ, hσeq⟩ := mem_baseGroup.1 hnA; obtain ⟨τ, ρ, hρ, hf⟩ := hG''_top g.2
        refine mem_baseGroup.2 ⟨_, fun j => ?_, (baseHom_conj_productForm hf).symm.trans (by rw [hσeq]; rfl)⟩
        obtain ⟨π, hπ⟩ := hρ (τ⁻¹ j); obtain ⟨x, hxA, hx⟩ := hσ (τ⁻¹ j)
        exact ⟨π * x * π⁻¹, (inferInstance : (alternatingGroup _).Normal).conj_mem x hxA π, by rw [map_mul, map_mul, map_inv, hπ, hx]⟩⟩⟩
    rcases hN₀_min.2.2 K₀ hK₀_norm (fun _ ⟨⟨_, hy, hyx⟩, _⟩ => by rwa [← Subtype.ext hyx]) with hbot | htop
    · exfalso
      let sgnMap : N₀ →* (Fin l → ℤˣ) := ⟨⟨fun x j => Equiv.Perm.sign (toPerm x j), funext fun _ => by simp⟩,
        fun _ _ => funext fun _ => by simp⟩
      have hsgn_inj : Function.Injective sgnMap := (injective_iff_map_eq_one sgnMap).2 fun x hx => by
        have hxK : x.1 ∈ K₀ := ⟨⟨x.1, x.2, rfl⟩, mem_baseGroup.2 ⟨_, fun j => ⟨toPerm x j, Equiv.Perm.mem_alternatingGroup.2 (congrFun hx j), rfl⟩, htoPerm_eval x⟩⟩
        rw [hbot, Subgroup.mem_bot] at hxK; exact Subtype.ext hxK
      obtain ⟨c1, c2, hc12⟩ := alternatingGroup_nonabelian (k := d - 1) (by omega)
      obtain ⟨x₁, hx₁⟩ := hN₀_projA c₀ c1.1 c1.2; obtain ⟨x₂, hx₂⟩ := hN₀_projA c₀ c2.1 c2.2
      have hcomm : x₁ * x₂ = x₂ * x₁ := hsgn_inj (by rw [map_mul, map_mul, mul_comm])
      exact hc12 (Subtype.ext (by simpa [hx₁, hx₂] using congrFun (congrArg toPerm hcomm) c₀))
    · rintro _ ⟨x, hxN, rfl⟩; exact (htop.symm ▸ hxN).2
  let embA : (Fin l → alternatingGroup (Fin (d - 1))) →* Perm (Fin l → KSet (d - 1) (a - 1)) :=
    (baseHom (KSet (d - 1) (a - 1)) l).comp ⟨⟨fun f j => ksetHom (Fin (d - 1)) (a - 1) (f j).1, funext fun _ => map_one _⟩,
      fun _ _ => funext fun _ => map_mul _ _ _⟩
  let M : Subgroup (Fin l → alternatingGroup (Fin (d - 1))) := (N₀.map G''.subtype).comap embA
  have hM_surj : ∀ c : Fin l, ∀ x : alternatingGroup (Fin (d - 1)), ∃ m ∈ M, m c = x := fun c x => by
    obtain ⟨g, hg⟩ := hN₀_projA c x.1 x.2
    obtain ⟨ρ, hρ, hρeq⟩ := mem_baseGroup.1 (hN₀_baseA ⟨g.1, g.2, rfl⟩); choose y hyA hy using hρ
    have hρeq' : baseHom (KSet (d - 1) (a - 1)) l ρ = g.1.1 := hρeq
    have heq : embA (fun j => ⟨y j, hyA j⟩) = g.1.1 := by
      rw [← hρeq']; change baseHom (KSet (d - 1) (a - 1)) l _ = baseHom (KSet (d - 1) (a - 1)) l ρ; congr 1; funext j; exact hy j
    exact ⟨fun j => ⟨y j, hyA j⟩, by change embA _ ∈ N₀.map G''.subtype; rw [heq]; exact ⟨g.1, g.2, rfl⟩,
      Subtype.ext (hkh_inj ((hy c).trans ((congrFun (baseHom_injective (hρeq'.trans (htoPerm_eval g).symm)) c).trans (by rw [hg]))))⟩
  have : IsSimpleGroup (alternatingGroup (Fin (d - 1))) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
  have hM_nolink : ∀ c₁ c₂ : Fin l, c₁ ≠ c₂ →
      ¬ ∃ φ : alternatingGroup (Fin (d - 1)) ≃* alternatingGroup (Fin (d - 1)), ∀ m ∈ M, m c₂ = φ (m c₁) := by
    rintro c₁ c₂ hne ⟨φ, hφ⟩; obtain ⟨π, hπ⟩ := hAut (d - 1) (by omega) (by omega) φ
    obtain ⟨S₀, -, -⟩ := exists_pair_ne (KSet (d - 1) (a - 1))
    let S₁ := ksetHom (Fin (d - 1)) (a - 1) π S₀; obtain ⟨S₃, hS₃⟩ := exists_ne S₁
    obtain ⟨⟨g, hgN⟩, hgz⟩ := hN₀_trans.exists_smul_eq (Function.update (fun _ : Fin l => S₀) c₂ S₁) (Function.update (fun _ : Fin l => S₀) c₂ S₃)
    obtain ⟨ρ, hρ, rfl⟩ := mem_baseGroup.1 (hN₀_baseA hgN); choose y hyA hy using hρ
    have hmM : (fun j => ⟨y j, hyA j⟩) ∈ M := by
      change embA _ ∈ N₀.map G''.subtype
      rwa [show embA (fun j => ⟨y j, hyA j⟩) = baseHom (KSet (d - 1) (a - 1)) l ρ by
        change baseHom (KSet (d - 1) (a - 1)) l _ = baseHom (KSet (d - 1) (a - 1)) l ρ; congr 1; funext j; exact hy j]
    have hy2 : y c₂ = π * y c₁ * π⁻¹ := (congrArg Subtype.val (hφ _ hmM)).trans (hπ ⟨y c₁, hyA c₁⟩)
    have hc1_eq : ksetHom (Fin (d - 1)) (a - 1) (y c₁) S₀ = S₀ := by simpa [Function.update_of_ne hne, ← hy c₁] using congrFun hgz c₁
    have hc2_eq : ksetHom (Fin (d - 1)) (a - 1) (y c₂) S₁ = S₃ := by simpa [← hy c₂] using congrFun hgz c₂
    exact hS₃ (hc2_eq.symm.trans (by rw [hy2, map_mul, map_mul, map_inv]; simp [S₁, Perm.mul_apply, hc1_eq]))
  have hM_top : M = ⊤ := subdirect_eq_top_of_not_linked (alternatingGroup_nonabelian (k := d - 1) (by omega)) M hM_surj hM_nolink
  have hBase_le : cameronBase (d - 1) (a - 1) l ≤ G'' := fun g hg => by
    obtain ⟨ρ, hρ, rfl⟩ := mem_baseGroup.1 hg; choose y hyA hy using hρ
    let yf : Fin l → alternatingGroup (Fin (d - 1)) := fun j => ⟨y j, hyA j⟩
    obtain ⟨x, -, hx⟩ := (show yf ∈ M by rw [hM_top]; exact Subgroup.mem_top yf)
    rw [show baseHom (KSet (d - 1) (a - 1)) l ρ = embA yf by
      change baseHom (KSet (d - 1) (a - 1)) l ρ = baseHom (KSet (d - 1) (a - 1)) l _; congr 1; funext j; exact (hy j).symm, ← hx]; exact x.2
  have hCam : IsCameron (GalLab f ℓ) (d - 1) (a - 1) l :=
    ⟨by omega, by omega, by omega, fun h => by have := congrArg Prod.snd h; dsimp at this; omega, ⟨eAll, hBase_le, hG''_top⟩⟩
  exact ⟨hCam, ⟨d - 1, a - 1, l, hCam⟩⟩

end CameronBridge

end

end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

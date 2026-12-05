import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine

/-!
# Soundness of c2CheckWInN1 (Semilinear Tensor-Product Factoring)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 3: Soundness of `c2CheckWInN1` (`W = π_GL(G)` factors semilinearly on `A ⊗_{K_q} B`) -/

set_option maxHeartbeats 800000 in
lemma c2CheckWInN1_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime] (ha0 : 2 ≤ a₀) (hb : 2 ≤ b)
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (_he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (hSub : letI := alg; ∀ v : Fin dQ → ZMod p,
      (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) v).isSome = true ↔
        eF v ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ)))
    {vecIdx : Fin f.natDegree → Fin e → ZMod p}
    {idxVec : (Fin e → ZMod p) → Fin f.natDegree}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    {orb3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    (horb3 : orb3 = (tupleOrbBoundedP f a 3 (by decide)).run O)
    {toTensor : Fin f.natDegree → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    (hι_mat : letI := alg; ∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
      (c2MatTensorEquiv a₀ b).symm (ι v) i m = eF (toTensor (idxVec v) i m))
    (hW : c2CheckWInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor = true) :
    letI := alg
    let K_q := GaloisField p f₀
    let K_Q := GaloisField p dQ
    let A := Fin a₀ → K_Q
    let B := Fin b → K_q
    ∀ g : GalLab f ℓ,
      let L : Perm (TensorProduct K_q A B) := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
      L ∈ GammaL K_q (TensorProduct K_q A B) ∧
      ∃ (σ : K_Q ≃+* K_Q) (σB : K_q ≃+* K_q) (gA : Perm A) (gB : Perm B),
        (∀ c, algebraMap K_q K_Q (σB c) = σ (algebraMap K_q K_Q c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
        (∀ (c : K_Q) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
        (∀ (c : K_q) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := by
  classical
  letI := alg
  let K_q := GaloisField p f₀
  let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q
  let B := Fin b → K_q
  haveI : Fintype K_q := Fintype.ofFinite K_q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hinj_idx : Function.Injective idxVec := fun u v h => by simpa [hiv] using congrArg vecIdx h
  -- Extract the three orbit-constancy predicates from `hW`
  unfold c2CheckWInN1 at hW
  dsimp only at hW
  set fqBasis := c2FQSubBasis p dQ f₀ F
  set inSmallSub : (Fin dQ → ZMod p) → Bool := fun x => (c2CoordsInBasisZMod p dQ fqBasis x).isSome
  set sameFQLineVec : (Fin a₀ → Fin b → Fin dQ → ZMod p) → (Fin a₀ → Fin b → Fin dQ → ZMod p) → Bool :=
    fun u v => match (List.finRange a₀).findSome? fun i => (List.finRange b).findSome? fun m =>
        if c2IsZeroQ (u i m) then none else some (i, m) with
      | none => false
      | some (i0, m0) =>
        let ratio := c2FQMul F (v i0 m0) (c2FQInv F (u i0 m0))
        inSmallSub ratio && (List.finRange a₀).all fun i => (List.finRange b).all fun m =>
          let prod := c2FQMul F ratio (u i m); (List.finRange dQ).all fun k => prod k == v i m k
  set isRank1 : (Fin a₀ → Fin b → Fin dQ → ZMod p) → Bool := fun u =>
    match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (u i m)) with
    | none => false
    | some m0 => (List.finRange b).all fun m =>
        if (List.finRange a₀).all fun i => c2IsZeroQ (u i m) then true
        else match (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i m0)) with
          | none => false
          | some i0 =>
            let ratio := c2FQMul F (u i0 m) (c2FQInv F (u i0 m0))
            inSmallSub ratio && (List.finRange a₀).all fun i =>
              let prod := c2FQMul F ratio (u i m0); (List.finRange dQ).all fun k => prod k == u i m k
  set sameASlice : (Fin a₀ → Fin b → Fin dQ → ZMod p) → (Fin a₀ → Fin b → Fin dQ → ZMod p) → Bool := fun u v =>
    match (List.finRange a₀).find? fun i => (List.finRange b).any fun m => !(c2IsZeroQ (u i m)),
          (List.finRange a₀).find? fun i => (List.finRange b).any fun m => !(c2IsZeroQ (v i m)) with
    | some iu, some iv => (c2FQRref F 2 ((List.finRange b).map fun m j => if j.1 == 0 then u iu m else v iv m)).1 == 1
    | _, _ => false
  set sameBSlice : (Fin a₀ → Fin b → Fin dQ → ZMod p) → (Fin a₀ → Fin b → Fin dQ → ZMod p) → Bool := fun u v =>
    match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (u i m)),
          (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (v i m)) with
    | some mu, some mv => (c2FQRref F 2 ((List.finRange a₀).map fun i j => if j.1 == 0 then u i mu else v i mv)).1 == 1
    | _, _ => false
  -- Helper: matrix view `MOf t` of `t : TensorProduct K_q A B`
  let MOf (t : TensorProduct K_q A B) : Fin a₀ → Fin b → Fin dQ → ZMod p :=
    toTensor (idxVec (ι.symm t))
  have hMOf_eF : ∀ (t : TensorProduct K_q A B) (i : Fin a₀) (m : Fin b),
      eF (MOf t i m) = (c2MatTensorEquiv a₀ b).symm t i m := fun t i m => by
    have h := hι_mat (ι.symm t) i m; rw [AddEquiv.apply_symm_apply] at h; exact h.symm
  have hMOf_zero : ∀ t, (∀ i m, eF (MOf t i m) = 0) ↔ t = 0 := fun t => by
    constructor
    · intro h
      have hm : (c2MatTensorEquiv a₀ b).symm t = 0 := by ext i m; rw [← hMOf_eF, h i m]; rfl
      exact (c2MatTensorEquiv a₀ b).symm.injective (hm.trans (map_zero _).symm)
    · rintro rfl i m; rw [hMOf_eF, map_zero]; rfl
  -- Semantics of `sameFQLineVec`
  have hsameFQ_iff : ∀ t₁ t₂ : TensorProduct K_q A B,
      sameFQLineVec (MOf t₁) (MOf t₂) = true ↔
        t₁ ≠ 0 ∧ ∃ c : K_q, t₂ = c • t₁ := by
    intro t₁ t₂
    have hfind : ∀ u : Fin a₀ → Fin b → Fin dQ → ZMod p,
        ((List.finRange a₀).findSome? fun i => (List.finRange b).findSome? fun m =>
          if c2IsZeroQ (u i m) then none else some (i, m)) = none ↔ ∀ i m, eF (u i m) = 0 := by
      intro u; constructor
      · intro h i m
        have h1 := List.findSome?_eq_none_iff.1 h i (List.mem_finRange i)
        have h2 := List.findSome?_eq_none_iff.1 h1 m (List.mem_finRange m)
        by_contra hnz
        have hzf : c2IsZeroQ (u i m) = false := Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)
        simp [hzf] at h2
      · intro h
        refine List.findSome?_eq_none_iff.2 fun i _ => List.findSome?_eq_none_iff.2 fun m _ => ?_
        have hzt : c2IsZeroQ (u i m) = true := (c2IsZeroQ_iff he0 _).2 (h i m)
        simp [hzt]
    dsimp only [sameFQLineVec]
    cases hf : (List.finRange a₀).findSome? fun i => (List.finRange b).findSome? fun m =>
        if c2IsZeroQ (MOf t₁ i m) then none else some (i, m) with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro ht1; exact absurd ((hMOf_zero t₁).1 ((hfind _).1 hf)) ht1
    | some pr =>
      rcases pr with ⟨i0, m0⟩
      obtain ⟨i1, _, hm_some⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨m1, _, hite⟩ := List.exists_of_findSome?_eq_some hm_some
      have hnz0 : eF (MOf t₁ i0 m0) ≠ 0 := by
        split_ifs at hite with hz
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hite)
        intro h0; exact absurd ((c2IsZeroQ_iff he0 _).2 h0) hz
      have ht1_nz : t₁ ≠ 0 := fun h => hnz0 ((hMOf_zero t₁).2 h i0 m0)
      have hrat : eF (c2FQMul F (MOf t₂ i0 m0) (c2FQInv F (MOf t₁ i0 m0))) =
          eF (MOf t₂ i0 m0) * (eF (MOf t₁ i0 m0))⁻¹ := by
        rw [heMul, heInv _ hnz0]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
      have hsm_all : ∀ (c : K_q) (t : TensorProduct K_q A B) (i : Fin a₀) (m : Fin b),
          (c2MatTensorEquiv a₀ b).symm (c • t) i m =
            algebraMap K_q K_Q c * (c2MatTensorEquiv a₀ b).symm t i m := fun c t i m => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul u w =>
          rw [← TensorProduct.tmul_smul, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul]
          rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
        | add x y ihx ihy =>
          rw [smul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
            ihx, ihy, mul_add]
      constructor
      · rintro ⟨hin, hall⟩
        obtain ⟨c, hc⟩ := (hSub _).1 hin
        refine ⟨ht1_nz, c, (c2MatTensorEquiv a₀ b).symm.injective ?_⟩
        ext i m
        rw [hsm_all c t₁ i m, ← hMOf_eF t₂, ← hMOf_eF t₁, hc]
        have hveq : c2FQMul F (c2FQMul F (MOf t₂ i0 m0) (c2FQInv F (MOf t₁ i0 m0))) (MOf t₁ i m) =
            MOf t₂ i m := funext (hall i m)
        rw [← heMul, hveq]
      · rintro ⟨_, c, rfl⟩
        have hsm : ∀ i m, eF (MOf (c • t₁) i m) = algebraMap K_q K_Q c * eF (MOf t₁ i m) := fun i m => by
          rw [hMOf_eF, hMOf_eF]; exact hsm_all c t₁ i m
        have hrat_c : eF (c2FQMul F (MOf (c • t₁) i0 m0) (c2FQInv F (MOf t₁ i0 m0))) =
            algebraMap K_q K_Q c := by
          rw [hrat, hsm, mul_assoc, mul_inv_cancel₀ hnz0, mul_one]
        refine ⟨(hSub _).2 ⟨c, hrat_c.symm⟩, fun i m k => ?_⟩
        have hfeq : c2FQMul F (c2FQMul F (MOf (c • t₁) i0 m0) (c2FQInv F (MOf t₁ i0 m0))) (MOf t₁ i m) =
            MOf (c • t₁) i m :=
          eF.injective (by rw [heMul, hrat_c, hsm])
        exact congrFun hfeq k
  -- Semantics of `isRank1`
  have hisRank1_iff : ∀ t : TensorProduct K_q A B,
      isRank1 (MOf t) = true ↔ ∃ (u : A) (w : B), u ≠ 0 ∧ w ≠ 0 ∧ t = u ⊗ₜ[K_q] w := by
    intro t
    dsimp only [isRank1]
    cases hm0 : (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (MOf t i m)) with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨u, w, hu, hw, rfl⟩
      obtain ⟨i0, hi0⟩ : ∃ i, u i ≠ 0 := by
        by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨m0, hm0_nz⟩ : ∃ m, w m ≠ 0 := by
        by_contra h; push Not at h; exact hw (funext h)
      have hnone := List.find?_eq_none.1 hm0 m0 (List.mem_finRange m0)
      have hnz : eF (MOf (u ⊗ₜ[K_q] w) i0 m0) ≠ 0 := by
        rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]
        exact mul_ne_zero ((map_ne_zero (algebraMap K_q K_Q)).2 hm0_nz) hi0
      have hzf : c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i0 m0) = false :=
        Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)
      have hany : ((List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m0))) = true :=
        List.any_eq_true.2 ⟨i0, List.mem_finRange i0, by simp [hzf]⟩
      simp [hany] at hnone
    | some m0 =>
      have hm0_spec := List.find?_some hm0
      obtain ⟨i1, _, hi1_nz⟩ := List.any_eq_true.1 hm0_spec
      have hi1_eF : eF (MOf t i1 m0) ≠ 0 := fun h0 => by
        have := (c2IsZeroQ_iff he0 _).2 h0; simp [this] at hi1_nz
      cases hi0 : (List.finRange a₀).find? fun i => !(c2IsZeroQ (MOf t i m0)) with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.1 hi0 i1 (List.mem_finRange i1)
        simp [hi1_nz] at hnone
      | some i0 =>
        have hi0_eF : eF (MOf t i0 m0) ≠ 0 := fun h0 => by
          have := List.find?_some hi0; rw [(c2IsZeroQ_iff he0 _).2 h0] at this; simp at this
        constructor
        · intro hall
          have hall' := List.all_eq_true.1 hall
          let u : A := fun i => eF (MOf t i m0)
          have hu_nz : u ≠ 0 := fun h => hi0_eF (congrFun h i0)
          have hw_ex : ∀ m : Fin b, ∃ wm : K_q, ∀ i : Fin a₀, eF (MOf t i m) = algebraMap K_q K_Q wm * u i := by
            intro m
            have hm := hall' m (List.mem_finRange m)
            split_ifs at hm with hcol0
            · refine ⟨0, fun i => ?_⟩
              have hzi := List.all_eq_true.1 hcol0 i (List.mem_finRange i)
              rw [(c2IsZeroQ_iff he0 _).1 hzi, map_zero, zero_mul]
            · rw [hi0] at hm
              simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hm
              obtain ⟨wm, hwm⟩ := (hSub _).1 hm.1
              refine ⟨wm, fun i => ?_⟩
              have hveq : c2FQMul F (c2FQMul F (MOf t i0 m) (c2FQInv F (MOf t i0 m0))) (MOf t i m0) = MOf t i m :=
                funext (hm.2 i)
              rw [hwm, ← heMul, hveq]
          let w : B := fun m => Classical.choose (hw_ex m)
          have hw_eq : ∀ i m, eF (MOf t i m) = algebraMap K_q K_Q (w m) * u i :=
            fun i m => Classical.choose_spec (hw_ex m) i
          have hw_nz : w ≠ 0 := fun h => by
            have := hw_eq i0 m0; rw [h, Pi.zero_apply, map_zero, zero_mul] at this; exact hi0_eF this
          refine ⟨u, w, hu_nz, hw_nz, (c2MatTensorEquiv a₀ b).symm.injective ?_⟩
          ext i m; rw [← hMOf_eF, hw_eq, c2MatTensorEquiv_symm_tmul]
        · rintro ⟨u, w, hu, hw, rfl⟩
          have hwm0_nz : w m0 ≠ 0 := fun h0 => by
            rw [hMOf_eF, c2MatTensorEquiv_symm_tmul, h0, map_zero, zero_mul] at hi0_eF
            exact hi0_eF rfl
          have hui0_nz : u i0 ≠ 0 := fun h0 => by
            rw [hMOf_eF, c2MatTensorEquiv_symm_tmul, h0, mul_zero] at hi0_eF
            exact hi0_eF rfl
          refine List.all_eq_true.2 fun m _ => ?_
          split_ifs with hcol0
          · rfl
          · rw [hi0]
            simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
            have hrat : eF (c2FQMul F (MOf (u ⊗ₜ[K_q] w) i0 m) (c2FQInv F (MOf (u ⊗ₜ[K_q] w) i0 m0))) =
                algebraMap K_q K_Q (w m * (w m0)⁻¹) := by
              rw [heMul, heInv _ hi0_eF, hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul,
                c2MatTensorEquiv_symm_tmul, map_mul, map_inv₀]
              field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwm0_nz, hui0_nz]
            refine ⟨(hSub _).2 ⟨w m * (w m0)⁻¹, hrat.symm⟩, fun i k => ?_⟩
            have hfeq : c2FQMul F (c2FQMul F (MOf (u ⊗ₜ[K_q] w) i0 m) (c2FQInv F (MOf (u ⊗ₜ[K_q] w) i0 m0)))
                (MOf (u ⊗ₜ[K_q] w) i m0) = MOf (u ⊗ₜ[K_q] w) i m :=
              eF.injective (by
                rw [heMul, hrat, hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul,
                  c2MatTensorEquiv_symm_tmul, map_mul, map_inv₀]
                field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwm0_nz])
            exact congrFun hfeq k
  -- Semantics of `sameASlice` and `sameBSlice` on pure tensors
  have hsameA_tmul : ∀ (u₁ u₂ : A) (w₁ w₂ : B), u₁ ≠ 0 → u₂ ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 →
      (sameASlice (MOf (u₁ ⊗ₜ[K_q] w₁)) (MOf (u₂ ⊗ₜ[K_q] w₂)) = true ↔
        ∃ c : K_q, c ≠ 0 ∧ w₂ = c • w₁) := by
    intro u₁ u₂ w₁ w₂ hu₁ hu₂ hw₁ hw₂
    dsimp only [sameASlice]
    have hrow_some : ∀ (u : A) (w : B), u ≠ 0 → w ≠ 0 →
        ∃ iu : Fin a₀,
          ((List.finRange a₀).find? fun i => (List.finRange b).any fun m => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m))) = some iu ∧
          u iu ≠ 0 := by
      intro u w hu hw
      obtain ⟨i1, hi1⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨m1, hm1⟩ : ∃ m, w m ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
      cases hf : (List.finRange a₀).find? fun i => (List.finRange b).any fun m => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m)) with
      | none =>
        exfalso
        have hn := List.find?_eq_none.1 hf i1 (List.mem_finRange i1)
        have hnz : eF (MOf (u ⊗ₜ[K_q] w) i1 m1) ≠ 0 := by
          rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]
          exact mul_ne_zero ((map_ne_zero (algebraMap K_q K_Q)).2 hm1) hi1
        have hzf : c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i1 m1) = false :=
          Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)
        have hany : ((List.finRange b).any fun m => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i1 m))) = true :=
          List.any_eq_true.2 ⟨m1, List.mem_finRange m1, by simp [hzf]⟩
        simp [hany] at hn
      | some iu =>
        refine ⟨iu, rfl, fun hui => ?_⟩
        have hfs := List.find?_some hf
        obtain ⟨m', _, hm'⟩ := List.any_eq_true.1 hfs
        have h0 : eF (MOf (u ⊗ₜ[K_q] w) iu m') = 0 := by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul, hui, mul_zero]
        rw [(c2IsZeroQ_iff he0 _).2 h0] at hm'; simp at hm'
    obtain ⟨iu, hiu, hui1⟩ := hrow_some u₁ w₁ hu₁ hw₁
    obtain ⟨iv, hiv_, hui2⟩ := hrow_some u₂ w₂ hu₂ hw₂
    rw [hiu, hiv_, beq_iff_eq]
    obtain ⟨m1, hm1⟩ : ∃ m, w₁ m ≠ 0 := by by_contra h; push Not at h; exact hw₁ (funext h)
    obtain ⟨m2, hm2⟩ : ∃ m, w₂ m ≠ 0 := by by_contra h; push Not at h; exact hw₂ (funext h)
    rw [c2FQRref_two_rank_one_iff he0 heAdd heMul heInv (fun m => MOf (u₁ ⊗ₜ[K_q] w₁) iu m)
      (fun m => MOf (u₂ ⊗ₜ[K_q] w₂) iv m)
      ⟨m1, by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hm1) hui1⟩
      ⟨m2, by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hm2) hui2⟩]
    constructor
    · rintro ⟨c, hc0, hall⟩
      have h1 := hall m1
      rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at h1
      let c0 : K_q := w₂ m1 * (w₁ m1)⁻¹
      have hc_eq : c * u₁ iu * (u₂ iv)⁻¹ = algebraMap K_q K_Q c0 := by
        rw [map_mul, map_inv₀]
        have h1' : algebraMap K_q K_Q (w₂ m1) * u₂ iv = (c * u₁ iu) * algebraMap K_q K_Q (w₁ m1) := by
          rw [h1]; ring
        field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hm1, hui2]
        linear_combination -h1'
      have hc0_nz : c0 ≠ 0 := fun h => by
        rw [h, map_zero] at hc_eq
        exact mul_ne_zero (mul_ne_zero hc0 hui1) (inv_ne_zero hui2) hc_eq
      refine ⟨c0, hc0_nz, funext fun m => (algebraMap K_q K_Q).injective ?_⟩
      have hm := hall m
      rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hm
      have hmul : algebraMap K_q K_Q (w₂ m) * u₂ iv = algebraMap K_q K_Q c0 * algebraMap K_q K_Q (w₁ m) * u₂ iv := by
        rw [← hc_eq]; field_simp [hui2]; linear_combination hm
      rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_right_cancel₀ hui2 hmul
    · rintro ⟨c, hc0, rfl⟩
      refine ⟨algebraMap K_q K_Q c * u₂ iv * (u₁ iu)⁻¹,
        mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hc0) hui2) (inv_ne_zero hui1), fun m => ?_⟩
      rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul]
      change algebraMap K_q K_Q (c * w₁ m) * u₂ iv = _
      rw [map_mul]; field_simp [hui1]
  have hsameB_tmul : ∀ (u₁ u₂ : A) (w₁ w₂ : B), u₁ ≠ 0 → u₂ ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 →
      (sameBSlice (MOf (u₁ ⊗ₜ[K_q] w₁)) (MOf (u₂ ⊗ₜ[K_q] w₂)) = true ↔
        ∃ c : K_Q, c ≠ 0 ∧ u₂ = c • u₁) := by
    intro u₁ u₂ w₁ w₂ hu₁ hu₂ hw₁ hw₂
    dsimp only [sameBSlice]
    have hcol_some : ∀ (u : A) (w : B), u ≠ 0 → w ≠ 0 →
        ∃ mu : Fin b,
          ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m))) = some mu ∧
          w mu ≠ 0 := by
      intro u w hu hw
      obtain ⟨i1, hi1⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨m1, hm1⟩ : ∃ m, w m ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
      cases hf : (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m)) with
      | none =>
        exfalso
        have hn := List.find?_eq_none.1 hf m1 (List.mem_finRange m1)
        have hnz : eF (MOf (u ⊗ₜ[K_q] w) i1 m1) ≠ 0 := by
          rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]
          exact mul_ne_zero ((map_ne_zero (algebraMap K_q K_Q)).2 hm1) hi1
        have hzf : c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i1 m1) = false :=
          Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)
        have hany : ((List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m1))) = true :=
          List.any_eq_true.2 ⟨i1, List.mem_finRange i1, by simp [hzf]⟩
        simp [hany] at hn
      | some mu =>
        refine ⟨mu, rfl, fun hwm => ?_⟩
        have hfs := List.find?_some hf
        obtain ⟨i', _, hi'⟩ := List.any_eq_true.1 hfs
        have h0 : eF (MOf (u ⊗ₜ[K_q] w) i' mu) = 0 := by
          rw [hMOf_eF, c2MatTensorEquiv_symm_tmul, hwm, map_zero, zero_mul]
        rw [(c2IsZeroQ_iff he0 _).2 h0] at hi'; simp at hi'
    obtain ⟨mu, hmu, hwm1⟩ := hcol_some u₁ w₁ hu₁ hw₁
    obtain ⟨mv, hmv, hwm2⟩ := hcol_some u₂ w₂ hu₂ hw₂
    rw [hmu, hmv, beq_iff_eq]
    obtain ⟨i1, hi1⟩ : ∃ i, u₁ i ≠ 0 := by by_contra h; push Not at h; exact hu₁ (funext h)
    obtain ⟨i2, hi2⟩ : ∃ i, u₂ i ≠ 0 := by by_contra h; push Not at h; exact hu₂ (funext h)
    rw [c2FQRref_two_rank_one_iff he0 heAdd heMul heInv (fun i => MOf (u₁ ⊗ₜ[K_q] w₁) i mu)
      (fun i => MOf (u₂ ⊗ₜ[K_q] w₂) i mv)
      ⟨i1, by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hwm1) hi1⟩
      ⟨i2, by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hwm2) hi2⟩]
    have hwm1' : algebraMap K_q K_Q (w₁ mu) ≠ 0 := (map_ne_zero _).2 hwm1
    have hwm2' : algebraMap K_q K_Q (w₂ mv) ≠ 0 := (map_ne_zero _).2 hwm2
    constructor
    · rintro ⟨c, hc0, hall⟩
      refine ⟨c * algebraMap K_q K_Q (w₁ mu) * (algebraMap K_q K_Q (w₂ mv))⁻¹,
        mul_ne_zero (mul_ne_zero hc0 hwm1') (inv_ne_zero hwm2'), funext fun i => ?_⟩
      have hi := hall i
      rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hi
      change u₂ i = (c * algebraMap K_q K_Q (w₁ mu) * (algebraMap K_q K_Q (w₂ mv))⁻¹) * u₁ i
      field_simp [hwm2']; linear_combination hi
    · rintro ⟨c, hc0, rfl⟩
      refine ⟨c * algebraMap K_q K_Q (w₂ mv) * (algebraMap K_q K_Q (w₁ mu))⁻¹,
        mul_ne_zero (mul_ne_zero hc0 hwm2') (inv_ne_zero hwm1'), fun i => ?_⟩
      rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul]
      change algebraMap K_q K_Q (w₂ mv) * (c * u₁ i) = _
      field_simp [hwm1']
  -- Helper: invoke `orb3` constancy for any `g : GalLab f ℓ` and distinct nonzero `t₁, t₂`
  obtain ⟨_, horb3_spec⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
  rw [← horb3] at horb3_spec
  let pairOf (t : Fin 3 ↪ Fin f.natDegree) :=
    (toTensor (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)),
     toTensor (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)))
  let predFQ (t : Fin 3 ↪ Fin f.natDegree) : Bool := let (ut, vt) := pairOf t; sameFQLineVec ut vt
  let predA (t : Fin 3 ↪ Fin f.natDegree) : Bool := let (ut, vt) := pairOf t; isRank1 ut && isRank1 vt && sameASlice ut vt
  let predB (t : Fin 3 ↪ Fin f.natDegree) : Bool := let (ut, vt) := pairOf t; isRank1 ut && isRank1 vt && sameBSlice ut vt
  have hokFQ : ∀ B ∈ orb3, ∀ hd tl, B = hd :: tl → ∀ t ∈ B, predFQ t = predFQ hd := fun B hB hd tl hBeq t ht => by
    have h := List.all_eq_true.1 hW B hB; rw [hBeq] at h
    have ht' := List.all_eq_true.1 h t (hBeq ▸ ht)
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at ht'; exact ht'.1.1
  have hokA : ∀ B ∈ orb3, ∀ hd tl, B = hd :: tl → ∀ t ∈ B, predA t = predA hd := fun B hB hd tl hBeq t ht => by
    have h := List.all_eq_true.1 hW B hB; rw [hBeq] at h
    have ht' := List.all_eq_true.1 h t (hBeq ▸ ht)
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at ht'; exact ht'.1.2
  have hokB : ∀ B ∈ orb3, ∀ hd tl, B = hd :: tl → ∀ t ∈ B, predB t = predB hd := fun B hB hd tl hBeq t ht => by
    have h := List.all_eq_true.1 hW B hB; rw [hBeq] at h
    have ht' := List.all_eq_true.1 h t (hBeq ▸ ht)
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at ht'; exact ht'.2
  let mk3 (x₁ x₂ : TensorProduct K_q A B) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx12 : x₁ ≠ x₂) :
      Fin 3 ↪ Fin f.natDegree :=
    ⟨![idxVec 0, idxVec (ι.symm x₁), idxVec (ι.symm x₂)], fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hij
      · rfl
      · exfalso; exact hx₁ (ι.symm.injective ((hinj_idx hij).symm.trans (map_zero _).symm))
      · exfalso; exact hx₂ (ι.symm.injective ((hinj_idx hij).symm.trans (map_zero _).symm))
      · exfalso; exact hx₁ (ι.symm.injective ((hinj_idx hij).trans (map_zero _).symm))
      · rfl
      · exfalso; exact hx12 (ι.symm.injective (hinj_idx hij))
      · exfalso; exact hx₂ (ι.symm.injective ((hinj_idx hij).trans (map_zero _).symm))
      · exfalso; exact hx12 (ι.symm.injective (hinj_idx hij).symm)
      · rfl⟩
  have hpair_mk3 : ∀ {x₁ x₂ : TensorProduct K_q A B} {hx₁ : x₁ ≠ 0} {hx₂ : x₂ ≠ 0} {hx12 : x₁ ≠ x₂},
      pairOf (mk3 x₁ x₂ hx₁ hx₂ hx12) = (MOf x₁, MOf x₂) := fun {x₁ x₂ hx₁ hx₂ hx12} => by
    have hv0 : vecIdx (idxVec 0) = 0 := hiv 0
    have hv1 : vecIdx (idxVec (ι.symm x₁)) = ι.symm x₁ := hiv (ι.symm x₁)
    have hv2 : vecIdx (idxVec (ι.symm x₂)) = ι.symm x₂ := hiv (ι.symm x₂)
    exact Prod.ext
      (congrArg toTensor (congrArg idxVec (funext fun k => by
        change vecIdx (idxVec (ι.symm x₁)) k - vecIdx (idxVec 0) k = (ι.symm x₁) k
        rw [hv1, hv0, Pi.zero_apply, sub_zero])))
      (congrArg toTensor (congrArg idxVec (funext fun k => by
        change vecIdx (idxVec (ι.symm x₂)) k - vecIdx (idxVec 0) k = (ι.symm x₂) k
        rw [hv2, hv0, Pi.zero_apply, sub_zero])))
  have hpres_pair : ∀ (g : GalLab f ℓ) (P : (Fin 3 ↪ Fin f.natDegree) → Bool),
      (∀ B ∈ orb3, ∀ hd tl, B = hd :: tl → ∀ t ∈ B, P t = P hd) →
      ∀ (t₁ t₂ : TensorProduct K_q A B) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht12 : t₁ ≠ t₂),
        let L : Perm (TensorProduct K_q A B) := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
        (∀ x y : Fin 3 ↪ Fin f.natDegree, pairOf x = pairOf y → P x = P y) →
        P (mk3 t₁ t₂ ht₁ ht₂ ht12) = true →
        P (mk3 (L t₁) (L t₂)
          (fun h => ht₁ (L.injective (h.trans (show L 0 = 0 by
            change ι (c2LinPartHom hvi hiv hAGL g (ι.symm 0)) = 0
            simp [c2LinPartHom_apply]).symm)))
          (fun h => ht₂ (L.injective (h.trans (show L 0 = 0 by
            change ι (c2LinPartHom hvi hiv hAGL g (ι.symm 0)) = 0
            simp [c2LinPartHom_apply]).symm)))
          (fun h => ht12 (L.injective h))) = true := by
    intro g P hokP t₁ t₂ ht₁ ht₂ ht12 L hPpair hPt
    let tr0 := mk3 t₁ t₂ ht₁ ht₂ ht12
    obtain ⟨B, hB, htr0, htr1⟩ := (horb3_spec tr0 (tr0.trans g.1.toEmbedding)).2 ⟨g.1, g.2, rfl⟩
    have hP1 := c2OrbConstancy P hokP hB htr0 htr1 hPt
    have hL0 : L 0 = 0 := by change ι (c2LinPartHom hvi hiv hAGL g (ι.symm 0)) = 0; simp [c2LinPartHom_apply]
    have hpair_eq : pairOf (tr0.trans g.1.toEmbedding) =
        pairOf (mk3 (L t₁) (L t₂) (fun h => ht₁ (L.injective (h.trans hL0.symm)))
          (fun h => ht₂ (L.injective (h.trans hL0.symm))) (fun h => ht12 (L.injective h))) := by
      simp only [hpair_mk3]
      have hdiff1 : (fun k => vecIdx (g.1 (idxVec (ι.symm t₁))) k - vecIdx (g.1 (idxVec 0)) k) =
          ι.symm (L t₁) := by
        change c2LinPartHom hvi hiv hAGL g (ι.symm t₁) = ι.symm (ι (c2LinPartHom hvi hiv hAGL g (ι.symm t₁)))
        rw [AddEquiv.symm_apply_apply]
      have hdiff2 : (fun k => vecIdx (g.1 (idxVec (ι.symm t₂))) k - vecIdx (g.1 (idxVec 0)) k) =
          ι.symm (L t₂) := by
        change c2LinPartHom hvi hiv hAGL g (ι.symm t₂) = ι.symm (ι (c2LinPartHom hvi hiv hAGL g (ι.symm t₂)))
        rw [AddEquiv.symm_apply_apply]
      exact Prod.ext
        (congrArg toTensor (congrArg idxVec (by change (fun k => vecIdx (g.1 (idxVec (ι.symm t₁))) k - vecIdx (g.1 (idxVec 0)) k) = _; exact hdiff1)))
        (congrArg toTensor (congrArg idxVec (by change (fun k => vecIdx (g.1 (idxVec (ι.symm t₂))) k - vecIdx (g.1 (idxVec 0)) k) = _; exact hdiff2)))
    rwa [hPpair _ _ hpair_eq] at hP1
  -- Main proof for fixed `g : GalLab f ℓ`
  dsimp only
  intro g
  let L : Perm (TensorProduct K_q A B) := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
  have hL_add : ∀ x y, L (x + y) = L x + L y := fun x y => by
    change ι (c2LinPartHom hvi hiv hAGL g (ι.symm (x + y))) = _
    rw [map_add, c2LinPartHom_add, map_add]; rfl
  have hL_zero : L 0 = 0 := by
    have h0 := hL_add 0 0; rw [add_zero] at h0
    exact add_left_cancel (a := L 0) (by rw [add_zero]; exact h0.symm)
  have hL_nz : ∀ {x}, x ≠ 0 → L x ≠ 0 := fun hx h => hx (L.injective (h.trans hL_zero.symm))
  -- Step 1: `L` preserves `K_q`-lines ⇒ `L ∈ GammaL K_q (A ⊗ B)` with `σB`
  have hL_fq : ∀ x : TensorProduct K_q A B, x ≠ 0 → ∀ c : K_q, c ≠ 0 → ∃ c' : K_q, L (c • x) = c' • L x := by
    intro x hx c hc
    by_cases hc1 : c = 1
    · exact ⟨1, by simp [hc1]⟩
    · have hne : x ≠ c • x := fun h => hc1 (by
        have hsub : ((1 : K_q) - c) • x = 0 := by rw [sub_smul (1 : K_q) c x, one_smul, ← h, sub_self]
        exact (sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hx)).symm)
      have hcx : c • x ≠ 0 := smul_ne_zero hc hx
      have hp := hpres_pair g predFQ hokFQ x (c • x) hx hcx hne (fun _ _ h => by simp [predFQ, h])
        (by
          dsimp only [predFQ]; simp only [hpair_mk3]
          exact (hsameFQ_iff x (c • x)).2 ⟨hx, c, rfl⟩)
      dsimp only [predFQ] at hp; simp only [hpair_mk3] at hp
      exact ((hsameFQ_iff (L x) (L (c • x))).1 hp).2
  have hdim_T : 2 ≤ Module.finrank K_q (TensorProduct K_q A B) := by
    haveI : Finite (TensorProduct K_q A B) := Finite.of_equiv _ (c2MatTensorEquiv (K_q := K_q) (K_Q := K_Q) a₀ b).toEquiv
    letI : Fintype (TensorProduct K_q A B) := Fintype.ofFinite _
    have hcard_T : Fintype.card (TensorProduct K_q A B) = Fintype.card K_q ^ Module.finrank K_q (TensorProduct K_q A B) :=
      Module.card_eq_pow_finrank (K := K_q) (V := TensorProduct K_q A B)
    have hcard_mat : Fintype.card (TensorProduct K_q A B) = Fintype.card K_Q ^ (a₀ * b) := by
      rw [← Fintype.card_congr (c2MatTensorEquiv (K_q := K_q) (K_Q := K_Q) a₀ b).toEquiv,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm b a₀]
    have hq_le_Q : Fintype.card K_q ≤ Fintype.card K_Q :=
      Fintype.card_le_of_injective (algebraMap K_q K_Q) (RingHom.injective _)
    have hq2 : 2 ≤ Fintype.card K_q := Fintype.one_lt_card
    by_contra hlt
    have hle1 : Module.finrank K_q (TensorProduct K_q A B) ≤ 1 := by omega
    have h1 : Fintype.card K_q ^ Module.finrank K_q (TensorProduct K_q A B) ≤ Fintype.card K_q ^ 1 :=
      Nat.pow_le_pow_right (by omega) hle1
    have h2 : Fintype.card K_q ^ 2 ≤ Fintype.card K_Q ^ (a₀ * b) :=
      (Nat.pow_le_pow_left hq_le_Q 2).trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have h3 : Fintype.card K_q ^ 1 < Fintype.card K_q ^ 2 := Nat.pow_lt_pow_right (by omega) (by decide)
    omega
  obtain ⟨σB, hσB⟩ := c2Semilinear_of_linePres hdim_T L hL_add hL_fq
  have hL_gam : L ∈ GammaL K_q (TensorProduct K_q A B) := ⟨σB, hL_add, hσB⟩
  -- Step 2: `L` preserves pure tensors, `sameASlice`, and `sameBSlice`
  have hL_sameA : ∀ (u₁ u₂ : A) (w : B), u₁ ≠ 0 → u₂ ≠ 0 → w ≠ 0 → u₁ ≠ u₂ →
      ∃ (v₁ v₂ : A) (w' : B), v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ w' ≠ 0 ∧
        L (u₁ ⊗ₜ[K_q] w) = v₁ ⊗ₜ[K_q] w' ∧ L (u₂ ⊗ₜ[K_q] w) = v₂ ⊗ₜ[K_q] w' := by
    intro u₁ u₂ w hu₁ hu₂ hw hu12
    have ht1 : u₁ ⊗ₜ[K_q] w ≠ 0 := fun h => by
      obtain ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := by by_contra hh; push Not at hh; exact hu₁ (funext hh)
      obtain ⟨m, hm⟩ : ∃ m, w m ≠ 0 := by by_contra hh; push Not at hh; exact hw (funext hh)
      have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) i) m
      rw [c2MatTensorEquiv_symm_tmul, map_zero] at this
      exact mul_ne_zero ((map_ne_zero _).2 hm) hi this
    have ht2 : u₂ ⊗ₜ[K_q] w ≠ 0 := fun h => by
      obtain ⟨i, hi⟩ : ∃ i, u₂ i ≠ 0 := by by_contra hh; push Not at hh; exact hu₂ (funext hh)
      obtain ⟨m, hm⟩ : ∃ m, w m ≠ 0 := by by_contra hh; push Not at hh; exact hw (funext hh)
      have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) i) m
      rw [c2MatTensorEquiv_symm_tmul, map_zero] at this
      exact mul_ne_zero ((map_ne_zero _).2 hm) hi this
    have ht12 : u₁ ⊗ₜ[K_q] w ≠ u₂ ⊗ₜ[K_q] w := fun h => hu12 (funext fun i => by
      obtain ⟨m, hm⟩ : ∃ m, w m ≠ 0 := by by_contra hh; push Not at hh; exact hw (funext hh)
      have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) i) m
      rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at this
      exact mul_left_cancel₀ ((map_ne_zero _).2 hm) this)
    have hp := hpres_pair g predA hokA (u₁ ⊗ₜ[K_q] w) (u₂ ⊗ₜ[K_q] w) ht1 ht2 ht12
      (fun _ _ h => by simp [predA, h])
      (by
        dsimp only [predA]; simp only [hpair_mk3]
        simp only [Bool.and_eq_true]
        exact ⟨⟨(hisRank1_iff _).2 ⟨u₁, w, hu₁, hw, rfl⟩, (hisRank1_iff _).2 ⟨u₂, w, hu₂, hw, rfl⟩⟩,
          (hsameA_tmul u₁ u₂ w w hu₁ hu₂ hw hw).2 ⟨1, one_ne_zero, by simp⟩⟩)
    dsimp only [predA] at hp; simp only [hpair_mk3] at hp
    rw [Bool.and_eq_true, Bool.and_eq_true] at hp
    obtain ⟨v₁, w₁, hv₁, hw₁, hL1⟩ := (hisRank1_iff _).1 hp.1.1
    obtain ⟨v₂, w₂, hv₂, hw₂, hL2⟩ := (hisRank1_iff _).1 hp.1.2
    rw [hL1, hL2] at hp
    obtain ⟨c, hc0, rfl⟩ := (hsameA_tmul v₁ v₂ w₁ w₂ hv₁ hv₂ hw₁ hw₂).1 hp.2
    refine ⟨v₁, c • v₂, w₁, hv₁, smul_ne_zero hc0 hv₂, hw₁, hL1, ?_⟩
    rw [hL2, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hL_sameB : ∀ (u₁ u₂ : A) (w₁ w₂ : B), u₁ ≠ 0 → u₂ ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 →
      (∃ c : K_Q, c ≠ 0 ∧ u₂ = c • u₁) → u₁ ⊗ₜ[K_q] w₁ ≠ u₂ ⊗ₜ[K_q] w₂ →
      ∀ (v₁ v₂ : A) (z₁ z₂ : B), v₁ ≠ 0 → v₂ ≠ 0 → z₁ ≠ 0 → z₂ ≠ 0 →
        L (u₁ ⊗ₜ[K_q] w₁) = v₁ ⊗ₜ[K_q] z₁ → L (u₂ ⊗ₜ[K_q] w₂) = v₂ ⊗ₜ[K_q] z₂ →
        ∃ c' : K_Q, c' ≠ 0 ∧ v₂ = c' • v₁ := by
    intro u₁ u₂ w₁ w₂ hu₁ hu₂ hw₁ hw₂ hcu ht12 v₁ v₂ z₁ z₂ hv₁ hv₂ hz₁ hz₂ hL1 hL2
    have ht1 : u₁ ⊗ₜ[K_q] w₁ ≠ 0 := fun h => by
      obtain ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := by by_contra hh; push Not at hh; exact hu₁ (funext hh)
      obtain ⟨m, hm⟩ : ∃ m, w₁ m ≠ 0 := by by_contra hh; push Not at hh; exact hw₁ (funext hh)
      have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) i) m
      rw [c2MatTensorEquiv_symm_tmul, map_zero] at this
      exact mul_ne_zero ((map_ne_zero _).2 hm) hi this
    have ht2 : u₂ ⊗ₜ[K_q] w₂ ≠ 0 := fun h => by
      obtain ⟨i, hi⟩ : ∃ i, u₂ i ≠ 0 := by by_contra hh; push Not at hh; exact hu₂ (funext hh)
      obtain ⟨m, hm⟩ : ∃ m, w₂ m ≠ 0 := by by_contra hh; push Not at hh; exact hw₂ (funext hh)
      have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) i) m
      rw [c2MatTensorEquiv_symm_tmul, map_zero] at this
      exact mul_ne_zero ((map_ne_zero _).2 hm) hi this
    have hp := hpres_pair g predB hokB (u₁ ⊗ₜ[K_q] w₁) (u₂ ⊗ₜ[K_q] w₂) ht1 ht2 ht12
      (fun _ _ h => by simp [predB, h])
      (by
        dsimp only [predB]; simp only [hpair_mk3]
        simp only [Bool.and_eq_true]
        exact ⟨⟨(hisRank1_iff _).2 ⟨u₁, w₁, hu₁, hw₁, rfl⟩, (hisRank1_iff _).2 ⟨u₂, w₂, hu₂, hw₂, rfl⟩⟩,
          (hsameB_tmul u₁ u₂ w₁ w₂ hu₁ hu₂ hw₁ hw₂).2 hcu⟩)
    dsimp only [predB] at hp; simp only [hpair_mk3] at hp
    rw [Bool.and_eq_true, Bool.and_eq_true] at hp
    rw [hL1, hL2] at hp
    exact (hsameB_tmul v₁ v₂ z₁ z₂ hv₁ hv₂ hz₁ hz₂).1 hp.2
  -- Step 3: Build `gA : Perm A` on slice `w₀ = Pi.single 0 1`
  let eA0 : A := Pi.single ⟨0, by omega⟩ 1
  let eA1 : A := Pi.single ⟨1, by omega⟩ 1
  have heA0_nz : eA0 ≠ 0 := fun h => by
    have h0 : eA0 ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp [eA0] at h0
  have heA1_nz : eA1 ≠ 0 := fun h => by
    have h0 : eA1 ⟨1, by omega⟩ = 0 := congrFun h ⟨1, by omega⟩; simp [eA1] at h0
  have heA01 : eA0 ≠ eA1 := fun h => by
    have h0 := congrFun h ⟨0, by omega⟩; simp [eA0, eA1] at h0
  let w0 : B := Pi.single ⟨0, by omega⟩ 1
  have hw0_nz : w0 ≠ 0 := fun h => by
    have h0 : w0 ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp [w0] at h0
  obtain ⟨v0, _, w0', hv0_nz, _, hw0'_nz, hL_eA0, _⟩ := hL_sameA eA0 eA1 w0 heA0_nz heA1_nz hw0_nz heA01
  have hA_ex : ∀ u : A, ∃! v : A, L (u ⊗ₜ[K_q] w0) = v ⊗ₜ[K_q] w0' := by
    intro u
    have huniq : ∀ v₁ v₂ : A, v₁ ⊗ₜ[K_q] w0' = v₂ ⊗ₜ[K_q] w0' → v₁ = v₂ := fun v₁ v₂ h => by
      obtain ⟨m, hm⟩ : ∃ m, w0' m ≠ 0 := by by_contra hh; push Not at hh; exact hw0'_nz (funext hh)
      ext i
      have hi := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) i) m
      rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hi
      exact mul_left_cancel₀ ((map_ne_zero _).2 hm) hi
    by_cases hu : u = 0
    · subst hu; exact ⟨0, by simp [hL_zero], fun v hv => huniq v 0 (by simpa [hL_zero] using hv.symm)⟩
    · by_cases hue : u = eA0
      · subst hue; exact ⟨v0, hL_eA0, fun v hv => huniq v v0 (hv.symm.trans hL_eA0)⟩
      · obtain ⟨v1, v2, z, hv1, hv2, hz, h1, h2⟩ := hL_sameA eA0 u w0 heA0_nz hu hw0_nz (Ne.symm hue)
        have hzw : ∃ c : K_q, c ≠ 0 ∧ z = c • w0' := by
          have h1' : v0 ⊗ₜ[K_q] w0' = v1 ⊗ₜ[K_q] z := hL_eA0.symm.trans h1
          obtain ⟨i, hi⟩ : ∃ i, v1 i ≠ 0 := by by_contra hh; push Not at hh; exact hv1 (funext hh)
          obtain ⟨m0, hm0⟩ : ∃ m, w0' m ≠ 0 := by by_contra hh; push Not at hh; exact hw0'_nz (funext hh)
          have hm0_eq := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h1') i) m0
          rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hm0_eq
          have hzm0 : z m0 ≠ 0 := fun h0 => by
            rw [h0, map_zero, zero_mul] at hm0_eq
            have hv0i : v0 i = 0 := (mul_eq_zero.1 hm0_eq).resolve_left ((map_ne_zero _).2 hm0)
            -- If `v0 i = 0`, pick `i'` with `v0 i' ≠ 0`
            obtain ⟨i', hi'⟩ : ∃ i', v0 i' ≠ 0 := by by_contra hh; push Not at hh; exact hv0_nz (funext hh)
            have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h1') i') m0
            rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, h0, map_zero, zero_mul] at this
            exact mul_ne_zero ((map_ne_zero _).2 hm0) hi' this
          let c : K_q := z m0 * (w0' m0)⁻¹
          refine ⟨c, mul_ne_zero hzm0 (inv_ne_zero hm0), funext fun m => (algebraMap K_q K_Q).injective ?_⟩
          have hm_eq := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h1') i) m
          rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hm_eq
          have hmul : algebraMap K_q K_Q (z m) * algebraMap K_q K_Q (w0' m0) * v1 i =
              algebraMap K_q K_Q (z m0) * algebraMap K_q K_Q (w0' m) * v1 i := by
            calc algebraMap K_q K_Q (z m) * algebraMap K_q K_Q (w0' m0) * v1 i
                = algebraMap K_q K_Q (w0' m0) * (algebraMap K_q K_Q (z m) * v1 i) := by ring
              _ = algebraMap K_q K_Q (w0' m0) * (algebraMap K_q K_Q (w0' m) * v0 i) := by rw [← hm_eq]
              _ = algebraMap K_q K_Q (w0' m) * (algebraMap K_q K_Q (w0' m0) * v0 i) := by ring
              _ = algebraMap K_q K_Q (w0' m) * (algebraMap K_q K_Q (z m0) * v1 i) := by rw [hm0_eq]
              _ = algebraMap K_q K_Q (z m0) * algebraMap K_q K_Q (w0' m) * v1 i := by ring
          have hcancel := mul_right_cancel₀ hi hmul
          have h1 := congrArg (· * (algebraMap K_q K_Q (w0' m0))⁻¹) hcancel
          rw [mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hm0), mul_one] at h1
          change algebraMap K_q K_Q (z m) = algebraMap K_q K_Q (z m0 * (w0' m0)⁻¹ * w0' m)
          rw [map_mul, map_mul, map_inv₀, h1]; ring
        obtain ⟨c, _, rfl⟩ := hzw
        have htmul_sc : v2 ⊗ₜ[K_q] (c • w0') = (c • v2) ⊗ₜ[K_q] w0' := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        refine ⟨c • v2, h2.trans htmul_sc, fun v hv => huniq v (c • v2) (hv.symm.trans (h2.trans htmul_sc))⟩
  let gAFun : A → A := fun u => Classical.choose (hA_ex u)
  have hgA_spec : ∀ u, L (u ⊗ₜ[K_q] w0) = gAFun u ⊗ₜ[K_q] w0' := fun u => (Classical.choose_spec (hA_ex u)).1
  have hgA_add : ∀ u₁ u₂, gAFun (u₁ + u₂) = gAFun u₁ + gAFun u₂ := fun u₁ u₂ =>
    (Classical.choose_spec (hA_ex (u₁ + u₂))).2 (gAFun u₁ + gAFun u₂) (by
      rw [TensorProduct.add_tmul, hL_add, hgA_spec, hgA_spec, ← TensorProduct.add_tmul]) |>.symm
  have hgA_inj : Function.Injective gAFun := fun u₁ u₂ h => by
    have h1 : L (u₁ ⊗ₜ[K_q] w0) = L (u₂ ⊗ₜ[K_q] w0) := by rw [hgA_spec, hgA_spec, h]
    have h2 := L.injective h1
    obtain ⟨m, hm⟩ : ∃ m, w0 m ≠ 0 := ⟨⟨0, by omega⟩, by simp [w0]⟩
    ext i
    have hi := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h2) i) m
    rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hi
    exact mul_left_cancel₀ ((map_ne_zero _).2 hm) hi
  let gA : Perm A := Equiv.ofBijective gAFun ⟨hgA_inj, Finite.injective_iff_surjective.1 hgA_inj⟩
  have hgA_spec' : ∀ u : A, L (u ⊗ₜ[K_q] w0) = gA u ⊗ₜ[K_q] w0' := hgA_spec
  have hgA_add' : ∀ u₁ u₂ : A, gA (u₁ + u₂) = gA u₁ + gA u₂ := hgA_add
  have hsmul_q : ∀ (r : K_q) (u : A), r • u = algebraMap K_q K_Q r • u := fun r u => funext fun i => by
    change r • u i = algebraMap K_q K_Q r * u i; exact Algebra.smul_def r (u i)
  have hgA_zero : gA 0 = 0 := by
    have := hgA_add 0 0; rw [add_zero] at this
    exact add_left_cancel (a := gA 0) (by rw [add_zero]; exact this.symm)
  have hgA_line : ∀ u : A, u ≠ 0 → ∀ c : K_Q, c ≠ 0 → ∃ c' : K_Q, gA (c • u) = c' • gA u := by
    intro u hu c hc
    by_cases hc1 : c = 1
    · exact ⟨1, by simp [hc1]⟩
    · have hne : u ⊗ₜ[K_q] w0 ≠ (c • u) ⊗ₜ[K_q] w0 := fun h => hc1 (by
        obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra hh; push Not at hh; exact hu (funext hh)
        have h0 := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) i) ⟨0, by omega⟩
        rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at h0
        simp only [w0, Pi.single_eq_same, map_one, one_mul, mul_one] at h0
        change u i = c * u i at h0
        exact mul_right_cancel₀ hi (by linear_combination -h0))
      have hgAu : gA u ≠ 0 := fun h => hu (gA.injective (h.trans hgA_zero.symm))
      have hgAcu : gA (c • u) ≠ 0 := fun h => (smul_ne_zero hc hu) (gA.injective (h.trans hgA_zero.symm))
      obtain ⟨c', _, hc'⟩ := hL_sameB u (c • u) w0 w0 hu (smul_ne_zero hc hu) hw0_nz hw0_nz
        ⟨c, hc, rfl⟩ hne (gA u) (gA (c • u)) w0' w0' hgAu hgAcu hw0'_nz hw0'_nz (hgA_spec u) (hgA_spec (c • u))
      exact ⟨c', hc'⟩
  have hdimA : 2 ≤ Module.finrank K_Q A := by rw [Module.finrank_fin_fun]; exact ha0
  obtain ⟨σ, hσ⟩ := c2Semilinear_of_linePres hdimA gA hgA_add hgA_line
  have hσ_compat : ∀ c : K_q, algebraMap K_q K_Q (σB c) = σ (algebraMap K_q K_Q c) := fun c => by
    have hcs : c • eA0 = algebraMap K_q K_Q c • eA0 := hsmul_q c eA0
    have hcs' : σB c • gA eA0 = algebraMap K_q K_Q (σB c) • gA eA0 := hsmul_q (σB c) (gA eA0)
    have h1 : L ((c • eA0) ⊗ₜ[K_q] w0) = (σ (algebraMap K_q K_Q c) • gA eA0) ⊗ₜ[K_q] w0' := by
      rw [hgA_spec, hcs]; exact congrArg (· ⊗ₜ[K_q] w0') (hσ (algebraMap K_q K_Q c) eA0)
    have h2 : L ((c • eA0) ⊗ₜ[K_q] w0) = (algebraMap K_q K_Q (σB c) • gA eA0) ⊗ₜ[K_q] w0' := by
      rw [← TensorProduct.smul_tmul', hσB, hgA_spec, TensorProduct.smul_tmul']; exact congrArg (· ⊗ₜ[K_q] w0') hcs'
    have h3 : σ (algebraMap K_q K_Q c) • gA eA0 = algebraMap K_q K_Q (σB c) • gA eA0 := by
      have h4 := h1.symm.trans h2
      obtain ⟨m, hm⟩ : ∃ m, w0' m ≠ 0 := by by_contra hh; push Not at hh; exact hw0'_nz (funext hh)
      ext i
      have hi := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h4) i) m
      rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hi
      exact mul_left_cancel₀ ((map_ne_zero _).2 hm) hi
    have hge : gA eA0 ≠ 0 := fun h => heA0_nz (gA.injective (h.trans hgA_zero.symm))
    have hsub : (algebraMap K_q K_Q (σB c) - σ (algebraMap K_q K_Q c)) • gA eA0 = 0 := by
      rw [sub_smul, h3, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hge)
  -- Step 4: Build `gB : Perm B` using `L(u ⊗ w) = gA u ⊗ gB w`
  have hB_ex : ∀ w : B, ∃! w' : B, ∀ u : A, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] w' := by
    intro w
    have huniq : ∀ w₁' w₂' : B, (∀ u, gA u ⊗ₜ[K_q] w₁' = gA u ⊗ₜ[K_q] w₂') → w₁' = w₂' := fun w₁' w₂' h => by
      have h0 := h eA0
      have hge : gA eA0 ≠ 0 := fun hh => heA0_nz (gA.injective (hh.trans hgA_zero.symm))
      obtain ⟨i, hi⟩ : ∃ i, gA eA0 i ≠ 0 := by by_contra hh; push Not at hh; exact hge (funext hh)
      ext m; apply (algebraMap K_q K_Q).injective
      have hm := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h0) i) m
      rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hm
      exact mul_right_cancel₀ hi hm
    by_cases hw : w = 0
    · subst hw
      exact ⟨0, fun u => by simp [hL_zero], fun w' hw' => huniq w' 0 fun u => by simpa [hL_zero] using (hw' u).symm⟩
    · by_cases hdep : ∃ c : K_q, w = c • w0
      · rcases hdep with ⟨c, rfl⟩
        refine ⟨σB c • w0', fun u => ?_, fun w' hw' => huniq w' _ fun u => (hw' u).symm.trans (by
          rw [TensorProduct.tmul_smul, hσB, hgA_spec, TensorProduct.tmul_smul]; rfl)⟩
        rw [TensorProduct.tmul_smul, hσB, hgA_spec, TensorProduct.tmul_smul]; rfl
      · -- `w` and `w0` are `K_q`-independent!
        obtain ⟨v1, v2, z, hv1, hv2, hz, hL1, hL2⟩ := hL_sameA eA0 eA1 w heA0_nz heA1_nz hw heA01
        -- `v1 = c1 • gA eA0` and `v2 = c2 • gA eA1` by `hL_sameB`
        have hne_w : ∀ u : A, u ≠ 0 → u ⊗ₜ[K_q] w0 ≠ u ⊗ₜ[K_q] w := fun u hu h => hdep (by
          obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra hh; push Not at hh; exact hu (funext hh)
          refine ⟨1, funext fun m => (algebraMap K_q K_Q).injective ?_⟩
          have hm := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) i) m
          rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hm
          simpa using (mul_right_cancel₀ hi hm).symm)
        have hge0 : gA eA0 ≠ 0 := fun h => heA0_nz (gA.injective (h.trans hgA_zero.symm))
        have hge1 : gA eA1 ≠ 0 := fun h => heA1_nz (gA.injective (h.trans hgA_zero.symm))
        obtain ⟨c1, hc1, hv1_eq⟩ := hL_sameB eA0 eA0 w0 w heA0_nz heA0_nz hw0_nz hw ⟨1, one_ne_zero, by simp⟩
          (hne_w eA0 heA0_nz) (gA eA0) v1 w0' z hge0 hv1 hw0'_nz hz (hgA_spec eA0) hL1
        obtain ⟨c2, hc2, hv2_eq⟩ := hL_sameB eA1 eA1 w0 w heA1_nz heA1_nz hw0_nz hw ⟨1, one_ne_zero, by simp⟩
          (hne_w eA1 heA1_nz) (gA eA1) v2 w0' z hge1 hv2 hw0'_nz hz (hgA_spec eA1) hL2
        -- Compare `eA0 + eA1` to get `c1 = c2`!
        have heA01_sum : eA0 + eA1 ≠ 0 := fun h => by
          have h0 : (eA0 ⟨0, by omega⟩ + eA1 ⟨0, by omega⟩ : K_Q) = 0 := congrFun h ⟨0, by omega⟩
          simp [eA0, eA1, Fin.ext_iff] at h0
        have hge01 : gA (eA0 + eA1) ≠ 0 := fun h => heA01_sum (gA.injective (h.trans hgA_zero.symm))
        have hL_sum : L ((eA0 + eA1) ⊗ₜ[K_q] w) = (c1 • gA eA0 + c2 • gA eA1) ⊗ₜ[K_q] z := by
          rw [TensorProduct.add_tmul, hL_add, hL1, hL2, hv1_eq, hv2_eq, ← TensorProduct.add_tmul]
        have hsum_nz : c1 • gA eA0 + c2 • gA eA1 ≠ 0 := fun h => by
          rw [h, TensorProduct.zero_tmul] at hL_sum
          exact hL_nz (fun hh => by
            obtain ⟨m, hm⟩ : ∃ m, w m ≠ 0 := by by_contra hhh; push Not at hhh; exact hw (funext hhh)
            have h0 := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm hh) ⟨0, by omega⟩) m
            rw [c2MatTensorEquiv_symm_tmul, map_zero] at h0
            change algebraMap K_q K_Q (w m) * (eA0 ⟨0, by omega⟩ + eA1 ⟨0, by omega⟩) = 0 at h0
            simp [eA0, eA1, Fin.ext_iff] at h0
            exact hm h0) hL_sum
        obtain ⟨c3, _, hc3⟩ := hL_sameB (eA0 + eA1) (eA0 + eA1) w0 w heA01_sum heA01_sum hw0_nz hw
          ⟨1, one_ne_zero, by simp⟩ (hne_w _ heA01_sum) (gA (eA0 + eA1)) (c1 • gA eA0 + c2 • gA eA1)
          w0' z hge01 hsum_nz hw0'_nz hz (hgA_spec _) hL_sum
        have hge_ind : ∀ x y : K_Q, x • gA eA0 + y • gA eA1 = 0 → x = 0 ∧ y = 0 := fun x y h => by
          have h1 : gA (σ.symm x • eA0 + σ.symm y • eA1) = 0 := by
            rw [hgA_add', hσ, hσ, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, h]
          have h2 : σ.symm x • eA0 + σ.symm y • eA1 = 0 := gA.injective (h1.trans hgA_zero.symm)
          have h0 : σ.symm x * eA0 ⟨0, by omega⟩ + σ.symm y * eA1 ⟨0, by omega⟩ = 0 := congrFun h2 ⟨0, by omega⟩
          have h1' : σ.symm x * eA0 ⟨1, by omega⟩ + σ.symm y * eA1 ⟨1, by omega⟩ = 0 := congrFun h2 ⟨1, by omega⟩
          simp [eA0, eA1, Fin.ext_iff] at h0 h1'
          exact ⟨h0, h1'⟩
        have hc12 : c1 = c2 := by
          rw [hgA_add', smul_add] at hc3
          have hdiff : (c1 - c3) • gA eA0 + (c2 - c3) • gA eA1 = 0 := by
            calc (c1 - c3) • gA eA0 + (c2 - c3) • gA eA1
                = (c1 • gA eA0 + c2 • gA eA1) - (c3 • gA eA0 + c3 • gA eA1) := by simp [sub_smul]; abel
              _ = 0 := by rw [hc3, sub_self]
          have hd := hge_ind (c1 - c3) (c2 - c3) hdiff
          exact (sub_eq_zero.1 hd.1).trans (sub_eq_zero.1 hd.2).symm
        -- Now prove `c1 ∈ Set.range (algebraMap K_q K_Q)` using rank-1 of `L(eA0 ⊗ (w0 + w))`!
        have hw0w : w0 + w ≠ 0 := fun h => hdep ⟨-1, by simpa using eq_neg_of_add_eq_zero_right h⟩
        obtain ⟨vs, _, zs, hvs, _, hzs, hLs, _⟩ := hL_sameA eA0 eA1 (w0 + w) heA0_nz heA1_nz hw0w heA01
        have hLs_eq : gA eA0 ⊗ₜ[K_q] w0' + (c1 • gA eA0) ⊗ₜ[K_q] z = vs ⊗ₜ[K_q] zs := by
          rw [← hgA_spec' eA0, ← hv1_eq, ← hL1, ← hL_add, ← TensorProduct.tmul_add, hLs]
        -- `w0'` and `z` are `K_q`-independent (else `L⁻¹` maps `z` into `K_q • w0'`, contradicting `¬ hdep`)
        have hw0'z_ind : ¬ ∃ d : K_q, z = d • w0' := by
          rintro ⟨d, rfl⟩
          have hd0 : d ≠ 0 := fun h => hz (by simp [h])
          have hL_eq : L (eA0 ⊗ₜ[K_q] w) = L ((σ.symm (c1 * algebraMap K_q K_Q d) • eA0) ⊗ₜ[K_q] w0) := by
            rw [hL1, hv1_eq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hgA_spec', hσ,
              RingEquiv.apply_symm_apply, hsmul_q, smul_smul, mul_comm (algebraMap K_q K_Q d)]
          have ht_eq := L.injective hL_eq
          refine hdep ⟨w ⟨0, by omega⟩, funext fun m => (algebraMap K_q K_Q).injective ?_⟩
          have hm := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm ht_eq) ⟨0, by omega⟩) m
          rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hm
          simp only [eA0, Pi.single_eq_same, mul_one] at hm
          by_cases hm0 : m = ⟨0, by omega⟩
          · subst hm0; change algebraMap K_q K_Q (w ⟨0, by omega⟩) = algebraMap K_q K_Q (w ⟨0, by omega⟩ * w0 ⟨0, by omega⟩)
            simp [w0]
          · have hwm0 : w0 m = 0 := by simp [w0, Pi.single_eq_of_ne hm0]
            rw [hwm0, map_zero, zero_mul] at hm
            change algebraMap K_q K_Q (w m) = algebraMap K_q K_Q (w ⟨0, by omega⟩ * w0 m)
            rw [hwm0, mul_zero, map_zero]; exact hm
        have hc1_in : ∃ c1q : K_q, algebraMap K_q K_Q c1q = c1 := by
          -- Pick two coordinates `m1, m2` where `(w0', z)` has nonzero 2x2 determinant over `K_q`
          obtain ⟨i0, hi0⟩ : ∃ i, gA eA0 i ≠ 0 := by by_contra hh; push Not at hh; exact hge0 (funext hh)
          obtain ⟨m1, hm1⟩ : ∃ m, w0' m ≠ 0 := by by_contra hh; push Not at hh; exact hw0'_nz (funext hh)
          obtain ⟨m2, hm2⟩ : ∃ m, z m * w0' m1 ≠ z m1 * w0' m := by
            by_contra hall; push Not at hall
            refine hw0'z_ind ⟨z m1 * (w0' m1)⁻¹, funext fun m => ?_⟩
            have := hall m; change z m = z m1 * (w0' m1)⁻¹ * w0' m
            field_simp [hm1]; linear_combination this
          have hrow : ∀ m : Fin b,
              (algebraMap K_q K_Q (w0' m) + c1 * algebraMap K_q K_Q (z m)) * gA eA0 i0 =
                algebraMap K_q K_Q (zs m) * vs i0 := fun m => by
            have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm hLs_eq) i0) m
            rw [map_add, Pi.add_apply, Pi.add_apply, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul,
              c2MatTensorEquiv_symm_tmul] at this
            change algebraMap K_q K_Q (w0' m) * gA eA0 i0 + algebraMap K_q K_Q (z m) * (c1 * gA eA0 i0) =
              algebraMap K_q K_Q (zs m) * vs i0 at this
            linear_combination this
          have hvs_nz : vs i0 ≠ 0 := fun h0 => by
            have h1 := hrow m1; have h2 := hrow m2; rw [h0, mul_zero] at h1 h2
            have h1' := (mul_eq_zero.1 h1).resolve_right hi0
            have h2' := (mul_eq_zero.1 h2).resolve_right hi0
            have hdet : algebraMap K_q K_Q (z m2 * w0' m1 - z m1 * w0' m2) = 0 := by
              rw [map_sub, map_mul, map_mul]
              linear_combination algebraMap K_q K_Q (z m2) * h1' - algebraMap K_q K_Q (z m1) * h2'
            exact hm2 (sub_eq_zero.1 ((map_eq_zero (algebraMap K_q K_Q)).1 hdet))
          -- Cross-multiply `hrow m1` and `hrow m2` to eliminate `vs i0` and `gA eA0 i0`!
          have hcross : (algebraMap K_q K_Q (w0' m1) + c1 * algebraMap K_q K_Q (z m1)) * algebraMap K_q K_Q (zs m2) =
              (algebraMap K_q K_Q (w0' m2) + c1 * algebraMap K_q K_Q (z m2)) * algebraMap K_q K_Q (zs m1) := by
            have hmul : ((algebraMap K_q K_Q (w0' m1) + c1 * algebraMap K_q K_Q (z m1)) * algebraMap K_q K_Q (zs m2)) *
                (gA eA0 i0 * vs i0) =
                ((algebraMap K_q K_Q (w0' m2) + c1 * algebraMap K_q K_Q (z m2)) * algebraMap K_q K_Q (zs m1)) *
                (gA eA0 i0 * vs i0) := by
              have h1 := hrow m1; have h2 := hrow m2
              calc _ = ((algebraMap K_q K_Q (w0' m1) + c1 * algebraMap K_q K_Q (z m1)) * gA eA0 i0) *
                      (algebraMap K_q K_Q (zs m2) * vs i0) := by ring
                _ = (algebraMap K_q K_Q (zs m1) * vs i0) *
                      ((algebraMap K_q K_Q (w0' m2) + c1 * algebraMap K_q K_Q (z m2)) * gA eA0 i0) := by rw [h1, h2]
                _ = _ := by ring
            exact mul_right_cancel₀ (mul_ne_zero hi0 hvs_nz) hmul
          -- Rearrange: `c1 * map(z m1 * zs m2 - z m2 * zs m1) = map(w0' m2 * zs m1 - w0' m1 * zs m2)`
          have hlin : c1 * algebraMap K_q K_Q (z m1 * zs m2 - z m2 * zs m1) =
              algebraMap K_q K_Q (w0' m2 * zs m1 - w0' m1 * zs m2) := by
            simp only [map_sub, map_mul]; linear_combination hcross
          have hden_nz : z m1 * zs m2 - z m2 * zs m1 ≠ 0 := fun h0 => by
            rw [h0, map_zero, mul_zero] at hlin
            have hnum : w0' m2 * zs m1 - w0' m1 * zs m2 = 0 := (map_eq_zero (algebraMap K_q K_Q)).1 hlin.symm
            have hzs_nz : zs m1 ≠ 0 ∨ zs m2 ≠ 0 := by
              by_contra hboth; push Not at hboth
              have h1 := hrow m1; have h2 := hrow m2
              rw [hboth.1, map_zero, zero_mul] at h1
              rw [hboth.2, map_zero, zero_mul] at h2
              have h1' := (mul_eq_zero.1 h1).resolve_right hi0
              have h2' := (mul_eq_zero.1 h2).resolve_right hi0
              have hdet : algebraMap K_q K_Q (z m2 * w0' m1 - z m1 * w0' m2) = 0 := by
                rw [map_sub, map_mul, map_mul]
                linear_combination algebraMap K_q K_Q (z m2) * h1' - algebraMap K_q K_Q (z m1) * h2'
              exact hm2 (sub_eq_zero.1 ((map_eq_zero _).1 hdet))
            rcases hzs_nz with hzm1 | hzm2
            · exact hm2 (mul_right_cancel₀ hzm1 (by linear_combination -w0' m1 * h0 - z m1 * hnum))
            · exact hm2 (mul_right_cancel₀ hzm2 (by linear_combination -w0' m2 * h0 - z m2 * hnum))
          refine ⟨(w0' m2 * zs m1 - w0' m1 * zs m2) * (z m1 * zs m2 - z m2 * zs m1)⁻¹, ?_⟩
          have hden' : algebraMap K_q K_Q (z m1 * zs m2 - z m2 * zs m1) ≠ 0 := (map_ne_zero _).2 hden_nz
          rw [map_mul, map_inv₀, ← hlin, mul_assoc, mul_inv_cancel₀ hden', mul_one]
        obtain ⟨c1q, hc1q⟩ := hc1_in
        have hLw_all : ∀ u : A, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] (c1q • z) := by
          intro u
          by_cases hu : u = 0
          · subst hu; simp [hL_zero, hgA_zero]
          · by_cases hue0 : u = eA0
            · subst hue0; rw [hL1, hv1_eq, ← hc1q, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hsmul_q]
            · obtain ⟨va, vb, za, hva, hvb, hza, hLa, hLb⟩ := hL_sameA eA0 u w heA0_nz hu hw (Ne.symm hue0)
              have h1' : (c1 • gA eA0) ⊗ₜ[K_q] z = va ⊗ₜ[K_q] za := (hv1_eq ▸ hL1).symm.trans hLa
              obtain ⟨d, hd0, rfl⟩ : ∃ d : K_q, d ≠ 0 ∧ za = d • z := by
                obtain ⟨i, hi⟩ : ∃ i, va i ≠ 0 := by by_contra hh; push Not at hh; exact hva (funext hh)
                obtain ⟨m0, hm0⟩ : ∃ m, z m ≠ 0 := by by_contra hh; push Not at hh; exact hz (funext hh)
                have h0 := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h1') i) m0
                rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at h0
                have hzam0 : za m0 ≠ 0 := fun hza0 => by
                  rw [hza0, map_zero, zero_mul] at h0
                  obtain ⟨i', hi'⟩ : ∃ i', (c1 • gA eA0) i' ≠ 0 := by
                    by_contra hh; push Not at hh; exact smul_ne_zero hc1 hge0 (funext hh)
                  have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h1') i') m0
                  rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, hza0, map_zero, zero_mul] at this
                  exact mul_ne_zero ((map_ne_zero _).2 hm0) hi' this
                refine ⟨za m0 * (z m0)⁻¹, mul_ne_zero hzam0 (inv_ne_zero hm0), funext fun m => (algebraMap K_q K_Q).injective ?_⟩
                have hm := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h1') i) m
                rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hm
                have hmul : algebraMap K_q K_Q (za m) * algebraMap K_q K_Q (z m0) * va i =
                    algebraMap K_q K_Q (za m0) * algebraMap K_q K_Q (z m) * va i := by
                  calc algebraMap K_q K_Q (za m) * algebraMap K_q K_Q (z m0) * va i
                      = algebraMap K_q K_Q (z m0) * (algebraMap K_q K_Q (za m) * va i) := by ring
                    _ = algebraMap K_q K_Q (z m0) * (algebraMap K_q K_Q (z m) * (c1 • gA eA0) i) := by rw [← hm]
                    _ = algebraMap K_q K_Q (z m) * (algebraMap K_q K_Q (z m0) * (c1 • gA eA0) i) := by ring
                    _ = algebraMap K_q K_Q (z m) * (algebraMap K_q K_Q (za m0) * va i) := by rw [h0]
                    _ = algebraMap K_q K_Q (za m0) * algebraMap K_q K_Q (z m) * va i := by ring
                have hcancel := mul_right_cancel₀ hi hmul
                change algebraMap K_q K_Q (za m) = algebraMap K_q K_Q (za m0 * (z m0)⁻¹ * z m)
                rw [map_mul, map_mul, map_inv₀]
                field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hm0]; linear_combination hcancel
              have hLb' : L (u ⊗ₜ[K_q] w) = (d • vb) ⊗ₜ[K_q] z := by
                rw [hLb, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
              have hgu : gA u ≠ 0 := fun h => hu (gA.injective (h.trans hgA_zero.symm))
              obtain ⟨cu, hcu, hdv_eq⟩ := hL_sameB u u w0 w hu hu hw0_nz hw ⟨1, one_ne_zero, by simp⟩
                (hne_w u hu) (gA u) (d • vb) w0' z hgu (smul_ne_zero hd0 hvb) hw0'_nz hz (hgA_spec' u) hLb'
              have hcu_eq : cu = c1 := by
                by_cases hdepA : ∃ r : K_Q, u = r • eA0
                · rcases hdepA with ⟨r, rfl⟩
                  have hr : r ≠ 0 := fun h => hu (by simp [h])
                  have hu1_sum : r • eA0 + eA1 ≠ 0 := fun h => by
                    have h0 : r * eA0 ⟨1, by omega⟩ + eA1 ⟨1, by omega⟩ = 0 := congrFun h ⟨1, by omega⟩
                    simp [eA0, eA1, Fin.ext_iff] at h0
                  have hgu1 : gA (r • eA0 + eA1) ≠ 0 := fun h => hu1_sum (gA.injective (h.trans hgA_zero.symm))
                  have hsum_eq : L ((r • eA0 + eA1) ⊗ₜ[K_q] w) = (cu • gA (r • eA0) + c2 • gA eA1) ⊗ₜ[K_q] z := by
                    rw [TensorProduct.add_tmul, hL_add, hLb', hdv_eq, hL2, hv2_eq, ← TensorProduct.add_tmul]
                  have hsum_nz' : cu • gA (r • eA0) + c2 • gA eA1 ≠ 0 := fun h => by
                    rw [h, TensorProduct.zero_tmul] at hsum_eq
                    exact hL_nz (fun hh => by
                      obtain ⟨m, hm⟩ : ∃ m, w m ≠ 0 := by by_contra hhh; push Not at hhh; exact hw (funext hhh)
                      have h0 := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm hh) ⟨1, by omega⟩) m
                      rw [c2MatTensorEquiv_symm_tmul, map_zero] at h0
                      change algebraMap K_q K_Q (w m) * (r * eA0 ⟨1, by omega⟩ + eA1 ⟨1, by omega⟩) = 0 at h0
                      simp [eA0, eA1, Fin.ext_iff] at h0
                      exact hm h0) hsum_eq
                  obtain ⟨c', _, hc'⟩ := hL_sameB _ _ w0 w hu1_sum hu1_sum hw0_nz hw ⟨1, one_ne_zero, by simp⟩
                    (hne_w _ hu1_sum) (gA (r • eA0 + eA1)) _ w0' z hgu1 hsum_nz' hw0'_nz hz (hgA_spec' _) hsum_eq
                  rw [hgA_add', smul_add, hσ] at hc'
                  have hdiff : ((cu - c') * σ r) • gA eA0 + (c2 - c') • gA eA1 = 0 := by
                    rw [sub_mul, sub_smul, sub_smul, mul_smul, mul_smul]
                    have hc'' : cu • (σ r • gA eA0) + c2 • gA eA1 = c' • (σ r • gA eA0) + c' • gA eA1 := by
                      simpa [hσ] using hc'
                    calc cu • (σ r • gA eA0) - c' • (σ r • gA eA0) + (c2 • gA eA1 - c' • gA eA1)
                        = (cu • (σ r • gA eA0) + c2 • gA eA1) - (c' • (σ r • gA eA0) + c' • gA eA1) := by abel
                      _ = 0 := by rw [hc'', sub_self]
                  have hd := hge_ind _ _ hdiff
                  have hsr : σ r ≠ 0 := (map_ne_zero σ).2 hr
                  have hcu_c' : cu = c' := sub_eq_zero.1 ((mul_eq_zero.1 hd.1).resolve_right hsr)
                  have hc2_c' : c2 = c' := sub_eq_zero.1 hd.2
                  rw [hcu_c', ← hc2_c', hc12]
                · have hsum_ne : eA0 + u ≠ 0 := fun h => hdepA ⟨-1, by simpa using eq_neg_of_add_eq_zero_right h⟩
                  have hge0u : gA (eA0 + u) ≠ 0 := fun h => hsum_ne (gA.injective (h.trans hgA_zero.symm))
                  have hsum_eq : L ((eA0 + u) ⊗ₜ[K_q] w) = (c1 • gA eA0 + cu • gA u) ⊗ₜ[K_q] z := by
                    rw [TensorProduct.add_tmul, hL_add, hL1, hv1_eq, hLb', hdv_eq, ← TensorProduct.add_tmul]
                  have hsum_nz' : c1 • gA eA0 + cu • gA u ≠ 0 := fun h => by
                    rw [h, TensorProduct.zero_tmul] at hsum_eq
                    exact hL_nz (fun hh => by
                      obtain ⟨i, hi⟩ : ∃ i, (eA0 + u) i ≠ 0 := by by_contra hhh; push Not at hhh; exact hsum_ne (funext hhh)
                      obtain ⟨m, hm⟩ : ∃ m, w m ≠ 0 := by by_contra hhh; push Not at hhh; exact hw (funext hhh)
                      have h0 := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm hh) i) m
                      rw [c2MatTensorEquiv_symm_tmul, map_zero] at h0
                      exact mul_ne_zero ((map_ne_zero _).2 hm) hi h0) hsum_eq
                  obtain ⟨c', _, hc'⟩ := hL_sameB _ _ w0 w hsum_ne hsum_ne hw0_nz hw ⟨1, one_ne_zero, by simp⟩
                    (hne_w _ hsum_ne) (gA (eA0 + u)) _ w0' z hge0u hsum_nz' hw0'_nz hz (hgA_spec' _) hsum_eq
                  rw [hgA_add', smul_add] at hc'
                  have hdiff : (c1 - c') • gA eA0 + (cu - c') • gA u = 0 := by
                    calc (c1 - c') • gA eA0 + (cu - c') • gA u
                        = (c1 • gA eA0 + cu • gA u) - (c' • gA eA0 + c' • gA u) := by simp [sub_smul]; abel
                      _ = 0 := by rw [hc', sub_self]
                  have hgu_ind : ∀ x y : K_Q, x • gA eA0 + y • gA u = 0 → x = 0 ∧ y = 0 := fun x y h => by
                    have h1 : gA (σ.symm x • eA0 + σ.symm y • u) = 0 := by
                      rw [hgA_add', hσ, hσ, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, h]
                    have h2 : σ.symm x • eA0 + σ.symm y • u = 0 := gA.injective (h1.trans hgA_zero.symm)
                    by_cases hy : y = 0
                    · rw [hy, map_zero, zero_smul, add_zero] at h2
                      exact ⟨σ.symm.injective (((smul_eq_zero.1 h2).resolve_right heA0_nz).trans (map_zero _).symm), hy⟩
                    · exfalso; refine hdepA ⟨-(σ.symm y)⁻¹ * σ.symm x, ?_⟩
                      have h3 : σ.symm y • u = -(σ.symm x • eA0) := eq_neg_of_add_eq_zero_right h2
                      have h4 := congrArg ((σ.symm y)⁻¹ • ·) h3
                      rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero σ.symm).2 hy), one_smul, smul_neg,
                        smul_smul, ← neg_smul, ← neg_mul] at h4
                      exact h4
                  have hd := hgu_ind _ _ hdiff
                  exact (sub_eq_zero.1 hd.2).trans (sub_eq_zero.1 hd.1).symm
              rw [hLb', hdv_eq, hcu_eq, ← hc1q, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hsmul_q]
        exact ⟨c1q • z, hLw_all, fun w' hw' => huniq w' (c1q • z) fun u => (hw' u).symm.trans (hLw_all u)⟩
  -- Cleanly extract `gB` without repeating the uniqueness step!
  let gBFun : B → B := fun w => Classical.choose (hB_ex w)
  have hgB_spec : ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gBFun w := fun u w =>
    (Classical.choose_spec (hB_ex w)).1 u
  have hgB_add : ∀ w₁ w₂, gBFun (w₁ + w₂) = gBFun w₁ + gBFun w₂ := fun w₁ w₂ =>
    ((Classical.choose_spec (hB_ex (w₁ + w₂))).2 (gBFun w₁ + gBFun w₂) fun u => by
      rw [TensorProduct.tmul_add, hL_add, hgB_spec, hgB_spec, ← TensorProduct.tmul_add]).symm
  have hgB_smul : ∀ (c : K_q) (w : B), gBFun (c • w) = σB c • gBFun w := fun c w =>
    ((Classical.choose_spec (hB_ex (c • w))).2 (σB c • gBFun w) fun u => by
      rw [TensorProduct.tmul_smul, hσB, hgB_spec, TensorProduct.tmul_smul]).symm
  have hgB_inj : Function.Injective gBFun := fun w₁ w₂ h => by
    have h1 : L (eA0 ⊗ₜ[K_q] w₁) = L (eA0 ⊗ₜ[K_q] w₂) := by rw [hgB_spec, hgB_spec, h]
    have h2 := L.injective h1
    ext m; apply (algebraMap K_q K_Q).injective
    have hm := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h2) ⟨0, by omega⟩) m
    rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hm
    simpa [eA0] using hm
  let gB : Perm B := Equiv.ofBijective gBFun ⟨hgB_inj, Finite.injective_iff_surjective.1 hgB_inj⟩
  exact ⟨hL_gam, σ, σB, gA, gB, hσ_compat, hgA_add, hσ, hgB_add, hgB_smul, hgB_spec⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompRescale
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarBase
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarOrth

/-!
# Stage 3 Completeness Part 4: Completeness of `c2CheckPolarInN1`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 4: Completeness of `c2CheckPolarInN1` across all 4 types -/

/-- Exact completeness of `c2CheckPolarInN1` across all 4 classical types (`.sl`, `.sp`, `.su`, `.orth`). -/
lemma c2CheckPolarInN1_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {n p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime] (hfn : f.natDegree = n)
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (hSub : letI := alg; ∀ v : Fin dQ → ZMod p,
      (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) v).isSome = true ↔
        eF v ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ)))
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hiv : ∀ v, vecIdx (idxVec v) = v)
    {toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    (hι_mat : letI := alg; ∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
      (c2MatTensorEquiv a₀ b).symm (ι v) i m = eF (toTensor (idxVec v) i m))
    (hG_split : letI := alg; ∀ g ∈ GalLab f ℓ,
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ) (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀))
        (L : Perm (TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))),
        (∀ x y : Fin n, ι (fun k => vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm y))) k -
            vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm x))) k) = L (ι (fun k => vecIdx y k - vecIdx x k))) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, L (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    (polar : C2PolarData p dQ a₀)
    (hpol_inv :
      letI := alg
      let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
      let A := Fin a₀ → K_Q; let B := Fin b → K_q
      match polar.xType with
      | .sl => True
      | .sp => ∃ (Bmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p) (B₀ : LinearMap.BilinForm K_Q A) (c : K_Q),
          polar.spB = some Bmat ∧ c ≠ 0 ∧
          (∀ i j : Fin a₀, eF (Bmat i j) = c * B₀ (Pi.single i 1) (Pi.single j 1)) ∧
          (∀ g ∈ GalLab f ℓ, ∀ (gA : Perm A) (gB : Perm B) (L : Perm (TensorProduct K_q A B)),
            (∀ x y : Fin n, ι (fun k => vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm y))) k -
                vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm x))) k) = L (ι (fun k => vecIdx y k - vecIdx x k))) →
            (∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) → gA ∈ GammaSp K_Q A B₀)
      | .su => ∃ (Hmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p) (σ₀ : K_Q ≃+* K_Q) (H₀ : A → A → K_Q) (lam : K_Q),
          polar.suH = some Hmat ∧ lam ≠ 0 ∧ (∀ x : K_Q, σ₀ x = x ^ (p ^ (dQ / 2))) ∧
          IsHermitianForm σ₀ H₀ ∧ (∀ i j : Fin a₀, eF (Hmat i j) = lam * H₀ (Pi.single i 1) (Pi.single j 1)) ∧
          (∀ g ∈ GalLab f ℓ, ∀ (gA : Perm A) (gB : Perm B) (L : Perm (TensorProduct K_q A B)),
            (∀ x y : Fin n, ι (fun k => vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm y))) k -
                vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm x))) k) = L (ι (fun k => vecIdx y k - vecIdx x k))) →
            (∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) → gA ∈ GammaUV K_Q A H₀)
      | .orth => ∃ (Qmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p) (Q₀ : QuadraticForm K_Q A) (c : K_Q),
          polar.omegaQ = some Qmat ∧ c ≠ 0 ∧
          (∀ u : A, (∑ j : Fin a₀, ∑ k : Fin a₀, if j.1 ≤ k.1 then eF (Qmat j k) * u j * u k else 0) = c * Q₀ u) ∧
          (∀ g ∈ GalLab f ℓ, ∀ (gA : Perm A) (gB : Perm B) (L : Perm (TensorProduct K_q A B)),
            (∀ x y : Fin n, ι (fun k => vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm y))) k -
                vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm x))) k) = L (ι (fun k => vecIdx y k - vecIdx x k))) →
            (∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) → gA ∈ GammaOV K_Q A Q₀)) :
    let orb3 := ((tupleOrbBoundedP f a 3 (by decide)).run O).map (·.map fun t => t.trans (finCongr hfn).toEmbedding)
    c2CheckPolarInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor polar = true := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  have hsmul_A : ∀ (c : K_Q) (x : A) (k : Fin a₀), (c • x) k = c * x k := fun _ _ _ => rfl
  let orb3 := ((tupleOrbBoundedP f a 3 (by decide)).run O).map (·.map fun t => t.trans (finCongr hfn).toEmbedding)
  obtain ⟨_, horb3_spec_raw⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
  have horb3_mem : ∀ B_orb ∈ orb3, ∀ t0 ∈ B_orb, ∀ t ∈ B_orb,
      ∃ g ∈ GalLab f ℓ, ∀ k : Fin 3, t k = Fin.cast hfn (g (Fin.cast hfn.symm (t0 k))) := fun B_orb hB t0 ht0 t ht => by
    rcases List.mem_map.1 hB with ⟨B0, hB0, rfl⟩
    rcases List.mem_map.1 ht0 with ⟨t0', ht0', rfl⟩
    rcases List.mem_map.1 ht with ⟨t', ht', rfl⟩
    obtain ⟨g, hgG, hge⟩ := (horb3_spec_raw t0' t').1 ⟨B0, hB0, ht0', ht'⟩
    exact ⟨g, hgG, fun k => by have := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e k) hge.symm; simpa [Fin.cast] using congrArg (Fin.cast hfn) this⟩
  let fqBasis := c2FQSubBasis p dQ f₀ F
  let inSmallSub (x : Fin dQ → ZMod p) : Bool := (c2CoordsInBasisZMod p dQ fqBasis x).isSome
  let isRank1 (u : Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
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
  let vecAOf (u : Fin a₀ → Fin b → Fin dQ → ZMod p) : Option (Fin a₀ → Fin dQ → ZMod p) :=
    if !isRank1 u then none
    else ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (u i m))).map fun m0 i => u i m0
  let MOf (t : TensorProduct K_q A B) := toTensor (idxVec (ι.symm t))
  have hMOf_eF : ∀ t i m, eF (MOf t i m) = (c2MatTensorEquiv a₀ b).symm t i m := fun t i m => by
    have h := hι_mat (ι.symm t) i m; rw [AddEquiv.apply_symm_apply] at h; exact h.symm
  -- Exact characterization of `vecAOf (MOf t)`: `some ua` ↔ `t = u ⊗ w` (`u ≠ 0, w ≠ 0`) with `vecA ua = c • u` (`c ≠ 0`)!
  have hvecAOf_spec : ∀ t : TensorProduct K_q A B,
      (∀ ua, vecAOf (MOf t) = some ua → ∃ (u : A) (w : B) (c : K_Q),
        u ≠ 0 ∧ w ≠ 0 ∧ c ≠ 0 ∧ t = u ⊗ₜ[K_q] w ∧ (fun i => eF (ua i)) = c • u) ∧
      (∀ (u : A) (w : B), u ≠ 0 → w ≠ 0 → t = u ⊗ₜ[K_q] w →
        ∃ (ua : Fin a₀ → Fin dQ → ZMod p) (c : K_Q), vecAOf (MOf t) = some ua ∧ c ≠ 0 ∧ (fun i => eF (ua i)) = c • u) := fun t => by
    constructor
    · intro ua hua
      dsimp only [vecAOf] at hua
      by_cases hrk : isRank1 (MOf t) = true
      · simp only [hrk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hua
        rcases hua with ⟨m0, hm0, rfl⟩
        have hms := List.find?_some hm0; obtain ⟨i_ex, _, hi_ex⟩ := List.any_eq_true.1 hms
        have hi_ex_nz : eF (MOf t i_ex m0) ≠ 0 := fun h0 => by rw [(c2IsZeroQ_iff he0 _).2 h0] at hi_ex; simp at hi_ex
        dsimp only [isRank1, inSmallSub] at hrk; rw [hm0] at hrk
        cases hf2 : (List.finRange a₀).find? fun i => !(c2IsZeroQ (MOf t i m0)) with
        | none => exfalso; have := List.find?_eq_none.1 hf2 i_ex (List.mem_finRange i_ex); simp [hi_ex] at this
        | some i0 =>
          have hi0_nz : eF (MOf t i0 m0) ≠ 0 := fun h0 => by
            have := List.find?_some hf2; rw [(c2IsZeroQ_iff he0 _).2 h0] at this; simp at this
          let u : A := fun i => eF (MOf t i m0)
          have hu_nz : u ≠ 0 := fun h0 => hi0_nz (congrFun h0 i0)
          have hw_ex : ∀ m : Fin b, ∃ wm : K_q, ∀ i : Fin a₀, eF (MOf t i m) = algebraMap K_q K_Q wm * u i := fun m => by
            have hm := List.all_eq_true.1 hrk m (List.mem_finRange m)
            by_cases hzm : ((List.finRange a₀).all fun i => c2IsZeroQ (MOf t i m)) = true
            · exact ⟨0, fun i => by rw [map_zero, zero_mul]; exact (c2IsZeroQ_iff he0 _).1 (List.all_eq_true.1 hzm i (List.mem_finRange i))⟩
            · rw [if_neg hzm, hf2] at hm
              dsimp only [fqBasis] at hm
              rw [Bool.and_eq_true, hSub] at hm
              rcases hm with ⟨⟨wm, hwm⟩, hcols⟩
              simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hcols
              rw [heMul, heInv _ hi0_nz] at hwm
              exact ⟨wm, fun i => by have h1 := congrArg eF (funext (hcols i)); rw [heMul, heMul, heInv _ hi0_nz, ← hwm] at h1; exact h1.symm⟩
          let w : B := fun m => (hw_ex m).choose
          have hw_nz : w ≠ 0 := fun h0 => hi0_nz (by
            have h1 := (hw_ex m0).choose_spec i0
            have h2 : (hw_ex m0).choose = 0 := congrFun h0 m0
            rw [h2, map_zero, zero_mul] at h1; exact h1)
          refine ⟨u, w, 1, hu_nz, hw_nz, one_ne_zero, (c2MatTensorEquiv a₀ b).symm.injective (by
            ext i m; rw [← hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact (hw_ex m).choose_spec i), by simp [u]⟩
      · simp [hrk] at hua
    · rintro u w hu hw rfl
      obtain ⟨i1, hi1⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨m1, hm1⟩ : ∃ m, w m ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
      cases hm0 : (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m)) with
      | none =>
        exfalso; have hn := List.find?_eq_none.1 hm0 m1 (List.mem_finRange m1)
        have hnz : eF (MOf (u ⊗ₜ[K_q] w) i1 m1) ≠ 0 := by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hm1) hi1
        have hany : ((List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m1))) = true :=
          List.any_eq_true.2 ⟨i1, List.mem_finRange i1, by simp [Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)]⟩
        simp [hany] at hn
      | some m0 =>
        have hms := List.find?_some hm0; obtain ⟨i2, _, hi2⟩ := List.any_eq_true.1 hms
        have hi2_nz : eF (MOf (u ⊗ₜ[K_q] w) i2 m0) ≠ 0 := fun h0 => by rw [(c2IsZeroQ_iff he0 _).2 h0] at hi2; simp at hi2
        have hwm0 : w m0 ≠ 0 := fun h0 => hi2_nz (by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul, h0, map_zero, zero_mul])
        cases hi0 : (List.finRange a₀).find? fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m0)) with
        | none => exfalso; have := List.find?_eq_none.1 hi0 i2 (List.mem_finRange i2); simp [hi2] at this
        | some i0 =>
          have hi0_nz : eF (MOf (u ⊗ₜ[K_q] w) i0 m0) ≠ 0 := fun h0 => by
            have := List.find?_some hi0; rw [(c2IsZeroQ_iff he0 _).2 h0] at this; simp at this
          have hui0 : u i0 ≠ 0 := fun h0 => hi0_nz (by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul, h0, mul_zero])
          have hrk : isRank1 (MOf (u ⊗ₜ[K_q] w)) = true := by
            dsimp only [isRank1, inSmallSub]; rw [hm0]; refine List.all_eq_true.2 fun m _ => ?_
            by_cases hzm : ((List.finRange a₀).all fun i => c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m)) = true
            · rw [if_pos hzm]
            · rw [if_neg hzm, hi0]
              dsimp only [fqBasis]
              rw [Bool.and_eq_true, hSub]
              refine ⟨⟨w m * (w m0)⁻¹, ?_⟩, List.all_eq_true.2 fun i _ => List.all_eq_true.2 fun k _ => beq_iff_eq.2 (congrFun (eF.injective ?_) k)⟩
              · rw [heMul, heInv _ hi0_nz, hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, map_mul, map_inv₀]
                field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwm0, hui0]; ring
              · rw [heMul, heMul, heInv _ hi0_nz, hMOf_eF, hMOf_eF, hMOf_eF, hMOf_eF,
                  c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul]
                field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwm0, hui0]
          refine ⟨fun i => MOf (u ⊗ₜ[K_q] w) i m0, algebraMap K_q K_Q (w m0), ?_, (map_ne_zero _).2 hwm0, funext fun i => ?_⟩
          · dsimp only [vecAOf]; rw [hrk, hm0]; rfl
          · rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; rfl
  -- Helper: transport `MOf` across `g ∈ GalLab f ℓ`
  have hdiff_MOf : ∀ t : Fin 3 ↪ Fin n, ∀ k : Fin 3,
      toTensor (idxVec (fun j => vecIdx (t k) j - vecIdx (t 0) j)) = MOf (ι (fun j => vecIdx (t k) j - vecIdx (t 0) j)) := fun t k => by
    simp [MOf]
  unfold c2CheckPolarInN1; dsimp only
  cases hxt : polar.xType with
  | sl => rfl
  | sp =>
    rw [hxt] at hpol_inv; dsimp only at hpol_inv ⊢
    rcases hpol_inv with ⟨Bmat, B₀, c, hspB, hc_nz, hBmat, hG_sp⟩
    rw [hspB]; dsimp only
    let e_i (j : Fin a₀) : A := Pi.single j 1
    have hBmat_eval : ∀ ua va : Fin a₀ → Fin dQ → ZMod p,
        eF (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (ua i) (Bmat i j)) (va j)) =
          c * B₀ (fun i => eF (ua i)) (fun j => eF (va j)) := fun ua va => by
      have heSum : ∀ (s : Finset (Fin a₀)) (g : Fin a₀ → Fin dQ → ZMod p), eF (∑ i ∈ s, g i) = ∑ i ∈ s, eF (g i) := fun s g => by
        induction s using Finset.induction_on with
        | empty => exact he0
        | insert a s ha ih => rw [Finset.sum_insert ha, show (g a + ∑ i ∈ s, g i) = (fun k => g a k + (∑ i ∈ s, g i) k) from rfl, heAdd, ih, Finset.sum_insert ha]
      have hB_exp : ∀ u v : A, B₀ u v = ∑ i : Fin a₀, ∑ j : Fin a₀, u i * B₀ (e_i i) (e_i j) * v j := fun u v => by
        have hu : u = ∑ i : Fin a₀, u i • e_i i := funext fun k => by rw [Finset.sum_apply]; simp [e_i, hsmul_A, Pi.single_apply]
        have hv : v = ∑ j : Fin a₀, v j • e_i j := funext fun k => by rw [Finset.sum_apply]; simp [e_i, hsmul_A, Pi.single_apply]
        conv_lhs => rw [hu, hv]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heSum, hB_exp, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [heSum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [heMul, heMul, hBmat]; ring
    refine List.all_eq_true.2 fun B_orb hB => ?_
    cases hB_eq : B_orb with
    | nil => rfl
    | cons t0 rest =>
      refine List.all_eq_true.2 fun t ht => beq_iff_eq.2 ?_
      have ht0_B : t0 ∈ B_orb := by rw [hB_eq]; exact List.mem_cons_self
      have ht_B : t ∈ B_orb := by rw [hB_eq]; exact ht
      obtain ⟨g, hgG, hgt⟩ := horb3_mem B_orb hB t0 ht0_B t ht_B
      obtain ⟨σ, σB, gA, gB, L, hL_diff, hgA_add, hgA_smul, hgB_add, _, hL_tmul⟩ := hG_split g hgG
      have hgA_sp := hG_sp g hgG gA gB L hL_diff hL_tmul
      obtain ⟨τ, μ, hμ, _, _, hB_sim⟩ := hgA_sp
      have hgA0 : gA 0 = 0 := by have h := hgA_add 0 0; rw [add_zero] at h; exact add_left_cancel (show gA 0 + gA 0 = gA 0 + 0 by rw [add_zero]; exact h.symm)
      have hgB0 : gB 0 = 0 := by have h := hgB_add 0 0; rw [add_zero] at h; exact add_left_cancel (show gB 0 + gB 0 = gB 0 + 0 by rw [add_zero]; exact h.symm)
      let t0_1 := ι (fun j => vecIdx (t0 1) j - vecIdx (t0 0) j)
      let t0_2 := ι (fun j => vecIdx (t0 2) j - vecIdx (t0 0) j)
      have ht1_eq : ι (fun j => vecIdx (t 1) j - vecIdx (t 0) j) = L t0_1 := by
        rw [hgt 1, hgt 0]; exact hL_diff (t0 0) (t0 1)
      have ht2_eq : ι (fun j => vecIdx (t 2) j - vecIdx (t 0) j) = L t0_2 := by
        rw [hgt 2, hgt 0]; exact hL_diff (t0 0) (t0 2)
      rw [Bool.eq_iff_iff]
      simp only [hdiff_MOf, ht1_eq, ht2_eq]
      have hisP : ∀ (s1 s2 : TensorProduct K_q A B),
          (match vecAOf (MOf s1), vecAOf (MOf s2) with
            | some ua, some va => c2IsZeroQ (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (ua i) (Bmat i j)) (va j))
            | _, _ => false) = true ↔
          ∃ (u1 u2 : A) (w1 w2 : B), u1 ≠ 0 ∧ u2 ≠ 0 ∧ w1 ≠ 0 ∧ w2 ≠ 0 ∧ s1 = u1 ⊗ₜ[K_q] w1 ∧ s2 = u2 ⊗ₜ[K_q] w2 ∧ B₀ u1 u2 = 0 := fun s1 s2 => by
        constructor
        · intro h
          cases h1 : vecAOf (MOf s1) with | none => simp [h1] at h | some ua =>
          cases h2 : vecAOf (MOf s2) with | none => simp [h1, h2] at h | some va =>
          rw [h1, h2] at h; dsimp only at h
          obtain ⟨u1, w1, c1, hu1, hw1, hc1, hs1, hua⟩ := (hvecAOf_spec s1).1 ua h1
          obtain ⟨u2, w2, c2, hu2, hw2, hc2, hs2, hva⟩ := (hvecAOf_spec s2).1 va h2
          rw [c2IsZeroQ_iff he0, hBmat_eval, hua, hva, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
          exact ⟨u1, u2, w1, w2, hu1, hu2, hw1, hw2, hs1, hs2,
            (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hc_nz)).resolve_left hc2)).resolve_left hc1⟩
        · rintro ⟨u1, u2, w1, w2, hu1, hu2, hw1, hw2, hs1, hs2, hB0⟩
          obtain ⟨ua, c1, h1, _, hua⟩ := (hvecAOf_spec s1).2 u1 w1 hu1 hw1 hs1
          obtain ⟨va, c2, h2, _, hva⟩ := (hvecAOf_spec s2).2 u2 w2 hu2 hw2 hs2
          rw [h1, h2]; dsimp only
          rw [c2IsZeroQ_iff he0, hBmat_eval, hua, hva, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hB0]
          simp
      change (match vecAOf (MOf (L t0_1)), vecAOf (MOf (L t0_2)) with | some ua, some va => _ | _, _ => false) = true ↔
        (match vecAOf (MOf t0_1), vecAOf (MOf t0_2) with | some ua, some va => _ | _, _ => false) = true
      rw [hisP (L t0_1) (L t0_2), hisP t0_1 t0_2]
      constructor
      · rintro ⟨u1, u2, w1, w2, hu1, hu2, hw1, hw2, h1, h2, hB0⟩
        refine ⟨gA.symm u1, gA.symm u2, gB.symm w1, gB.symm w2,
          fun h => hu1 (by rw [← gA.apply_symm_apply u1, h, hgA0]),
          fun h => hu2 (by rw [← gA.apply_symm_apply u2, h, hgA0]),
          fun h => hw1 (by rw [← gB.apply_symm_apply w1, h, hgB0]),
          fun h => hw2 (by rw [← gB.apply_symm_apply w2, h, hgB0]),
          L.injective (by rw [h1, hL_tmul, gA.apply_symm_apply, gB.apply_symm_apply]),
          L.injective (by rw [h2, hL_tmul, gA.apply_symm_apply, gB.apply_symm_apply]), ?_⟩
        have hsim := hB_sim (gA.symm u1) (gA.symm u2)
        rw [gA.apply_symm_apply, gA.apply_symm_apply, hB0] at hsim
        exact (map_eq_zero τ).1 ((mul_eq_zero.1 hsim.symm).resolve_left hμ)
      · rintro ⟨u1, u2, w1, w2, hu1, hu2, hw1, hw2, h1, h2, hB0⟩
        refine ⟨gA u1, gA u2, gB w1, gB w2,
          fun h => hu1 (gA.injective (h.trans hgA0.symm)), fun h => hu2 (gA.injective (h.trans hgA0.symm)),
          fun h => hw1 (gB.injective (h.trans hgB0.symm)), fun h => hw2 (gB.injective (h.trans hgB0.symm)),
          by rw [h1, hL_tmul], by rw [h2, hL_tmul], by rw [hB_sim, hB0, map_zero, mul_zero]⟩
  | su =>
    rw [hxt] at hpol_inv; dsimp only at hpol_inv ⊢
    rcases hpol_inv with ⟨Hmat, σ₀, H₀, lam, hsuH, hlam_nz, hσ_frob, hH₀, hHmat, hG_su⟩
    rw [hsuH]; dsimp only
    have heFrob : ∀ x : Fin dQ → ZMod p, eF (c2FQFrob F x (dQ / 2)) = σ₀ (eF x) := fun x => by
      rw [(c2FQ_pow_frob_of_equiv he1 heMul).2 x (dQ / 2), ← hσ_frob]
    let e_i (j : Fin a₀) : A := Pi.single j 1
    have hHmat_eval : ∀ ua : Fin a₀ → Fin dQ → ZMod p,
        eF (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (c2FQFrob F (ua i) (dQ / 2)) (Hmat i j)) (ua j)) =
          lam * H₀ (fun i => eF (ua i)) (fun j => eF (ua j)) := fun ua => by
      have heSum : ∀ (s : Finset (Fin a₀)) (g : Fin a₀ → Fin dQ → ZMod p), eF (∑ i ∈ s, g i) = ∑ i ∈ s, eF (g i) := fun s g => by
        induction s using Finset.induction_on with
        | empty => exact he0
        | insert a s ha ih => rw [Finset.sum_insert ha, show (g a + ∑ i ∈ s, g i) = (fun k => g a k + (∑ i ∈ s, g i) k) from rfl, heAdd, ih, Finset.sum_insert ha]
      have hH₀_exp : ∀ u : A, H₀ u u = ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * H₀ (e_i i) (e_i j) * u j := fun u => by
        have hu : u = ∑ i : Fin a₀, u i • e_i i := funext fun k => by rw [Finset.sum_apply]; simp [e_i, hsmul_A, Pi.single_apply]
        have hsumL : ∀ (s : Finset (Fin a₀)) (g : Fin a₀ → A) (w : A), H₀ (∑ i ∈ s, g i) w = ∑ i ∈ s, H₀ (g i) w := fun s g w => by
          induction s using Finset.induction_on with | empty => simp [hH₀.zero_left] | insert a s ha ih => rw [Finset.sum_insert ha, hH₀.add_left, ih, Finset.sum_insert ha]
        have hsumR : ∀ (w : A) (s : Finset (Fin a₀)) (g : Fin a₀ → A), H₀ w (∑ j ∈ s, g j) = ∑ j ∈ s, H₀ w (g j) := fun w s g => by
          induction s using Finset.induction_on with | empty => simp [hH₀.zero_right] | insert a s ha ih => rw [Finset.sum_insert ha, hH₀.add_right, ih, Finset.sum_insert ha]
        conv_lhs => rw [hu, hsumL]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsumR]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [hH₀.smul_left, hH₀.smul_right]; ring
      rw [heSum, hH₀_exp, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [heSum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [heMul, heMul, heFrob, hHmat]; ring
    refine List.all_eq_true.2 fun B_orb hB => ?_
    cases hB_eq : B_orb with
    | nil => rfl
    | cons t0 rest =>
      refine List.all_eq_true.2 fun t ht => beq_iff_eq.2 ?_
      obtain ⟨g, hgG, hgt⟩ := horb3_mem B_orb hB t0 (by rw [hB_eq]; exact List.mem_cons_self) t (by rw [hB_eq]; exact ht)
      obtain ⟨σ, σB, gA, gB, L, hL_diff, hgA_add, hgA_smul, hgB_add, _, hL_tmul⟩ := hG_split g hgG
      obtain ⟨_, τ, μ, hμ, _, hH_sim⟩ := hG_su g hgG gA gB L hL_diff hL_tmul
      have hgA0 : gA 0 = 0 := by have h := hgA_add 0 0; rw [add_zero] at h; exact add_left_cancel (show gA 0 + gA 0 = gA 0 + 0 by rw [add_zero]; exact h.symm)
      have hgB0 : gB 0 = 0 := by have h := hgB_add 0 0; rw [add_zero] at h; exact add_left_cancel (show gB 0 + gB 0 = gB 0 + 0 by rw [add_zero]; exact h.symm)
      let t0_1 := ι (fun j => vecIdx (t0 1) j - vecIdx (t0 0) j)
      have ht1_eq : ι (fun j => vecIdx (t 1) j - vecIdx (t 0) j) = L t0_1 := by rw [hgt 1, hgt 0]; exact hL_diff (t0 0) (t0 1)
      rw [Bool.eq_iff_iff]; simp only [hdiff_MOf, ht1_eq]
      have hisI : ∀ s : TensorProduct K_q A B,
          (match vecAOf (MOf s) with
            | some ua => c2IsZeroQ (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (c2FQFrob F (ua i) (dQ / 2)) (Hmat i j)) (ua j))
            | none => false) = true ↔
          ∃ (u : A) (w : B), u ≠ 0 ∧ w ≠ 0 ∧ s = u ⊗ₜ[K_q] w ∧ H₀ u u = 0 := fun s => by
        constructor
        · intro h; cases h1 : vecAOf (MOf s) with | none => simp [h1] at h | some ua =>
          rw [h1] at h; dsimp only at h
          obtain ⟨u, w, c1, hu, hw, hc1, hs, hua⟩ := (hvecAOf_spec s).1 ua h1
          rw [c2IsZeroQ_iff he0, hHmat_eval, hua, hH₀.smul_left, hH₀.smul_right] at h
          exact ⟨u, w, hu, hw, hs, (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hlam_nz)).resolve_left ((map_ne_zero σ₀).2 hc1))).resolve_left hc1⟩
        · rintro ⟨u, w, hu, hw, hs, h0⟩
          obtain ⟨ua, c1, h1, _, hua⟩ := (hvecAOf_spec s).2 u w hu hw hs
          rw [h1]; dsimp only; rw [c2IsZeroQ_iff he0, hHmat_eval, hua, hH₀.smul_left, hH₀.smul_right, h0]; simp
      change (match vecAOf (MOf (L t0_1)) with | some ua => _ | none => false) = true ↔
        (match vecAOf (MOf t0_1) with | some ua => _ | none => false) = true
      rw [hisI (L t0_1), hisI t0_1]
      constructor
      · rintro ⟨u, w, hu, hw, h1, h0⟩
        refine ⟨gA.symm u, gB.symm w, fun h => hu (by rw [← gA.apply_symm_apply u, h, hgA0]),
          fun h => hw (by rw [← gB.apply_symm_apply w, h, hgB0]),
          L.injective (by rw [h1, hL_tmul, gA.apply_symm_apply, gB.apply_symm_apply]), ?_⟩
        have hsim := hH_sim (gA.symm u) (gA.symm u)
        rw [gA.apply_symm_apply, h0] at hsim
        exact (map_eq_zero τ).1 ((mul_eq_zero.1 hsim.symm).resolve_left hμ)
      · rintro ⟨u, w, hu, hw, h1, h0⟩
        exact ⟨gA u, gB w, fun h => hu (gA.injective (h.trans hgA0.symm)),
          fun h => hw (gB.injective (h.trans hgB0.symm)), by rw [h1, hL_tmul], by rw [hH_sim, h0, map_zero, mul_zero]⟩
  | orth =>
    rw [hxt] at hpol_inv; dsimp only at hpol_inv ⊢
    rcases hpol_inv with ⟨Qmat, Q₀, c, homQ, hc_nz, hQmat_sum, hG_ov⟩
    rw [homQ]; dsimp only
    set qPairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 ≤ ·.1)).map (j, ·)
    obtain ⟨_, _, hqP_nd⟩ := c2_qPairs_spec a₀
    have hQmat_eval : ∀ ua : Fin a₀ → Fin dQ → ZMod p,
        eF (qPairs.foldl (fun acc ⟨j, k⟩ => let term := c2FQMul F (Qmat j k) (c2FQMul F (ua j) (ua k)); fun m => acc m + term m) (fun _ => 0)) =
          c * Q₀ (fun i => eF (ua i)) := fun ua => by
      have hfold : ∀ (l : List (Fin a₀ × Fin a₀)) (acc : Fin dQ → ZMod p),
          eF (l.foldl (fun a ⟨j, k⟩ => let term := c2FQMul F (Qmat j k) (c2FQMul F (ua j) (ua k)); fun m => a m + term m) acc) =
            eF acc + (l.map fun ⟨j, k⟩ => eF (Qmat j k) * eF (ua j) * eF (ua k)).sum := fun l => by
        induction l with
        | nil => intro acc; simp
        | cons pr rest ih =>
          intro acc; rw [List.foldl_cons, ih]; dsimp only
          rw [heAdd, heMul, heMul, List.map_cons, List.sum_cons]; ring
      have hlist_sum : ∀ (l : List (Fin a₀ × Fin a₀)) (f : Fin a₀ × Fin a₀ → K_Q),
          l.Nodup → (l.map f).sum = ∑ pr ∈ l.toFinset, f pr := fun l f => by
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hnd; rcases List.nodup_cons.1 hnd with ⟨hx, hxs⟩
          rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hx), ih hxs]
      rw [hfold, he0, zero_add, ← hQmat_sum (fun i => eF (ua i)),
        hlist_sum qPairs _ hqP_nd, ← Fintype.sum_prod_type',
        ← Finset.sum_filter (p := fun pr : Fin a₀ × Fin a₀ => pr.1.1 ≤ pr.2.1)]
      have hto : qPairs.toFinset = Finset.univ.filter (fun pr : Fin a₀ × Fin a₀ => pr.1.1 ≤ pr.2.1) := by
        ext ⟨a, b⟩; simp [qPairs]
      rw [hto]
    refine List.all_eq_true.2 fun B_orb hB => ?_
    cases hB_eq : B_orb with
    | nil => rfl
    | cons t0 rest =>
      refine List.all_eq_true.2 fun t ht => beq_iff_eq.2 ?_
      obtain ⟨g, hgG, hgt⟩ := horb3_mem B_orb hB t0 (by rw [hB_eq]; exact List.mem_cons_self) t (by rw [hB_eq]; exact ht)
      obtain ⟨σ, σB, gA, gB, L, hL_diff, hgA_add, hgA_smul, hgB_add, _, hL_tmul⟩ := hG_split g hgG
      obtain ⟨_, τ, μ, hμ, _, hQ_sim⟩ := hG_ov g hgG gA gB L hL_diff hL_tmul
      have hgA0 : gA 0 = 0 := by have h := hgA_add 0 0; rw [add_zero] at h; exact add_left_cancel (show gA 0 + gA 0 = gA 0 + 0 by rw [add_zero]; exact h.symm)
      have hgB0 : gB 0 = 0 := by have h := hgB_add 0 0; rw [add_zero] at h; exact add_left_cancel (show gB 0 + gB 0 = gB 0 + 0 by rw [add_zero]; exact h.symm)
      let t0_1 := ι (fun j => vecIdx (t0 1) j - vecIdx (t0 0) j)
      have ht1_eq : ι (fun j => vecIdx (t 1) j - vecIdx (t 0) j) = L t0_1 := by rw [hgt 1, hgt 0]; exact hL_diff (t0 0) (t0 1)
      rw [Bool.eq_iff_iff]; simp only [hdiff_MOf, ht1_eq]
      have hisS : ∀ s : TensorProduct K_q A B,
          (match vecAOf (MOf s) with
            | some ua => c2IsZeroQ (qPairs.foldl (fun acc ⟨j, k⟩ => let term := c2FQMul F (Qmat j k) (c2FQMul F (ua j) (ua k)); fun m => acc m + term m) (fun _ => 0))
            | none => false) = true ↔
          ∃ (u : A) (w : B), u ≠ 0 ∧ w ≠ 0 ∧ s = u ⊗ₜ[K_q] w ∧ Q₀ u = 0 := fun s => by
        constructor
        · intro h; cases h1 : vecAOf (MOf s) with | none => simp [h1] at h | some ua =>
          rw [h1] at h; dsimp only at h
          obtain ⟨u, w, c1, hu, hw, hc1, hs, hua⟩ := (hvecAOf_spec s).1 ua h1
          rw [c2IsZeroQ_iff he0, hQmat_eval, hua, QuadraticMap.map_smul, smul_eq_mul] at h
          exact ⟨u, w, hu, hw, hs, (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hc_nz)).resolve_left (mul_ne_zero hc1 hc1)⟩
        · rintro ⟨u, w, hu, hw, hs, h0⟩
          obtain ⟨ua, c1, h1, _, hua⟩ := (hvecAOf_spec s).2 u w hu hw hs
          rw [h1]; dsimp only; rw [c2IsZeroQ_iff he0, hQmat_eval, hua, QuadraticMap.map_smul, smul_eq_mul, h0]; simp
      change (match vecAOf (MOf (L t0_1)) with | some ua => _ | none => false) = true ↔
        (match vecAOf (MOf t0_1) with | some ua => _ | none => false) = true
      rw [hisS (L t0_1), hisS t0_1]
      constructor
      · rintro ⟨u, w, hu, hw, h1, h0⟩
        refine ⟨gA.symm u, gB.symm w, fun h => hu (by rw [← gA.apply_symm_apply u, h, hgA0]),
          fun h => hw (by rw [← gB.apply_symm_apply w, h, hgB0]),
          L.injective (by rw [h1, hL_tmul, gA.apply_symm_apply, gB.apply_symm_apply]), ?_⟩
        have hsim := hQ_sim (gA.symm u)
        rw [gA.apply_symm_apply, h0] at hsim
        exact (map_eq_zero τ).1 ((mul_eq_zero.1 hsim.symm).resolve_left hμ)
      · rintro ⟨u, w, hu, hw, h1, h0⟩
        exact ⟨gA u, gB w, fun h => hu (gA.injective (h.trans hgA0.symm)),
          fun h => hw (gB.injective (h.trans hgB0.symm)), by rw [h1, hL_tmul], by rw [hQ_sim, h0, map_zero, mul_zero]⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompLinAlg

/-!
# Stage 2 Completeness Part 3: Subfield Basis, Coset Rescaling, and `c2CheckWInN1`

Proves:
1. `c2FQSubBasis_length_eq`: `(c2FQSubBasis p dQ f₀ F).length = f₀` whenever `f₀ ∣ dQ`.
2. `c2FQCosetReps_spec` and `c2TuplesCapped_mem`: `c2TuplesCapped (c2FQCosetReps ...) n (b - 1)`
   contains the true rescaling tuple `gam` aligning all slices `β : Fin b → 𝔽_Q^×` into `𝔽_q^×`.
3. `c2CheckWInN1_complete`: semilinearly-factored tensor actions pass `c2CheckWInN1`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: `c2FQSubBasis` length and `c2FQCosetReps` / `c2TuplesCapped` completeness -/

/-- Under a `ZMod p`-linear ring isomorphism `eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ`,
`c2FQPow` and `c2FQFrob` correspond to powering and iterated Frobenius. -/
lemma c2FQ_pow_frob_of_equiv {p dQ : ℕ} [Fact p.Prime]
    {F : C2FQFieldData p dQ} {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}
    (he1 : eF F.oneVec = 1) (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y) :
    (∀ x m, eF (c2FQPow F x m) = (eF x) ^ m) ∧
    (∀ x k, eF (c2FQFrob F x k) = (eF x) ^ (p ^ k)) := by
  have hePow : ∀ x m, eF (c2FQPow F x m) = (eF x) ^ m := fun x m => by
    have hloop : ∀ (fuel n : ℕ) (base acc : Fin dQ → ZMod p), n ≤ fuel →
        eF (c2FQPow.loop F fuel n base acc) = eF acc * (eF base) ^ n := by
      intro fuel; induction fuel with
      | zero => intro n base acc hn; obtain rfl : n = 0 := (by omega); simp [c2FQPow.loop]
      | succ fuel ih =>
        intro n base acc hn; cases n with
        | zero => simp [c2FQPow.loop]
        | succ n' =>
          have hstep : c2FQPow.loop F (fuel + 1) (n' + 1) base acc =
              c2FQPow.loop F fuel ((n' + 1) / 2) (c2FQMul F base base)
                (if (n' + 1) % 2 == 1 then c2FQMul F acc base else acc) := rfl
          rw [hstep, ih _ _ _ (by omega), heMul]
          have hmod := Nat.div_add_mod (n' + 1) 2
          rcases Nat.mod_two_eq_zero_or_one (n' + 1) with h0 | h1
          · simp only [h0, beq_iff_eq, zero_ne_one, ↓reduceIte]
            conv_rhs => rw [← hmod, h0, add_zero, pow_mul, pow_two]
          · simp only [h1, beq_self_eq_true, ↓reduceIte, heMul]
            conv_rhs => rw [← hmod, h1, pow_add, pow_one, pow_mul, pow_two]
            ring
    unfold c2FQPow; rw [hloop (m + 1) m x F.oneVec (Nat.le_succ m), he1, one_mul]
  refine ⟨hePow, fun x k => ?_⟩
  induction k generalizing x with
  | zero => simp [c2FQFrob]
  | succ k ih =>
    simp only [c2FQFrob]; rw [ih (c2FQPow F x p), hePow, ← pow_mul, ← pow_succ']

/-- Whenever `f₀` divides `dQ` (`1 ≤ f₀`, via `alg : Algebra (GaloisField p f₀) (GaloisField p dQ)`),
`c2FQSubBasis p dQ f₀ F` has exact length `f₀`. -/
lemma c2FQSubBasis_length_eq {p f₀ dQ : ℕ} [hp : Fact p.Prime] (hf0 : 1 ≤ f₀) (hdQ : 1 ≤ dQ)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {F : C2FQFieldData p dQ} {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heSmul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y) :
    (c2FQSubBasis p dQ f₀ F).length = f₀ := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have he0' : eF 0 = 0 := he0
  have heFrob := (c2FQ_pow_frob_of_equiv he1 heMul).2
  let eBasis : Fin dQ → (Fin dQ → ZMod p) := fun i j => if j == i then 1 else 0
  set fRows : List (Fin dQ → ZMod p) := (List.finRange dQ).map fun k i => c2FQFrob F (eBasis i) f₀ k - eBasis i k
  let φ : (Fin dQ → ZMod p) →ₗ[ZMod p] (Fin dQ → ZMod p) :=
    { toFun := fun v k => ∑ i : Fin dQ, (c2FQFrob F (eBasis i) f₀ k - eBasis i k) * v i
      map_add' := fun u v => funext fun k => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hadd_pm : ∀ (m : ℕ) (x y : K_Q), (x + y) ^ (p ^ m) = x ^ (p ^ m) + y ^ (p ^ m) := fun m => by
    induction m with
    | zero => intro x y; simp
    | succ m ih => intro x y; rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
  have hφ_eq : ∀ v : Fin dQ → ZMod p, eF (φ v) = (eF v) ^ (p ^ f₀) - eF v := fun v => by
    have heSum : ∀ (s : Finset (Fin dQ)) (g : Fin dQ → Fin dQ → ZMod p),
        eF (fun k => ∑ i ∈ s, g i k) = ∑ i ∈ s, eF (g i) := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp [he0]
      | insert a s ha ih =>
        rw [show (fun k => ∑ i ∈ insert a s, g i k) = (fun k => g a k + ∑ i ∈ s, g i k) from
          funext fun k => Finset.sum_insert ha, heAdd, ih, Finset.sum_insert ha]
    have hpow_sum : ∀ (s : Finset (Fin dQ)) (g : Fin dQ → K_Q),
        (∑ i ∈ s, g i) ^ (p ^ f₀) = ∑ i ∈ s, (g i) ^ (p ^ f₀) := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp [zero_pow (pow_ne_zero f₀ hp.out.ne_zero)]
      | insert a s ha ih => simp only [Finset.sum_insert ha, hadd_pm f₀, ih]
    have hv_exp : v = fun k => ∑ i : Fin dQ, v i * eBasis i k := funext fun k => by simp [eBasis]
    have hve : eF v = ∑ i : Fin dQ, algebraMap (ZMod p) K_Q (v i) * eF (eBasis i) := by
      conv_lhs => rw [hv_exp, heSum Finset.univ]
      exact Finset.sum_congr rfl fun i _ => heSmul (v i) (eBasis i)
    have hφ_sub : φ v = fun k => (∑ i : Fin dQ, v i * c2FQFrob F (eBasis i) f₀ k) + (-(v k)) := funext fun k => by
      change ∑ i : Fin dQ, (c2FQFrob F (eBasis i) f₀ k - eBasis i k) * v i = _
      calc ∑ i : Fin dQ, (c2FQFrob F (eBasis i) f₀ k - eBasis i k) * v i
          = (∑ i : Fin dQ, v i * c2FQFrob F (eBasis i) f₀ k) - ∑ i : Fin dQ, v i * eBasis i k := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin dQ, v i * c2FQFrob F (eBasis i) f₀ k) + (-(v k)) := by
            rw [sub_eq_add_neg]; congr 2; exact (congrFun hv_exp k).symm
    rw [hφ_sub, heAdd, c2FQ_map_neg he0 heAdd, ← sub_eq_add_neg, heSum Finset.univ, hve, hpow_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [heSmul, heFrob, mul_pow, ← map_pow (algebraMap (ZMod p) K_Q), ZMod.pow_card_pow]
  -- `card (ker φ) = p ^ f₀` (upper bound from roots of `X ^ (p ^ f₀) - X`, lower bound from `algebraMap K_q K_Q`)!
  have hcard_le : Fintype.card (LinearMap.ker φ) ≤ p ^ f₀ := by
    let P : Polynomial K_Q := Polynomial.X ^ (p ^ f₀) - Polynomial.X
    have hp_lt : 1 < p ^ f₀ := Nat.one_lt_pow (by omega) hp.out.one_lt
    have hP_ne : P ≠ 0 := fun h0 => by
      have hc := congrArg (fun q : Polynomial K_Q => q.coeff 1) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
      have h1q : (1 : ℕ) ≠ p ^ f₀ := by omega
      simp [h1q] at hc
    let emb : LinearMap.ker φ → P.roots.toFinset := fun v =>
      ⟨eF v.1, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP_ne).2 (by
        have hv0 := congrArg eF (LinearMap.mem_ker.1 v.2)
        rw [hφ_eq, he0'] at hv0; simpa [P] using hv0))⟩
    have hinj : Function.Injective emb := fun v₁ v₂ h => Subtype.ext (eF.injective (congrArg Subtype.val h))
    calc Fintype.card (LinearMap.ker φ) ≤ P.roots.toFinset.card :=
          (Fintype.card_le_of_injective emb hinj).trans (le_of_eq (Fintype.card_coe _))
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ p ^ f₀ := (Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans (by omega)))
  have hcard_ge : p ^ f₀ ≤ Fintype.card (LinearMap.ker φ) := by
    let emb : K_q → LinearMap.ker φ := fun x =>
      ⟨eF.symm (algebraMap K_q K_Q x), by
        change φ (eF.symm (algebraMap K_q K_Q x)) = 0
        apply eF.injective; rw [hφ_eq, eF.apply_symm_apply, he0', ← map_pow]
        have hcardq : Fintype.card K_q = p ^ f₀ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f₀ (by omega)
        rw [← hcardq, FiniteField.pow_card, sub_self]⟩
    have hinj : Function.Injective emb := fun x₁ x₂ h =>
      (algebraMap K_q K_Q).injective (eF.symm.injective (congrArg Subtype.val h))
    have hqcard : Fintype.card K_q = p ^ f₀ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f₀ (by omega)
    rw [← hqcard]; exact Fintype.card_le_of_injective emb hinj
  have hcard_ker : Fintype.card (LinearMap.ker φ) = p ^ f₀ := le_antisymm hcard_le hcard_ge
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker φ) = f₀ := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker φ)
    rw [Nat.card_eq_fintype_card, hcard_ker, Nat.card_eq_fintype_card, ZMod.card] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  -- `c2NullspaceZMod p dQ fRows` has length `dQ - c2RankZMod p dQ fRows = finrank (ker φ) = f₀`!
  have hrank_sum : Module.finrank (ZMod p) (Submodule.span (ZMod p) {r | r ∈ fRows}) +
      Module.finrank (ZMod p) (LinearMap.ker φ) = dQ := by
    let ψ : (Fin dQ → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) (Submodule.span (ZMod p) {r | r ∈ fRows}) :=
      { toFun := fun v =>
          { toFun := fun u => ∑ j : Fin dQ, u.1 j * v j
            map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun c u => by
              simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring }
        map_add' := fun v₁ v₂ => LinearMap.ext fun u => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => LinearMap.ext fun u => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply,
            RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring }
    have hker_ψ : LinearMap.ker ψ = LinearMap.ker φ := by
      ext v; simp only [LinearMap.mem_ker, LinearMap.ext_iff, ψ, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.zero_apply, funext_iff, Pi.zero_apply]
      constructor
      · intro h k; exact h ⟨fun i => c2FQFrob F (eBasis i) f₀ k - eBasis i k,
          Submodule.subset_span (List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩)⟩
      · intro h ⟨u, hu⟩
        refine Submodule.span_induction (p := fun u _ => ∑ j : Fin dQ, u j * v j = 0)
          (fun r hr => by rcases List.mem_map.1 hr with ⟨k, -, rfl⟩; exact h k) (by simp)
          (fun a b _ _ ha hb => by simp [add_mul, Finset.sum_add_distrib, ha, hb])
          (fun c a _ ha => by
            simp only [Pi.smul_apply, smul_eq_mul]
            calc ∑ j : Fin dQ, c * a j * v j = c * ∑ j : Fin dQ, a j * v j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
              _ = 0 := by rw [ha, mul_zero]) hu
    have hsurj_ψ : Function.Surjective ψ := fun f => by
      obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Submodule.span (ZMod p) {r | r ∈ fRows})
      let f' := f.comp (Submodule.linearProjOfIsCompl _ T hT)
      refine ⟨fun j => f' (Pi.single j 1), LinearMap.ext fun u => ?_⟩
      change ∑ j : Fin dQ, u.1 j * f' (Pi.single j 1) = f u
      have hu_exp : u.1 = ∑ j : Fin dQ, u.1 j • Pi.single j (1 : ZMod p) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc ∑ j : Fin dQ, u.1 j * f' (Pi.single j 1)
          = f' (∑ j : Fin dQ, u.1 j • Pi.single j (1 : ZMod p)) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
        _ = f' u.1 := by rw [← hu_exp]
        _ = f u := congrArg f (Submodule.linearProjOfIsCompl_apply_left hT u)
    have h2 := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.2 hsurj_ψ, finrank_top, Subspace.dual_finrank_eq, hker_ψ, Module.finrank_fin_fun] at h2
    exact h2
  have hrk : (c2FieldRref dQ fRows).1 = dQ - f₀ := by
    have h1 : (c2FieldRref dQ fRows).1 = c2RankZMod p dQ fRows := by unfold c2RankZMod; rw [c2RrefZMod_eq_field]
    rw [h1, c2RankZMod_eq_finrank_span]; omega
  set res := c2FieldRref dQ fRows
  have hinv := c2FieldRref_inv fRows
  have hsub_len : (c2FQSubBasis p dQ f₀ F).length = ((List.finRange dQ).filter fun c => !(res.2.1.any (· == c))).length := by
    change (c2NullspaceZMod p dQ fRows).length = _
    unfold c2NullspaceZMod; rw [c2RrefZMod_eq_field]; simp [res]
  rw [hsub_len]
  have hfc_nd : ((List.finRange dQ).filter fun c => !(res.2.1.any (· == c))).Nodup := (List.nodup_finRange dQ).filter _
  have hto : ((List.finRange dQ).filter fun c => !(res.2.1.any (· == c))).toFinset = Finset.univ \ res.2.1.toFinset := by
    ext c; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Bool.not_eq_true', Finset.mem_sdiff, Finset.mem_univ]
    constructor
    · intro h hm
      have h1 : res.2.1.any (· == c) = true := List.any_eq_true.2 ⟨c, hm, beq_self_eq_true c⟩
      rw [h1] at h; cases h
    · intro h; exact Bool.eq_false_iff.2 fun h1 => by
        obtain ⟨x, hx, hxe⟩ := List.any_eq_true.1 h1; exact h (beq_iff_eq.1 hxe ▸ hx)
  have hcard := List.toFinset_card_of_nodup hfc_nd
  rw [hto, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup hinv.hnodup, hinv.hlen, hrk] at hcard
  have hf0_le : f₀ ≤ dQ := by omega
  omega

/-- Specification of `c2FQCosetReps`: returns a nodup list of `≤ p ^ dQ` nonzero representatives
covering every coset of `𝔽_q^×` in `𝔽_Q^×`. -/
lemma c2FQCosetReps_spec {p f₀ dQ : ℕ} [hp : Fact p.Prime] (hp2 : 2 ≤ p)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {F : C2FQFieldData p dQ} {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (hSub : letI := alg; ∀ v : Fin dQ → ZMod p,
      (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) v).isSome = true ↔
        eF v ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ))) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let reps := c2FQCosetReps p dQ f₀ hp2 F
    reps.length ≤ p ^ dQ ∧
    (∀ r ∈ reps, eF r ≠ 0) ∧
    (∀ x : K_Q, x ≠ 0 → ∃ r ∈ reps, ∃ c : K_q, c ≠ 0 ∧ eF r * x = algebraMap K_q K_Q c) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let fqBasis := c2FQSubBasis p dQ f₀ F
  let sameCoset (x y : Fin dQ → ZMod p) : Bool :=
    (c2CoordsInBasisZMod p dQ fqBasis (c2FQMul F y (c2FQInv F x))).isSome
  let allNz : List (Fin dQ → ZMod p) :=
    ((List.finRange (p ^ dQ)).map (zvecEquivFin p dQ hp2).symm).filter fun x => !(c2IsZeroQ x)
  have hfold : ∀ (l acc : List (Fin dQ → ZMod p)),
      acc.Nodup → (∀ r ∈ acc, eF r ≠ 0) →
      (∀ x ∈ l, eF x ≠ 0) →
      let out := l.foldl (fun reps x => if reps.any fun r => sameCoset r x then reps else reps ++ [x]) acc
      out.Nodup ∧ (∀ r ∈ out, eF r ≠ 0) ∧ (∀ r ∈ acc, r ∈ out) ∧
      (∀ x ∈ l, ∃ r ∈ out, sameCoset r x = true) := by
    intro l; induction l with
    | nil => intro acc hnd hnz _; exact ⟨hnd, hnz, fun _ h => h, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro acc hnd hnz hl
      have hx_nz : eF x ≠ 0 := hl x List.mem_cons_self
      have hxs_nz : ∀ z ∈ xs, eF z ≠ 0 := fun z hz => hl z (List.mem_cons_of_mem _ hz)
      by_cases hany : (acc.any fun r => sameCoset r x) = true
      · simp only [List.foldl_cons, hany, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih acc hnd hnz hxs_nz
        obtain ⟨r0, hr0_acc, hr0_sc⟩ := List.any_eq_true.1 hany
        refine ⟨h1, h2, h3, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hzs
        · exact ⟨r0, h3 r0 hr0_acc, hr0_sc⟩
        · exact h4 z hzs
      · have hnot_mem : x ∉ acc := fun hx_acc => hany (List.any_eq_true.2 ⟨x, hx_acc, by
          simp only [sameCoset, fqBasis, hSub, heMul, heInv x hx_nz, mul_inv_cancel₀ hx_nz]
          exact ⟨1, map_one _⟩⟩)
        have hnd' : (acc ++ [x]).Nodup := List.nodup_append.2 ⟨hnd, List.nodup_singleton x,
          fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact fun heq => hnot_mem (heq ▸ ha)⟩
        have hnz' : ∀ r ∈ acc ++ [x], eF r ≠ 0 := fun r hr => by
          rcases List.mem_append.1 hr with h | h; exact hnz r h; rw [List.mem_singleton.1 h]; exact hx_nz
        simp only [List.foldl_cons, hany, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih (acc ++ [x]) hnd' hnz' hxs_nz
        refine ⟨h1, h2, fun r hr => h3 r (List.mem_append_left _ hr), fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hzs
        · refine ⟨z, h3 z (List.mem_append_right _ List.mem_cons_self), ?_⟩
          simp only [sameCoset, fqBasis, hSub, heMul, heInv z hx_nz, mul_inv_cancel₀ hx_nz]
          exact ⟨1, map_one _⟩
        · exact h4 z hzs
  have hallNz_nz : ∀ x ∈ allNz, eF x ≠ 0 := fun x hx h0 => by
    have h1 := (List.mem_filter.1 hx).2
    rw [(c2IsZeroQ_iff he0 x).2 h0] at h1; simp at h1
  obtain ⟨hnd, hnz, _, hcov⟩ := hfold allNz [F.oneVec] (List.nodup_singleton _)
    (fun r hr => by rw [List.mem_singleton.1 hr, he1]; exact one_ne_zero) hallNz_nz
  refine ⟨?_, hnz, fun x hx => ?_⟩
  · have hcard := List.toFinset_card_of_nodup hnd
    have hle : (allNz.foldl (fun reps x => if reps.any fun r => sameCoset r x then reps else reps ++ [x]) [F.oneVec]).toFinset.card ≤
        Fintype.card (Fin dQ → ZMod p) := Finset.card_le_univ _
    rw [hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle; exact hle
  · let y := eF.symm x⁻¹
    have hy_nz : eF y ≠ 0 := by rw [eF.apply_symm_apply]; exact inv_ne_zero hx
    have hy_in : y ∈ allNz := List.mem_filter.2 ⟨List.mem_map.2
      ⟨zvecEquivFin p dQ hp2 y, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩,
      by simp only [Bool.not_eq_true']; exact Bool.eq_false_iff.2 fun hz => hy_nz ((c2IsZeroQ_iff he0 y).1 hz)⟩
    obtain ⟨r, hr_reps, hr_sc⟩ := hcov y hy_in
    have hmem : eF (c2FQMul F y (c2FQInv F r)) ∈ Set.range (algebraMap K_q K_Q) := (hSub _).1 hr_sc
    rw [heMul, eF.apply_symm_apply, heInv r (hnz r hr_reps)] at hmem
    obtain ⟨c0, hc0⟩ := hmem
    have hc0_nz : c0 ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hc0; exact mul_ne_zero (inv_ne_zero hx) (inv_ne_zero (hnz r hr_reps)) hc0.symm
    refine ⟨r, hr_reps, c0⁻¹, inv_ne_zero hc0_nz, ?_⟩
    rw [map_inv₀, hc0, mul_inv, inv_inv, inv_inv, mul_comm]

/-- When `reps.length ^ len ≤ cap`, `c2TuplesCapped reps cap len` never truncates and contains
every list of length `len` whose entries lie in `reps`. -/
lemma c2TuplesCapped_spec {α : Type} (reps : List α) (cap : ℕ) :
    ∀ len : ℕ, reps.length ^ len ≤ cap →
      (c2TuplesCapped reps cap len).length = reps.length ^ len ∧
      ∀ t : List α, t.length = len → (∀ x ∈ t, x ∈ reps) → t ∈ c2TuplesCapped reps cap len
  | 0, hcap => by
    refine ⟨by simp [c2TuplesCapped], fun t ht _ => ?_⟩
    cases t with
    | nil => simp [c2TuplesCapped]
    | cons _ _ => simp at ht
  | len + 1, hcap => by
    rcases eq_or_ne reps.length 0 with h0 | hpos
    · have hnil : reps = [] := List.eq_nil_of_length_eq_zero h0
      subst hnil
      refine ⟨by simp [c2TuplesCapped], fun t ht hall => ?_⟩
      cases t with
      | nil => simp at ht
      | cons r _ => exact absurd (hall r List.mem_cons_self) (by simp)
    · have hsub_cap : reps.length ^ len ≤ cap :=
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hpos)).trans (by rwa [← pow_succ])
      obtain ⟨hlen, hmem⟩ := c2TuplesCapped_spec reps cap len hsub_cap
      have hflat_len : ((c2TuplesCapped reps cap len).flatMap fun t => reps.map fun r => r :: t).length =
          reps.length ^ (len + 1) := by
        have haux : ∀ l : List (List α), (l.flatMap fun t => reps.map fun r => r :: t).length = l.length * reps.length := fun l => by
          induction l with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, add_comm]
        rw [haux, hlen, pow_succ]
      have htake : ((c2TuplesCapped reps cap len).flatMap fun t => reps.map fun r => r :: t).take cap =
          (c2TuplesCapped reps cap len).flatMap fun t => reps.map fun r => r :: t :=
        List.take_of_length_le (hflat_len.le.trans hcap)
      refine ⟨by unfold c2TuplesCapped; dsimp only; rw [htake, hflat_len], fun t ht hall => ?_⟩
      cases t with
      | nil => simp at ht
      | cons r rest =>
        unfold c2TuplesCapped; dsimp only; rw [htake]
        refine List.mem_flatMap.2 ⟨rest, hmem rest (by simp at ht; omega) (fun x hx => hall x (List.mem_cons_of_mem _ hx)),
          List.mem_map.2 ⟨r, hall r List.mem_cons_self, rfl⟩⟩

/-! ### Section 2: Completeness of `c2CheckWInN1` -/

/-- Exact completeness of `c2CheckWInN1`: if `toTensor` represents a `K_q`-tensor product
identification `ι : (Fin e → ZMod p) ≃+ A ⊗_{K_q} B` on which every `g ∈ GalLab f ℓ` acts
affinely with semilinearly factored linear part `gA ⊗ gB`, then `c2CheckWInN1` returns `true`. -/
lemma c2CheckWInN1_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {n p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime] (hfn : f.natDegree = n)
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0)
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
            vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm x))) k) =
          L (ι (fun k => vecIdx y k - vecIdx x k))) ∧
        (∀ t₁ t₂, L (t₁ + t₂) = L t₁ + L t₂) ∧
        (∀ (c : GaloisField p f₀) t, L (c • t) = σB c • L t) ∧
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, L (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) :
    let orb3 := ((tupleOrbBoundedP f a 3 (by decide)).run O).map (·.map fun t => t.trans (finCongr hfn).toEmbedding)
    c2CheckWInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor = true := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  let fqBasis := c2FQSubBasis p dQ f₀ F
  let inSmallSub (x : Fin dQ → ZMod p) : Bool := (c2CoordsInBasisZMod p dQ fqBasis x).isSome
  let sameFQLineVec (u v : Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
    match (List.finRange a₀).findSome? fun i => (List.finRange b).findSome? fun m =>
        if c2IsZeroQ (u i m) then none else some (i, m) with
    | none => false
    | some (i0, m0) =>
      let ratio := c2FQMul F (v i0 m0) (c2FQInv F (u i0 m0))
      inSmallSub ratio && (List.finRange a₀).all fun i => (List.finRange b).all fun m =>
        let prod := c2FQMul F ratio (u i m); (List.finRange dQ).all fun k => prod k == v i m k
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
  let sameASlice (u v : Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
    match (List.finRange a₀).find? fun i => (List.finRange b).any fun m => !(c2IsZeroQ (u i m)),
          (List.finRange a₀).find? fun i => (List.finRange b).any fun m => !(c2IsZeroQ (v i m)) with
    | some iu, some iv => (c2FQRref F 2 ((List.finRange b).map fun m j => if j.1 == 0 then u iu m else v iv m)).1 == 1
    | _, _ => false
  let sameBSlice (u v : Fin a₀ → Fin b → Fin dQ → ZMod p) : Bool :=
    match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (u i m)),
          (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (v i m)) with
    | some mu, some mv => (c2FQRref F 2 ((List.finRange a₀).map fun i j => if j.1 == 0 then u i mu else v i mv)).1 == 1
    | _, _ => false
  let MOf (t : TensorProduct K_q A B) : Fin a₀ → Fin b → Fin dQ → ZMod p := toTensor (idxVec (ι.symm t))
  have hMOf_eF : ∀ (t : TensorProduct K_q A B) (i : Fin a₀) (m : Fin b),
      eF (MOf t i m) = (c2MatTensorEquiv a₀ b).symm t i m := fun t i m => by
    have h := hι_mat (ι.symm t) i m; rw [AddEquiv.apply_symm_apply] at h; exact h.symm
  have hMOf_zero : ∀ t, (∀ i m, eF (MOf t i m) = 0) ↔ t = 0 := fun t => by
    constructor
    · intro h; exact (c2MatTensorEquiv a₀ b).symm.injective (by ext i m; rw [← hMOf_eF, h i m]; rfl)
    · rintro rfl i m; rw [hMOf_eF, map_zero]; rfl
  -- Exact characterizations of `sameFQLineVec`, `isRank1`, `sameASlice`, `sameBSlice` on `MOf`
  have hsameFQ : ∀ t₁ t₂ : TensorProduct K_q A B,
      sameFQLineVec (MOf t₁) (MOf t₂) = true ↔ t₁ ≠ 0 ∧ ∃ c : K_q, t₂ = c • t₁ := fun t₁ t₂ => by
    dsimp only [sameFQLineVec, inSmallSub]
    cases hf : (List.finRange a₀).findSome? fun i => (List.finRange b).findSome? fun m =>
        if c2IsZeroQ (MOf t₁ i m) then none else some (i, m) with
    | none =>
      have ht10 : t₁ = 0 := (hMOf_zero t₁).1 fun i m => by
        by_contra hnz
        have h1 := List.findSome?_eq_none_iff.1 hf i (List.mem_finRange i)
        have h2 := List.findSome?_eq_none_iff.1 h1 m (List.mem_finRange m)
        have hzf : c2IsZeroQ (MOf t₁ i m) = false := Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)
        simp [hzf] at h2
      simp [ht10]
    | some im =>
      rcases im with ⟨i0, m0⟩
      obtain ⟨i', _, hinner⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨m', _, hite⟩ := List.exists_of_findSome?_eq_some hinner
      by_cases hz : c2IsZeroQ (MOf t₁ i' m') = true
      · simp [hz] at hite
      · rw [ite_eq_right hz] at hite
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hite)
        have hnz0 : eF (MOf t₁ i' m') ≠ 0 := fun h0 => hz ((c2IsZeroQ_iff he0 _).2 h0)
        have ht1_nz : t₁ ≠ 0 := fun h0 => hnz0 ((hMOf_zero t₁).2 h0 i' m')
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, fqBasis, hSub,
          heMul, heInv _ hnz0, ht1_nz, true_and, ne_eq, not_false_eq_true]
        have hmat_smul : ∀ (c : K_q) (t : TensorProduct K_q A B) (i : Fin a₀) (m : Fin b),
            (c2MatTensorEquiv a₀ b).symm (c • t) i m = algebraMap K_q K_Q c * (c2MatTensorEquiv a₀ b).symm t i m := fun c t => by
          induction t using TensorProduct.induction_on with
          | zero => intro i m; simp
          | tmul u w =>
            intro i m; rw [← TensorProduct.tmul_smul, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul]
            change algebraMap K_q K_Q (c * w m) * u i = _; rw [map_mul, mul_assoc]
          | add x y ihx ihy =>
            intro i m; rw [smul_add, map_add, map_add]; change _ + _ = algebraMap K_q K_Q c * (_ + _); rw [ihx i m, ihy i m, mul_add]
        constructor
        · rintro ⟨⟨c, hc⟩, hall⟩
          refine ⟨c, (c2MatTensorEquiv a₀ b).symm.injective (by
            ext i m; rw [hmat_smul, ← hMOf_eF, ← hMOf_eF, hc]
            have := congrArg eF (funext (hall i m)); rw [heMul, heMul, heInv _ hnz0] at this; exact this.symm)⟩
        · rintro ⟨c, rfl⟩
          refine ⟨⟨c, ?_⟩, fun i m k => congrFun (eF.injective ?_) k⟩
          · rw [hMOf_eF, hMOf_eF, hmat_smul, mul_assoc,
              mul_inv_cancel₀ (by rwa [← hMOf_eF]), mul_one]
          · rw [heMul, heMul, heInv _ hnz0, hMOf_eF, hMOf_eF, hMOf_eF, hMOf_eF, hmat_smul, hmat_smul]
            field_simp [show (c2MatTensorEquiv a₀ b).symm t₁ i' m' ≠ 0 by rwa [← hMOf_eF]]
  have hisRank1 : ∀ t : TensorProduct K_q A B,
      isRank1 (MOf t) = true ↔ ∃ (u : A) (w : B), u ≠ 0 ∧ w ≠ 0 ∧ t = u ⊗ₜ[K_q] w := fun t => by
    dsimp only [isRank1, inSmallSub]
    cases hf : (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (MOf t i m)) with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      rintro u w hu hw rfl
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨m, hm⟩ : ∃ m, w m ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
      have hn := List.find?_eq_none.1 hf m (List.mem_finRange m)
      have hnz : eF (MOf (u ⊗ₜ[K_q] w) i m) ≠ 0 := by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hm) hi
      have hany : ((List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m))) = true :=
        List.any_eq_true.2 ⟨i, List.mem_finRange i, by simp [Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)]⟩
      simp [hany] at hn
    | some m0 =>
      have hfs := List.find?_some hf
      obtain ⟨i_ex, _, hi_ex⟩ := List.any_eq_true.1 hfs
      have hi_ex_nz : eF (MOf t i_ex m0) ≠ 0 := fun h0 => by rw [(c2IsZeroQ_iff he0 _).2 h0] at hi_ex; simp at hi_ex
      cases hf2 : (List.finRange a₀).find? fun i => !(c2IsZeroQ (MOf t i m0)) with
      | none =>
        exfalso; have := List.find?_eq_none.1 hf2 i_ex (List.mem_finRange i_ex); simp [hi_ex] at this
      | some i0 =>
        have hi0_nz : eF (MOf t i0 m0) ≠ 0 := fun h0 => by
          have := List.find?_some hf2; rw [(c2IsZeroQ_iff he0 _).2 h0] at this; simp at this
        constructor
        · intro hall
          let u : A := fun i => eF (MOf t i m0)
          have hu_nz : u ≠ 0 := fun h0 => hi0_nz (congrFun h0 i0)
          have hw_ex : ∀ m : Fin b, ∃ wm : K_q, ∀ i : Fin a₀, eF (MOf t i m) = algebraMap K_q K_Q wm * u i := fun m => by
            have hm := List.all_eq_true.1 hall m (List.mem_finRange m)
            by_cases hzm : ((List.finRange a₀).all fun i => c2IsZeroQ (MOf t i m)) = true
            · refine ⟨0, fun i => ?_⟩
              rw [map_zero, zero_mul]; exact (c2IsZeroQ_iff he0 _).1 (List.all_eq_true.1 hzm i (List.mem_finRange i))
            · rw [ite_eq_right hzm, hf2] at hm
              simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, fqBasis, hSub,
                heMul, heInv _ hi0_nz] at hm
              obtain ⟨⟨wm, hwm⟩, hcols⟩ := hm
              refine ⟨wm, fun i => ?_⟩
              have h1 := congrArg eF (funext (hcols i)); rw [heMul, heMul, heInv _ hi0_nz, ← hwm] at h1; exact h1.symm
          let w : B := fun m => (hw_ex m).choose
          have hw_nz : w ≠ 0 := fun h0 => hi0_nz (by
            have := (hw_ex m0).choose_spec i0
            rw [show (hw_ex m0).choose = 0 from congrFun h0 m0, map_zero, zero_mul] at this; exact this)
          refine ⟨u, w, hu_nz, hw_nz, (c2MatTensorEquiv a₀ b).symm.injective (by
            ext i m; rw [← hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact (hw_ex m).choose_spec i)⟩
        · rintro ⟨u, w, hu, hw, rfl⟩
          refine List.all_eq_true.2 fun m _ => ?_
          by_cases hzm : ((List.finRange a₀).all fun i => c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m)) = true
          · rw [ite_eq_left hzm]
          · rw [ite_eq_right hzm, hf2]
            have hwm0 : w m0 ≠ 0 := fun h0 => hi0_nz (by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul, h0, map_zero, zero_mul])
            have hui0 : u i0 ≠ 0 := fun h0 => hi0_nz (by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul, h0, mul_zero])
            simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, fqBasis, hSub,
              heMul, heInv _ hi0_nz]
            refine ⟨⟨w m * (w m0)⁻¹, ?_⟩, fun i k => congrFun (eF.injective ?_) k⟩
            · rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, map_mul, map_inv₀]
              field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwm0, hui0]; ring
            · rw [heMul, heMul, heInv _ hi0_nz, hMOf_eF, hMOf_eF, hMOf_eF, hMOf_eF,
                c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul]
              field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwm0, hui0]
  have hsameA : ∀ (u₁ u₂ : A) (w₁ w₂ : B), u₁ ≠ 0 → u₂ ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 →
      (sameASlice (MOf (u₁ ⊗ₜ[K_q] w₁)) (MOf (u₂ ⊗ₜ[K_q] w₂)) = true ↔ ∃ c : K_q, c ≠ 0 ∧ w₂ = c • w₁) := by
    intro u₁ u₂ w₁ w₂ hu₁ hu₂ hw₁ hw₂
    dsimp only [sameASlice]
    have hrow : ∀ (u : A) (w : B), u ≠ 0 → w ≠ 0 → ∃ iu : Fin a₀,
        ((List.finRange a₀).find? fun i => (List.finRange b).any fun m => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m))) = some iu ∧ u iu ≠ 0 := by
      intro u w hu hw
      obtain ⟨i1, hi1⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨m1, hm1⟩ : ∃ m, w m ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
      cases hf : (List.finRange a₀).find? fun i => (List.finRange b).any fun m => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m)) with
      | none =>
        exfalso; have hn := List.find?_eq_none.1 hf i1 (List.mem_finRange i1)
        have hnz : eF (MOf (u ⊗ₜ[K_q] w) i1 m1) ≠ 0 := by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hm1) hi1
        have hany : ((List.finRange b).any fun m => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i1 m))) = true :=
          List.any_eq_true.2 ⟨m1, List.mem_finRange m1, by simp [Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)]⟩
        simp [hany] at hn
      | some iu =>
        refine ⟨iu, rfl, fun hui => ?_⟩
        have hfs := List.find?_some (p := fun i => (List.finRange b).any fun m => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m))) hf
        obtain ⟨m', _, hm'⟩ := List.any_eq_true.1 hfs
        have h0 : eF (MOf (u ⊗ₜ[K_q] w) iu m') = 0 := by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul, hui, mul_zero]
        rw [(c2IsZeroQ_iff he0 _).2 h0] at hm'; simp at hm'
    obtain ⟨iu, hiu, hui1⟩ := hrow u₁ w₁ hu₁ hw₁
    obtain ⟨iv, hiv_, hui2⟩ := hrow u₂ w₂ hu₂ hw₂
    rw [hiu, hiv_, beq_iff_eq]
    obtain ⟨m1, hm1⟩ : ∃ m, w₁ m ≠ 0 := by by_contra h; push Not at h; exact hw₁ (funext h)
    obtain ⟨m2, hm2⟩ : ∃ m, w₂ m ≠ 0 := by by_contra h; push Not at h; exact hw₂ (funext h)
    rw [c2FQRref_two_rank_one_iff he0 heAdd heMul heInv (fun m => MOf (u₁ ⊗ₜ[K_q] w₁) iu m) (fun m => MOf (u₂ ⊗ₜ[K_q] w₂) iv m)
      ⟨m1, by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hm1) hui1⟩
      ⟨m2, by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hm2) hui2⟩]
    constructor
    · rintro ⟨c, hc0, hall⟩
      have h1 := hall m1; rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at h1
      let c0 : K_q := w₂ m1 * (w₁ m1)⁻¹
      have hc_eq : c * u₁ iu * (u₂ iv)⁻¹ = algebraMap K_q K_Q c0 := by
        rw [map_mul, map_inv₀]; field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hm1, hui2]; linear_combination -h1
      have hc0_nz : c0 ≠ 0 := fun h => by rw [h, map_zero] at hc_eq; exact mul_ne_zero (mul_ne_zero hc0 hui1) (inv_ne_zero hui2) hc_eq
      refine ⟨c0, hc0_nz, funext fun m => (algebraMap K_q K_Q).injective ?_⟩
      have hm := hall m; rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hm
      have hmul : algebraMap K_q K_Q (w₂ m) * u₂ iv = algebraMap K_q K_Q c0 * algebraMap K_q K_Q (w₁ m) * u₂ iv := by
        rw [← hc_eq]; field_simp [hui2]; linear_combination hm
      rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_right_cancel₀ hui2 hmul
    · rintro ⟨c, hc0, rfl⟩
      refine ⟨algebraMap K_q K_Q c * u₂ iv * (u₁ iu)⁻¹,
        mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hc0) hui2) (inv_ne_zero hui1), fun m => ?_⟩
      rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul]
      change algebraMap K_q K_Q (c * w₁ m) * u₂ iv = _
      rw [map_mul]; field_simp [hui1]
  have hsameB : ∀ (u₁ u₂ : A) (w₁ w₂ : B), u₁ ≠ 0 → u₂ ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 →
      (sameBSlice (MOf (u₁ ⊗ₜ[K_q] w₁)) (MOf (u₂ ⊗ₜ[K_q] w₂)) = true ↔ ∃ c : K_Q, c ≠ 0 ∧ u₂ = c • u₁) := by
    intro u₁ u₂ w₁ w₂ hu₁ hu₂ hw₁ hw₂
    dsimp only [sameBSlice]
    have hcol : ∀ (u : A) (w : B), u ≠ 0 → w ≠ 0 → ∃ mu : Fin b,
        ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m))) = some mu ∧ w mu ≠ 0 := by
      intro u w hu hw
      obtain ⟨i1, hi1⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨m1, hm1⟩ : ∃ m, w m ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
      cases hf : (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m)) with
      | none =>
        exfalso; have hn := List.find?_eq_none.1 hf m1 (List.mem_finRange m1)
        have hnz : eF (MOf (u ⊗ₜ[K_q] w) i1 m1) ≠ 0 := by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hm1) hi1
        have hany : ((List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m1))) = true :=
          List.any_eq_true.2 ⟨i1, List.mem_finRange i1, by simp [Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)]⟩
        simp [hany] at hn
      | some mu =>
        refine ⟨mu, rfl, fun hwm => ?_⟩
        have hfs := List.find?_some (p := fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (MOf (u ⊗ₜ[K_q] w) i m))) hf
        obtain ⟨i', _, hi'⟩ := List.any_eq_true.1 hfs
        have h0 : eF (MOf (u ⊗ₜ[K_q] w) i' mu) = 0 := by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul, hwm, map_zero, zero_mul]
        rw [(c2IsZeroQ_iff he0 _).2 h0] at hi'; simp at hi'
    obtain ⟨mu, hmu, hwm1⟩ := hcol u₁ w₁ hu₁ hw₁
    obtain ⟨mv, hmv, hwm2⟩ := hcol u₂ w₂ hu₂ hw₂
    rw [hmu, hmv, beq_iff_eq]
    obtain ⟨i1, hi1⟩ : ∃ i, u₁ i ≠ 0 := by by_contra h; push Not at h; exact hu₁ (funext h)
    obtain ⟨i2, hi2⟩ : ∃ i, u₂ i ≠ 0 := by by_contra h; push Not at h; exact hu₂ (funext h)
    rw [c2FQRref_two_rank_one_iff he0 heAdd heMul heInv (fun i => MOf (u₁ ⊗ₜ[K_q] w₁) i mu) (fun i => MOf (u₂ ⊗ₜ[K_q] w₂) i mv)
      ⟨i1, by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hwm1) hi1⟩
      ⟨i2, by rw [hMOf_eF, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hwm2) hi2⟩]
    have hwm1' : algebraMap K_q K_Q (w₁ mu) ≠ 0 := (map_ne_zero _).2 hwm1
    have hwm2' : algebraMap K_q K_Q (w₂ mv) ≠ 0 := (map_ne_zero _).2 hwm2
    constructor
    · rintro ⟨c, hc0, hall⟩
      refine ⟨c * algebraMap K_q K_Q (w₁ mu) * (algebraMap K_q K_Q (w₂ mv))⁻¹,
        mul_ne_zero (mul_ne_zero hc0 hwm1') (inv_ne_zero hwm2'), funext fun i => ?_⟩
      have hi := hall i; rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at hi
      change u₂ i = (c * algebraMap K_q K_Q (w₁ mu) * (algebraMap K_q K_Q (w₂ mv))⁻¹) * u₁ i
      field_simp [hwm2']; linear_combination hi
    · rintro ⟨c, hc0, rfl⟩
      refine ⟨c * algebraMap K_q K_Q (w₂ mv) * (algebraMap K_q K_Q (w₁ mu))⁻¹,
        mul_ne_zero (mul_ne_zero hc0 hwm2') (inv_ne_zero hwm1'), fun i => ?_⟩
      rw [hMOf_eF, hMOf_eF, c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul]
      change algebraMap K_q K_Q (w₂ mv) * (c * u₁ i) = _
      field_simp [hwm1']
  -- Check orbit constancy on `orb3`!
  obtain ⟨_, horb3_spec⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
  unfold c2CheckWInN1; dsimp only
  refine List.all_eq_true.2 fun Bo hBo => ?_
  cases Bo with
  | nil => rfl
  | cons t0 rest =>
    refine List.all_eq_true.2 fun t ht => ?_
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
    rcases List.mem_map.1 hBo with ⟨B0, hB0, hBeq⟩
    have ht0_in : t0 ∈ t0 :: rest := List.mem_cons_self
    rw [← hBeq] at ht0_in ht
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 ht0_in
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    obtain ⟨g, hg_mem, hgu⟩ := (horb3_spec u0 u).1 ⟨B0, hB0, hu0, hu⟩
    obtain ⟨σ, σB, gA, gB, L, hL_act, hL_add, hL_smul, hσc, hgA_add, hgA_smul, hgB_add, hgB_smul, hL_tmul⟩ := hG_split g hg_mem
    have hL0 : L 0 = 0 := add_left_cancel (a := L 0) (by have := hL_add 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
    have hgA0 : gA 0 = 0 := add_left_cancel (a := gA 0) (by have := hgA_add 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
    have hgB0 : gB 0 = 0 := add_left_cancel (a := gB 0) (by have := hgB_add 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
    let x := ι (fun k => vecIdx (Fin.cast hfn (u0 1)) k - vecIdx (Fin.cast hfn (u0 0)) k)
    let y := ι (fun k => vecIdx (Fin.cast hfn (u0 2)) k - vecIdx (Fin.cast hfn (u0 0)) k)
    have hu_eq : ∀ j : Fin 3, Fin.cast hfn (u j) = Fin.cast hfn (g (Fin.cast hfn.symm (Fin.cast hfn (u0 j)))) := fun j => by
      have := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e j) hgu
      simpa using congrArg (Fin.cast hfn) this.symm
    have hx_t : toTensor (idxVec (fun k => vecIdx ((u.trans (finCongr hfn).toEmbedding) 1) k -
        vecIdx ((u.trans (finCongr hfn).toEmbedding) 0) k)) = MOf (L x) := by
      dsimp only [MOf, x]; congr 2
      have h1 := hL_act (Fin.cast hfn (u0 0)) (Fin.cast hfn (u0 1))
      rw [← hu_eq 0, ← hu_eq 1] at h1
      have h2 := congrArg ι.symm h1; rw [AddEquiv.symm_apply_apply] at h2; exact h2
    have hy_t : toTensor (idxVec (fun k => vecIdx ((u.trans (finCongr hfn).toEmbedding) 2) k -
        vecIdx ((u.trans (finCongr hfn).toEmbedding) 0) k)) = MOf (L y) := by
      dsimp only [MOf, y]; congr 2
      have h1 := hL_act (Fin.cast hfn (u0 0)) (Fin.cast hfn (u0 2))
      rw [← hu_eq 0, ← hu_eq 2] at h1
      have h2 := congrArg ι.symm h1; rw [AddEquiv.symm_apply_apply] at h2; exact h2
    have hx_0 : toTensor (idxVec (fun k => vecIdx ((u0.trans (finCongr hfn).toEmbedding) 1) k -
        vecIdx ((u0.trans (finCongr hfn).toEmbedding) 0) k)) = MOf x := by
      dsimp only [MOf, x]; rw [AddEquiv.symm_apply_apply]; rfl
    have hy_0 : toTensor (idxVec (fun k => vecIdx ((u0.trans (finCongr hfn).toEmbedding) 2) k -
        vecIdx ((u0.trans (finCongr hfn).toEmbedding) 0) k)) = MOf y := by
      dsimp only [MOf, y]; rw [AddEquiv.symm_apply_apply]; rfl
    have hL_rank1 : ∀ z, (∃ (u' : A) (w' : B), u' ≠ 0 ∧ w' ≠ 0 ∧ L z = u' ⊗ₜ[K_q] w') ↔
        ∃ (u' : A) (w' : B), u' ≠ 0 ∧ w' ≠ 0 ∧ z = u' ⊗ₜ[K_q] w' := fun z => by
      constructor
      · rintro ⟨u', w', hu', hw', hLz⟩
        refine ⟨gA.symm u', gB.symm w', fun h0 => hu' (by rw [← gA.apply_symm_apply u', h0, hgA0]),
          fun h0 => hw' (by rw [← gB.apply_symm_apply w', h0, hgB0]), L.injective ?_⟩
        rw [hLz, hL_tmul, gA.apply_symm_apply, gB.apply_symm_apply]
      · rintro ⟨u', w', hu', hw', rfl⟩
        exact ⟨gA u', gB w', fun h0 => hu' (gA.injective (h0.trans hgA0.symm)),
          fun h0 => hw' (gB.injective (h0.trans hgB0.symm)), hL_tmul u' w'⟩
    change (sameFQLineVec _ _ = sameFQLineVec _ _ ∧
      (isRank1 _ && isRank1 _ && sameASlice _ _) = (isRank1 _ && isRank1 _ && sameASlice _ _)) ∧
      (isRank1 _ && isRank1 _ && sameBSlice _ _) = (isRank1 _ && isRank1 _ && sameBSlice _ _)
    rw [hx_t, hy_t, hx_0, hy_0]
    refine ⟨⟨Bool.eq_iff_iff.2 ?_, Bool.eq_iff_iff.2 ?_⟩, Bool.eq_iff_iff.2 ?_⟩
    · rw [hsameFQ, hsameFQ]
      constructor
      · rintro ⟨hLx, c, hLy⟩
        refine ⟨fun h0 => hLx (by rw [h0, hL0]), σB.symm c, L.injective ?_⟩
        rw [hLy, hL_smul, RingEquiv.apply_symm_apply]
      · rintro ⟨hx, c, hyc⟩
        exact ⟨fun h0 => hx (L.injective (h0.trans hL0.symm)), σB c, by rw [hyc, hL_smul]⟩
    · simp only [Bool.and_eq_true, hisRank1]
      constructor
      · rintro ⟨⟨⟨u1', w1', hu1', hw1', hLx⟩, ⟨u2', w2', hu2', hw2', hLy⟩⟩, hA⟩
        rw [hLx, hLy, hsameA _ _ _ _ hu1' hu2' hw1' hw2'] at hA
        obtain ⟨c, hc0, hw_eq⟩ := hA
        let u1 := gA.symm u1'; let w1 := gB.symm w1'; let u2 := gA.symm u2'; let w2 := gB.symm w2'
        have hu1 : u1 ≠ 0 := fun h0 => hu1' (by rw [← gA.apply_symm_apply u1', show gA.symm u1' = 0 from h0, hgA0])
        have hw1 : w1 ≠ 0 := fun h0 => hw1' (by rw [← gB.apply_symm_apply w1', show gB.symm w1' = 0 from h0, hgB0])
        have hu2 : u2 ≠ 0 := fun h0 => hu2' (by rw [← gA.apply_symm_apply u2', show gA.symm u2' = 0 from h0, hgA0])
        have hw2 : w2 ≠ 0 := fun h0 => hw2' (by rw [← gB.apply_symm_apply w2', show gB.symm w2' = 0 from h0, hgB0])
        have hx_eq : x = u1 ⊗ₜ[K_q] w1 := L.injective (by rw [hLx, hL_tmul, gA.apply_symm_apply, gB.apply_symm_apply])
        have hy_eq : y = u2 ⊗ₜ[K_q] w2 := L.injective (by rw [hLy, hL_tmul, gA.apply_symm_apply, gB.apply_symm_apply])
        refine ⟨⟨⟨u1, w1, hu1, hw1, hx_eq⟩, ⟨u2, w2, hu2, hw2, hy_eq⟩⟩, ?_⟩
        rw [hx_eq, hy_eq, hsameA _ _ _ _ hu1 hu2 hw1 hw2]
        refine ⟨σB.symm c, (map_ne_zero σB.symm).2 hc0, gB.injective ?_⟩
        rw [hgB_smul, RingEquiv.apply_symm_apply, gB.apply_symm_apply, gB.apply_symm_apply, hw_eq]
      · rintro ⟨⟨⟨u1, w1, hu1, hw1, hx_eq⟩, ⟨u2, w2, hu2, hw2, hy_eq⟩⟩, hA⟩
        rw [hx_eq, hy_eq, hsameA _ _ _ _ hu1 hu2 hw1 hw2] at hA
        obtain ⟨c, hc0, hw_eq⟩ := hA
        have hgu1 : gA u1 ≠ 0 := fun h0 => hu1 (gA.injective (h0.trans hgA0.symm))
        have hgw1 : gB w1 ≠ 0 := fun h0 => hw1 (gB.injective (h0.trans hgB0.symm))
        have hgu2 : gA u2 ≠ 0 := fun h0 => hu2 (gA.injective (h0.trans hgA0.symm))
        have hgw2 : gB w2 ≠ 0 := fun h0 => hw2 (gB.injective (h0.trans hgB0.symm))
        have hLx : L x = gA u1 ⊗ₜ[K_q] gB w1 := by rw [hx_eq, hL_tmul]
        have hLy : L y = gA u2 ⊗ₜ[K_q] gB w2 := by rw [hy_eq, hL_tmul]
        refine ⟨⟨⟨gA u1, gB w1, hgu1, hgw1, hLx⟩, ⟨gA u2, gB w2, hgu2, hgw2, hLy⟩⟩, ?_⟩
        rw [hLx, hLy, hsameA _ _ _ _ hgu1 hgu2 hgw1 hgw2]
        exact ⟨σB c, (map_ne_zero σB).2 hc0, by rw [hw_eq, hgB_smul]⟩
    · simp only [Bool.and_eq_true, hisRank1]
      constructor
      · rintro ⟨⟨⟨u1', w1', hu1', hw1', hLx⟩, ⟨u2', w2', hu2', hw2', hLy⟩⟩, hB_sl⟩
        rw [hLx, hLy, hsameB _ _ _ _ hu1' hu2' hw1' hw2'] at hB_sl
        obtain ⟨c, hc0, hu_eq'⟩ := hB_sl
        let u1 := gA.symm u1'; let w1 := gB.symm w1'; let u2 := gA.symm u2'; let w2 := gB.symm w2'
        have hu1 : u1 ≠ 0 := fun h0 => hu1' (by rw [← gA.apply_symm_apply u1', show gA.symm u1' = 0 from h0, hgA0])
        have hw1 : w1 ≠ 0 := fun h0 => hw1' (by rw [← gB.apply_symm_apply w1', show gB.symm w1' = 0 from h0, hgB0])
        have hu2 : u2 ≠ 0 := fun h0 => hu2' (by rw [← gA.apply_symm_apply u2', show gA.symm u2' = 0 from h0, hgA0])
        have hw2 : w2 ≠ 0 := fun h0 => hw2' (by rw [← gB.apply_symm_apply w2', show gB.symm w2' = 0 from h0, hgB0])
        have hx_eq : x = u1 ⊗ₜ[K_q] w1 := L.injective (by rw [hLx, hL_tmul, gA.apply_symm_apply, gB.apply_symm_apply])
        have hy_eq : y = u2 ⊗ₜ[K_q] w2 := L.injective (by rw [hLy, hL_tmul, gA.apply_symm_apply, gB.apply_symm_apply])
        refine ⟨⟨⟨u1, w1, hu1, hw1, hx_eq⟩, ⟨u2, w2, hu2, hw2, hy_eq⟩⟩, ?_⟩
        rw [hx_eq, hy_eq, hsameB _ _ _ _ hu1 hu2 hw1 hw2]
        refine ⟨σ.symm c, (map_ne_zero σ.symm).2 hc0, gA.injective ?_⟩
        rw [hgA_smul, RingEquiv.apply_symm_apply, gA.apply_symm_apply, gA.apply_symm_apply, hu_eq']
      · rintro ⟨⟨⟨u1, w1, hu1, hw1, hx_eq⟩, ⟨u2, w2, hu2, hw2, hy_eq⟩⟩, hB_sl⟩
        rw [hx_eq, hy_eq, hsameB _ _ _ _ hu1 hu2 hw1 hw2] at hB_sl
        obtain ⟨c, hc0, hu_eq'⟩ := hB_sl
        have hgu1 : gA u1 ≠ 0 := fun h0 => hu1 (gA.injective (h0.trans hgA0.symm))
        have hgw1 : gB w1 ≠ 0 := fun h0 => hw1 (gB.injective (h0.trans hgB0.symm))
        have hgu2 : gA u2 ≠ 0 := fun h0 => hu2 (gA.injective (h0.trans hgA0.symm))
        have hgw2 : gB w2 ≠ 0 := fun h0 => hw2 (gB.injective (h0.trans hgB0.symm))
        have hLx : L x = gA u1 ⊗ₜ[K_q] gB w1 := by rw [hx_eq, hL_tmul]
        have hLy : L y = gA u2 ⊗ₜ[K_q] gB w2 := by rw [hy_eq, hL_tmul]
        refine ⟨⟨⟨gA u1, gB w1, hgu1, hgw1, hLx⟩, ⟨gA u2, gB w2, hgu2, hgw2, hLy⟩⟩, ?_⟩
        rw [hLx, hLy, hsameB _ _ _ _ hgu1 hgu2 hgw1 hgw2]
        exact ⟨σ c, (map_ne_zero σ).2 hc0, by rw [hu_eq', hgA_smul]⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

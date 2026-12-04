import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg

/-!
# Soundness of the Trace–Frobenius Field Test and 𝔽_Q Linear Algebra

Proves c2FQCheckField_sound, c2FQSubBasis_sound, and transport of c2FQRref,
c2FQNullspace, and c2FQDet via eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 3: Trace–Frobenius soundness (`c2FQCheckField_sound`) and `c2FQSubBasis_sound` -/

@[ext] private structure C2FQRing (p dQ : ℕ) (F : C2FQFieldData p dQ) where
  val : Fin dQ → ZMod p

theorem c2FQCheckField_sound (p dQ : ℕ) [hp : Fact p.Prime] (hdQ : 1 ≤ dQ)
    (F : C2FQFieldData p dQ) (hchk : c2FQCheckField p dQ hdQ F = true) :
    ∃ (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ),
      eF (fun _ => 0) = 0 ∧ eF F.oneVec = 1 ∧
      (∀ x y, eF (fun k => x k + y k) = eF x + eF y) ∧
      (∀ x y, eF (c2FQMul F x y) = eF x * eF y) ∧
      (∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x) ∧
      (∀ x m, eF (c2FQPow F x m) = (eF x) ^ m) ∧
      (∀ x k, eF (c2FQFrob F x k) = (eF x) ^ (p ^ k)) ∧
      (∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹) := by
  classical
  simp only [c2FQCheckField, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨⟨hokOne, hokComm⟩, hokAssoc⟩, hokTr⟩, hokFrob⟩
  let eBasis : Fin dQ → (Fin dQ → ZMod p) := fun i j => if j = i then 1 else 0
  have hvec : ∀ (x : Fin dQ → ZMod p), x = fun k => ∑ i : Fin dQ, x i * eBasis i k := fun x => funext fun k =>
    ((Finset.sum_eq_single k (fun i _ hik => by simp [eBasis, hik.symm])
      (fun h => absurd (Finset.mem_univ k) h)).trans (by simp [eBasis])).symm
  have hmul_zero_l : ∀ y, c2FQMul F (fun _ => 0) y = fun _ => 0 := fun y => funext fun k => by simp [c2FQMul]
  have hmul_zero_r : ∀ x, c2FQMul F x (fun _ => 0) = fun _ => 0 := fun x => funext fun k => by simp [c2FQMul]
  have hmul_add_l : ∀ x₁ x₂ y, c2FQMul F (fun k => x₁ k + x₂ k) y =
      fun k => c2FQMul F x₁ y k + c2FQMul F x₂ y k := fun x₁ x₂ y => funext fun k => by
    simp only [c2FQMul, add_mul, Finset.sum_add_distrib]
  have hmul_add_r : ∀ x y₁ y₂, c2FQMul F x (fun k => y₁ k + y₂ k) =
      fun k => c2FQMul F x y₁ k + c2FQMul F x y₂ k := fun x y₁ y₂ => funext fun k => by
    simp only [c2FQMul, mul_add, add_mul, Finset.sum_add_distrib]
  have hmul_smul_l : ∀ (c : ZMod p) x y, c2FQMul F (fun k => c * x k) y =
      fun k => c * c2FQMul F x y k := fun c x y => funext fun k => by
    simp only [c2FQMul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hmul_smul_r : ∀ (c : ZMod p) x y, c2FQMul F x (fun k => c * y k) =
      fun k => c * c2FQMul F x y k := fun c x y => funext fun k => by
    simp only [c2FQMul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hmul_sum_r : ∀ (s : Finset (Fin dQ)) x (g : Fin dQ → Fin dQ → ZMod p) k,
      c2FQMul F x (fun t => ∑ i ∈ s, g i t) k = ∑ i ∈ s, c2FQMul F x (g i) k := by
    intro s x g k; induction s using Finset.induction_on with
    | empty => simp [c2FQMul]
    | insert a s ha ih =>
      rw [show (fun t => ∑ i ∈ insert a s, g i t) = (fun t => g a t + ∑ i ∈ s, g i t) from
        funext fun t => Finset.sum_insert ha, hmul_add_r]; dsimp only; rw [ih, Finset.sum_insert ha]
  have hmul_comm_fn : ∀ x y, c2FQMul F x y = c2FQMul F y x := fun x y => funext fun k => by
    dsimp only [c2FQMul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hokComm i j k, mul_comm (x i) (y j)]
  have hmul_one_l : ∀ x, c2FQMul F F.oneVec x = x := fun x => funext fun k => by
    conv_lhs => rw [hvec x]
    rw [hmul_sum_r]
    have h1 : ∀ i, c2FQMul F F.oneVec (fun t => x i * eBasis i t) k = x i * eBasis i k := fun i => by
      have h0 : c2FQMul F F.oneVec (eBasis i) k = eBasis i k := by simpa [eBasis] using (hokOne i k).1
      rw [congrFun (hmul_smul_r (x i) F.oneVec (eBasis i)) k, h0]
    simp_rw [h1]; exact (congrFun (hvec x) k).symm
  have hmul_one_r : ∀ x, c2FQMul F x F.oneVec = x := fun x => (hmul_comm_fn x F.oneVec).trans (hmul_one_l x)
  have hmul_assoc_basis : ∀ i j l k,
      ∑ m : Fin dQ, F.mulTable i j m * F.mulTable m l k = ∑ m : Fin dQ, F.mulTable j l m * F.mulTable i m k := by
    intro i j l k; have h := hokAssoc i j l k
    have hlhs : c2FQMul F (F.mulTable i j) (fun t => if t = l then 1 else 0) k =
        ∑ m : Fin dQ, F.mulTable i j m * F.mulTable m l k := by
      dsimp only [c2FQMul]; refine Finset.sum_congr rfl fun m _ =>
        (Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (fun hm => absurd (Finset.mem_univ l) hm)).trans (by simp)
    have hrhs : c2FQMul F (fun t => if t = i then 1 else 0) (F.mulTable j l) k =
        ∑ m : Fin dQ, F.mulTable j l m * F.mulTable i m k := by
      dsimp only [c2FQMul]
      refine (Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun m _ => by simp [ha])
        (fun hm => absurd (Finset.mem_univ i) hm)).trans (Finset.sum_congr rfl fun m _ => by simp [mul_comm])
    rw [hlhs, hrhs] at h; exact h
  have hmul_assoc_fn : ∀ x y z, c2FQMul F (c2FQMul F x y) z = c2FQMul F x (c2FQMul F y z) := fun x y z => funext fun k => by
    dsimp only [c2FQMul]
    have hL_ord : (∑ l : Fin dQ, ∑ i : Fin dQ, ∑ j : Fin dQ, x i * y j * z l * ∑ m : Fin dQ, F.mulTable j l m * F.mulTable i m k) =
        ∑ i : Fin dQ, ∑ j : Fin dQ, ∑ l : Fin dQ, x i * y j * z l * ∑ m : Fin dQ, F.mulTable j l m * F.mulTable i m k := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have hL' : (∑ m : Fin dQ, ∑ l : Fin dQ, (∑ i : Fin dQ, ∑ j : Fin dQ, x i * y j * F.mulTable i j m) * z l * F.mulTable m l k) =
        ∑ i : Fin dQ, ∑ j : Fin dQ, ∑ l : Fin dQ, x i * y j * z l * ∑ m : Fin dQ, F.mulTable j l m * F.mulTable i m k := by
      simp_rw [Finset.sum_mul]
      calc (∑ m, ∑ l, ∑ i, ∑ j, x i * y j * F.mulTable i j m * z l * F.mulTable m l k)
          = ∑ l, ∑ i, ∑ j, x i * y j * z l * ∑ m, F.mulTable i j m * F.mulTable m l k := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ l, ∑ i, ∑ j, x i * y j * z l * ∑ m, F.mulTable j l m * F.mulTable i m k :=
            Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hmul_assoc_basis]
        _ = _ := hL_ord
    have hR' : (∑ i : Fin dQ, ∑ m : Fin dQ, x i * (∑ j : Fin dQ, ∑ l : Fin dQ, y j * z l * F.mulTable j l m) * F.mulTable i m k) =
        ∑ i : Fin dQ, ∑ j : Fin dQ, ∑ l : Fin dQ, x i * y j * z l * ∑ m : Fin dQ, F.mulTable j l m * F.mulTable i m k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
      exact Finset.sum_congr rfl fun m _ => by ring
    exact hL'.trans hR'.symm
  letI : CommRing (C2FQRing p dQ F) :=
    { add := fun x y => ⟨fun k => x.val k + y.val k⟩
      add_assoc := fun _ _ _ => C2FQRing.ext (funext fun _ => add_assoc _ _ _)
      zero := ⟨fun _ => 0⟩
      zero_add := fun _ => C2FQRing.ext (funext fun _ => zero_add _)
      add_zero := fun _ => C2FQRing.ext (funext fun _ => add_zero _)
      nsmul := fun n x => ⟨fun k => (n : ZMod p) * x.val k⟩
      nsmul_zero := fun x => C2FQRing.ext (funext fun k => by change ((0 : ℕ) : ZMod p) * x.val k = 0; rw [Nat.cast_zero, zero_mul])
      nsmul_succ := fun n x => C2FQRing.ext (funext fun k => by
        change ((n + 1 : ℕ) : ZMod p) * x.val k = (n : ZMod p) * x.val k + x.val k; push_cast; ring)
      neg := fun x => ⟨fun k => -x.val k⟩
      sub := fun x y => ⟨fun k => x.val k - y.val k⟩
      zsmul := fun z x => ⟨fun k => (z : ZMod p) * x.val k⟩
      zsmul_zero' := fun x => C2FQRing.ext (funext fun k => by change ((0 : ℤ) : ZMod p) * x.val k = 0; rw [Int.cast_zero, zero_mul])
      zsmul_succ' := fun n x => C2FQRing.ext (funext fun k => by
        change (((n + 1 : ℕ) : ℤ) : ZMod p) * x.val k = ((n : ℤ) : ZMod p) * x.val k + x.val k; push_cast; ring)
      zsmul_neg' := fun n x => C2FQRing.ext (funext fun k => by
        change ((Int.negSucc n : ℤ) : ZMod p) * x.val k = -((((n + 1 : ℕ) : ℤ) : ZMod p) * x.val k); push_cast; ring)
      add_comm := fun _ _ => C2FQRing.ext (funext fun _ => add_comm _ _)
      neg_add_cancel := fun _ => C2FQRing.ext (funext fun _ => neg_add_cancel _)
      sub_eq_add_neg := fun _ _ => C2FQRing.ext (funext fun _ => sub_eq_add_neg _ _)
      mul := fun x y => ⟨c2FQMul F x.val y.val⟩
      left_distrib := fun x y z => C2FQRing.ext (hmul_add_r x.val y.val z.val)
      right_distrib := fun x y z => C2FQRing.ext (hmul_add_l x.val y.val z.val)
      zero_mul := fun x => C2FQRing.ext (hmul_zero_l x.val)
      mul_zero := fun x => C2FQRing.ext (hmul_zero_r x.val)
      mul_assoc := fun x y z => C2FQRing.ext (hmul_assoc_fn x.val y.val z.val)
      one := ⟨F.oneVec⟩
      one_mul := fun x => C2FQRing.ext (hmul_one_l x.val)
      mul_one := fun x => C2FQRing.ext (hmul_one_r x.val)
      natCast := fun n => ⟨fun k => (n : ZMod p) * F.oneVec k⟩
      natCast_zero := C2FQRing.ext (funext fun k => by change ((0 : ℕ) : ZMod p) * F.oneVec k = 0; rw [Nat.cast_zero, zero_mul])
      natCast_succ := fun n => C2FQRing.ext (funext fun k => by
        change ((n + 1 : ℕ) : ZMod p) * F.oneVec k = (n : ZMod p) * F.oneVec k + F.oneVec k; push_cast; ring)
      intCast := fun z => ⟨fun k => (z : ZMod p) * F.oneVec k⟩
      intCast_ofNat := fun n => C2FQRing.ext (funext fun k => by
        change ((n : ℤ) : ZMod p) * F.oneVec k = (n : ZMod p) * F.oneVec k; simp)
      intCast_negSucc := fun n => C2FQRing.ext (funext fun k => by
        change ((Int.negSucc n : ℤ) : ZMod p) * F.oneVec k = -(((n + 1 : ℕ) : ZMod p) * F.oneVec k); push_cast; ring)
      mul_comm := fun x y => C2FQRing.ext (hmul_comm_fn x.val y.val) }
  letI : Module (ZMod p) (C2FQRing p dQ F) :=
    { smul := fun c x => ⟨fun k => c * x.val k⟩
      one_smul := fun _ => C2FQRing.ext (funext fun _ => one_mul _)
      mul_smul := fun _ _ _ => C2FQRing.ext (funext fun _ => mul_assoc _ _ _)
      smul_zero := fun _ => C2FQRing.ext (funext fun _ => mul_zero _)
      smul_add := fun _ _ _ => C2FQRing.ext (funext fun _ => mul_add _ _ _)
      add_smul := fun _ _ _ => C2FQRing.ext (funext fun _ => add_mul _ _ _)
      zero_smul := fun _ => C2FQRing.ext (funext fun _ => zero_mul _) }
  letI : Algebra (ZMod p) (C2FQRing p dQ F) := Algebra.ofModule
    (fun c x y => C2FQRing.ext (hmul_smul_l c x.val y.val))
    (fun c x y => C2FQRing.ext (hmul_smul_r c x.val y.val))
  let eqV : (Fin dQ → ZMod p) ≃ C2FQRing p dQ F := ⟨C2FQRing.mk, C2FQRing.val, fun _ => rfl, fun _ => rfl⟩
  letI : Fintype (C2FQRing p dQ F) := Fintype.ofEquiv (Fin dQ → ZMod p) eqV
  have hcard : Fintype.card (C2FQRing p dQ F) = p ^ dQ := by
    rw [Fintype.card_congr eqV.symm, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hpow : ∀ (x : Fin dQ → ZMod p) (m : ℕ), ⟨c2FQPow F x m⟩ = (⟨x⟩ : C2FQRing p dQ F) ^ m := by
    intro x m
    have hloop : ∀ (fuel n : ℕ) (base acc : Fin dQ → ZMod p), n ≤ fuel →
        (⟨c2FQPow.loop F fuel n base acc⟩ : C2FQRing p dQ F) = ⟨acc⟩ * (⟨base⟩ : C2FQRing p dQ F) ^ n := by
      intro fuel; induction fuel with
      | zero =>
        intro n base acc hn
        have hn0 : n = 0 := by omega
        subst hn0; simp [c2FQPow.loop]
      | succ fuel ih =>
        intro n base acc hn; cases n with
        | zero => simp [c2FQPow.loop]
        | succ n' =>
          have hdiv : (n' + 1) / 2 ≤ fuel := by omega
          have hstep : c2FQPow.loop F (fuel + 1) (n' + 1) base acc =
              c2FQPow.loop F fuel ((n' + 1) / 2) (c2FQMul F base base)
                (if (n' + 1) % 2 = 1 then c2FQMul F acc base else acc) := by
            simp [c2FQPow.loop]
          rw [hstep, ih ((n' + 1) / 2) _ _ hdiv]
          have hsq : (⟨c2FQMul F base base⟩ : C2FQRing p dQ F) = ⟨base⟩ * ⟨base⟩ := rfl
          rw [hsq]
          by_cases hmod : (n' + 1) % 2 = 1
          · simp only [hmod]
            have hmul_ab : (⟨c2FQMul F acc base⟩ : C2FQRing p dQ F) = ⟨acc⟩ * ⟨base⟩ := rfl
            calc (⟨c2FQMul F acc base⟩ : C2FQRing p dQ F) * (⟨base⟩ * ⟨base⟩) ^ ((n' + 1) / 2)
                = ⟨acc⟩ * (⟨base⟩ * (⟨base⟩ ^ 2) ^ ((n' + 1) / 2)) := by rw [hmul_ab, mul_assoc, pow_two]
              _ = ⟨acc⟩ * ⟨base⟩ ^ (2 * ((n' + 1) / 2) + 1) := by rw [← pow_mul, ← pow_succ']
              _ = ⟨acc⟩ * ⟨base⟩ ^ (n' + 1) := by congr 2; omega
          · have hmod0 : (n' + 1) % 2 = 0 := by omega
            simp only [hmod0, ↓reduceIte]
            calc (⟨acc⟩ : C2FQRing p dQ F) * (⟨base⟩ * ⟨base⟩) ^ ((n' + 1) / 2)
                = ⟨acc⟩ * ⟨base⟩ ^ (2 * ((n' + 1) / 2)) := by rw [← pow_two, ← pow_mul]
              _ = ⟨acc⟩ * ⟨base⟩ ^ (n' + 1) := by congr 2; omega
    exact (hloop (m + 1) m x F.oneVec (by omega)).trans (one_mul _)
  have hfrob : ∀ (x : Fin dQ → ZMod p) (k : ℕ), ⟨c2FQFrob F x k⟩ = (⟨x⟩ : C2FQRing p dQ F) ^ (p ^ k) := by
    intro x k; induction k generalizing x with
    | zero => simp [c2FQFrob]
    | succ k ih => simp only [c2FQFrob]; rw [ih (c2FQPow F x p), hpow x p, ← pow_mul, ← pow_succ']
  let lEquiv : (Fin dQ → ZMod p) ≃ₗ[ZMod p] C2FQRing p dQ F :=
    { eqV with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let bBasis : Module.Basis (Fin dQ) (ZMod p) (C2FQRing p dQ F) := (Pi.basisFun (ZMod p) (Fin dQ)).map lEquiv
  have htr : ∀ x : C2FQRing p dQ F,
      LinearMap.trace (ZMod p) (C2FQRing p dQ F) (LinearMap.mul (ZMod p) (C2FQRing p dQ F) x) = c2FQTrace F x.val := fun x => by
    rw [LinearMap.trace_eq_matrix_trace (ZMod p) bBasis, Matrix.trace, c2FQTrace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change ((bBasis.repr) (x * bBasis i)) i = c2FQMul F x.val (fun j => if j == i then 1 else 0) i
    have hbi : bBasis i = ⟨fun j => if j == i then 1 else 0⟩ := by
      apply C2FQRing.ext; funext j
      simp only [bBasis, Module.Basis.map_apply, Pi.basisFun_apply, lEquiv, eqV,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.coe_fn_mk, Pi.single_apply, beq_iff_eq]
    rw [hbi]
    change (x * ⟨fun j => if j == i then 1 else 0⟩).val i = _
    rfl
  have hnil : ∀ x : C2FQRing p dQ F, IsNilpotent x → x = 0 := fun x hx => C2FQRing.ext <| by
    by_contra hnz
    refine hokTr (c2DetZMod_zero_of_orth hnz fun i => ?_)
    have hni : IsNilpotent (⟨eBasis i⟩ * x : C2FQRing p dQ F) := Commute.isNilpotent_mul_left (Commute.all _ _) hx
    have hml : IsNilpotent (Algebra.lmul (ZMod p) (C2FQRing p dQ F) (⟨eBasis i⟩ * x)) :=
      hni.map (Algebra.lmul (ZMod p) (C2FQRing p dQ F))
    have htz : c2FQTrace F (⟨eBasis i⟩ * x : C2FQRing p dQ F).val = 0 := by
      rw [← htr]; exact IsNilpotent.eq_zero (LinearMap.isNilpotent_trace_of_isNilpotent hml)
    have hsumx : (⟨eBasis i⟩ * x : C2FQRing p dQ F).val = fun k => ∑ j : Fin dQ, x.val j * F.mulTable i j k := by
      funext k; change c2FQMul F (eBasis i) x.val k = _
      dsimp only [c2FQMul]
      rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [eBasis, ha])
        (fun h => absurd (Finset.mem_univ i) h)]
      exact Finset.sum_congr rfl fun j _ => by simp [eBasis, mul_comm]
    suffices h : c2FQTrace F (⟨eBasis i⟩ * x : C2FQRing p dQ F).val = ∑ j : Fin dQ, c2FQTrace F (F.mulTable i j) * x.val j from
      h.symm.trans htz
    simp only [c2FQTrace, hsumx]
    calc ∑ a : Fin dQ, c2FQMul F (fun k => ∑ j : Fin dQ, x.val j * F.mulTable i j k) (fun t => if (t == a) = true then 1 else 0) a
        = ∑ a : Fin dQ, ∑ b : Fin dQ, ∑ c : Fin dQ, ∑ j : Fin dQ,
            F.mulTable i j b * (if (c == a) = true then 1 else 0) * F.mulTable b c a * x.val j := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin dQ, ∑ a : Fin dQ, ∑ b : Fin dQ, ∑ c : Fin dQ,
            F.mulTable i j b * (if (c == a) = true then 1 else 0) * F.mulTable b c a * x.val j := by
          conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ j : Fin dQ, c2FQTrace F (F.mulTable i j) * x.val j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [c2FQTrace, c2FQMul, Finset.sum_mul]
  have h1nz : (1 : C2FQRing p dQ F) ≠ 0 := by
    intro h10; have hi0 : Fin dQ := ⟨0, hdQ⟩
    have hmul : (1 : C2FQRing p dQ F) * ⟨eBasis hi0⟩ = 0 := by rw [h10, zero_mul]
    rw [one_mul] at hmul; have h1 := congrFun (congrArg C2FQRing.val hmul) hi0
    have h1' : (1 : ZMod p) = 0 := by change (eBasis hi0 hi0 : ZMod p) = 0 at h1; simpa [eBasis] using h1
    exact one_ne_zero h1'
  have hinv : ∀ a : C2FQRing p dQ F, a ≠ 0 → ∃ b, a * b = 1 := by
    intro a ha
    have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card (C2FQRing p dQ F) + 1) => a ^ (k.1 + 1)) := by
      intro hinj; have := Fintype.card_le_of_injective _ hinj; rw [Fintype.card_fin] at this; omega
    rw [Function.Injective] at hnotinj; push Not at hnotinj; rcases hnotinj with ⟨i, j, heq, hne⟩
    wlog hij : i.1 < j.1 generalizing i j
    · exact this j i heq.symm hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hij) (Fin.val_ne_of_ne hne).symm)
    let d := j.1 - i.1; have hd : 1 ≤ d := by omega
    have hstep : a ^ (i.1 + 1) * a ^ d = a ^ (i.1 + 1) := by
      rw [← pow_add, show i.1 + 1 + d = j.1 + 1 by omega]; exact heq.symm
    have hmul_k : ∀ k, a ^ (i.1 + 1) * a ^ (k * d) = a ^ (i.1 + 1) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        calc a ^ (i.1 + 1) * a ^ ((k + 1) * d) = a ^ (i.1 + 1) * (a ^ (k * d) * a ^ d) := by rw [← pow_add]; congr 2; ring
          _ = (a ^ (i.1 + 1) * a ^ (k * d)) * a ^ d := by rw [mul_assoc]
          _ = a ^ (i.1 + 1) := by rw [ih, hstep]
    let t := (i.1 + 1) * d; have hle_t : i.1 + 1 ≤ t := Nat.le_mul_of_pos_right _ hd
    let e := a ^ t
    have hidem : e * e = e := by
      have hteq : t - (i.1 + 1) + (i.1 + 1) = t := by omega
      calc e * e = a ^ (t - (i.1 + 1) + (i.1 + 1)) * a ^ ((i.1 + 1) * d) := by dsimp only [e]; rw [hteq]
        _ = a ^ (t - (i.1 + 1)) * (a ^ (i.1 + 1) * a ^ ((i.1 + 1) * d)) := by rw [pow_add, mul_assoc]
        _ = a ^ (t - (i.1 + 1)) * a ^ (i.1 + 1) := by rw [hmul_k]
        _ = e := by rw [← pow_add, hteq]
    have he0 : e ≠ 0 := fun h => ha (hnil a ⟨t, h⟩)
    by_cases he1 : e = 1
    · refine ⟨a ^ (t - 1), ?_⟩; rw [← pow_succ', show t - 1 + 1 = t by have := Nat.mul_pos (by omega : 0 < i.1 + 1) hd; omega]; exact he1
    · exfalso
      have he_pow : ∀ m, 1 ≤ m → e ^ m = e := fun m hm => by
        induction m, hm using Nat.le_induction with | base => simp | succ _ _ ih => rw [pow_succ, ih, hidem]
      have hsum_val : ∀ (s : Finset (Fin dQ)) (f : Fin dQ → C2FQRing p dQ F) k,
          (∑ j ∈ s, f j).val k = ∑ j ∈ s, (f j).val k := fun s f k => by
        induction s using Finset.induction_on with | empty => simp; rfl | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg (_ + ·) ih
      have : CharP (C2FQRing p dQ F) p := ⟨fun n => by
        change (⟨fun k => (n : ZMod p) * F.oneVec k⟩ : C2FQRing p dQ F) = 0 ↔ p ∣ n
        constructor
        · intro h0
          obtain ⟨i0, hi0⟩ : ∃ i0, (1 : C2FQRing p dQ F).val i0 ≠ 0 := by
            by_contra h0'; push Not at h0'; exact h1nz (C2FQRing.ext (funext h0'))
          have hmul0 := congrFun (congrArg C2FQRing.val h0) i0
          exact (ZMod.natCast_eq_zero_iff n p).1 (mul_eq_zero.1 hmul0 |>.resolve_right hi0)
        · rintro ⟨m, rfl⟩; apply C2FQRing.ext; funext k; change ((p * m : ℕ) : ZMod p) * F.oneVec k = 0; simp [Nat.cast_mul]⟩
      have hsum_pow_char : ∀ (s : Finset (Fin dQ)) (g : Fin dQ → C2FQRing p dQ F),
          (∑ j ∈ s, g j) ^ p = ∑ j ∈ s, (g j) ^ p := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp [zero_pow hp.out.ne_zero]
        | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [add_pow_char, ih]
      let fRows := (List.finRange dQ).map fun k i => c2FQPow F (eBasis i) p k - eBasis i k
      have hfrob_orth : ∀ v : C2FQRing p dQ F, v ^ p = v →
          ∀ row ∈ fRows, ∑ j : Fin dQ, row j * v.val j = 0 := by
        intro v hvp row hrow; rcases List.mem_map.1 hrow with ⟨k, -, rfl⟩
        have hv_sum : v = ∑ j : Fin dQ, v.val j • ⟨eBasis j⟩ := C2FQRing.ext <| funext fun t => by
          rw [hsum_val Finset.univ _ t]; exact congrFun (hvec v.val) t
        have hv_p : v ^ p = ∑ j : Fin dQ, v.val j • (⟨eBasis j⟩ : C2FQRing p dQ F) ^ p := by
          conv_lhs => rw [hv_sum, hsum_pow_char]
          refine Finset.sum_congr rfl fun j _ => by rw [_root_.smul_pow, ZMod.pow_card]
        have h0k := congrFun (congrArg C2FQRing.val (hv_p.symm.trans hvp)) k
        rw [hsum_val] at h0k
        have h0_sub : (∑ j : Fin dQ, v.val j * (⟨eBasis j⟩ ^ p : C2FQRing p dQ F).val k) - v.val k = 0 :=
          sub_eq_zero.2 h0k
        rw [← h0_sub]
        calc ∑ j : Fin dQ, (c2FQPow F (eBasis j) p k - eBasis j k) * v.val j
            = ∑ j : Fin dQ, (v.val j * (⟨eBasis j⟩ ^ p : C2FQRing p dQ F).val k - v.val j * eBasis j k) := by
              refine Finset.sum_congr rfl fun j _ => by rw [← hpow (eBasis j) p]; ring
          _ = (∑ j : Fin dQ, v.val j * (⟨eBasis j⟩ ^ p : C2FQRing p dQ F).val k) -
                ∑ j : Fin dQ, v.val j * eBasis j k := Finset.sum_sub_distrib _ _
          _ = (∑ j : Fin dQ, v.val j * (⟨eBasis j⟩ ^ p : C2FQRing p dQ F).val k) - v.val k := by
              congr 1; exact (congrFun (hvec v.val) k).symm
      have hrref := c2FieldRref_inv fRows
      set pivs := (c2FieldRref dQ fRows).2.1
      have hplen : pivs.length = dQ - 1 := by
        rw [hrref.hlen, ← c2RrefZMod_eq_field]; change c2RankZMod p dQ fRows = dQ - 1
        simpa [fRows, eBasis, c2RankZMod] using hokFrob
      have hdiff_card : (Finset.univ \ pivs.toFinset).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          List.toFinset_card_of_nodup hrref.hnodup, hplen]; omega
      obtain ⟨fc, hfc_eq⟩ := Finset.card_eq_one.1 hdiff_card
      have hfc_mem : ∀ c : Fin dQ, c ∉ pivs → c = fc := fun c hnc => by
        have hc : c ∈ (Finset.univ \ pivs.toFinset) := Finset.mem_sdiff.2 ⟨Finset.mem_univ c, by simpa⟩
        rwa [hfc_eq, Finset.mem_singleton] at hc
      have h1fc : (1 : C2FQRing p dQ F).val fc ≠ 0 := fun h0 => h1nz <| C2FQRing.ext
        (c2FieldRref_orth_of_free_zero fRows (1 : C2FQRing p dQ F).val (hfrob_orth 1 (one_pow p))
          fun c hnc => by rw [hfc_mem c hnc]; exact h0)
      let w : C2FQRing p dQ F := (e.val fc) • (1 : C2FQRing p dQ F) - ((1 : C2FQRing p dQ F).val fc) • e
      have hw_orth : ∀ row ∈ fRows, ∑ j : Fin dQ, row j * w.val j = 0 := fun row hrow => by
        have h1o := hfrob_orth 1 (one_pow p) row hrow
        have heo := hfrob_orth e (he_pow p (Nat.Prime.one_lt hp.out).le) row hrow
        calc ∑ j : Fin dQ, row j * (e.val fc * (1 : C2FQRing p dQ F).val j - (1 : C2FQRing p dQ F).val fc * e.val j)
            = e.val fc * (∑ j : Fin dQ, row j * (1 : C2FQRing p dQ F).val j) -
                (1 : C2FQRing p dQ F).val fc * (∑ j : Fin dQ, row j * e.val j) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [h1o, heo, mul_zero, mul_zero, sub_zero]
      have hw0 : w = 0 := C2FQRing.ext (c2FieldRref_orth_of_free_zero fRows w.val hw_orth fun c hnc => by
        rw [hfc_mem c hnc]; change e.val fc * (1 : C2FQRing p dQ F).val fc - (1 : C2FQRing p dQ F).val fc * e.val fc = 0; ring)
      let c0 : ZMod p := e.val fc * ((1 : C2FQRing p dQ F).val fc)⁻¹
      have he_c0 : e = c0 • (1 : C2FQRing p dQ F) := by
        have h1 : (e.val fc) • (1 : C2FQRing p dQ F) = ((1 : C2FQRing p dQ F).val fc) • e := sub_eq_zero.1 hw0
        have h2 := congrArg (((1 : C2FQRing p dQ F).val fc)⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ h1fc, one_smul] at h2; rw [← h2]; congr 1; ring
      have hc0_eq : (c0 * c0 - c0) • (1 : C2FQRing p dQ F) = 0 := by
        calc (c0 * c0 - c0) • (1 : C2FQRing p dQ F)
            = (c0 • (1 : C2FQRing p dQ F)) * (c0 • (1 : C2FQRing p dQ F)) - c0 • (1 : C2FQRing p dQ F) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul, sub_smul]
          _ = e * e - e := by rw [← he_c0]
          _ = 0 := sub_eq_zero.2 hidem
      have hc0_mul : c0 * c0 - c0 = 0 := by
        have h0 := congrFun (congrArg C2FQRing.val hc0_eq) fc
        exact mul_eq_zero.1 h0 |>.resolve_right h1fc
      rcases mul_eq_zero.1 (show c0 * (c0 - 1) = 0 by linear_combination hc0_mul) with h0 | h1
      · exact he0 (by rw [he_c0, h0, zero_smul])
      · exact he1 (by rw [he_c0, sub_eq_zero.1 h1, one_smul])
  let : Field (C2FQRing p dQ F) :=
    { (inferInstance : CommRing (C2FQRing p dQ F)) with
      inv := fun a => if ha : a = 0 then 0 else Classical.choose (hinv a ha)
      exists_pair_ne := ⟨1, 0, h1nz⟩
      mul_inv_cancel := fun a ha => by simp [ha]; exact Classical.choose_spec (hinv a ha)
      inv_zero := by simp
      nnqsmul := _
      qsmul := _ }
  let eGal := GaloisField.algEquivGaloisFieldOfFintype p dQ hcard
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  refine ⟨eqV.trans eGal.toEquiv, eGal.map_zero, eGal.map_one, fun _ _ => map_add eGal _ _,
    fun _ _ => map_mul eGal _ _, fun c x => by
      change eGal (c • ⟨x⟩) = algebraMap (ZMod p) (GaloisField p dQ) c * eGal ⟨x⟩
      rw [Algebra.smul_def, map_mul, AlgEquiv.commutes],
    fun x m => by change eGal ⟨c2FQPow F x m⟩ = (eGal ⟨x⟩) ^ m; rw [hpow x m, map_pow],
    fun x k => by change eGal ⟨c2FQFrob F x k⟩ = (eGal ⟨x⟩) ^ (p ^ k); rw [hfrob x k, map_pow],
    fun x hx => ?_⟩
  change eGal ⟨c2FQPow F x (p ^ dQ - 2)⟩ = (eGal ⟨x⟩)⁻¹
  rw [hpow x (p ^ dQ - 2), map_pow]
  haveI : Fintype (GaloisField p dQ) := Fintype.ofFinite _
  have hcardG : Fintype.card (GaloisField p dQ) = p ^ dQ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hpow1 : (eGal ⟨x⟩) ^ (p ^ dQ - 1) = 1 := by
    rw [← hcardG]; exact FiniteField.pow_card_sub_one_eq_one (eGal ⟨x⟩) hx
  have hmul1 : (eGal ⟨x⟩) * (eGal ⟨x⟩) ^ (p ^ dQ - 2) = 1 := by
    rw [← pow_succ', show (p ^ dQ - 2) + 1 = p ^ dQ - 1 by omega]; exact hpow1
  exact mul_left_cancel₀ hx (hmul1.trans (mul_inv_cancel₀ hx).symm)

theorem c2FQSubBasis_sound {p dQ f₀ : ℕ} [hp : Fact p.Prime] (hf0 : 1 ≤ f₀)
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (_he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (_heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heSmul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x)
    (heFrob : ∀ x k, eF (c2FQFrob F x k) = (eF x) ^ (p ^ k))
    (hlen : (c2FQSubBasis p dQ f₀ F).length = f₀) :
    ∃ (alg : Algebra (GaloisField p f₀) (GaloisField p dQ)),
      letI := alg
      (∀ x : GaloisField p dQ, x ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ)) ↔
        x ^ (p ^ f₀) = x) ∧
      (∀ v : Fin dQ → ZMod p, (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) v).isSome = true ↔
        eF v ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ))) := by
  classical
  let fqB := c2FQSubBasis p dQ f₀ F
  let eBasis : Fin dQ → (Fin dQ → ZMod p) := fun i j => if j == i then 1 else 0
  have heVec : ∀ x : Fin dQ → ZMod p, x = fun k => ∑ i : Fin dQ, x i * eBasis i k := fun x => funext fun k =>
    ((Finset.sum_eq_single k (fun i _ hik => by simp [eBasis, hik.symm])
      (fun h => absurd (Finset.mem_univ k) h)).trans (by simp [eBasis])).symm
  have heSum : ∀ (s : Finset (Fin dQ)) (g : Fin dQ → Fin dQ → ZMod p),
      eF (fun k => ∑ i ∈ s, g i k) = ∑ i ∈ s, eF (g i) := fun s g => by
    induction s using Finset.induction_on with
    | empty => simp [he0]
    | insert a s ha ih =>
      rw [show (fun k => ∑ i ∈ insert a s, g i k) = (fun k => g a k + ∑ i ∈ s, g i k) from
        funext fun k => Finset.sum_insert ha, heAdd, ih, Finset.sum_insert ha]
  have hpow_p : ∀ (s : Finset (Fin dQ)) (g : Fin dQ → GaloisField p dQ),
      (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := fun s g => by
    induction s using Finset.induction_on with
    | empty => simp [zero_pow hp.out.ne_zero]
    | insert a s ha ihs => simp only [Finset.sum_insert ha, add_pow_char, ihs]
  have hfrob_pow_sum : ∀ (s : Finset (Fin dQ)) (g : Fin dQ → GaloisField p dQ) (m : ℕ),
      (∑ i ∈ s, g i) ^ (p ^ m) = ∑ i ∈ s, (g i) ^ (p ^ m) := fun s g m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, hpow_p]
      refine Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_succ]
  have hfrob_basis : ∀ v ∈ fqB, (eF v) ^ (p ^ f₀) = eF v := fun v hv => by
    have horth := c2NullspaceZMod_mem_orth _ hv
    have hve : eF v = ∑ j : Fin dQ, algebraMap (ZMod p) (GaloisField p dQ) (v j) * eF (eBasis j) := by
      conv_lhs => rw [heVec v, heSum Finset.univ]
      exact Finset.sum_congr rfl fun j _ => heSmul (v j) (eBasis j)
    have hvp : (eF v) ^ (p ^ f₀) = ∑ j : Fin dQ, algebraMap (ZMod p) (GaloisField p dQ) (v j) *
        eF (c2FQFrob F (eBasis j) f₀) := by
      rw [hve, hfrob_pow_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← map_pow, ZMod.pow_card_pow, heFrob (eBasis j) f₀]
    rw [hvp]
    have heq : (fun k => ∑ j : Fin dQ, v j * c2FQFrob F (eBasis j) f₀ k) = v := funext fun k => by
      have hk := horth _ (List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩)
      have hsub : (∑ j : Fin dQ, (c2FQFrob F (eBasis j) f₀ k - eBasis j k) * v j) =
          (∑ j : Fin dQ, v j * c2FQFrob F (eBasis j) f₀ k) - v k := by
        calc ∑ j : Fin dQ, (c2FQFrob F (eBasis j) f₀ k - eBasis j k) * v j
            = ∑ j : Fin dQ, (v j * c2FQFrob F (eBasis j) f₀ k - v j * eBasis j k) := Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ j : Fin dQ, v j * c2FQFrob F (eBasis j) f₀ k) - ∑ j : Fin dQ, v j * eBasis j k := Finset.sum_sub_distrib _ _
          _ = _ := by congr 1; exact (congrFun (heVec v) k).symm
      rw [hsub, sub_eq_zero] at hk; exact hk
    conv_rhs => rw [← heq, heSum Finset.univ]
    exact Finset.sum_congr rfl fun j _ => (heSmul (v j) _).symm
  let fRows := (List.finRange dQ).map fun k i => c2FQFrob F (eBasis i) f₀ k - eBasis i k
  set res := c2FieldRref dQ fRows
  have hrref_eq : c2RrefZMod p dQ fRows = res := c2RrefZMod_eq_field fRows
  let freeCols := (List.finRange dQ).filter fun c => !(res.2.1.any (· == c))
  have hns_eq : fqB = freeCols.map fun fc0 c =>
      if c == fc0 then (1 : ZMod p)
      else match (List.range res.1).find? fun t =>
          res.2.1.getD t ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
        | none => 0
        | some rowIdx => -(res.2.2.getD rowIdx (fun _ => 0) fc0) := by
    change c2NullspaceZMod p dQ fRows = _
    unfold c2NullspaceZMod
    rw [hrref_eq]
    rfl
  have hfq_fc : fqB.length = freeCols.length := by rw [hns_eq, List.length_map]
  have hfc_nd : freeCols.Nodup := (List.nodup_finRange dQ).filter _
  have hlin : ∀ cs : Fin fqB.length → ZMod p,
      (fun col => ∑ i : Fin fqB.length, cs i * (fqB.getD i.1 (fun _ => 0)) col) = 0 → cs = 0 := by
    intro cs h0; funext i
    have hi_fc : i.1 < freeCols.length := hfq_fc ▸ i.2
    set fc := freeCols[i.1]'hi_fc
    have hval := congrFun h0 fc
    have honly : (∑ j : Fin fqB.length, cs j * (fqB.getD j.1 (fun _ => 0)) fc) = cs i := by
      refine (Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)).trans ?_
      · have hj_fc : j.1 < freeCols.length := hfq_fc ▸ j.2
        set fcj := freeCols[j.1]'hj_fc
        have hne : fc ≠ fcj := fun h => hj (Fin.ext (hfc_nd.getElem_inj_iff.1 h).symm)
        have hgetj : (fqB.getD j.1 (fun _ => 0)) fc = 0 := by
          rw [List.getD_eq_getElem _ _ j.2]
          have hfc_nmem : fc ∉ res.2.1 := fun h => by
            have hmem : (!(res.2.1.any (· == fc))) = true := (List.mem_filter.1 (List.getElem_mem hi_fc)).2
            have h1 : res.2.1.any (· == fc) = true := List.any_eq_true.2 ⟨fc, h, beq_self_eq_true fc⟩
            rw [h1] at hmem; simp at hmem
          have hfk_none : ((List.range res.1).find? fun t =>
              res.2.1.getD t ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) fc.isLt⟩ == fc) = none := by
            rw [List.find?_eq_none]; intro t ht
            have ht' : t < res.2.1.length := (c2FieldRref_inv fRows).hlen.symm ▸ (List.mem_range.1 ht)
            rw [List.getD_eq_getElem _ _ ht', beq_iff_eq]; exact fun h => hfc_nmem (h ▸ List.getElem_mem ht')
          have hne_beq : (fc == fcj) = false := beq_eq_false_iff_ne.2 hne
          have hge := congrFun (List.getElem_of_eq hns_eq j.2) fc
          rw [hge, List.getElem_map]
          change (if (fc == fcj) = true then (1 : ZMod p) else match (List.range res.1).find? _ with | none => 0 | some _ => _) = 0
          rw [hne_beq, hfk_none]; rfl
        rw [hgetj, mul_zero]
      · have hgeti : (fqB.getD i.1 (fun _ => 0)) fc = 1 := by
          rw [List.getD_eq_getElem _ _ i.2]
          have hge := congrFun (List.getElem_of_eq hns_eq i.2) fc
          rw [hge, List.getElem_map]
          change (if (fc == fc) = true then (1 : ZMod p) else _) = 1
          simp
        rw [hgeti, mul_one]
    rwa [honly] at hval
  have hadd_p : ∀ (m : ℕ) (x y : GaloisField p dQ), (x + y) ^ (p ^ m) = x ^ (p ^ m) + y ^ (p ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => intro x y; rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
  let Ksub : Subfield (GaloisField p dQ) :=
    { carrier := {x : GaloisField p dQ | x ^ (p ^ f₀) = x}
      zero_mem' := zero_pow (pow_ne_zero f₀ hp.out.ne_zero)
      one_mem' := one_pow _
      add_mem' := fun hx hy => by change (_ + _) ^ _ = _; rw [hadd_p f₀, hx, hy]
      neg_mem' := fun {x} hx => by
        change (-x) ^ (p ^ f₀) = -x
        have h0 := hadd_p f₀ x (-x)
        rw [add_neg_cancel, zero_pow (pow_ne_zero f₀ hp.out.ne_zero), hx] at h0
        exact eq_neg_of_add_eq_zero_right h0.symm
      mul_mem' := fun hx hy => by change (_ * _) ^ _ = _; rw [mul_pow, hx, hy]
      inv_mem' := fun {x} hx => by change (x⁻¹) ^ (p ^ f₀) = x⁻¹; rw [inv_pow, hx] }
  haveI : Fintype (GaloisField p dQ) := Fintype.ofFinite _
  haveI : Fintype (GaloisField p f₀) := Fintype.ofFinite _
  letI : Fintype Ksub := Subtype.fintype _
  let injMap : (Fin f₀ → ZMod p) → Ksub := fun cs =>
    ⟨eF (fun k => ∑ i : Fin f₀, cs i * (fqB.getD i.1 (fun _ => 0)) k), by
      change (eF _) ^ (p ^ f₀) = eF _
      have hvecF : eF (fun k => ∑ i : Fin f₀, cs i * (fqB.getD i.1 (fun _ => 0)) k) =
          ∑ i : Fin f₀, algebraMap (ZMod p) (GaloisField p dQ) (cs i) * eF (fqB.getD i.1 (fun _ => 0)) := by
        have hsum_fin : ∀ (s : Finset (Fin f₀)) (g : Fin f₀ → Fin dQ → ZMod p),
            eF (fun k => ∑ i ∈ s, g i k) = ∑ i ∈ s, eF (g i) := fun s g => by
          induction s using Finset.induction_on with
          | empty => simp [he0]
          | insert a s ha ih =>
            rw [show (fun k => ∑ i ∈ insert a s, g i k) = (fun k => g a k + ∑ i ∈ s, g i k) from
              funext fun k => Finset.sum_insert ha, heAdd, ih, Finset.sum_insert ha]
        rw [hsum_fin Finset.univ]; exact Finset.sum_congr rfl fun i _ => heSmul (cs i) _
      have hpow_fin : ∀ (s : Finset (Fin f₀)) (g : Fin f₀ → GaloisField p dQ),
          (∑ i ∈ s, g i) ^ (p ^ f₀) = ∑ i ∈ s, (g i) ^ (p ^ f₀) := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp [zero_pow (pow_ne_zero f₀ hp.out.ne_zero)]
        | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [hadd_p f₀, ih]
      rw [hvecF, hpow_fin Finset.univ]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_len : i.1 < fqB.length := hlen.symm ▸ i.2
      have hmem := List.getElem_mem hi_len
      rw [mul_pow, ← map_pow, ZMod.pow_card_pow, List.getD_eq_getElem _ _ hi_len, hfrob_basis _ hmem]⟩
  have hinj : Function.Injective injMap := fun cs₁ cs₂ h => by
    have h0 := eF.injective (congrArg Subtype.val h)
    have hdiff : (fun col => ∑ i : Fin fqB.length,
        (cs₁ ⟨i.1, hlen ▸ i.2⟩ - cs₂ ⟨i.1, hlen ▸ i.2⟩) * (fqB.getD i.1 (fun _ => 0)) col) = 0 := funext fun col => by
      have hsub := sub_eq_zero.2 (congrFun h0 col)
      have hs1 : (∑ i : Fin fqB.length, cs₁ ⟨i.1, hlen ▸ i.2⟩ * (fqB.getD i.1 (fun _ => 0)) col) =
          ∑ i : Fin f₀, cs₁ i * (fqB.getD i.1 (fun _ => 0)) col :=
        Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun i _ => rfl
      have hs2 : (∑ i : Fin fqB.length, cs₂ ⟨i.1, hlen ▸ i.2⟩ * (fqB.getD i.1 (fun _ => 0)) col) =
          ∑ i : Fin f₀, cs₂ i * (fqB.getD i.1 (fun _ => 0)) col :=
        Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun i _ => rfl
      have hdist : (∑ i : Fin fqB.length, (cs₁ ⟨i.1, hlen ▸ i.2⟩ - cs₂ ⟨i.1, hlen ▸ i.2⟩) * (fqB.getD i.1 (fun _ => 0)) col) =
          (∑ i : Fin fqB.length, cs₁ ⟨i.1, hlen ▸ i.2⟩ * (fqB.getD i.1 (fun _ => 0)) col) -
            ∑ i : Fin fqB.length, cs₂ ⟨i.1, hlen ▸ i.2⟩ * (fqB.getD i.1 (fun _ => 0)) col := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hdist, hs1, hs2]; exact hsub
    have hzero := hlin _ hdiff
    funext i; exact sub_eq_zero.1 (congrFun hzero ⟨i.1, hlen.symm ▸ i.2⟩)
  have hle_card : p ^ f₀ ≤ Fintype.card Ksub := by
    calc p ^ f₀ = Fintype.card (Fin f₀ → ZMod p) := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      _ ≤ Fintype.card Ksub := Fintype.card_le_of_injective injMap hinj
  have hge_card : Fintype.card Ksub ≤ p ^ f₀ := by
    let P : Polynomial (GaloisField p dQ) := Polynomial.X ^ (p ^ f₀) - Polynomial.X
    have hp_lt : 1 < p ^ f₀ := Nat.one_lt_pow (by omega) hp.out.one_lt
    have hP_ne : P ≠ 0 := fun h0 => by
      have hc := congrArg (fun q : Polynomial (GaloisField p dQ) => q.coeff 1) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
      have hne1 : (1 : ℕ) ≠ p ^ f₀ := by omega
      simp [hne1] at hc
    have hsub_roots : (Finset.univ.image (Subtype.val : Ksub → GaloisField p dQ)) ⊆ P.roots.toFinset := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨⟨x, hxm⟩, -, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      exact sub_eq_zero.2 hxm
    calc Fintype.card Ksub = (Finset.univ.image (Subtype.val : Ksub → GaloisField p dQ)).card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ p ^ f₀ := (Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans (by omega)))
  have hcardK : Fintype.card Ksub = p ^ f₀ := le_antisymm hge_card hle_card
  have hsurj : Function.Surjective injMap :=
    ((Fintype.bijective_iff_injective_and_card injMap).2 ⟨hinj, by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hcardK]⟩).2
  have : CharP Ksub p := ⟨fun n => by
    rw [← Subtype.coe_inj]; simp [CharP.cast_eq_zero_iff (GaloisField p dQ) p n]⟩
  letI : Algebra (ZMod p) Ksub := ZMod.algebra Ksub p
  let eSub := GaloisField.algEquivGaloisFieldOfFintype p f₀ hcardK
  let algHom : GaloisField p f₀ →+* GaloisField p dQ := Ksub.subtype.comp eSub.symm.toRingHom
  refine ⟨algHom.toAlgebra, fun x => ⟨fun ⟨y, hy⟩ => hy ▸ (eSub.symm y).2,
    fun hx => ⟨eSub ⟨x, hx⟩, by change (eSub.symm (eSub ⟨x, hx⟩)).1 = x; simp⟩⟩, fun v => ?_⟩
  have hmem_iff : eF v ∈ Set.range algHom ↔
      ∃ cs : Fin fqB.length → ZMod p, v = fun col => ∑ i : Fin fqB.length, cs i * (fqB.getD i.1 (fun _ => 0)) col := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨cs, hcs⟩ := hsurj ⟨eF v, by rw [← hy]; exact (eSub.symm y).2⟩
      refine ⟨fun i => cs ⟨i.1, hlen ▸ i.2⟩, eF.injective ?_⟩
      have hcs' : eF (fun k => ∑ i : Fin f₀, cs i * (fqB.getD i.1 (fun _ => 0)) k) = eF v := congrArg Subtype.val hcs
      rw [← hcs']
      exact congrArg eF (funext fun col => (Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun i _ => rfl).symm)
    · rintro ⟨cs, hveq⟩
      have hmemK : eF v ∈ Ksub := by
        have := (injMap fun i => cs ⟨i.1, hlen.symm ▸ i.2⟩).2
        convert this using 2
        rw [hveq]; funext col; exact (Finset.sum_equiv (finCongr hlen.symm) (fun _ => by simp) fun i _ => rfl).symm
      exact ⟨eSub ⟨eF v, hmemK⟩, by change (eSub.symm (eSub ⟨eF v, hmemK⟩)).1 = eF v; simp⟩
  change (c2CoordsInBasisZMod p dQ fqB v).isSome = true ↔ eF v ∈ Set.range algHom
  rw [hmem_iff]
  exact ⟨fun h => by
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 h
    exact ⟨fun i => cs.getD i.1 0, (c2CoordsInBasisZMod_spec fqB hlin v).1 cs hcs |>.2⟩,
    (c2CoordsInBasisZMod_spec fqB hlin v).2⟩

/-! ### Section 4: Transport of `c2FQRref`, `c2FQNullspace`, and `c2FQDet` via `eF` -/

section FQTransport

open scoped Classical

variable {p dQ : ℕ} [Fact p.Prime] {F : C2FQFieldData p dQ}
  {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}

lemma c2IsZeroQ_iff (he0 : eF (fun _ => 0) = 0) (x : Fin dQ → ZMod p) :
    c2IsZeroQ x = true ↔ eF x = 0 := by
  simp only [c2IsZeroQ, List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq]
  constructor
  · intro h; have hx : x = fun _ => 0 := funext h; rw [hx, he0]
  · intro h k; have hx : x = fun _ => 0 := eF.injective (h.trans he0.symm); exact congrFun hx k

lemma c2FQ_map_neg (he0 : eF (fun _ => 0) = 0)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y) (x : Fin dQ → ZMod p) :
    eF (fun k => -(x k)) = -(eF x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← heAdd, show (fun k => -(x k) + x k) = (fun _ => 0) from funext fun k => neg_add_cancel (x k), he0]

lemma c2FQ_map_sub (he0 : eF (fun _ => 0) = 0)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y) (x y : Fin dQ → ZMod p) :
    eF (fun k => x k - y k) = eF x - eF y := by
  rw [sub_eq_add_neg, ← c2FQ_map_neg he0 heAdd, ← heAdd]
  exact congrArg eF (funext fun k => sub_eq_add_neg (x k) (y k))

private def mapState {d : ℕ} (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (st : ℕ × List (Fin d) × List (Fin d → Fin dQ → ZMod p)) :
    ℕ × List (Fin d) × List (Fin d → GaloisField p dQ) :=
  (st.1, st.2.1, st.2.2.map fun row c => eF (row c))

lemma c2FQRrefStep_map {d : ℕ}
    (he0 : eF (fun _ => 0) = 0) (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (st : ℕ × List (Fin d) × List (Fin d → Fin dQ → ZMod p)) (col : Fin d) :
    mapState eF (c2FQRrefStep F d st col) = c2FieldRrefStep d (mapState eF st) col := by
  classical
  unfold c2FQRrefStep c2FieldRrefStep mapState; dsimp only
  have hfind_eq :
      ((st.2.2.mapIdx fun i row => (i, row)).find? fun pr => decide (st.1 ≤ pr.1) && !(c2IsZeroQ (pr.2 col))).map
        (fun pr => (pr.1, fun c => eF (pr.2 c))) =
      (((st.2.2.map fun row c => eF (row c)).mapIdx fun i row => (i, row)).find?
        fun pr => decide (st.1 ≤ pr.1) && decide (pr.2 col ≠ 0)) := by
    have hmi : ((st.2.2.map fun row c => eF (row c)).mapIdx fun i row => (i, row)) =
        (st.2.2.mapIdx fun i row => (i, row)).map fun pr => (pr.1, fun c => eF (pr.2 c)) := by
      refine List.ext_getElem (by simp) fun i hi _ => by simp
    rw [hmi, List.find?_map]
    have hcomp : ((fun pr : ℕ × (Fin d → GaloisField p dQ) => decide (st.1 ≤ pr.1) && decide (pr.2 col ≠ 0)) ∘
        fun pr : ℕ × (Fin d → Fin dQ → ZMod p) => (pr.1, fun c => eF (pr.2 c))) =
        fun pr => decide (st.1 ≤ pr.1) && !(c2IsZeroQ (pr.2 col)) := by
      funext pr; simp only [Function.comp_apply]
      congr 1; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true']
      rw [ne_eq, ← c2IsZeroQ_iff he0]; cases c2IsZeroQ (pr.2 col) <;> simp
    rw [hcomp]
  cases hfind : (st.2.2.mapIdx fun i row => (i, row)).find? fun pr => decide (st.1 ≤ pr.1) && !(c2IsZeroQ (pr.2 col)) with
  | none => rw [hfind] at hfind_eq; rw [← hfind_eq]; rfl
  | some pr =>
    rcases pr with ⟨pivIdx, pivRow⟩
    rw [hfind] at hfind_eq; rw [← hfind_eq]; dsimp only
    have hpiv_nz : eF (pivRow col) ≠ 0 := by
      have hp := (List.find?_some hfind)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      exact fun h0 => Bool.false_ne_true (hp.2.symm.trans ((c2IsZeroQ_iff he0 _).2 h0))
    congr 2
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_mapIdx]
    have hsw : ∀ k (hk : k < st.2.2.length),
        (fun c => eF ((if k == st.1 then fun c => c2FQMul F (pivRow c) (c2FQInv F (pivRow col))
          else if k == pivIdx then st.2.2.getD st.1 (fun _ _ => 0) else st.2.2[k]'hk) c)) =
        (if k == st.1 then fun c => eF (pivRow c) * (eF (pivRow col))⁻¹
          else if k == pivIdx then (st.2.2.map fun row c => eF (row c)).getD st.1 (fun _ => 0)
          else fun c => eF ((st.2.2[k]'hk) c)) := by
      intro k hk; funext c
      by_cases h1 : k = st.1
      · simp [h1, heMul, heInv _ hpiv_nz]
      · by_cases h2 : k = pivIdx
        · have h1b : (k == st.1) = false := beq_eq_false_iff_ne.2 h1
          have h2b : (k == pivIdx) = true := beq_iff_eq.2 h2
          simp only [h1b, Bool.false_eq_true, ↓reduceIte, h2b]
          by_cases hst : st.1 < st.2.2.length
          · rw [List.getD_eq_getElem _ _ hst, List.getD_eq_getElem _ _ (by simp [hst]), List.getElem_map]
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hst),
                List.getD_eq_default _ _ (by simp; exact Nat.le_of_not_lt hst), he0]
        · simp [h1, h2]
    have hi_len : i < st.2.2.length := by simpa using hi
    by_cases h1 : i = st.1
    · simp only [beq_iff_eq, h1, ↓reduceIte]; funext c; rw [heMul, heInv _ hpiv_nz]
    · have h1b : (i == st.1) = false := beq_eq_false_iff_ne.2 h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte]
      have hsw_i := hsw i hi_len
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hsw_i
      by_cases hfac : eF ((if i == pivIdx then st.2.2.getD st.1 (fun _ _ => 0) else st.2.2[i]'hi_len) col) = 0
      · have hfz := (c2IsZeroQ_iff he0 _).2 hfac
        have hfac' : (if i == pivIdx then (st.2.2.map fun row c => eF (row c)).getD st.1 (fun _ => 0)
            else fun c => eF ((st.2.2[i]'hi_len) c)) col = 0 := by rw [← congrFun hsw_i col]; exact hfac
        simp only [hfz, hfac', ↓reduceIte]; exact hsw_i
      · have hfz : c2IsZeroQ ((if i == pivIdx then st.2.2.getD st.1 (fun _ _ => 0) else st.2.2[i]'hi_len) col) = false :=
          Bool.eq_false_iff.2 fun h => hfac ((c2IsZeroQ_iff he0 _).1 h)
        have hfac' : (if i == pivIdx then (st.2.2.map fun row c => eF (row c)).getD st.1 (fun _ => 0)
            else fun c => eF ((st.2.2[i]'hi_len) c)) col ≠ 0 := by rw [← congrFun hsw_i col]; exact hfac
        simp only [hfz, Bool.false_eq_true, hfac', ↓reduceIte]
        funext c
        rw [c2FQ_map_sub he0 heAdd, heMul, heMul, heInv _ hpiv_nz, congrFun hsw_i c, congrFun hsw_i col]

lemma c2FQRref_map {d : ℕ}
    (he0 : eF (fun _ => 0) = 0) (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (rows : List (Fin d → Fin dQ → ZMod p)) :
    mapState eF (c2FQRref F d rows) = c2FieldRref d (rows.map fun row c => eF (row c)) := by
  have hfold : ∀ (cols : List (Fin d)) (st : ℕ × List (Fin d) × List (Fin d → Fin dQ → ZMod p)),
      mapState eF (cols.foldl (c2FQRrefStep F d) st) = cols.foldl (c2FieldRrefStep d) (mapState eF st) := by
    intro cols; induction cols with
    | nil => intro _; rfl
    | cons col cols ih => intro st; rw [List.foldl_cons, List.foldl_cons, ih, c2FQRrefStep_map he0 heAdd heMul heInv]
  exact hfold (List.finRange d) (0, [], rows)

lemma c2FQDet_map {d : ℕ}
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (mat : Fin d → Fin d → Fin dQ → ZMod p) :
    eF (c2FQDet F d mat) = c2FieldDetStep d (List.finRange d) ((List.finRange d).map fun i j => eF (mat i j)) 1 := by
  classical
  have hstep : ∀ (cols : List (Fin d)) (mat0 : List (Fin d → Fin dQ → ZMod p)) (acc : Fin dQ → ZMod p),
      eF (c2FQDetStep F d cols mat0 acc) =
        c2FieldDetStep d cols (mat0.map fun row c => eF (row c)) (eF acc) := by
    intro cols; induction cols with
    | nil => intro _ _; rfl
    | cons col cols ih =>
      intro mat0 acc; unfold c2FQDetStep c2FieldDetStep; dsimp only
      have hfind_eq :
          ((mat0.mapIdx fun i row => (i, row)).find? fun pr => !(c2IsZeroQ (pr.2 col))).map
            (fun pr => (pr.1, fun c => eF (pr.2 c))) =
          (((mat0.map fun row c => eF (row c)).mapIdx fun i row => (i, row)).find? fun pr => decide (pr.2 col ≠ 0)) := by
        have hmi : ((mat0.map fun row c => eF (row c)).mapIdx fun i row => (i, row)) =
            (mat0.mapIdx fun i row => (i, row)).map fun pr => (pr.1, fun c => eF (pr.2 c)) :=
          List.ext_getElem (by simp) fun i hi _ => by simp
        rw [hmi, List.find?_map]
        have hcomp : ((fun pr : ℕ × (Fin d → GaloisField p dQ) => decide (pr.2 col ≠ 0)) ∘
            fun pr : ℕ × (Fin d → Fin dQ → ZMod p) => (pr.1, fun c => eF (pr.2 c))) =
            fun pr => !(c2IsZeroQ (pr.2 col)) := by
          funext pr; simp only [Function.comp_apply]; rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Bool.not_eq_true']
          rw [ne_eq, ← c2IsZeroQ_iff he0]; cases c2IsZeroQ (pr.2 col) <;> simp
        rw [hcomp]
      cases hfind : (mat0.mapIdx fun i row => (i, row)).find? fun pr => !(c2IsZeroQ (pr.2 col)) with
      | none => rw [hfind] at hfind_eq; rw [← hfind_eq]; exact he0
      | some pr =>
        rcases pr with ⟨pivIdx, pivRow⟩
        rw [hfind] at hfind_eq; rw [← hfind_eq]; dsimp only
        have hpiv_nz : eF (pivRow col) ≠ 0 := fun h0 => by
          have hp := List.find?_some hfind; simp only [Bool.not_eq_true'] at hp
          exact Bool.false_ne_true (hp.symm.trans ((c2IsZeroQ_iff he0 _).2 h0))
        rw [ih]; congr 1
        · have hmi2 : ((mat0.map fun row c => eF (row c)).mapIdx fun i row => (i, row)) =
              (mat0.mapIdx fun i row => (i, row)).map fun pr => (pr.1, fun c => eF (pr.2 c)) :=
            List.ext_getElem (by simp) fun i hi _ => by simp
          rw [hmi2, List.filterMap_map, List.map_filterMap]
          refine List.filterMap_congr fun ⟨i, row⟩ _ => ?_
          by_cases hi : i = pivIdx
          · simp [hi]
          · simp only [beq_iff_eq, hi, ↓reduceIte, Option.map_some, Function.comp_apply, Option.some.injEq]
            funext c; rw [c2FQ_map_sub he0 heAdd, heMul, heMul, heInv _ hpiv_nz]
        · rw [heMul]; congr 1
          by_cases h0 : pivIdx = 0
          · simp [h0]
          · simp only [beq_iff_eq, h0, ↓reduceIte]; exact c2FQ_map_neg he0 heAdd acc
  rw [c2FQDet, hstep, he1, List.map_map]; rfl

lemma c2FQDet_zero_of_orth {d : ℕ}
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    {mat : Fin d → Fin d → Fin dQ → ZMod p}
    {v : Fin d → GaloisField p dQ} (hv : v ≠ 0)
    (horth : ∀ i : Fin d, ∑ j : Fin d, eF (mat i j) * v j = 0) :
    c2IsZeroQ (c2FQDet F d mat) = true := by
  rw [c2IsZeroQ_iff he0, c2FQDet_map he0 he1 heAdd heMul heInv]
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hv
  exact c2FieldDetStep_zero_of_orth (List.finRange d) ((List.finRange d).map fun i j => eF (mat i j)) 1
    (List.nodup_finRange d) (fun _ _ j hj => absurd (List.mem_finRange j) hj)
    ⟨v, ⟨j0, List.mem_finRange j0, hj0⟩, fun row hr => by rcases List.mem_map.1 hr with ⟨i, -, rfl⟩; exact horth i⟩

lemma c2FQNullspace_singleton_spec {d : ℕ}
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (rows : List (Fin d → Fin dQ → ZMod p))
    {sol : Fin d → Fin dQ → ZMod p} (hns : c2FQNullspace F d rows = [sol]) :
    (∀ row ∈ rows, ∑ j : Fin d, eF (row j) * eF (sol j) = 0) ∧
    (∃ j : Fin d, eF (sol j) ≠ 0) ∧
    (∀ v : Fin d → GaloisField p dQ,
      (∀ row ∈ rows, ∑ j : Fin d, eF (row j) * v j = 0) →
      ∃ c : GaloisField p dQ, ∀ j : Fin d, v j = c * eF (sol j)) := by
  classical
  set res := c2FQRref F d rows
  set resK := c2FieldRref d (rows.map fun row c => eF (row c))
  have hmap : mapState eF res = resK := c2FQRref_map he0 heAdd heMul heInv rows
  have h1 : res.1 = resK.1 := congrArg Prod.fst hmap
  have h2 : res.2.1 = resK.2.1 := congrArg (fun s => s.2.1) hmap
  have h3 : res.2.2.map (fun row c => eF (row c)) = resK.2.2 := congrArg (fun s => s.2.2) hmap
  set freeCols := (List.finRange d).filter fun c => !(res.2.1.any (· == c))
  have hfc_len : freeCols.length = 1 := by
    have := congrArg List.length hns; simp [c2FQNullspace, freeCols] at this; exact this
  obtain ⟨fc, hfc_eq⟩ := List.length_eq_one_iff.1 hfc_len
  have hfc_nmem : fc ∉ resK.2.1 := by
    rw [← h2]; have hmem : fc ∈ freeCols := by rw [hfc_eq]; simp
    have hf := (List.mem_filter.1 hmem).2; simp only [Bool.not_eq_true'] at hf
    exact fun h => Bool.false_ne_true (hf.symm.trans (List.any_eq_true.2 ⟨fc, h, beq_self_eq_true fc⟩))
  have hfc_uniq : ∀ c : Fin d, c ∉ resK.2.1 → c = fc := fun c hc => by
    have hmem : c ∈ freeCols := List.mem_filter.2 ⟨List.mem_finRange c, by
      rw [Bool.not_eq_true']; exact Bool.eq_false_iff.2 fun h => by
        obtain ⟨x, hx, hxe⟩ := List.any_eq_true.1 h; exact hc (h2 ▸ (beq_iff_eq.1 hxe ▸ hx))⟩
    rw [hfc_eq, List.mem_singleton] at hmem; exact hmem
  have hsol_def : ∀ c : Fin d, eF (sol c) =
      if c == fc then (1 : GaloisField p dQ) else match (List.range resK.1).find? fun i =>
          resK.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
        | none => 0 | some rowIdx => -(resK.2.2.getD rowIdx (fun _ => 0) fc) := by
    have hsol_eq : sol = fun c =>
        if c == fc then F.oneVec else match (List.range res.1).find? fun i =>
            res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
          | none => fun _ => 0 | some rowIdx => fun k => -(res.2.2.getD rowIdx (fun _ _ => 0) fc k) := by
      have h' : freeCols.map (fun fc c =>
          if c == fc then F.oneVec else match (List.range res.1).find? fun i =>
              res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
            | none => fun _ => 0 | some rowIdx => fun k => -(res.2.2.getD rowIdx (fun _ _ => 0) fc k)) = [sol] := hns
      rw [hfc_eq, List.map_singleton] at h'; exact (List.cons.inj h').1.symm
    intro c; rw [hsol_eq, ← h1, ← h2]
    by_cases hc : c = fc
    · subst hc; simp [he1]
    · simp only [beq_iff_eq, hc, ↓reduceIte]
      cases (List.range res.1).find? fun i =>
          res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
      | none => exact he0
      | some rowIdx =>
        dsimp only; rw [c2FQ_map_neg he0 heAdd, ← h3]
        congr 1
        by_cases hr : rowIdx < res.2.2.length
        · rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map]
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr),
              List.getD_eq_default _ _ (by simp; exact Nat.le_of_not_lt hr), he0]
  have hsol_orth : ∀ row ∈ rows, ∑ j : Fin d, eF (row j) * eF (sol j) = 0 := by
    have ho := c2FieldRref_foldl_back (List.finRange d) (0, [], rows.map fun row c => eF (row c))
      (fun j => eF (sol j)) (by
        have h := c2FieldNullVec_orth_of_inv (List.finRange d) resK (c2FieldRref_inv _)
          (List.mem_finRange fc) hfc_nmem (fun x _ => List.mem_finRange x)
        intro row hrow
        have h1 := h row hrow
        rw [← h1]; refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; exact hsol_def j)
    intro row hrow; exact ho _ (List.mem_map.2 ⟨row, hrow, rfl⟩)
  have hsol_fc : eF (sol fc) = 1 := by simp [hsol_def]
  refine ⟨hsol_orth, ⟨fc, by rw [hsol_fc]; exact one_ne_zero⟩, fun v hv => ?_⟩
  refine ⟨v fc, ?_⟩
  let diff : Fin d → GaloisField p dQ := fun j => v j - v fc * eF (sol j)
  have hdiff_orth : ∀ row ∈ rows.map (fun row c => eF (row c)), ∑ j : Fin d, row j * diff j = 0 := by
    intro r hr; obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hr
    calc ∑ j : Fin d, eF (row j) * (v j - v fc * eF (sol j))
        = (∑ j : Fin d, eF (row j) * v j) - v fc * ∑ j : Fin d, eF (row j) * eF (sol j) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hv row hrow, hsol_orth row hrow, mul_zero, sub_zero]
  have hdiff0 := c2FieldRref_orth_of_free_zero _ diff hdiff_orth fun c hc => by
    rw [hfc_uniq c hc]; simp [diff, hsol_fc]
  intro j; exact sub_eq_zero.1 (congrFun hdiff0 j)

lemma c2FQRref_two_rank_one_iff {d : ℕ}
    (he0 : eF (fun _ => 0) = 0) (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (u v : Fin d → Fin dQ → ZMod p)
    (hu : ∃ i, eF (u i) ≠ 0) (hv : ∃ i, eF (v i) ≠ 0) :
    (c2FQRref F 2 ((List.finRange d).map fun i (j : Fin 2) => if j.1 == 0 then u i else v i)).1 = 1 ↔
      ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ i : Fin d, eF (v i) = c * eF (u i) := by
  classical
  let rows := (List.finRange d).map fun i (j : Fin 2) => if j.1 == 0 then u i else v i
  let rowsK : List (Fin 2 → GaloisField p dQ) := rows.map fun row j => eF (row j)
  have hmap := c2FQRref_map he0 heAdd heMul heInv rows
  have hrk : (c2FQRref F 2 rows).1 = (c2FieldRref 2 rowsK).1 := congrArg Prod.fst hmap
  rw [hrk]
  have hinv := c2FieldRref_inv rowsK
  have hne0 : (c2FieldRref 2 rowsK).1 ≠ 0 := fun h0 => by
    obtain ⟨i0, hi0⟩ := hu
    have hp0 : (c2FieldRref 2 rowsK).2.1 = [] := List.eq_nil_of_length_eq_zero (hinv.hlen.trans h0)
    have hrow0 : (c2FieldRref 2 rowsK).2.2 = rowsK := by
      have hfold : ∀ (cols : List (Fin 2)) (st : ℕ × List (Fin 2) × List (Fin 2 → GaloisField p dQ)),
          (cols.foldl (c2FieldRrefStep 2) st).1 = st.1 → (cols.foldl (c2FieldRrefStep 2) st).2.2 = st.2.2 := by
        intro cols; induction cols with
        | nil => intro _ _; rfl
        | cons c cs ih =>
          intro st hst; rw [List.foldl_cons] at hst ⊢
          have hge : ∀ (l : List (Fin 2)) (s : ℕ × List (Fin 2) × List (Fin 2 → GaloisField p dQ)),
              s.1 ≤ (l.foldl (c2FieldRrefStep 2) s).1 := by
            intro l; induction l with
            | nil => intro _; exact le_rfl
            | cons a as iha =>
              intro s; rw [List.foldl_cons]
              refine le_trans ?_ (iha _)
              unfold c2FieldRrefStep; dsimp only; cases (s.2.2.mapIdx _).find? _ <;> simp
          have hge_step := hge cs (c2FieldRrefStep 2 st c)
          cases hf : (st.2.2.mapIdx fun i row => (i, row)).find? fun pr => decide (st.1 ≤ pr.1) && decide (pr.2 c ≠ 0) with
          | none =>
            have hstep_eq : c2FieldRrefStep 2 st c = st := by unfold c2FieldRrefStep; dsimp only; rw [hf]
            rw [hstep_eq] at hst ⊢; exact ih st hst
          | some pr =>
            have hstep1 : (c2FieldRrefStep 2 st c).1 = st.1 + 1 := by unfold c2FieldRrefStep; dsimp only; rw [hf]
            omega
      exact hfold (List.finRange 2) (0, [], rowsK) h0
    have hlen_r : i0.1 < (c2FieldRref 2 rowsK).2.2.length := by rw [hrow0]; simp [rowsK, rows]
    have htail := hinv.htail i0.1 (by omega) hlen_r ⟨0, by decide⟩ (List.mem_finRange _) (by simp [hp0])
    have hget : (c2FieldRref 2 rowsK).2.2[i0.1]'hlen_r = rowsK[i0.1]'(by simp [rowsK, rows]) := by
      simp [hrow0]
    rw [hget] at htail
    simp [rowsK, rows] at htail; exact hi0 htail
  have hle2 : (c2FieldRref 2 rowsK).1 ≤ 2 := by
    rw [← hinv.hlen, ← List.toFinset_card_of_nodup hinv.hnodup]
    exact (Finset.card_le_univ _).trans (by simp)
  constructor
  · intro h1
    have hdiff : (Finset.univ \ (c2FieldRref 2 rowsK).2.1.toFinset).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup hinv.hnodup, hinv.hlen, h1]
    obtain ⟨fc, hfc_eq⟩ := Finset.card_eq_one.1 hdiff
    have hfc_nmem : fc ∉ (c2FieldRref 2 rowsK).2.1 := fun h => by
      have : fc ∈ Finset.univ \ (c2FieldRref 2 rowsK).2.1.toFinset := by rw [hfc_eq]; simp
      exact (Finset.mem_sdiff.1 this).2 (List.mem_toFinset.2 h)
    let w : Fin 2 → GaloisField p dQ := fun c =>
      if c == fc then 1 else match (List.range (c2FieldRref 2 rowsK).1).find? fun i =>
          (c2FieldRref 2 rowsK).2.1.getD i ⟨0, by decide⟩ == c with
        | none => 0 | some rowIdx => -((c2FieldRref 2 rowsK).2.2.getD rowIdx (fun _ => 0) fc)
    have hw_orth := c2FieldRref_foldl_back (List.finRange 2) (0, [], rowsK) w
      (c2FieldNullVec_orth_of_inv (List.finRange 2) _ hinv (List.mem_finRange fc) hfc_nmem fun x _ => List.mem_finRange x)
    have hw_eq : ∀ i : Fin d, eF (u i) * w 0 + eF (v i) * w 1 = 0 := fun i => by
      have hi := hw_orth _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, rfl⟩)
      simpa [Fin.sum_univ_two] using hi
    have hw_nz : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      fin_cases fc
      · left; simp [w]
      · right; simp [w]
    have hw1_nz : w 1 ≠ 0 := fun h10 => by
      have hw0_nz : w 0 ≠ 0 := hw_nz.resolve_right (not_not.2 h10)
      obtain ⟨i0, hi0⟩ := hu
      have := hw_eq i0; rw [h10, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).elim hi0 hw0_nz
    have hw0_nz : w 0 ≠ 0 := fun h00 => by
      obtain ⟨i0, hi0⟩ := hv
      have := hw_eq i0; rw [h00, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).elim hi0 hw1_nz
    refine ⟨-(w 0) * (w 1)⁻¹, mul_ne_zero (neg_ne_zero.2 hw0_nz) (inv_ne_zero hw1_nz), fun i => ?_⟩
    have hi := hw_eq i
    have hmul := congrArg (· * (w 1)⁻¹) (eq_neg_of_add_eq_zero_right hi)
    rw [mul_assoc, mul_inv_cancel₀ hw1_nz, mul_one] at hmul
    rw [hmul]; ring
  · rintro ⟨c, hc0, hveq⟩
    by_contra hne1
    have h2 : (c2FieldRref 2 rowsK).1 = 2 := by omega
    have hall : ∀ j : Fin 2, j ∈ (c2FieldRref 2 rowsK).2.1 := fun j => by
      by_contra hnj
      have hne_u : (c2FieldRref 2 rowsK).2.1.toFinset ≠ Finset.univ := fun h => by
        have hj : j ∈ (c2FieldRref 2 rowsK).2.1.toFinset := by rw [h]; exact Finset.mem_univ j
        exact hnj (List.mem_toFinset.1 hj)
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hne_u⟩)
      rw [List.toFinset_card_of_nodup hinv.hnodup, hinv.hlen, h2, Finset.card_univ, Fintype.card_fin] at hlt; omega
    let w : Fin 2 → GaloisField p dQ := fun j => if j.1 = 0 then -c else 1
    have hw_orth : ∀ row ∈ rowsK, ∑ j : Fin 2, row j * w j = 0 := by
      intro r hr
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, beq_iff_eq,
        Nat.one_ne_zero, ↓reduceIte, w, hveq i]; ring
    have hw0 := c2FieldRref_orth_of_free_zero rowsK w hw_orth fun j hj => absurd (hall j) hj
    have h1 := congrFun hw0 1; simp [w] at h1

end FQTransport

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

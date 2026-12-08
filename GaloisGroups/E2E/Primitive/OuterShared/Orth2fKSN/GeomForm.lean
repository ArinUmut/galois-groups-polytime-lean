import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.EntryBounds

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Finite-Field Quadratic Space & Witt Splitting
(`OuterShared.Orth2fKSN.GeomForm`)

This module connects `Orth2fGeomInput` (`ops, qMat, sReps`) to finite characteristic-2 quadratic
spaces (`Char2QuadSpace`), proves Witt decomposition (`witt_decomp_exists`,
`ValidOrth2fQuad.witt_decomp`), singular and norm-one counting (`orthSCard`, `orthN1Card`), and
hyperbolic-pair existence (`findHyperbolicPairs_nonempty`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

/-! ## 1. `F2qCarrier` Characteristic 2 and `Char2QuadSpace` Bridge -/

section CarrierAndQuad

theorem f2qCarrier_charP {q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h) :
    CharP (F2qCarrier ops) 2 := by
  have h2 : (2 : F2qCarrier ops) = 0 := by
    rw [← one_add_one_eq_two]
    subst hF
    exact F2qCarrier.ext (ops.add_self ops.one)
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    by_contra hndvd
    have hmod : n % 2 = 1 := by omega
    have hsplit : (n : F2qCarrier ops) = ((2 * (n / 2) + n % 2 : ℕ) : F2qCarrier ops) := by
      rw [Nat.div_add_mod]
    rw [hsplit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, hmod, Nat.cast_one] at hn
    exact one_ne_zero hn
  · intro hdvd
    rcases hdvd with ⟨k, rfl⟩
    rw [Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]

theorem f2qCarrier_card {q : ℕ} (ops : F2qOps q) : Fintype.card (F2qCarrier ops) = q := by
  have heq : (F2qCarrier ops) ≃ Fin q := ⟨F2qCarrier.val, F2qCarrier.mk, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr heq, Fintype.card_fin]

private theorem f2q_zero_def {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h) :
    (0 : F2qCarrier ops) = ⟨ops.zero⟩ := by subst hF; rfl

private theorem f2q_add_def {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (a b : Fin q) :
    (F2qCarrier.mk a : F2qCarrier ops) + ⟨b⟩ = ⟨ops.add a b⟩ := by subst hF; rfl

private theorem f2q_mul_def {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (a b : Fin q) :
    (F2qCarrier.mk a : F2qCarrier ops) * ⟨b⟩ = ⟨ops.mul a b⟩ := by subst hF; rfl

private theorem f2q_inv_def {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (a : Fin q) :
    (F2qCarrier.mk a : F2qCarrier ops)⁻¹ =
      ⟨if a = ops.zero then ops.zero else ops.inv a⟩ := by subst hF; rfl

private theorem dotF2q_foldl_eq {n q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (l : List (Fin n)) (u v : Fin n → Fin q) (init : Fin q) :
    (F2qCarrier.mk (l.foldl (fun acc i => ops.add acc (ops.mul (u i) (v i))) init) :
        F2qCarrier ops) =
      (F2qCarrier.mk init : F2qCarrier ops) +
        (l.map fun i => (F2qCarrier.mk (u i) : F2qCarrier ops) * F2qCarrier.mk (v i)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (ops.add init (ops.mul (u a) (v a))),
      ← f2q_add_def h hF, ← f2q_mul_def h hF]
    ring

theorem dotF2q_eq_sum {n q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (u v : Fin n → Fin q) :
    (F2qCarrier.mk (dotF2q ops u v) : F2qCarrier ops) =
      ∑ i : Fin n, (F2qCarrier.mk (u i) : F2qCarrier ops) * F2qCarrier.mk (v i) := by
  unfold dotF2q
  rw [dotF2q_foldl_eq ops h hF]
  have hz : (F2qCarrier.mk ops.zero : F2qCarrier ops) = 0 := by subst hF; rfl
  rw [hz, zero_add]
  simpa using (Fin.sum_univ_def fun i : Fin n =>
    (F2qCarrier.mk (u i) : F2qCarrier ops) * F2qCarrier.mk (v i)).symm

theorem evalQuadF2q_eq_sum {n q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (qMat : Fin n → Fin n → Fin q) (v : Fin n → F2qCarrier ops) :
    (F2qCarrier.mk (evalQuadF2q ops qMat fun i => (v i).val) : F2qCarrier ops) =
      ∑ i : Fin n, ∑ j : Fin n, F2qCarrier.mk (qMat i j) * (v i * v j) := by
  unfold evalQuadF2q
  rw [dotF2q_eq_sum ops h hF]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotF2q_eq_sum ops h hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem evalPolarF2q_eq_sum {n q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (qMat : Fin n → Fin n → Fin q) (u v : Fin n → F2qCarrier ops) :
    (F2qCarrier.mk (evalPolarF2q ops qMat (fun i => (u i).val) (fun i => (v i).val)) :
        F2qCarrier ops) =
      (∑ i : Fin n, ∑ j : Fin n, F2qCarrier.mk (qMat i j) * (u i * v j)) +
        ∑ i : Fin n, ∑ j : Fin n, F2qCarrier.mk (qMat i j) * (v i * u j) := by
  unfold evalPolarF2q
  have hadd : (F2qCarrier.mk (ops.add
        (dotF2q ops (fun i => (u i).val) fun j => dotF2q ops (fun k => qMat j k) (fun i => (v i).val))
        (dotF2q ops (fun i => (v i).val) fun j => dotF2q ops (fun k => qMat j k) (fun i => (u i).val))) :
      F2qCarrier ops) =
      F2qCarrier.mk (dotF2q ops (fun i => (u i).val) fun j => dotF2q ops (fun k => qMat j k) (fun i => (v i).val)) +
      F2qCarrier.mk (dotF2q ops (fun i => (v i).val) fun j => dotF2q ops (fun k => qMat j k) (fun i => (u i).val)) := by
    subst hF; rfl
  rw [hadd, dotF2q_eq_sum ops h hF, dotF2q_eq_sum ops h hF]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    rw [dotF2q_eq_sum ops h hF, Finset.mul_sum] <;>
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Package `(ops, qMat)` as a `Char2QuadSpace` over `F2qCarrier ops`. -/
def toChar2QuadSpace {n q : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    [CharP (F2qCarrier ops) 2] :
    Char2QuadSpace (F2qCarrier ops) (Fin n → F2qCarrier ops) where
  Q v := F2qCarrier.mk (evalQuadF2q ops qMat fun i => (v i).val)
  B u v := F2qCarrier.mk (evalPolarF2q ops qMat (fun i => (u i).val) (fun i => (v i).val))
  polar u v := by
    simp only [evalQuadF2q_eq_sum ops h hF, evalPolarF2q_eq_sum ops h hF, Pi.add_apply]
    have hstep : ∀ i j : Fin n, F2qCarrier.mk (qMat i j) * ((u i + v i) * (u j + v j)) =
        F2qCarrier.mk (qMat i j) * (u i * u j) + F2qCarrier.mk (qMat i j) * (v i * v j) +
        (F2qCarrier.mk (qMat i j) * (u i * v j) + F2qCarrier.mk (qMat i j) * (v i * u j)) :=
      fun i j => by ring
    simp_rw [hstep, Finset.sum_add_distrib]
  Q_smul a u := by
    simp only [evalQuadF2q_eq_sum ops h hF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  B_add_left u v w := by
    simp only [evalPolarF2q_eq_sum ops h hF, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    abel
  B_smul_left a u v := by
    simp only [evalPolarF2q_eq_sum ops h hF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  B_symm u v := by
    simp only [evalPolarF2q_eq_sum ops h hF]
    rw [add_comm]

theorem toChar2QuadSpace_Q_eq_zero_iff {n q : ℕ} {ops : F2qOps q}
    {qMat : Fin n → Fin n → Fin q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    [CharP (F2qCarrier ops) 2] (v : Fin n → Fin q) :
    (toChar2QuadSpace ops qMat h hF).Q (fun i => ⟨v i⟩) = 0 ↔ evalQuadF2q ops qMat v = ops.zero := by
  have hz : (0 : F2qCarrier ops) = ⟨ops.zero⟩ := by subst hF; rfl
  simp [toChar2QuadSpace, hz, F2qCarrier.ext_iff]

theorem toChar2QuadSpace_Q_eq_one_iff {n q : ℕ} {ops : F2qOps q}
    {qMat : Fin n → Fin n → Fin q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    [CharP (F2qCarrier ops) 2] (v : Fin n → Fin q) :
    (toChar2QuadSpace ops qMat h hF).Q (fun i => ⟨v i⟩) = 1 ↔ evalQuadF2q ops qMat v = ops.one := by
  have ho : (1 : F2qCarrier ops) = ⟨ops.one⟩ := by subst hF; rfl
  simp [toChar2QuadSpace, ho, F2qCarrier.ext_iff]

theorem toChar2QuadSpace_B_eq_zero_iff {n q : ℕ} {ops : F2qOps q}
    {qMat : Fin n → Fin n → Fin q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    [CharP (F2qCarrier ops) 2] (u v : Fin n → Fin q) :
    (toChar2QuadSpace ops qMat h hF).B (fun i => ⟨u i⟩) (fun i => ⟨v i⟩) = 0 ↔
      evalPolarF2q ops qMat u v = ops.zero := by
  have hz : (0 : F2qCarrier ops) = ⟨ops.zero⟩ := by subst hF; rfl
  simp [toChar2QuadSpace, hz, F2qCarrier.ext_iff]

theorem projEqB_iff {n q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (u v : Fin n → Fin q) :
    projEqB ops u v = true ↔
      ∃ c : F2qCarrier ops, c ≠ 0 ∧ (fun i => (⟨u i⟩ : F2qCarrier ops)) = c • (fun i => ⟨v i⟩) := by
  unfold projEqB projNormVec
  have hz : (0 : F2qCarrier ops) = ⟨ops.zero⟩ := f2q_zero_def h hF
  have hfind_none : ∀ x : Fin n → Fin q,
      ((List.finRange n).find? fun i => decide (x i ≠ ops.zero)) = none ↔
        (fun i => (⟨x i⟩ : F2qCarrier ops)) = 0 := by
    intro x
    constructor
    · intro hfn
      funext i
      have h1 := List.find?_eq_none.1 hfn i (List.mem_finRange i)
      simp only [decide_eq_true_eq, not_not] at h1
      exact F2qCarrier.ext (h1.trans (congrArg F2qCarrier.val hz.symm))
    · intro hx0
      rw [List.find?_eq_none]
      intro i _ hdec
      have hxi : x i = ops.zero := congrArg F2qCarrier.val ((congrFun hx0 i).trans hz)
      exact (of_decide_eq_true hdec) hxi
  have hinvSafe : ∀ a : Fin q,
      (F2qCarrier.mk (invSafe ops a) : F2qCarrier ops) = (F2qCarrier.mk a : F2qCarrier ops)⁻¹ := by
    intro a
    have hinv_all : a = ops.zero ∨ ops.mul a (ops.inv a) = ops.one := by
      unfold checkF2qOps at h
      simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      exact h a (List.mem_finRange a)
    rw [f2q_inv_def h hF]
    refine F2qCarrier.ext ?_
    unfold invSafe
    by_cases ha : a = ops.zero
    · simp [ha]
    · simp [ha, hinv_all.resolve_left ha]
  have hnorm : ∀ x : Fin n → Fin q,
      (fun i => (⟨projNormVec ops x i⟩ : F2qCarrier ops)) =
        match (List.finRange n).find? fun i => decide (x i ≠ ops.zero) with
        | none => (0 : Fin n → F2qCarrier ops)
        | some i0 => (F2qCarrier.mk (x i0) : F2qCarrier ops)⁻¹ • (fun i => (⟨x i⟩ : F2qCarrier ops)) := by
    intro x
    funext i
    dsimp only [projNormVec]
    cases hf : (List.finRange n).find? fun i => decide (x i ≠ ops.zero) with
    | none =>
      exact congrFun ((hfind_none x).1 hf) i
    | some i0 =>
      have hi := hinvSafe (x i0)
      change (F2qCarrier.mk (ops.mul (invSafe ops (x i0)) (x i)) : F2qCarrier ops) =
        (F2qCarrier.mk (x i0) : F2qCarrier ops)⁻¹ * ⟨x i⟩
      rw [← f2q_mul_def h hF, hi]
  constructor
  · intro hp
    have heq : (fun i => (⟨projNormVec ops u i⟩ : F2qCarrier ops)) =
        (fun i => (⟨projNormVec ops v i⟩ : F2qCarrier ops)) := by
      funext i; exact F2qCarrier.ext (congrFun (of_decide_eq_true hp) i)
    rw [hnorm u, hnorm v] at heq
    have hz : (0 : F2qCarrier ops) = ⟨ops.zero⟩ := by subst hF; rfl
    cases hfu : (List.finRange n).find? fun i => decide (u i ≠ ops.zero) with
    | none =>
      cases hfv : (List.finRange n).find? fun i => decide (v i ≠ ops.zero) with
      | none =>
        refine ⟨1, one_ne_zero, ?_⟩
        rw [(hfind_none u).1 hfu, (hfind_none v).1 hfv, smul_zero]
      | some j0 =>
        rw [hfu, hfv] at heq
        have hj0_ne : (F2qCarrier.mk (v j0) : F2qCarrier ops) ≠ 0 := fun h0 =>
          of_decide_eq_true (List.find?_some (p := fun i => decide (v i ≠ ops.zero)) hfv)
            (congrArg F2qCarrier.val (h0.trans hz))
        have h0_j0 : ((F2qCarrier.mk (v j0) : F2qCarrier ops)⁻¹ •
            (fun i => (⟨v i⟩ : F2qCarrier ops))) j0 = 0 := congrFun heq.symm j0
        simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hj0_ne] at h0_j0
        exact absurd h0_j0 one_ne_zero
    | some i0 =>
      cases hfv : (List.finRange n).find? fun i => decide (v i ≠ ops.zero) with
      | none =>
        rw [hfu, hfv] at heq
        have hi0_ne : (F2qCarrier.mk (u i0) : F2qCarrier ops) ≠ 0 := fun h0 =>
          of_decide_eq_true (List.find?_some (p := fun i => decide (u i ≠ ops.zero)) hfu)
            (congrArg F2qCarrier.val (h0.trans hz))
        have h0_i0 : ((F2qCarrier.mk (u i0) : F2qCarrier ops)⁻¹ •
            (fun i => (⟨u i⟩ : F2qCarrier ops))) i0 = 0 := congrFun heq i0
        simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi0_ne] at h0_i0
        exact absurd h0_i0 one_ne_zero
      | some j0 =>
        rw [hfu, hfv] at heq
        dsimp only at heq
        have hi0_ne : (F2qCarrier.mk (u i0) : F2qCarrier ops) ≠ 0 := fun h0 =>
          of_decide_eq_true (List.find?_some (p := fun i => decide (u i ≠ ops.zero)) hfu)
            (congrArg F2qCarrier.val (h0.trans hz))
        have hj0_ne : (F2qCarrier.mk (v j0) : F2qCarrier ops) ≠ 0 := fun h0 =>
          of_decide_eq_true (List.find?_some (p := fun i => decide (v i ≠ ops.zero)) hfv)
            (congrArg F2qCarrier.val (h0.trans hz))
        refine ⟨F2qCarrier.mk (u i0) * (F2qCarrier.mk (v j0))⁻¹, mul_ne_zero hi0_ne (inv_ne_zero hj0_ne), ?_⟩
        calc (fun i => (⟨u i⟩ : F2qCarrier ops))
            = F2qCarrier.mk (u i0) • ((F2qCarrier.mk (u i0) : F2qCarrier ops)⁻¹ •
                (fun i => (⟨u i⟩ : F2qCarrier ops))) := by
              rw [smul_smul, mul_inv_cancel₀ hi0_ne, one_smul]
          _ = F2qCarrier.mk (u i0) • ((F2qCarrier.mk (v j0) : F2qCarrier ops)⁻¹ •
                (fun i => (⟨v i⟩ : F2qCarrier ops))) := by rw [heq]
          _ = (F2qCarrier.mk (u i0) * (F2qCarrier.mk (v j0))⁻¹) •
                (fun i => (⟨v i⟩ : F2qCarrier ops)) := by rw [smul_smul]
  · rintro ⟨c, hc, huv⟩
    simp only [projEqB, decide_eq_true_eq]
    have hz : (0 : F2qCarrier ops) = ⟨ops.zero⟩ := by subst hF; rfl
    have hnorm_eq : (fun i => (⟨projNormVec ops u i⟩ : F2qCarrier ops)) =
        (fun i => (⟨projNormVec ops v i⟩ : F2qCarrier ops)) := by
      rw [hnorm u, hnorm v]
      cases hfv : (List.finRange n).find? fun i => decide (v i ≠ ops.zero) with
      | none =>
        have hv0 := (hfind_none v).1 hfv
        have hu0 : (fun i => (⟨u i⟩ : F2qCarrier ops)) = 0 := by rw [huv, hv0, smul_zero]
        rw [(hfind_none u).2 hu0]
      | some j0 =>
        have hfu_eq : (List.finRange n).find? (fun i => decide (u i ≠ ops.zero)) = some j0 := by
          have hpred : ∀ i, decide (u i ≠ ops.zero) = decide (v i ≠ ops.zero) := fun i => by
            have hui : (⟨u i⟩ : F2qCarrier ops) = c * ⟨v i⟩ := congrFun huv i
            have : u i = ops.zero ↔ v i = ops.zero := by
              constructor
              · intro hu0
                have h0 : c * (⟨v i⟩ : F2qCarrier ops) = 0 := by
                  rw [← hui]
                  exact F2qCarrier.ext (hu0.trans (congrArg F2qCarrier.val hz.symm))
                exact congrArg F2qCarrier.val (((mul_eq_zero.1 h0).resolve_left hc).trans hz)
              · intro hv0
                have hv0' : (⟨v i⟩ : F2qCarrier ops) = 0 := F2qCarrier.ext (hv0.trans (congrArg F2qCarrier.val hz.symm))
                exact congrArg F2qCarrier.val ((hui.trans (by rw [hv0', mul_zero])).trans hz)
            simp [this]
          simp_rw [hpred]
          exact hfv
        rw [hfu_eq, huv]
        dsimp only
        have hvj0 : (⟨v j0⟩ : F2qCarrier ops) ≠ 0 := fun h0 =>
          of_decide_eq_true (List.find?_some (p := fun i => decide (v i ≠ ops.zero)) hfv)
            (congrArg F2qCarrier.val (h0.trans hz))
        have huj0 : (⟨u j0⟩ : F2qCarrier ops) = c * ⟨v j0⟩ := congrFun huv j0
        rw [show F2qCarrier.mk (u j0) = c * F2qCarrier.mk (v j0) from huj0]
        rw [_root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    funext i
    exact congrArg F2qCarrier.val (congrFun hnorm_eq i)

end CarrierAndQuad

/-! ## 2. Witt Decomposition and Singular/Norm-One Counting -/

section WittDecomp

def restrictQuadSpace {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (qs : Char2QuadSpace F V) (W : Submodule F V) : Char2QuadSpace F W where
  Q x := qs.Q x.1
  B x y := qs.B x.1 y.1
  polar x y := qs.polar x.1 y.1
  Q_smul a x := qs.Q_smul a x.1
  B_add_left x y z := qs.B_add_left x.1 y.1 z.1
  B_smul_left a x y := qs.B_smul_left a x.1 y.1
  B_symm x y := qs.B_symm x.1 y.1

private theorem exists_singular_nonzero_of_finrank_ge_three {F V : Type*}
    [Field F] [CharP F 2] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (qs : Char2QuadSpace F V) (hdim : 3 ≤ Module.finrank F V) :
    ∃ e : V, e ≠ 0 ∧ qs.Q e = 0 := by
  let b := Module.finBasis F V
  let i0 : Fin (Module.finrank F V) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank F V) := ⟨1, by omega⟩
  let i2 : Fin (Module.finrank F V) := ⟨2, by omega⟩
  let v1 := b i0
  let v2 := b i1
  let v3 := b i2
  by_cases h1 : qs.Q v1 = 0
  · exact ⟨v1, b.ne_zero _, h1⟩
  by_cases h2 : qs.Q v2 = 0
  · exact ⟨v2, b.ne_zero _, h2⟩
  by_cases h3 : qs.Q v3 = 0
  · exact ⟨v3, b.ne_zero _, h3⟩
  have hlin12 : LinearIndependent F ![v1, v2] := by
    have hinj : Function.Injective ![i0, i1] := by
      intro a c hac; fin_cases a <;> fin_cases c
      · rfl
      · exfalso; have := congrArg Fin.val hac; simp [i0, i1] at this
      · exfalso; have := congrArg Fin.val hac; simp [i0, i1] at this
      · rfl
    convert b.linearIndependent.comp ![i0, i1] hinj
    ext k; fin_cases k <;> rfl
  have makeZero : ∀ u w : V, LinearIndependent F ![u, w] → qs.Q u ≠ 0 → qs.B u w = 0 →
      ∃ e : V, e ≠ 0 ∧ qs.Q e = 0 := by
    intro u w hli hu hB
    obtain ⟨a, ha⟩ := (sq_bijective_char2 (F := F)).2 (qs.Q w * (qs.Q u)⁻¹)
    dsimp only at ha
    refine ⟨a • u + w, ?_, ?_⟩
    · intro h0
      have hli' := Fintype.linearIndependent_iff.1 hli ![a, 1]
      have hc : ∑ i : Fin 2, (![a, 1] i) • (![u, w] i) = 0 := by
        simpa [Fin.sum_univ_two] using h0
      have h10 := hli' hc 1
      simp at h10
    · rw [qs.polar, qs.Q_smul, qs.B_smul_left, hB, mul_zero, add_zero, ha,
        mul_assoc, inv_mul_cancel₀ hu, mul_one, CharTwo.add_self_eq_zero]
  by_cases hB12 : qs.B v1 v2 = 0
  · exact makeZero v1 v2 hlin12 h1 hB12
  · let w := v3 + (qs.B v1 v3 * (qs.B v1 v2)⁻¹) • v2
    have hwB : qs.B v1 w = 0 := by
      rw [qs.B_add_right, qs.B_smul_right, mul_assoc, inv_mul_cancel₀ hB12, mul_one,
        CharTwo.add_self_eq_zero]
    have hlin1w : LinearIndependent F ![v1, w] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g 0 • v1 + (g 1 * (qs.B v1 v3 * (qs.B v1 v2)⁻¹)) • v2 + g 1 • v3 = 0 := by
        calc g 0 • v1 + (g 1 * (qs.B v1 v3 * (qs.B v1 v2)⁻¹)) • v2 + g 1 • v3
            = g 0 • v1 + g 1 • (v3 + (qs.B v1 v3 * (qs.B v1 v2)⁻¹) • v2) := by
              rw [smul_add, smul_smul]; abel
          _ = ∑ i : Fin 2, g i • ![v1, w] i := by simp [Fin.sum_univ_two, w]
          _ = 0 := hg
      have h123 : LinearIndependent F ![v1, v2, v3] := by
        have hinj : Function.Injective ![i0, i1, i2] := by
          intro a c hac
          have hval : (![i0, i1, i2] a).1 = (![i0, i1, i2] c).1 := congrArg Fin.val hac
          fin_cases a <;> fin_cases c <;> simp_all [i0, i1, i2]
        convert b.linearIndependent.comp ![i0, i1, i2] hinj
        ext k; fin_cases k <;> rfl
      have hcoeff := Fintype.linearIndependent_iff.1 h123
        ![g 0, g 1 * (qs.B v1 v3 * (qs.B v1 v2)⁻¹), g 1] (by simpa [Fin.sum_univ_three] using hg')
      intro i; fin_cases i
      · exact hcoeff 0
      · exact hcoeff 2
    exact makeZero v1 w hlin1w h1 hwB

theorem complete_hyperbolic_pair {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (qs : Char2QuadSpace F V)
    (hB : ∀ u, (∀ v, qs.B u v = 0) → u = 0) {e : V} (he_ne : e ≠ 0) (heQ : qs.Q e = 0) :
    ∃ f : V, qs.Q f = 0 ∧ qs.B e f = 1 := by
  have hne : ¬ ∀ v, qs.B e v = 0 := fun h => he_ne (hB e h)
  push Not at hne
  obtain ⟨g, hg⟩ := hne
  let g1 := (qs.B e g)⁻¹ • g
  have hg1 : qs.B e g1 = 1 := by
    rw [qs.B_smul_right, inv_mul_cancel₀ hg]
  refine ⟨g1 + qs.Q g1 • e, ?_, ?_⟩
  · rw [qs.polar, qs.Q_smul (qs.Q g1) e, heQ, mul_zero, add_zero, qs.B_smul_right (qs.Q g1) g1 e,
      qs.B_symm g1 e, hg1, mul_one, CharTwo.add_self_eq_zero]
  · rw [qs.B_add_right, qs.B_smul_right (qs.Q g1) e e, qs.B_self, mul_zero, add_zero, hg1]

def perpSubmodule {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (qs : Char2QuadSpace F V) (e f : V) : Submodule F V where
  carrier := {v | qs.B e v = 0 ∧ qs.B f v = 0}
  zero_mem' := ⟨by simpa using qs.B_smul_right 0 e 0, by simpa using qs.B_smul_right 0 f 0⟩
  add_mem' := fun hx hy => ⟨by rw [qs.B_add_right, hx.1, hy.1, add_zero],
    by rw [qs.B_add_right, hx.2, hy.2, add_zero]⟩
  smul_mem' := fun a x hx => ⟨by rw [qs.B_smul_right, hx.1, mul_zero],
    by rw [qs.B_smul_right, hx.2, mul_zero]⟩

def hyperbolicSplitEquiv {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (qs : Char2QuadSpace F V) (e f : V)
    (_heQ : qs.Q e = 0) (_hfQ : qs.Q f = 0) (hef : qs.B e f = 1) :
    V ≃ₗ[F] (F × F) × perpSubmodule qs e f where
  toFun v :=
    ((qs.B v f, qs.B v e), ⟨v + qs.B v f • e + qs.B v e • f,
      ⟨by rw [qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right, qs.B_self,
           mul_zero, add_zero, hef, mul_one, qs.B_symm e v, CharTwo.add_self_eq_zero],
       by rw [qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
           qs.B_symm f e, hef, mul_one, qs.B_self, mul_zero, add_zero,
           qs.B_symm f v, CharTwo.add_self_eq_zero]⟩⟩)
  invFun p := p.1.1 • e + p.1.2 • f + p.2.1
  map_add' u v := by
    refine Prod.ext (Prod.ext (qs.B_add_left _ _ _) (qs.B_add_left _ _ _)) (Subtype.ext ?_)
    simp only [Prod.snd_add, Submodule.coe_add, qs.B_add_left, add_smul]
    abel
  map_smul' a v := by
    refine Prod.ext (Prod.ext (qs.B_smul_left _ _ _) (qs.B_smul_left _ _ _)) (Subtype.ext ?_)
    simp only [RingHom.id_apply, Prod.smul_snd, SetLike.val_smul, qs.B_smul_left, smul_add, smul_smul]
  left_inv v := by
    change qs.B v f • e + qs.B v e • f + (v + qs.B v f • e + qs.B v e • f) = v
    calc qs.B v f • e + qs.B v e • f + (v + qs.B v f • e + qs.B v e • f)
        = v + (qs.B v f • e + qs.B v f • e) + (qs.B v e • f + qs.B v e • f) := by abel
      _ = v + (qs.B v f + qs.B v f) • e + (qs.B v e + qs.B v e) • f := by rw [← add_smul, ← add_smul]
      _ = v := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_smul, zero_smul, add_zero, add_zero]
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨v', hv'⟩⟩
    have hv'e : qs.B v' e = 0 := by rw [qs.B_symm]; exact hv'.1
    have hv'f : qs.B v' f = 0 := by rw [qs.B_symm]; exact hv'.2
    have hBf : qs.B (a • e + b • f + v') f = a := by
      rw [qs.B_add_left, qs.B_add_left, qs.B_smul_left, qs.B_smul_left, hef, qs.B_self, hv'f]
      simp
    have hBe : qs.B (a • e + b • f + v') e = b := by
      rw [qs.B_add_left, qs.B_add_left, qs.B_smul_left, qs.B_smul_left, qs.B_self,
        qs.B_symm f e, hef, hv'e]
      simp
    refine Prod.ext (Prod.ext hBf hBe) (Subtype.ext ?_)
    change a • e + b • f + v' + qs.B (a • e + b • f + v') f • e +
      qs.B (a • e + b • f + v') e • f = v'
    rw [hBf, hBe]
    calc a • e + b • f + v' + a • e + b • f
        = v' + (a + a) • e + (b + b) • f := by rw [add_smul, add_smul]; abel
      _ = v' := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_smul, zero_smul, add_zero, add_zero]

theorem hyperbolicSplitEquiv_Q {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (qs : Char2QuadSpace F V) (e f : V)
    (heQ : qs.Q e = 0) (hfQ : qs.Q f = 0) (hef : qs.B e f = 1)
    (a b : F) (v' : perpSubmodule qs e f) :
    qs.Q (a • e + b • f + v'.1) = a * b + qs.Q v'.1 := by
  have hv'e : qs.B e v'.1 = 0 := v'.2.1
  have hv'f : qs.B f v'.1 = 0 := v'.2.2
  rw [qs.polar, qs.polar, qs.Q_smul, qs.Q_smul, heQ, hfQ, mul_zero, mul_zero, zero_add,
    qs.B_smul_left, qs.B_smul_right, hef, mul_one, zero_add,
    qs.B_add_left, qs.B_smul_left, qs.B_smul_left, hv'e, hv'f, mul_zero, mul_zero, add_zero, add_zero]

theorem perpSubmodule_nondeg {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (qs : Char2QuadSpace F V)
    (hB : ∀ u, (∀ v, qs.B u v = 0) → u = 0) (e f : V)
    (heQ : qs.Q e = 0) (hfQ : qs.Q f = 0) (hef : qs.B e f = 1) :
    ∀ u : perpSubmodule qs e f, (∀ v : perpSubmodule qs e f, (restrictQuadSpace qs _).B u v = 0) → u = 0 := by
  intro u hu
  ext
  refine hB u.1 fun v => ?_
  let split := hyperbolicSplitEquiv qs e f heQ hfQ hef
  have hv : v = qs.B v f • e + qs.B v e • f + (split v).2.1 := (split.left_inv v).symm
  rw [hv, qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
    qs.B_symm u.1 e, u.2.1, qs.B_symm u.1 f, u.2.2, mul_zero, mul_zero, zero_add, zero_add]
  exact hu (split v).2

/-- Standard Witt quadratic form `∑ᵢ xᵢ yᵢ + Q_ε(z₀, z₁)` on `(Fin (m - 1) → F × F) × (F × F)`. -/
def stdWittQuad {F : Type*} [Field F] (m : ℕ) (ε : ℤ) (c₀ : F)
    (p : (Fin (m - 1) → F × F) × (F × F)) : F :=
  (∑ i : Fin (m - 1), (p.1 i).1 * (p.1 i).2) +
    if ε = 1 then p.2.1 * p.2.2 else p.2.1 ^ 2 + p.2.1 * p.2.2 + c₀ * p.2.2 ^ 2

private theorem card_mul_eq_zero {F : Type*} [Field F] [Fintype F] :
    Fintype.card {p : F × F // p.1 * p.2 = 0} = 2 * Fintype.card F - 1 := by
  have heq : {p : F × F // p.1 * p.2 = 0} ≃
      (Unit ⊕ ({a : F // a ≠ 0} ⊕ {b : F // b ≠ 0})) :=
    { toFun := fun ⟨⟨a, b⟩, _⟩ =>
        if ha : a = 0 then if hb : b = 0 then .inl () else .inr (.inr ⟨b, hb⟩)
        else .inr (.inl ⟨a, ha⟩)
      invFun := fun x => match x with
        | .inl () => ⟨(0, 0), by simp⟩
        | .inr (.inl ⟨a, _⟩) => ⟨(a, 0), by simp⟩
        | .inr (.inr ⟨b, _⟩) => ⟨(0, b), by simp⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        by_cases ha : a = 0
        · by_cases hb : b = 0 <;> simp [ha, hb]
        · have hb : b = 0 := (mul_eq_zero.1 hab).resolve_left ha
          simp [ha, hb]
      right_inv := fun x => by
        rcases x with ⟨⟩ | ⟨⟨a, ha⟩ | ⟨b, hb⟩⟩ <;> simp [*] }
  rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
  have hne : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
    simpa using Fintype.card_subtype_compl (fun a : F => a = 0)
  rw [hne]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

private theorem card_mul_eq_ne_zero {F : Type*} [Field F] [Fintype F] {c : F} (hc : c ≠ 0) :
    Fintype.card {p : F × F // p.1 * p.2 = c} = Fintype.card F - 1 := by
  have heq : {p : F × F // p.1 * p.2 = c} ≃ {a : F // a ≠ 0} :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ => ⟨a, fun h => hc (by rw [h, zero_mul] at hab; exact hab.symm)⟩
      invFun := fun ⟨a, ha⟩ => ⟨(a, c / a), by field_simp [ha]⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        have ha : a ≠ 0 := fun h => hc (by rw [h, zero_mul] at hab; exact hab.symm)
        refine Subtype.ext (Prod.ext rfl ?_)
        change c / a = b
        exact (div_eq_iff ha).2 (by rw [mul_comm]; exact hab.symm)
      right_inv := fun ⟨a, _⟩ => rfl }
  rw [Fintype.card_congr heq]
  simpa using Fintype.card_subtype_compl (fun a : F => a = 0)

private theorem card_hyp_add_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Fintype V] (Q' : V → F) (c : F) :
    Fintype.card {p : (F × F) × V // p.1.1 * p.1.2 + Q' p.2 = c} =
      (Fintype.card F - 1) * Fintype.card V +
        Fintype.card F * Fintype.card {v : V // Q' v = c} := by
  have hfiber : Fintype.card {p : (F × F) × V // p.1.1 * p.1.2 + Q' p.2 = c} =
      ∑ v : V, Fintype.card {ab : F × F // ab.1 * ab.2 = c - Q' v} := by
    have heq : {p : (F × F) × V // p.1.1 * p.1.2 + Q' p.2 = c} ≃
        Σ v : V, {ab : F × F // ab.1 * ab.2 = c - Q' v} :=
      { toFun := fun ⟨⟨ab, v⟩, h⟩ => ⟨v, ⟨ab, eq_sub_of_add_eq h⟩⟩
        invFun := fun ⟨v, ⟨ab, h⟩⟩ => ⟨(ab, v), add_eq_of_eq_sub h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
  rw [hfiber]
  have hterm : ∀ v : V, Fintype.card {ab : F × F // ab.1 * ab.2 = c - Q' v} =
      (Fintype.card F - 1) + if Q' v = c then Fintype.card F else 0 := fun v => by
    by_cases hv : Q' v = c
    · have h0 : c - Q' v = 0 := sub_eq_zero.2 hv.symm
      rw [h0, card_mul_eq_zero, if_pos hv]
      have : 1 ≤ Fintype.card F := Fintype.card_pos
      omega
    · have hne : c - Q' v ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
      rw [card_mul_eq_ne_zero hne, if_neg hv, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm (Fintype.card V)]
  congr 1
  have hcount : (∑ v : V, if Q' v = c then Fintype.card F else 0) =
      Fintype.card F * Fintype.card {v : V // Q' v = c} := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm, Fintype.card_subtype]
  exact hcount

/-- Every nondegenerate `Char2QuadSpace` of `finrank = 2 * m` (`1 ≤ m`) over a finite char-2 field
admits a Witt decomposition `H^{m - 1} ⊕ P_{ε'}` (`ε' ∈ {1, -1}`), with exact singular-vector count
`q^{2m - 1} + ε' (q - 1) q^{m - 1}`. -/
theorem witt_decomp_exists {F V : Type*} [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    (qs : Char2QuadSpace F V) (hB : ∀ u, (∀ v, qs.B u v = 0) → u = 0)
    (m : ℕ) (hm : 1 ≤ m) (hdim : Module.finrank F V = 2 * m) :
    ∃ (ε' : ℤ) (c₀ : F) (eWitt : V ≃ₗ[F] (Fin (m - 1) → F × F) × (F × F)),
      (ε' = 1 ∨ ε' = -1) ∧
      (ε' = -1 → ∀ t : F, t ^ 2 + t + c₀ ≠ 0) ∧
      (∀ v : V, qs.Q v = stdWittQuad m ε' c₀ (eWitt v)) ∧
      ((Fintype.card {v : V // qs.Q v = 0} : ℤ) =
        (Fintype.card F : ℤ) ^ (2 * m - 1) + ε' * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (m - 1)) := by
  induction m generalizing V with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hdim2 : Module.finrank F V = 2 := by simpa using hdim
      by_cases hsing : ∃ e : V, e ≠ 0 ∧ qs.Q e = 0
      · obtain ⟨e, he_ne, heQ⟩ := hsing
        obtain ⟨f, hfQ, hef⟩ := complete_hyperbolic_pair qs hB he_ne heQ
        let split := hyperbolicSplitEquiv qs e f heQ hfQ hef
        have hperp_dim : Module.finrank F (perpSubmodule qs e f) = 0 := by
          have hcard := LinearEquiv.finrank_eq split
          rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim2] at hcard
          omega
        have hperp_sub : ∀ x : perpSubmodule qs e f, x = 0 := fun x => by
          have hbot := Submodule.finrank_eq_zero.1 hperp_dim
          have hmem : (x : V) ∈ (⊥ : Submodule F V) := hbot ▸ x.2
          exact Subtype.ext ((Submodule.mem_bot F).1 hmem)
        let e0 : ((Fin 0 → F × F) × (F × F)) ≃ₗ[F] ((F × F) × perpSubmodule qs e f) :=
          { toFun := fun p => (p.2, 0)
            invFun := fun q => (Fin.elim0, q.1)
            map_add' := fun _ _ => Prod.ext rfl (by simp)
            map_smul' := fun _ _ => Prod.ext rfl (by simp)
            left_inv := fun p => Prod.ext (funext fun i => Fin.elim0 i) rfl
            right_inv := fun q => Prod.ext rfl (hperp_sub q.2).symm }
        let eWitt : V ≃ₗ[F] (Fin 0 → F × F) × (F × F) := split.trans e0.symm
        refine ⟨1, 0, eWitt, Or.inl rfl, fun h => by omega, fun v => ?_, ?_⟩
        · have hv : v = split.symm (split v) := (split.left_inv v).symm
          have hQ := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef (split v).1.1 (split v).1.2 (split v).2
          have hv0 : (split v).2 = 0 := hperp_sub _
          have hQ0 : qs.Q ((split v).2.1) = 0 := by
            rw [hv0]; simp only [ZeroMemClass.coe_zero]
            simpa using qs.Q_smul 0 0
          change qs.Q v = (∑ i : Fin 0, _) + ((split v).1.1 * (split v).1.2)
          rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
          calc qs.Q v = qs.Q ((split v).1.1 • e + (split v).1.2 • f + (split v).2.1) := congrArg qs.Q hv
            _ = (split v).1.1 * (split v).1.2 + qs.Q ((split v).2.1) := hQ
            _ = (split v).1.1 * (split v).1.2 := by rw [hQ0, add_zero]
        · have heq : {v : V // qs.Q v = 0} ≃ {ab : F × F // ab.1 * ab.2 = 0} :=
            { toFun := fun ⟨v, hv⟩ => ⟨(split v).1, by
                have hQ := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef (split v).1.1 (split v).1.2 (split v).2
                have hv0 : (split v).2 = 0 := hperp_sub _
                have hQ0 : qs.Q ((split v).2.1) = 0 := by rw [hv0]; simpa using qs.Q_smul 0 0
                have hv' : v = (split v).1.1 • e + (split v).1.2 • f + (split v).2.1 :=
                  (split.left_inv v).symm
                rw [hv', hQ, hQ0, add_zero] at hv; exact hv⟩
              invFun := fun ⟨ab, hab⟩ => ⟨split.symm (ab, 0), by
                have hsymm : split.symm (ab, 0) = ab.1 • e + ab.2 • f + (0 : perpSubmodule qs e f).1 := rfl
                rw [hsymm, hyperbolicSplitEquiv_Q qs e f heQ hfQ hef, ZeroMemClass.coe_zero,
                  show qs.Q 0 = 0 from by simpa using qs.Q_smul 0 0, add_zero, hab]⟩
              left_inv := fun ⟨v, _⟩ => Subtype.ext (by
                dsimp only
                have hv0 : (split v).2 = 0 := hperp_sub _
                have hsp : ((split v).1, (0 : perpSubmodule qs e f)) = split v :=
                  Prod.ext rfl hv0.symm
                rw [hsp]; exact split.left_inv v)
              right_inv := fun ⟨ab, _⟩ => Subtype.ext (congrArg Prod.fst (split.right_inv (ab, 0))) }
          rw [Fintype.card_congr heq, card_mul_eq_zero]
          have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          simp; ring
      · push Not at hsing
        let b := Module.finBasis F V
        let u0 := b ⟨0, by omega⟩
        have hu0_ne : u0 ≠ 0 := b.ne_zero _
        have hu0_Q : qs.Q u0 ≠ 0 := hsing u0 hu0_ne
        obtain ⟨a, ha⟩ := (sq_bijective_char2 (F := F)).2 (qs.Q u0)⁻¹
        dsimp only at ha
        let e1 := a • u0
        have he1_ne : e1 ≠ 0 := fun h0 => hu0_ne (by
          have ha0 : a ≠ 0 := fun ha' => by rw [ha', zero_pow (by decide)] at ha; exact inv_ne_zero hu0_Q ha.symm
          exact (smul_eq_zero.1 h0).resolve_left ha0)
        have he1Q : qs.Q e1 = 1 := by
          rw [qs.Q_smul, ha, inv_mul_cancel₀ hu0_Q]
        have he1B : ¬ ∀ v, qs.B e1 v = 0 := fun h => he1_ne (hB e1 h)
        push Not at he1B
        obtain ⟨g, hg⟩ := he1B
        let f1 := (qs.B e1 g)⁻¹ • g
        have hf1B : qs.B e1 f1 = 1 := by rw [qs.B_smul_right, inv_mul_cancel₀ hg]
        let c₀ := qs.Q f1
        have hlin : LinearIndependent F ![e1, f1] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have he := congrArg (qs.B e1) hc
          have hf := congrArg (qs.B f1) hc
          have hc0 : (c 0 • e1 + c 1 • f1) = ∑ i : Fin 2, c i • ![e1, f1] i := by
            simp [Fin.sum_univ_two]
          rw [← hc0] at he hf
          have hBe1 : qs.B e1 e1 = 0 := qs.B_self e1
          have hBf1 : qs.B f1 f1 = 0 := qs.B_self f1
          have hBe0 : qs.B e1 0 = 0 := by simpa using qs.B_smul_right 0 e1 0
          have hBf0 : qs.B f1 0 = 0 := by simpa using qs.B_smul_right 0 f1 0
          rw [qs.B_add_right, qs.B_smul_right (c 0), qs.B_smul_right (c 1), hBe1, hf1B,
            mul_zero, mul_one, zero_add, hBe0] at he
          rw [qs.B_add_right, qs.B_smul_right (c 0), qs.B_smul_right (c 1), qs.B_symm f1 e1, hf1B,
            hBf1, mul_one, mul_zero, add_zero, hBf0] at hf
          intro i; fin_cases i <;> [exact hf; exact he]
        let b2 : Module.Basis (Fin 2) F V := basisOfLinearIndependentOfCardEqFinrank hlin (by simp [hdim2])
        let e2 : V ≃ₗ[F] (Fin 0 → F × F) × (F × F) :=
          b2.repr.trans
            { toFun := fun l => (Fin.elim0, (l 0, l 1))
              invFun := fun p => Finsupp.equivFunOnFinite.symm ![p.2.1, p.2.2]
              map_add' := fun _ _ => Prod.ext (funext fun i => Fin.elim0 i) rfl
              map_smul' := fun _ _ => Prod.ext (funext fun i => Fin.elim0 i) rfl
              left_inv := fun l => by
                ext i; fin_cases i <;> simp [Finsupp.equivFunOnFinite]
              right_inv := fun p => Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext (by simp) (by simp)) }
        have hc₀_irred : ∀ t : F, t ^ 2 + t + c₀ ≠ 0 := fun t ht => by
          have hvec : t • e1 + f1 ≠ 0 := fun h0 => by
            have h1 := congrArg (qs.B e1) h0
            rw [qs.B_add_right, qs.B_smul_right, qs.B_self, mul_zero, zero_add, hf1B,
              show qs.B e1 0 = 0 from by simpa using qs.B_smul_right 0 e1 0] at h1
            exact one_ne_zero h1
          have hQ0 : qs.Q (t • e1 + f1) = 0 := by
            rw [qs.polar, qs.Q_smul, he1Q, mul_one, qs.B_smul_left, hf1B, mul_one]
            dsimp only [c₀] at ht
            linear_combination ht
          exact hsing _ hvec hQ0
        have hQ_eq : ∀ v : V, qs.Q v = stdWittQuad 1 (-1) c₀ (e2 v) := fun v => by
          have hv : v = (e2 v).2.1 • e1 + (e2 v).2.2 • f1 := by
            have hrep := b2.sum_repr v
            rw [Fin.sum_univ_two] at hrep
            simpa [e2, b2] using hrep.symm
          have h1 : qs.Q e1 = 1 := he1Q
          calc qs.Q v = qs.Q ((e2 v).2.1 • e1 + (e2 v).2.2 • f1) := congrArg qs.Q hv
            _ = (e2 v).2.1 ^ 2 * qs.Q e1 + (e2 v).2.2 ^ 2 * qs.Q f1 +
                  (e2 v).2.1 * (e2 v).2.2 * qs.B e1 f1 := by
                rw [qs.polar, qs.Q_smul ((e2 v).2.1) e1, qs.Q_smul ((e2 v).2.2) f1,
                  qs.B_smul_left, qs.B_smul_right]; ring
            _ = stdWittQuad 1 (-1) c₀ (e2 v) := by
                rw [h1, hf1B]; simp [stdWittQuad, c₀]; ring
        have hcard0 : Fintype.card {v : V // qs.Q v = 0} = 1 := by
          have heq : {v : V // qs.Q v = 0} ≃ Unit :=
            { toFun := fun _ => ()
              invFun := fun () => ⟨0, by simpa using qs.Q_smul 0 0⟩
              left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
                by_contra hne; exact hsing v (Ne.symm hne) hv)
              right_inv := fun () => rfl }
          rw [Fintype.card_congr heq, Fintype.card_unit]
        refine ⟨-1, c₀, e2, Or.inr rfl, fun _ => hc₀_irred, hQ_eq, ?_⟩
        rw [hcard0]
        simp
    | succ k' =>
      have hdim3 : 3 ≤ Module.finrank F V := by omega
      obtain ⟨e, he_ne, heQ⟩ := exists_singular_nonzero_of_finrank_ge_three qs hdim3
      obtain ⟨f, hfQ, hef⟩ := complete_hyperbolic_pair qs hB he_ne heQ
      let split := hyperbolicSplitEquiv qs e f heQ hfQ hef
      let V' := perpSubmodule qs e f
      let qs' := restrictQuadSpace qs V'
      have hB' := perpSubmodule_nondeg qs hB e f heQ hfQ hef
      have hdim' : Module.finrank F V' = 2 * (k' + 1) := by
        have hcard := LinearEquiv.finrank_eq split
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim] at hcard
        change 2 * (k' + 1 + 1) = 1 + 1 + Module.finrank F V' at hcard
        omega
      letI : Fintype V' := Subtype.fintype _
      obtain ⟨ε', c₀, eWitt', hε', hirred, hQ', hcard'⟩ := ih qs' hB' (by omega) hdim'
      let eWitt'' : V' ≃ₗ[F] (Fin k' → F × F) × (F × F) := eWitt'
      let prodEquiv : ((F × F) × ((Fin k' → F × F) × (F × F))) ≃ₗ[F]
          ((Fin (k' + 1) → F × F) × (F × F)) :=
        { toFun := fun p => (Fin.cons p.1 p.2.1, p.2.2)
          invFun := fun q => (q.1 0, (Fin.tail q.1, q.2))
          map_add' := fun a b => Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i) rfl
          map_smul' := fun c a => Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i) rfl
          left_inv := fun p => Prod.ext (by simp) (Prod.ext (by simp) rfl)
          right_inv := fun q => Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i) rfl }
      let eWitt : V ≃ₗ[F] (Fin (k' + 1) → F × F) × (F × F) :=
        (split.trans (LinearEquiv.prodCongr (LinearEquiv.refl F (F × F)) eWitt'')).trans prodEquiv
      refine ⟨ε', c₀, eWitt, hε', hirred, fun v => ?_, ?_⟩
      · have hv : v = (split v).1.1 • e + (split v).1.2 • f + (split v).2.1 := (split.left_inv v).symm
        calc qs.Q v = (split v).1.1 * (split v).1.2 + qs.Q ((split v).2.1) := by
              conv_lhs => rw [hv]; exact hyperbolicSplitEquiv_Q qs e f heQ hfQ hef _ _ _
          _ = (split v).1.1 * (split v).1.2 + stdWittQuad (k' + 1) ε' c₀ (eWitt' (split v).2) := by
              rw [← hQ' (split v).2]; rfl
          _ = stdWittQuad (k' + 2) ε' c₀ (eWitt v) := by
              simp [stdWittQuad, eWitt, prodEquiv, Fin.sum_univ_succ]; ring
      · have heq : {v : V // qs.Q v = 0} ≃ {p : (F × F) × V' // p.1.1 * p.1.2 + qs'.Q p.2 = 0} :=
          { toFun := fun ⟨v, hv⟩ => ⟨split v, by
              have hv' : v = (split v).1.1 • e + (split v).1.2 • f + (split v).2.1 := (split.left_inv v).symm
              rw [← hv]; conv_rhs => rw [hv']
              exact (hyperbolicSplitEquiv_Q qs e f heQ hfQ hef _ _ _).symm⟩
            invFun := fun ⟨p, hp⟩ => ⟨split.symm p, by
              change qs.Q (p.1.1 • e + p.1.2 • f + p.2.1) = 0
              rw [hyperbolicSplitEquiv_Q qs e f heQ hfQ hef]
              exact hp⟩
            left_inv := fun ⟨v, _⟩ => Subtype.ext (split.left_inv v)
            right_inv := fun ⟨p, _⟩ => Subtype.ext (split.right_inv p) }
        rw [Fintype.card_congr heq, card_hyp_add_eq]
        have hV'_card : Fintype.card V' = Fintype.card F ^ (2 * (k' + 1)) := by
          have := Module.card_eq_pow_finrank (K := F) (V := V')
          simpa [hdim'] using this
        rw [hV'_card]
        have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one,
          Nat.cast_pow, hcard']
        have hsub : 2 * (k' + 2) - 1 = 2 * (k' + 1) + 1 := by omega
        have hsub1 : (k' + 2) - 1 = k' + 1 := by omega
        have h2k : 2 * (k' + 1) = (2 * (k' + 1) - 1) + 1 := by omega
        have hk1 : k' + 1 = (k' + 1 - 1) + 1 := by omega
        rw [hsub, hsub1]
        have hp1 : (Fintype.card F : ℤ) ^ (2 * (k' + 1) + 1) =
            (Fintype.card F : ℤ) ^ (2 * (k' + 1)) * (Fintype.card F : ℤ) := pow_succ _ _
        have hp2 : (Fintype.card F : ℤ) ^ (2 * (k' + 1)) =
            (Fintype.card F : ℤ) ^ (2 * (k' + 1) - 1) * (Fintype.card F : ℤ) := by
          conv_lhs => rw [h2k, pow_succ]
        have hp3 : (Fintype.card F : ℤ) ^ (k' + 1) =
            (Fintype.card F : ℤ) ^ (k' + 1 - 1) * (Fintype.card F : ℤ) := by
          conv_lhs => rw [hk1, pow_succ]
        rw [hp1, hp2, hp3]
        ring

end WittDecomp

/-! ## 3. Canonical `ValidOrth2fQuad` / `ValidOrth2fGeomInput` & Hyperbolic Closure -/

section ValidInput

/-- Intrinsic geometric validity predicate for an `Orth2fGeomInput` (`m₀ ≥ 2`, even `q ≥ 2`,
`ε ∈ {1, -1}`, valid `F2qOps`, non-degenerate polar form `B`, exact singular vector count
`q^{2m₀-1} + ε(q - 1)q^{m₀-1}`, and canonical projective transversal `sReps`). -/
structure ValidOrth2fQuad (inp : Orth2fGeomInput) : Prop where
  hm_ge2 : 2 ≤ inp.m₀
  hq_ge2 : 2 ≤ inp.q
  hq_even : 2 ∣ inp.q
  hε : inp.ε = 1 ∨ inp.ε = -1
  hops : checkF2qOps inp.ops = true
  hB_nondeg : ∀ u : Fin (2 * inp.m₀) → F2qCarrier inp.ops,
    (∀ v : Fin (2 * inp.m₀) → F2qCarrier inp.ops,
      evalPolarF2q inp.ops inp.qMat (fun i => (u i).val) (fun i => (v i).val) = inp.ops.zero) →
    u = fun _ => ⟨inp.ops.zero⟩
  hsing_card : (Fintype.card {v : Fin (2 * inp.m₀) → Fin inp.q //
      evalQuadF2q inp.ops inp.qMat v = inp.ops.zero} : ℤ) =
    (inp.q : ℤ) ^ (2 * inp.m₀ - 1) + inp.ε * ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ (inp.m₀ - 1)
  hsReps_nodup : inp.sReps.Nodup
  hsReps_mem_nonzero : ∀ s ∈ inp.sReps, ∃ i, s i ≠ inp.ops.zero
  hsReps_mem_sing : ∀ s ∈ inp.sReps, evalQuadF2q inp.ops inp.qMat s = inp.ops.zero
  hsReps_pair_nonprop : ∀ i j : Fin inp.sReps.length, i ≠ j →
    projEqB inp.ops inp.sReps[i] inp.sReps[j] = false
  hsReps_complete : ∀ v : Fin (2 * inp.m₀) → Fin inp.q,
    (∃ i, v i ≠ inp.ops.zero) → evalQuadF2q inp.ops inp.qMat v = inp.ops.zero →
    ∃ s ∈ inp.sReps, projEqB inp.ops s v = true

/-- Full bridge geometric validity (`ValidOrth2fQuad` plus `3 ≤ m₀ ∨ (m₀ = 2 ∧ ε = 1)`). -/
structure ValidOrth2fGeomInput (inp : Orth2fGeomInput) : Prop extends ValidOrth2fQuad inp where
  hm_bridge : 3 ≤ inp.m₀ ∨ (inp.m₀ = 2 ∧ inp.ε = 1)

theorem ValidOrth2fQuad.witt_decomp {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] :
    ∃ (c₀ : F2qCarrier inp.ops)
      (eWitt : (Fin (2 * inp.m₀) → F2qCarrier inp.ops) ≃ₗ[F2qCarrier inp.ops]
        (Fin (inp.m₀ - 1) → F2qCarrier inp.ops × F2qCarrier inp.ops) ×
          (F2qCarrier inp.ops × F2qCarrier inp.ops)),
      (inp.ε = -1 → ∀ t : F2qCarrier inp.ops, t ^ 2 + t + c₀ ≠ 0) ∧
      (∀ v, (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q v =
        stdWittQuad inp.m₀ inp.ε c₀ (eWitt v)) := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := by subst hF; rfl
  have hB : ∀ u, (∀ v, qs.B u v = 0) → u = 0 := fun u hu => by
    have h0 := hv.hB_nondeg u fun v => congrArg F2qCarrier.val ((hu v).trans hz)
    funext i; rw [congrFun h0 i, ← hz]; rfl
  have hdim : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
      2 * inp.m₀ := by simp
  obtain ⟨ε', c₀, eWitt, _, hirred, hQ, hcard'⟩ :=
    witt_decomp_exists qs hB inp.m₀ (by have := hv.hm_ge2; omega) hdim
  have hcard_eq : Fintype.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 0} =
      Fintype.card {v : Fin (2 * inp.m₀) → Fin inp.q // evalQuadF2q inp.ops inp.qMat v = inp.ops.zero} :=
    Fintype.card_congr
      { toFun := fun ⟨v, hvQ⟩ => ⟨fun i => (v i).val,
          (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF (fun i => (v i).val)).1 hvQ⟩
        invFun := fun ⟨v, hvQ⟩ => ⟨fun i => ⟨v i⟩,
          (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF v).2 hvQ⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hcard_eqZ : (Fintype.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 0} : ℤ) =
      (inp.q : ℤ) ^ (2 * inp.m₀ - 1) + inp.ε * ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ (inp.m₀ - 1) := by
    simpa only [← hv.hsing_card] using congrArg (Nat.cast (R := ℤ)) hcard_eq
  rw [f2qCarrier_card] at hcard'
  have hcard_eqZ' : (Fintype.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 0} : ℤ) =
      (inp.q : ℤ) ^ (2 * inp.m₀ - 1) + ε' * ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ (inp.m₀ - 1) := by
    rw [← hcard']
    refine congrArg (Nat.cast (R := ℤ)) ?_
    congr 1
    exact Subsingleton.elim _ _
  have hε_eq : ε' = inp.ε := by
    have hq1 : (0 : ℤ) < ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ (inp.m₀ - 1) :=
      mul_pos (by have := hv.hq_ge2; omega) (pow_pos (by have := hv.hq_ge2; omega) _)
    have hdiff : (ε' - inp.ε) * (((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ (inp.m₀ - 1)) = 0 := by
      linarith [hcard_eqZ, hcard_eqZ']
    have h0 := (mul_eq_zero.1 hdiff).resolve_right hq1.ne'
    omega
  subst hε_eq
  exact ⟨c₀, eWitt, hirred, hQ⟩

/-- Singular projective point count: `inp.sReps.length = (orthSCard inp.m₀ inp.q inp.ε).toNat`. -/
theorem ValidOrth2fQuad.sReps_length_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) :
    (inp.sReps.length : ℤ) = orthSCard inp.m₀ inp.q inp.ε := by
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  haveI : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let S_nz := {v : Fin (2 * inp.m₀) → Fin inp.q //
    (∃ i, v i ≠ inp.ops.zero) ∧ evalQuadF2q inp.ops inp.qMat v = inp.ops.zero}
  have hcard_nz : (Fintype.card S_nz : ℤ) + 1 =
      (Fintype.card {v : Fin (2 * inp.m₀) → Fin inp.q // evalQuadF2q inp.ops inp.qMat v = inp.ops.zero} : ℤ) := by
    let v0 : Fin (2 * inp.m₀) → Fin inp.q := fun _ => inp.ops.zero
    have hv0_Q : evalQuadF2q inp.ops inp.qMat v0 = inp.ops.zero := evalQuadF2q_zero inp.ops inp.qMat
    have heq : {v : Fin (2 * inp.m₀) → Fin inp.q // evalQuadF2q inp.ops inp.qMat v = inp.ops.zero} ≃
        Unit ⊕ S_nz :=
      { toFun := fun ⟨v, hvQ⟩ =>
          if hnz : ∃ i, v i ≠ inp.ops.zero then .inr ⟨v, hnz, hvQ⟩ else .inl ()
        invFun := fun x => match x with
          | .inl () => ⟨v0, hv0_Q⟩
          | .inr ⟨v, _, hvQ⟩ => ⟨v, hvQ⟩
        left_inv := fun ⟨v, hvQ⟩ => by
          by_cases hnz : ∃ i, v i ≠ inp.ops.zero
          · simp [hnz]
          · simp only [hnz, ↓reduceDIte]
            refine Subtype.ext (funext fun i => ?_)
            by_contra hne; exact hnz ⟨i, fun hv0 => hne (by simp [v0, hv0])⟩
        right_inv := fun x => by
          rcases x with ⟨⟩ | ⟨v, hnz, hvQ⟩
          · have : ¬ ∃ i : Fin (2 * inp.m₀), v0 i ≠ inp.ops.zero := by simp [v0]
            simp [this]
          · simp [hnz] }
    rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_unit]
    omega
  let findIdx : S_nz → Fin inp.sReps.length := fun ⟨v, hnz, hvQ⟩ =>
    let hex : ∃ i : Fin inp.sReps.length, projEqB inp.ops inp.sReps[i] v = true := by
      obtain ⟨s, hs_mem, hs_eq⟩ := hv.hsReps_complete v hnz hvQ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs_mem
      exact ⟨⟨i, hi⟩, hs_eq⟩
    ((List.finRange inp.sReps.length).find? fun i => projEqB inp.ops inp.sReps[i] v).get
      (List.find?_isSome.2 (by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, List.mem_finRange i, hi⟩))
  have hfindIdx_spec : ∀ x : S_nz, projEqB inp.ops inp.sReps[findIdx x] x.1 = true := fun x =>
    have hmem : findIdx x ∈ (List.finRange inp.sReps.length).find?
        (fun i => projEqB inp.ops inp.sReps[i] x.1) := Option.get_mem _
    List.find?_some (p := fun i => projEqB inp.ops inp.sReps[i] x.1) (Option.mem_def.1 hmem)
  let nzC := {c : F2qCarrier inp.ops // c ≠ 0}
  have hcoeff_of : ∀ (u v : Fin (2 * inp.m₀) → Fin inp.q),
      (∃ i, u i ≠ inp.ops.zero) → projEqB inp.ops u v = true →
      {c : F2qCarrier inp.ops // c ≠ 0 ∧ (fun i => (⟨v i⟩ : F2qCarrier inp.ops)) = c • (fun i => ⟨u i⟩)} := by
    intro u v _ huv
    have hex : ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧
        (fun i => (⟨v i⟩ : F2qCarrier inp.ops)) = c • (fun i => ⟨u i⟩) := by
      obtain ⟨c, hc, hce⟩ := (projEqB_iff hv.hops rfl u v).1 huv
      refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      rw [hce, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  have huniq : ∀ (i j : Fin inp.sReps.length) (c d : F2qCarrier inp.ops),
      c ≠ 0 → d ≠ 0 →
      c • (fun k => (⟨inp.sReps[i] k⟩ : F2qCarrier inp.ops)) =
        d • (fun k => (⟨inp.sReps[j] k⟩ : F2qCarrier inp.ops)) →
      i = j ∧ c = d := by
    intro i j c d hc hd hcd
    have hij_prop : projEqB inp.ops inp.sReps[i] inp.sReps[j] = true := by
      rw [projEqB_iff hv.hops rfl]
      refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_⟩
      have hcalc : (fun k => (⟨inp.sReps[i] k⟩ : F2qCarrier inp.ops)) =
          (c⁻¹ * d) • (fun k => ⟨inp.sReps[j] k⟩) := by
        rw [← smul_smul, ← hcd, smul_smul, inv_mul_cancel₀ hc, one_smul]
      convert hcalc
    have hij : i = j := by
      by_contra hne
      have hf := hv.hsReps_pair_nonprop i j hne
      rw [hij_prop] at hf; simp at hf
    subst hij
    refine ⟨rfl, ?_⟩
    obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[i] (List.getElem_mem i.2)
    have hk0' : (⟨inp.sReps[i] k0⟩ : F2qCarrier inp.ops) ≠ 0 := fun h0 =>
      hk0 (congrArg F2qCarrier.val h0)
    have hck := congrFun hcd k0
    simp only [Pi.smul_apply, smul_eq_mul] at hck
    exact mul_right_cancel₀ hk0' hck
  have hinv_nz : ∀ (i : Fin inp.sReps.length) (c : F2qCarrier inp.ops), c ≠ 0 →
      ∃ k, (c * (⟨inp.sReps[i] k⟩ : F2qCarrier inp.ops)).val ≠ inp.ops.zero := by
    intro i c hc
    obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[i] (List.getElem_mem i.2)
    refine ⟨k0, fun h0 => ?_⟩
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := rfl
    have h0' : c * (⟨inp.sReps[i] k0⟩ : F2qCarrier inp.ops) = 0 :=
      F2qCarrier.ext (h0.trans (congrArg F2qCarrier.val hz.symm))
    exact hk0 (congrArg F2qCarrier.val ((mul_eq_zero.1 h0').resolve_left hc))
  have hinv_Q : ∀ (i : Fin inp.sReps.length) (c : F2qCarrier inp.ops),
      evalQuadF2q inp.ops inp.qMat (fun k => (c * (⟨inp.sReps[i] k⟩ : F2qCarrier inp.ops)).val) =
        inp.ops.zero := by
    intro i c
    rw [← toChar2QuadSpace_Q_eq_zero_iff hv.hops rfl]
    have hsmul : (fun k => (⟨(c * (⟨inp.sReps[i] k⟩ : F2qCarrier inp.ops)).val⟩ : F2qCarrier inp.ops)) =
        c • (fun k => ⟨inp.sReps[i] k⟩) := by ext k; rfl
    rw [hsmul, (toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).Q_smul,
      (toChar2QuadSpace_Q_eq_zero_iff hv.hops rfl _).2
        (hv.hsReps_mem_sing inp.sReps[i] (List.getElem_mem i.2)), mul_zero]
  have hbij : S_nz ≃ Fin inp.sReps.length × nzC :=
    { toFun := fun x =>
        let i := findIdx x
        let hc := hcoeff_of inp.sReps[i] x.1
          (hv.hsReps_mem_nonzero inp.sReps[i] (List.getElem_mem i.2)) (hfindIdx_spec x)
        (i, ⟨hc.1, hc.2.1⟩)
      invFun := fun ⟨i, ⟨c, hc⟩⟩ =>
        ⟨fun k => (c * (⟨inp.sReps[i] k⟩ : F2qCarrier inp.ops)).val,
          hinv_nz i c hc, hinv_Q i c⟩
      left_inv := fun ⟨v, hnz, hvQ⟩ => by
        dsimp only
        have hc := (hcoeff_of inp.sReps[findIdx ⟨v, hnz, hvQ⟩] v
          (hv.hsReps_mem_nonzero _ (List.getElem_mem _)) (hfindIdx_spec ⟨v, hnz, hvQ⟩)).2.2
        refine Subtype.ext (funext fun k => ?_)
        exact congrArg F2qCarrier.val (congrFun hc k).symm
      right_inv := fun ⟨i, ⟨c, hc⟩⟩ => by
        dsimp only
        let x : S_nz := ⟨fun k => (c * (⟨inp.sReps[i] k⟩ : F2qCarrier inp.ops)).val,
          hinv_nz i c hc, hinv_Q i c⟩
        let c1 := hcoeff_of inp.sReps[findIdx x] x.1
          (hv.hsReps_mem_nonzero _ (List.getElem_mem _)) (hfindIdx_spec x)
        have hcd := huniq (findIdx x) i c1.1 c c1.2.1 hc (by rw [← c1.2.2]; ext k; rfl)
        exact Prod.ext (Fin.ext (congrArg Fin.val hcd.1)) (Subtype.ext hcd.2) }
  have hS_prod : Fintype.card S_nz = inp.sReps.length * (inp.q - 1) := by
    rw [Fintype.card_congr hbij, Fintype.card_prod, Fintype.card_fin]
    have hnzC : Fintype.card nzC = inp.q - 1 := by
      have := Fintype.card_subtype_compl (fun c : F2qCarrier inp.ops => c = 0)
      simpa [nzC, f2qCarrier_card] using this
    rw [hnzC]
  have hmul : (inp.sReps.length : ℤ) * ((inp.q : ℤ) - 1) =
      ((inp.q : ℤ) ^ inp.m₀ - inp.ε) * ((inp.q : ℤ) ^ (inp.m₀ - 1) + inp.ε) := by
    have h1 : (Fintype.card S_nz : ℤ) = (inp.sReps.length : ℤ) * ((inp.q : ℤ) - 1) := by
      have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
      rw [hS_prod, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
    have h2 := hcard_nz
    rw [h1, hv.hsing_card] at h2
    have hq_split : (inp.q : ℤ) ^ (2 * inp.m₀ - 1) =
        (inp.q : ℤ) ^ inp.m₀ * (inp.q : ℤ) ^ (inp.m₀ - 1) := by
      rw [← pow_add]; congr 1; have := hv.hm_ge2; omega
    have hm_pow : (inp.q : ℤ) ^ inp.m₀ = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 1) := by
      rw [← pow_succ']; congr 1; have := hv.hm_ge2; omega
    have hε2 : inp.ε * inp.ε = 1 := by rcases hv.hε with hε | hε <;> simp [hε]
    rw [hq_split] at h2
    rw [hm_pow] at h2 ⊢
    linear_combination h2 + hε2
  have hS_mul := orthSCard_mul_sub_one inp.m₀ inp.q inp.ε hv.hε (by have := hv.hm_ge2; omega) hv.hq_ge2
  have hq1_ne : (inp.q : ℤ) - 1 ≠ 0 := by have := hv.hq_ge2; omega
  exact mul_right_cancel₀ hq1_ne (hmul.trans hS_mul.symm)

theorem allVecs_nodup (q n : ℕ) : (allVecs q n).Nodup := by
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
    rw [allVecs_succ, List.nodup_flatMap]
    refine ⟨fun a _ => ih.map fun v1 v2 h => by
      funext i; have h1 := congrFun h i.succ; simpa only [Fin.cons_succ] using h1, ?_⟩
    have hd := List.nodup_finRange q
    refine hd.pairwise_of_forall_ne fun a _ b _ hab => ?_
    intro v hv1 hv2
    rw [List.mem_map] at hv1 hv2
    rcases hv1 with ⟨v1, _, rfl⟩
    rcases hv2 with ⟨v2, _, hv2⟩
    have h0 := congrFun hv2 0
    simp only [Fin.cons_zero] at h0
    exact hab h0.symm

theorem enumN1Vecs_nodup {q n : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q) :
    (enumN1Vecs ops qMat).Nodup :=
  (allVecs_nodup q n).filter _

/-- Norm-one vector count: `(enumN1Vecs inp.ops inp.qMat).length = orthN1Card inp.m₀ inp.q inp.ε`. -/
theorem ValidOrth2fQuad.n1Vecs_length_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) :
    ((enumN1Vecs inp.ops inp.qMat).length : ℤ) = orthN1Card inp.m₀ inp.q inp.ε := by
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  haveI : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  let V := Fin (2 * inp.m₀) → F2qCarrier inp.ops
  have hN1_card : (enumN1Vecs inp.ops inp.qMat).length = Fintype.card {v : V // qs.Q v = 1} := by
    have hlen : (enumN1Vecs inp.ops inp.qMat).length =
        (enumN1Vecs inp.ops inp.qMat).toFinset.card :=
      (List.toFinset_card_of_nodup (enumN1Vecs_nodup inp.ops inp.qMat)).symm
    rw [hlen]
    have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
    have heq : {v : Fin (2 * inp.m₀) → Fin inp.q // v ∈ enumN1Vecs inp.ops inp.qMat} ≃
        {v : V // qs.Q v = 1} :=
      { toFun := fun ⟨v, hv_mem⟩ => ⟨fun i => ⟨v i⟩,
          (toChar2QuadSpace_Q_eq_one_iff hv.hops rfl v).2 ((mem_enumN1Vecs_iff inp.ops hq_pos).1 hv_mem)⟩
        invFun := fun ⟨v, hv1⟩ => ⟨fun i => (v i).val,
          (mem_enumN1Vecs_iff inp.ops hq_pos).2 ((toChar2QuadSpace_Q_eq_one_iff hv.hops rfl _).1 hv1)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Fintype.card_coe (enumN1Vecs inp.ops inp.qMat).toFinset]
    exact Fintype.card_congr ((Equiv.subtypeEquivRight fun _ => List.mem_toFinset).trans heq)
  have hscale_card : ∀ c : F2qCarrier inp.ops, c ≠ 0 →
      Fintype.card {v : V // qs.Q v = c} = Fintype.card {v : V // qs.Q v = 1} := by
    intro c hc
    obtain ⟨a, ha⟩ := (sq_bijective_char2 (F := F2qCarrier inp.ops)).2 c
    dsimp only at ha
    have ha_ne : a ≠ 0 := fun h0 => hc (by rw [← ha, h0, zero_pow (by decide)])
    refine Fintype.card_congr
      { toFun := fun ⟨v, hvQ⟩ => ⟨a⁻¹ • v, by
          have hq := qs.Q_smul a⁻¹ v
          rw [hq, hvQ, inv_pow, ha, inv_mul_cancel₀ hc]⟩
        invFun := fun ⟨v, hvQ⟩ => ⟨a • v, by
          have hq := qs.Q_smul a v
          rw [hq, hvQ, mul_one, ha]⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (by dsimp only; rw [smul_smul, mul_inv_cancel₀ ha_ne, one_smul])
        right_inv := fun ⟨v, _⟩ => Subtype.ext (by dsimp only; rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul]) }
  have hpart : Fintype.card V =
      Fintype.card {v : V // qs.Q v = 0} +
        ∑ c : {c : F2qCarrier inp.ops // c ≠ 0}, Fintype.card {v : V // qs.Q v = c.1} := by
    have heq : V ≃ ({v : V // qs.Q v = 0} ⊕ Σ c : {c : F2qCarrier inp.ops // c ≠ 0},
        {v : V // qs.Q v = c.1}) :=
      { toFun := fun v => if h0 : qs.Q v = 0 then .inl ⟨v, h0⟩ else .inr ⟨⟨qs.Q v, h0⟩, ⟨v, rfl⟩⟩
        invFun := fun x => match x with
          | .inl ⟨v, _⟩ => v
          | .inr ⟨_, ⟨v, _⟩⟩ => v
        left_inv := fun v => by by_cases h0 : qs.Q v = 0 <;> simp [h0]
        right_inv := fun x => by
          rcases x with ⟨v, hv⟩ | ⟨⟨c, hc⟩, ⟨v, hv⟩⟩
          · simp [hv]
          · have hne : qs.Q v ≠ 0 := by rw [hv]; exact hc
            dsimp only
            rw [dite_eq_right hne]
            exact congrArg Sum.inr (Sigma.ext (Subtype.ext hv)
              ((Subtype.heq_iff_coe_eq (fun w => by simp [hv])).2 rfl)) }
    rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_sigma]
  have hsum : (∑ c : {c : F2qCarrier inp.ops // c ≠ 0}, Fintype.card {v : V // qs.Q v = c.1}) =
      (inp.q - 1) * Fintype.card {v : V // qs.Q v = 1} := by
    have hconst : ∀ c : {c : F2qCarrier inp.ops // c ≠ 0},
        Fintype.card {v : V // qs.Q v = c.1} = Fintype.card {v : V // qs.Q v = 1} :=
      fun c => hscale_card c.1 c.2
    simp_rw [hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    simp [f2qCarrier_card]
  have hV_card : Fintype.card V = inp.q ^ (2 * inp.m₀) := by
    simp [V, f2qCarrier_card]
  have hQ0_card : (Fintype.card {v : V // qs.Q v = 0} : ℤ) =
      (inp.q : ℤ) ^ (2 * inp.m₀ - 1) + inp.ε * ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ (inp.m₀ - 1) := by
    have hce : Fintype.card {v : V // qs.Q v = 0} =
        Fintype.card {v : Fin (2 * inp.m₀) → Fin inp.q // evalQuadF2q inp.ops inp.qMat v = inp.ops.zero} :=
      Fintype.card_congr
        { toFun := fun ⟨v, hvQ⟩ => ⟨fun i => (v i).val, congrArg F2qCarrier.val hvQ⟩
          invFun := fun ⟨v, hvQ⟩ => ⟨fun i => ⟨v i⟩, F2qCarrier.ext hvQ⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hce, hv.hsing_card]
  rw [hsum, hV_card] at hpart
  have hpartZ : ((inp.q : ℤ) ^ (2 * inp.m₀)) =
      (Fintype.card {v : V // qs.Q v = 0} : ℤ) +
        ((inp.q : ℤ) - 1) * (Fintype.card {v : V // qs.Q v = 1} : ℤ) := by
    have hpart' := congrArg (Nat.cast (R := ℤ)) hpart
    have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one] at hpart'
  rw [hQ0_card, ← hN1_card] at hpartZ
  have hm1 : (inp.q : ℤ) ^ (2 * inp.m₀) = (inp.q : ℤ) * (inp.q : ℤ) ^ (2 * inp.m₀ - 1) := by
    rw [← pow_succ']; congr 1; have := hv.hm_ge2; omega
  have hm2 : (inp.q : ℤ) ^ (2 * inp.m₀ - 1) =
      (inp.q : ℤ) ^ (inp.m₀ - 1) * (inp.q : ℤ) ^ inp.m₀ := by
    rw [← pow_add]; congr 1; have := hv.hm_ge2; omega
  have hmul : ((inp.q : ℤ) - 1) * ((enumN1Vecs inp.ops inp.qMat).length : ℤ) =
      ((inp.q : ℤ) - 1) * orthN1Card inp.m₀ inp.q inp.ε := by
    unfold orthN1Card
    nlinarith [hm1, hm2]
  have hq1_ne : (inp.q : ℤ) - 1 ≠ 0 := by have := hv.hq_ge2; omega
  exact mul_left_cancel₀ hq1_ne hmul

/-- On any `ValidOrth2fQuad` (`m₀ ≥ 2`), `findHyperbolicPairs` returns at least one hyperbolic pair. -/
theorem ValidOrth2fQuad.findHyperbolicPairs_nonempty {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) :
    findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ ≠ [] := by
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  haveI : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  obtain ⟨c₀, eWitt, _, hQ⟩ := hv.witt_decomp rfl
  have hm_pos : 0 < inp.m₀ - 1 := by have := hv.hm_ge2; omega
  let e0 := eWitt.symm (Pi.single ⟨0, hm_pos⟩ (1, 0), (0, 0))
  let f0 := eWitt.symm (Pi.single ⟨0, hm_pos⟩ (0, 1), (0, 0))
  have he0_ne : ∃ i, (e0 i).val ≠ inp.ops.zero := by
    by_contra h0; push Not at h0
    have he0_zero : e0 = 0 := funext fun i => F2qCarrier.ext (h0 i)
    have h1 : eWitt e0 = 0 := by rw [he0_zero, map_zero]
    have h2 : (eWitt e0).1 ⟨0, hm_pos⟩ = (1, 0) := by simp [e0]
    have h3 : (1 : F2qCarrier inp.ops) = 0 := by simpa [h1] using congrArg Prod.fst h2
    exact one_ne_zero h3
  have hf0_ne : ∃ i, (f0 i).val ≠ inp.ops.zero := by
    by_contra h0; push Not at h0
    have hf0_zero : f0 = 0 := funext fun i => F2qCarrier.ext (h0 i)
    have h1 : eWitt f0 = 0 := by rw [hf0_zero, map_zero]
    have h2 : (eWitt f0).1 ⟨0, hm_pos⟩ = (0, 1) := by simp [f0]
    have h3 : (1 : F2qCarrier inp.ops) = 0 := by simpa [h1] using congrArg Prod.snd h2
    exact one_ne_zero h3
  have he0_Q : qs.Q e0 = 0 := by
    rw [hQ]; simp only [e0, LinearEquiv.apply_symm_apply, stdWittQuad]
    have hsum0 : (∑ x : Fin (inp.m₀ - 1),
        (Pi.single (M := fun _ => F2qCarrier inp.ops × F2qCarrier inp.ops)
          ⟨0, hm_pos⟩ (1, 0) x).1 *
        (Pi.single (M := fun _ => F2qCarrier inp.ops × F2qCarrier inp.ops)
          ⟨0, hm_pos⟩ (1, 0) x).2) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        by_cases hx : x = ⟨0, hm_pos⟩
        · subst hx; simp
        · simp [Pi.single_eq_of_ne hx]
    by_cases hε : inp.ε = 1 <;> simp [hε, hsum0]
  have hf0_Q : qs.Q f0 = 0 := by
    rw [hQ]; simp only [f0, LinearEquiv.apply_symm_apply, stdWittQuad]
    have hsum0 : (∑ x : Fin (inp.m₀ - 1),
        (Pi.single (M := fun _ => F2qCarrier inp.ops × F2qCarrier inp.ops)
          ⟨0, hm_pos⟩ (0, 1) x).1 *
        (Pi.single (M := fun _ => F2qCarrier inp.ops × F2qCarrier inp.ops)
          ⟨0, hm_pos⟩ (0, 1) x).2) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        by_cases hx : x = ⟨0, hm_pos⟩
        · subst hx; simp
        · simp [Pi.single_eq_of_ne hx]
    by_cases hε : inp.ε = 1 <;> simp [hε, hsum0]
  have hef_Q : qs.Q (e0 + f0) = 1 := by
    rw [hQ, map_add]
    simp only [e0, f0, LinearEquiv.apply_symm_apply, stdWittQuad, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    have hsum1 : (∑ x : Fin (inp.m₀ - 1),
        ((Pi.single (M := fun _ => F2qCarrier inp.ops × F2qCarrier inp.ops)
            ⟨0, hm_pos⟩ (1, 0) x).1 +
          (Pi.single (M := fun _ => F2qCarrier inp.ops × F2qCarrier inp.ops)
            ⟨0, hm_pos⟩ (0, 1) x).1) *
        ((Pi.single (M := fun _ => F2qCarrier inp.ops × F2qCarrier inp.ops)
            ⟨0, hm_pos⟩ (1, 0) x).2 +
          (Pi.single (M := fun _ => F2qCarrier inp.ops × F2qCarrier inp.ops)
            ⟨0, hm_pos⟩ (0, 1) x).2)) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    by_cases hε : inp.ε = 1 <;> simp [hε, hsum1]
  have hef_B : qs.B e0 f0 = 1 := by
    have hp := qs.polar e0 f0
    rw [hef_Q, he0_Q, hf0_Q, zero_add, zero_add] at hp
    exact hp.symm
  obtain ⟨se, hse_mem, hse_eq⟩ := hv.hsReps_complete (fun i => (e0 i).val) he0_ne
    ((toChar2QuadSpace_Q_eq_zero_iff hv.hops rfl _).1 he0_Q)
  obtain ⟨sf, hsf_mem, hsf_eq⟩ := hv.hsReps_complete (fun i => (f0 i).val) hf0_ne
    ((toChar2QuadSpace_Q_eq_zero_iff hv.hops rfl _).1 hf0_Q)
  obtain ⟨ce, hce_ne, hce_smul⟩ := (projEqB_iff hv.hops rfl _ _).1 hse_eq
  obtain ⟨cf, hcf_ne, hcf_smul⟩ := (projEqB_iff hv.hops rfl _ _).1 hsf_eq
  obtain ⟨ie, hie_lt, hie_eq⟩ := List.mem_iff_getElem.1 hse_mem
  obtain ⟨jf, hjf_lt, hjf_eq⟩ := List.mem_iff_getElem.1 hsf_mem
  have hB_s : evalPolarF2q inp.ops inp.qMat se sf ≠ inp.ops.zero := by
    intro h0
    have hB0 : qs.B (fun i => ⟨se i⟩) (fun i => ⟨sf i⟩) = 0 :=
      (toChar2QuadSpace_B_eq_zero_iff hv.hops rfl se sf).2 h0
    rw [hce_smul, hcf_smul, qs.B_smul_left, qs.B_smul_right, hef_B, mul_one] at hB0
    exact mul_ne_zero hce_ne hcf_ne hB0
  have hij_ne : ie ≠ jf := fun h => by
    subst h
    have hself := evalPolarF2q_self inp.ops inp.qMat se
    have hse_sf : se = sf := hie_eq.symm.trans hjf_eq
    rw [← hse_sf] at hB_s
    exact hB_s hself
  have hm_eq : inp.m₀ = (inp.m₀ - 1) + 1 := by have := hv.hm_ge2; omega
  have hstep : findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ =
      findHyperbolicPairsAux inp.ops inp.qMat inp.sReps ((inp.m₀ - 1) + 1) [] := by
    unfold findHyperbolicPairs; congr 1
  rw [hstep]
  dsimp only [findHyperbolicPairsAux]
  simp only [List.all_nil, List.filter_true]
  have hfound : (List.range inp.sReps.length).findSome? (fun i =>
      let e := inp.sReps.getD i (fun _ => inp.ops.zero)
      match (List.range inp.sReps.length).find? fun j =>
          decide (i ≠ j) && decide (evalPolarF2q inp.ops inp.qMat e
            (inp.sReps.getD j (fun _ => inp.ops.zero)) ≠ inp.ops.zero) with
      | some j => some (i, j)
      | none => none) ≠ none := by
    intro hnone
    rw [List.findSome?_eq_none_iff] at hnone
    have hj_some : ((List.range inp.sReps.length).find? fun j =>
        decide (ie ≠ j) && decide (evalPolarF2q inp.ops inp.qMat
          (inp.sReps.getD ie (fun _ => inp.ops.zero))
          (inp.sReps.getD j (fun _ => inp.ops.zero)) ≠ inp.ops.zero)).isSome := by
      rw [List.find?_isSome]
      refine ⟨jf, List.mem_range.2 hjf_lt, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hij_ne, ?_⟩
      rw [List.getD_eq_getElem _ _ hie_lt, List.getD_eq_getElem _ _ hjf_lt, hie_eq, hjf_eq]
      exact hB_s
    obtain ⟨j0, hj0⟩ := Option.isSome_iff_exists.1 hj_some
    have hie_none := hnone ie (List.mem_range.2 hie_lt)
    dsimp only at hie_none
    rw [hj0] at hie_none
    simp at hie_none
  cases hres : List.findSome? _ _ with
  | none => exact absurd hres hfound
  | some p => simp

end ValidInput

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

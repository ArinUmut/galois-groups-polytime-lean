import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.Geom
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.PhiGL
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Vandermonde
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamQRHFree

/-!
# Family `(L)` punctured-line cyclic product, `P_1^{(q-1)}` resultant, and `5`-box separation

Constructs the computable `SL_a(q)`-invariant determinant separator `famLFZ` and combined
`5`-parameter separator `famLThetaAt`, and proves:
* `slpMeasure_famLThetaAt_le`: polynomial SLP size and formal degree bounds;
* `sl_and_gl_eval_famLCycPoly` and `famLFZ_sl_inv`: `GL_a(q)` semi-invariance with character
  `χ_ζ(det L)⁻¹` and unconditional `SL_a(q)`-invariance of `famLFZ`;
* `cycMPoly_ne_mul` and `famL_box5_exists`: existence of separating integer parameters
  `(u, w, t, t₀, Λ) ∈ {0, …, cosets.length² · n²}^5` via `poly_ne_zero_of_box 5`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Polynomial Equiv MulAction Matrix
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.OuterSubs
open scoped LinearAlgebra.Projectivization

/-! ### Computable cyclic-product and resultant SLPs -/

/-- Cyclic polynomial of degree `< qm1` on the punctured line of `v₀` at Vandermonde `(u, w, t)`. -/
def famLLinePoly {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (prim : FeN Lb bs) (qm1 : ℕ) (u w t : ℤ) (v₀ : Fin n) : List (SLP n) :=
  (List.range qm1).map fun r =>
    vdmCurveAt (powBase n (linePt Lb bs k prim v₀ r)) u w t

/-- Cyclic product modulo `Z^qm1 - 1` over all canonical punctured lines `reps`. -/
def famLCycPoly {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (prim : FeN Lb bs) (qm1 : ℕ) (reps : List (Fin n)) (u w t : ℤ) : List (SLP n) :=
  cyclicPolyProdSLP qm1 (reps.map (famLLinePoly Lb bs k prim qm1 u w t))

/-- Sylvester–Berkowitz `P_1^{(qm1)}(t₀; F_Z(u, w, t))` semi-invariant for family `(L)`. -/
def famLFZ {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (prim : FeN Lb bs) (qm1 : ℕ) (reps : List (Fin n)) (u w t t₀ : ℤ) : SLP n :=
  p1ResSLP qm1 t₀ (famLCycPoly Lb bs k prim qm1 reps u w t)

/-- Combined separator `famLFZ + Λ * J_L` using `vdmCurveAt [fz, J_L] Λ 0 0`. -/
def famLThetaAt {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (prim : FeN Lb bs) (qm1 : ℕ) (reps : List (Fin n)) (J_L : SLP n) (u w t t₀ Λ : ℤ) : SLP n :=
  vdmCurveAt [famLFZ Lb bs k prim qm1 reps u w t t₀, J_L] Λ 0 0

#assert_computable famLLinePoly famLCycPoly famLFZ famLThetaAt

/-! ### SLP size and degree bound for `famLThetaAt` -/

lemma slpMeasure_famLThetaAt_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)
    (bs : ℕ → Fin n) (k : ℕ) (prim : FeN Lb bs) (qm1 : ℕ) (reps : List (Fin n))
    (J_L : SLP n) (u w t t₀ Λ : ℤ) {M : ℕ}
    (hb : ∀ z ∈ ([u, w, t, t₀, Λ] : List ℤ), bitLen z ≤ M)
    (hM : 1 ≤ M) :
    slpMeasure (famLThetaAt Lb bs k prim qm1 reps J_L u w t t₀ Λ) ≤
      (let SZ1 := n * (n + 3) + n * (8 + n * (2 * M) + M) + 6
       let DG1 := n + n + 4
       let SZ2 := reps.length * (qm1 * (SZ1 + 4) + qm1 * (2 * qm1 + 3)) + 12
       let DG2 := reps.length * (DG1 + qm1 + 3) + 3
       let SZFZ := M + qm1 * SZ2 + 2 * qm1 + qm1 ^ 2 * (2 + qm1 * (5 + qm1 * (qm1 + (qm1 + 1) * (qm1 + 2)))) +
         8 * (qm1 + 1) ^ 4 + 2 * qm1 + 16
       let DGFZ := (2 * qm1 ^ 2 + 4) * (DG2 + qm1 + qm1 + 5)
       (SZFZ + J_L.size) + 2 * (8 + 2 * (2 * M) + M) + 6 + (max DGFZ J_L.deg + 6)) := by
  have hbu : bitLen u ≤ M := hb u (by simp)
  have hbw : bitLen w ≤ M := hb w (by simp)
  have hbt : bitLen t ≤ M := hb t (by simp)
  have hbt0 : bitLen t₀ ≤ M := hb t₀ (by simp)
  have hbL : bitLen Λ ≤ M := hb Λ (by simp)
  have hvdm : ∀ v₀ : Fin n, ∀ r : ℕ,
      (vdmCurveAt (powBase n (linePt Lb bs k prim v₀ r)) u w t).size ≤
        n * (n + 3) + n * (8 + n * (2 * M) + M) + 6 ∧
      (vdmCurveAt (powBase n (linePt Lb bs k prim v₀ r)) u w t).deg ≤ n + n + 4 := fun v₀ r => by
    have hpb := size_deg_powBase_le (n := n) (linePt Lb bs k prim v₀ r)
    have hlen : (powBase n (linePt Lb bs k prim v₀ r)).length = n := by simp [powBase]
    have hvd := vdmCurveAt_size_deg_le (powBase n (linePt Lb bs k prim v₀ r)) u w t
    rw [hlen] at hvd
    refine ⟨hvd.1.trans ?_, hvd.2.trans ?_⟩
    · refine Nat.add_le_add_right (Nat.add_le_add hpb.1 (Nat.mul_le_mul_left n ?_)) 6
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left n (by omega)) 8) hbt
    · omega
  have hfz : (famLFZ Lb bs k prim qm1 reps u w t t₀).size ≤
      M + qm1 * (reps.length * (qm1 * ((n * (n + 3) + n * (8 + n * (2 * M) + M) + 6) + 4) +
        qm1 * (2 * qm1 + 3)) + 12) + 2 * qm1 +
        qm1 ^ 2 * (2 + qm1 * (5 + qm1 * (qm1 + (qm1 + 1) * (qm1 + 2)))) +
        8 * (qm1 + 1) ^ 4 + 2 * qm1 + 16 ∧
      (famLFZ Lb bs k prim qm1 reps u w t t₀).deg ≤
      (2 * qm1 ^ 2 + 4) * ((reps.length * ((n + n + 4) + qm1 + 3) + 3) + qm1 + qm1 + 5) := by
    have hcyc_prop : (famLCycPoly Lb bs k prim qm1 reps u w t).length = qm1 ∧
        ((famLCycPoly Lb bs k prim qm1 reps u w t).map SLP.size).sum ≤
          qm1 * (reps.length * (qm1 * ((n * (n + 3) + n * (8 + n * (2 * M) + M) + 6) + 4) +
            qm1 * (2 * qm1 + 3)) + 12) ∧
        ((famLCycPoly Lb bs k prim qm1 reps u w t).map SLP.deg).foldr max 0 ≤
          reps.length * ((n + n + 4) + qm1 + 3) + 3 := by
      by_cases hqm0 : qm1 = 0
      · subst hqm0
        have hnil : famLCycPoly Lb bs k prim 0 reps u w t = [] := by
          simp [famLCycPoly, cyclicPolyProdSLP]
        simp [hnil]
      · have hpos : 0 < qm1 := Nat.pos_of_ne_zero hqm0
        have hcyc : ∀ P ∈ famLCycPoly Lb bs k prim qm1 reps u w t,
            P.size ≤ reps.length * (qm1 * ((n * (n + 3) + n * (8 + n * (2 * M) + M) + 6) + 4) +
              qm1 * (2 * qm1 + 3)) + 12 ∧
            P.deg ≤ reps.length * ((n + n + 4) + qm1 + 3) + 3 := by
          intro P hP
          have hbnd := cyclicPolyProdSLP_size_deg_le hpos (reps.map (famLLinePoly Lb bs k prim qm1 u w t))
            (S := n * (n + 3) + n * (8 + n * (2 * M) + M) + 6) (D := n + n + 4)
            (fun F hF Q hQ => by
              obtain ⟨v₀, _, rfl⟩ := List.mem_map.1 hF
              obtain ⟨r, _, rfl⟩ := List.mem_map.1 hQ
              exact (hvdm v₀ r).1)
            (fun F hF Q hQ => by
              obtain ⟨v₀, _, rfl⟩ := List.mem_map.1 hF
              obtain ⟨r, _, rfl⟩ := List.mem_map.1 hQ
              exact (hvdm v₀ r).2)
            P hP
          simpa [List.length_map] using hbnd
        have hclen : (famLCycPoly Lb bs k prim qm1 reps u w t).length = qm1 :=
          cyclicPolyProdSLP_length hpos _
        refine ⟨hclen, ?_, ?_⟩
        · have hs := List.sum_le_length_nsmul ((famLCycPoly Lb bs k prim qm1 reps u w t).map SLP.size)
            _ (fun s hs => by
              obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hs
              exact (hcyc Q hQ).1)
          simpa [List.length_map, hclen, smul_eq_mul] using hs
        · refine foldr_max_le fun d hd => ?_
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hd
          exact (hcyc Q hQ).2
    have hp1 := p1ResSLP_size_deg_le qm1 t₀ (famLCycPoly Lb bs k prim qm1 reps u w t)
    rw [hcyc_prop.1] at hp1
    have h1 := hp1.1
    have h2 := hp1.2
    have hcyc_s := hcyc_prop.2.1
    have hcyc_d := hcyc_prop.2.2
    change (p1ResSLP qm1 t₀ (famLCycPoly Lb bs k prim qm1 reps u w t)).size ≤ _ ∧
      (p1ResSLP qm1 t₀ (famLCycPoly Lb bs k prim qm1 reps u w t)).deg ≤ _
    refine ⟨h1.trans (by omega), h2.trans (Nat.mul_le_mul_left _ (by omega))⟩
  have hm := slpMeasure_vdmCurveAt_le [famLFZ Lb bs k prim qm1 reps u w t t₀, J_L] Λ 0 0
  have hb0 : bitLen (0 : ℤ) ≤ M := by
    have : bitLen (0 : ℤ) = 1 := by decide
    omega
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, List.foldr_cons, List.foldr_nil] at hm
  refine hm.trans ?_
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hfz.1 _)
    (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (by omega)) 8) hb0))) 6) ?_
  have hmax : max (famLFZ Lb bs k prim qm1 reps u w t t₀).deg (max J_L.deg 0) ≤
      max ((2 * qm1 ^ 2 + 4) * (reps.length * (n + n + 4 + qm1 + 3) + 3 + qm1 + qm1 + 5)) J_L.deg := by
    rw [Nat.max_zero]
    exact max_le_max hfz.2 le_rfl
  omega

/-! ### `GL_a(q)` semi-invariance and `SL_a(q)`-invariance of `famLFZ` -/

private lemma list_prod_toFinset {α β : Type*} [DecidableEq α] [CommMonoid β]
    (l : List α) (hl : l.Nodup) (f : α → β) :
    (l.map f).prod = ∏ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hl.1), ih hl.2]

private lemma sum_fin_length_eq_getD {n : ℕ} {F : List (SLP n)} {m : ℕ} (hlen : F.length = m)
    (x : Fin n → ℂ) (ζ : ℂ) :
    (∑ j : Fin F.length, (F.get j).eval x * ζ ^ (j : ℕ)) =
      ∑ r : Fin m, (F.getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1 := by
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
  congr 1
  have hjlt : ((finCongr hlen) j).1 < F.length := j.2
  rw [List.get_eq_getElem, List.getD_eq_getElem _ _ hjlt]
  rfl

private lemma eval_vdmCurveAt_powBase {n : ℕ} (v : Fin n) (u w t : ℤ) (x : Fin n → ℂ) :
    (vdmCurveAt (powBase n v) u w t).eval x =
      ∑ d : Fin n, ((u : ℂ) ^ d.1 + (t : ℂ) * (w : ℂ) ^ d.1) * (x v) ^ d.1 := by
  rw [eval_vdmCurveAt]
  have hlen : (powBase n v).length = n := by simp [powBase]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
  simp only [finCongr_apply, Fin.val_cast]
  congr 1
  rw [List.get_eq_getElem]
  simp only [powBase, List.getElem_map, List.getElem_range, eval_powVarSLP]

lemma eval_famLThetaAt {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n)
    (k : ℕ) (prim : FeN Lb bs) (qm1 : ℕ) (reps : List (Fin n)) (J_L : SLP n)
    (u w t t₀ Λ : ℤ) (x : Fin n → ℂ) :
    (famLThetaAt Lb bs k prim qm1 reps J_L u w t t₀ Λ).eval x =
      (famLFZ Lb bs k prim qm1 reps u w t t₀).eval x + (Λ : ℂ) * J_L.eval x := by
  unfold famLThetaAt
  rw [eval_vdmCurveAt]
  have hlen2 : ([famLFZ Lb bs k prim qm1 reps u w t t₀, J_L] : List (SLP n)).length = 2 := rfl
  rw [Fintype.sum_equiv (finCongr hlen2) _ (fun i : Fin 2 =>
    ((Λ : ℂ) ^ i.1 + ((0 : ℤ) : ℂ) * ((0 : ℤ) : ℂ) ^ i.1) *
      ([famLFZ Lb bs k prim qm1 reps u w t t₀, J_L][i.1]'(by omega)).eval x) (fun j => by
    simp [List.get_eq_getElem])]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
    List.getElem_cons_succ, pow_zero, pow_one, Int.cast_zero, zero_mul, add_zero, one_mul]

private lemma prod_lineReps_primU_eq_det {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (κ : Fin n ≃ (Fin (k + 2) → K)) (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) κ)
    (ho : κ (affO bs) = 0)
    (p e : ℕ) [Fact p.Prime] [CharP K p] (hcard : Fintype.card K = p ^ e) (he : 1 ≤ e)
    (hk2 : 2 ≤ k + 2) (primU : Kˣ)
    (L : (Fin (k + 2) → K) ≃ₗ[K] (Fin (k + 2) → K))
    (repMap : Fin n → Fin n) (eL_fn : Fin n → ℕ)
    (hrepMap_mem : ∀ v₀ ∈ lineReps Lb (affO bs), repMap v₀ ∈ lineReps Lb (affO bs))
    (hL_act : ∀ v₀ ∈ lineReps Lb (affO bs),
      L (κ v₀) = (primU ^ eL_fn v₀ : Kˣ).val • κ (repMap v₀)) :
    (∏ v₀ ∈ (lineReps Lb (affO bs)).toFinset, primU ^ eL_fn v₀) = LinearEquiv.det L := by
  classical
  have hcard_nat : Nat.card K = p ^ e := Nat.card_eq_fintype_card.trans hcard
  have hreps := lineReps_mem_iff κ hι ho
  rw [← phiGL_eq_det hk2 p e hcard_nat he L]
  let _ := Fintype.ofFinite (ℙ K (Fin (k + 2) → K))
  let repFn : ℙ K (Fin (k + 2) → K) → (Fin (k + 2) → K) := fun P =>
    let v := κ.symm P.rep
    have hv : v ≠ affO bs := fun h =>
      P.rep_ne_zero (by rw [← κ.apply_symm_apply P.rep, show κ.symm P.rep = v from rfl, h, ho])
    κ (Classical.choose (hreps.2 v hv).exists)
  have hrepFn : ∀ P, ∃ h : repFn P ≠ 0, Projectivization.mk K (repFn P) h = P := by
    intro P
    let v := κ.symm P.rep
    have hv : v ≠ affO bs := fun h =>
      P.rep_ne_zero (by rw [← κ.apply_symm_apply P.rep, show κ.symm P.rep = v from rfl, h, ho])
    have hspec := Classical.choose_spec (hreps.2 v hv).exists
    let v₀ := Classical.choose (hreps.2 v hv).exists
    have hv₀ne : v₀ ≠ affO bs := (hreps.1 v₀ hspec.1).1
    have hkv0 : κ v₀ ≠ 0 := fun h0 => hv₀ne (κ.injective (h0.trans ho.symm))
    refine ⟨hkv0, ?_⟩
    obtain ⟨c, hc⟩ := hspec.2
    conv_rhs => rw [← Projectivization.mk_rep P]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c⁻¹, ?_⟩
    have hrep : P.rep = κ v := (κ.apply_symm_apply P.rep).symm
    change c⁻¹ • P.rep = κ v₀
    rw [Units.smul_def, hrep, hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [phiGL_eq_prod_of_rep repFn hrepFn L]
  let eP : (lineReps Lb (affO bs)).toFinset ≃ ℙ K (Fin (k + 2) → K) :=
    { toFun := fun ⟨v₀, hv₀⟩ =>
        have hkv0 : κ v₀ ≠ 0 := fun h0 =>
          (hreps.1 v₀ (List.mem_toFinset.1 hv₀)).1 (κ.injective (h0.trans ho.symm))
        Projectivization.mk K (κ v₀) hkv0
      invFun := fun P =>
        let v := κ.symm P.rep
        have hv : v ≠ affO bs := fun h =>
          P.rep_ne_zero (by rw [← κ.apply_symm_apply P.rep, show κ.symm P.rep = v from rfl, h, ho])
        ⟨Classical.choose (hreps.2 v hv).exists,
          List.mem_toFinset.2 (Classical.choose_spec (hreps.2 v hv).exists).1⟩
      left_inv := fun ⟨v₀, hv₀⟩ => by
        dsimp only
        have hkv0 : κ v₀ ≠ 0 := fun h0 =>
          (hreps.1 v₀ (List.mem_toFinset.1 hv₀)).1 (κ.injective (h0.trans ho.symm))
        let P := Projectivization.mk K (κ v₀) hkv0
        let v := κ.symm P.rep
        have hv : v ≠ affO bs := fun h =>
          P.rep_ne_zero (by rw [← κ.apply_symm_apply P.rep, show κ.symm P.rep = v from rfl, h, ho])
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P)
        have hcv : κ v = (c : K) • κ v₀ := by simpa [v, Units.smul_def] using hc.symm
        exact Subtype.ext ((hreps.2 v hv).unique (Classical.choose_spec (hreps.2 v hv).exists)
          ⟨List.mem_toFinset.1 hv₀, c, hcv⟩)
      right_inv := fun P => by
        dsimp only
        let v := κ.symm P.rep
        have hv : v ≠ affO bs := fun h =>
          P.rep_ne_zero (by rw [← κ.apply_symm_apply P.rep, show κ.symm P.rep = v from rfl, h, ho])
        have hspec := Classical.choose_spec (hreps.2 v hv).exists
        obtain ⟨c, hc⟩ := hspec.2
        conv_rhs => rw [← Projectivization.mk_rep P]
        refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c⁻¹, ?_⟩
        have hrep : P.rep = κ v := (κ.apply_symm_apply P.rep).symm
        conv_lhs => rw [Units.smul_def, hrep, hc]
        rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] }
  have hrep_at : ∀ v₀ (hv₀ : v₀ ∈ (lineReps Lb (affO bs)).toFinset),
      repFn (eP ⟨v₀, hv₀⟩) = κ v₀ := fun v₀ hv₀ => by
    have hv0_eq := congrArg Subtype.val (eP.left_inv ⟨v₀, hv₀⟩)
    dsimp only [eP] at hv0_eq
    simpa [repFn] using congrArg κ hv0_eq
  have hsc_eP : ∀ v₀ (hv₀ : v₀ ∈ (lineReps Lb (affO bs)).toFinset),
      scOfRep repFn hrepFn L (eP ⟨v₀, hv₀⟩) = primU ^ eL_fn v₀ := fun v₀ hv₀ => by
    refine (scOfRep_unique repFn hrepFn L (eP ⟨v₀, hv₀⟩) (primU ^ eL_fn v₀) ?_).symm
    have hproj : projAction L (eP ⟨v₀, hv₀⟩) =
        eP ⟨repMap v₀, List.mem_toFinset.2 (hrepMap_mem v₀ (List.mem_toFinset.1 hv₀))⟩ := by
      have h1 := hL_act v₀ (List.mem_toFinset.1 hv₀)
      change projAction L (Projectivization.mk K (κ v₀) _) =
        Projectivization.mk K (κ (repMap v₀)) _
      rw [projAction_mk]
      refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨primU ^ eL_fn v₀, ?_⟩
      rw [Units.smul_def, h1]
    rw [hproj, hrep_at (repMap v₀) _, hrep_at v₀ _]
    exact (hL_act v₀ (List.mem_toFinset.1 hv₀)).symm
  rw [← Finset.prod_coe_sort (lineReps Lb (affO bs)).toFinset]
  exact Fintype.prod_equiv eP (fun x => primU ^ eL_fn x.1)
    (fun P => scOfRep repFn hrepFn L P)
    (fun ⟨v₀, hv₀⟩ => (hsc_eP v₀ hv₀).symm)

lemma sl_and_gl_eval_famLCycPoly {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {σ : FeN Lb bs → K} {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) κ)
    (ho : κ (affO bs) = 0)
    (p e : ℕ) [Fact p.Prime] [CharP K p] (hcard : Fintype.card K = p ^ e) (he : 1 ≤ e)
    (hk2 : 2 ≤ k + 2)
    {prim : FeN Lb bs} (hprim : Bse (Lb := Lb) (bs := bs) (k := k) prim)
    (hprim_ne : σ prim ≠ 0) (hprim_gen : Subgroup.zpowers (Units.mk0 (σ prim) hprim_ne) = ⊤)
    (qm1 : ℕ) (hqm1 : qm1 = Fintype.card Kˣ)
    (hprim_card : 0 < qm1)
    {L : (Fin (k + 2) → K) ≃ₗ[K] (Fin (k + 2) → K)}
    (g : Perm (Fin n)) (hg : g = (permCongrHom κ.symm) (linearToPerm K _ L))
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ : ζ ^ qm1 = 1)
    (u w t : ℤ) (x : Fin n → ℂ) :
    let primU := Units.mk0 (σ prim) hprim_ne
    let chi := chiZeta primU hprim_gen ζ hζ0 (by rw [Nat.card_eq_fintype_card, ← hqm1]; exact hζ)
    let cDet : ℂ := (chi (LinearEquiv.det L) : ℂˣ)
    (∑ r : Fin qm1, ((famLCycPoly Lb bs k prim qm1 (lineReps Lb (affO bs)) u w t).getD r.1
        ⟨[.const 0]⟩).eval (fun i => x (g i)) * ζ ^ r.1) =
      cDet⁻¹ * (∑ r : Fin qm1, ((famLCycPoly Lb bs k prim qm1 (lineReps Lb (affO bs)) u w t).getD r.1
        ⟨[.const 0]⟩).eval x * ζ ^ r.1) := by
  classical
  let primU := Units.mk0 (σ prim) hprim_ne
  have hord : orderOf primU = qm1 := by
    rw [hqm1]
    exact (orderOf_eq_card_of_forall_mem_zpowers fun u => hprim_gen ▸ Subgroup.mem_top u).trans
      Nat.card_eq_fintype_card
  have hprim_qm1 : primU ^ qm1 = 1 := hord ▸ pow_orderOf_eq_one primU
  let chi := chiZeta primU hprim_gen ζ hζ0 (by rw [Nat.card_eq_fintype_card, ← hqm1]; exact hζ)
  have hreps := lineReps_mem_iff κ hι ho
  have hζpow : ∀ r : ℕ, ζ ^ r = (chi (primU ^ r) : ℂˣ) := fun r =>
    (chiZeta_apply_pow primU hprim_gen ζ hζ0 (by rw [Nat.card_eq_fintype_card, ← hqm1]; exact hζ) r).symm
  have hcyc_x := eval_cyclicPolyProdSLP_root hprim_card
    ((lineReps Lb (affO bs)).map (famLLinePoly Lb bs k prim qm1 u w t)) x hζ
  have hcyc_gx := eval_cyclicPolyProdSLP_root hprim_card
    ((lineReps Lb (affO bs)).map (famLLinePoly Lb bs k prim qm1 u w t)) (fun i => x (g i)) hζ
  change _ = ((chi (LinearEquiv.det L) : ℂˣ) : ℂ)⁻¹ * _
  unfold famLCycPoly
  rw [hcyc_gx, hcyc_x]
  have hfac : ∀ v₀ ∈ lineReps Lb (affO bs),
      ∃ (v₁ : Fin n) (_ : v₁ ∈ lineReps Lb (affO bs)) (eL : ℕ),
        (∀ r : Fin qm1, g (linePt Lb bs k prim v₀ r.1) = linePt Lb bs k prim v₁ ((r.1 + eL) % qm1)) ∧
        L (κ v₀) = (primU ^ eL : Kˣ).val • κ v₁ := by
    intro v₀ hv₀
    have hv₀ne : v₀ ≠ affO bs := (hreps.1 v₀ hv₀).1
    have hκg : ∀ z : Fin n, κ (g z) = L (κ z) := fun z => by
      rw [hg]; simp [permCongrHom, linearToPerm]; rfl
    have hgv0ne : g v₀ ≠ affO bs := fun h => by
      have := congrArg κ h
      rw [hκg, ho] at this
      exact hv₀ne (κ.injective (by rw [ho]; exact L.injective (by simpa using this)))
    obtain ⟨v₁, ⟨hv₁, c₁, hc₁⟩, _⟩ := hreps.2 (g v₀) hgv0ne
    have hc₁' : L (κ v₀) = (c₁ : K) • κ v₁ := by rw [← hκg]; exact hc₁
    obtain ⟨k0, hk0⟩ := Subgroup.mem_zpowers_iff.1 (hprim_gen ▸ Subgroup.mem_top c₁)
    let eL : ℕ := Int.toNat (k0 % (qm1 : ℤ))
    have heL_eq : primU ^ eL = c₁ := by
      have hk1 : primU ^ (k0 % (qm1 : ℤ)) = primU ^ k0 := by
        have hdiv : k0 = (qm1 : ℤ) * (k0 / qm1) + k0 % qm1 := (Int.mul_ediv_add_emod k0 qm1).symm
        conv_rhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, hprim_qm1,
          _root_.one_zpow, one_mul]
      have hposZ : (0 : ℤ) < qm1 := by exact_mod_cast hprim_card
      have hnn : 0 ≤ k0 % (qm1 : ℤ) := Int.emod_nonneg k0 (ne_of_gt hposZ)
      rw [← zpow_natCast, show (eL : ℤ) = k0 % qm1 from Int.toNat_of_nonneg hnn, hk1, hk0]
    refine ⟨v₁, hv₁, eL, fun r => ?_, by rw [← heL_eq] at hc₁'; exact hc₁'⟩
    apply κ.injective
    rw [hκg, linePt_spec D κ hκ hprim, map_smul, hc₁', smul_smul, linePt_spec D κ hκ hprim]
    congr 1
    rw [← heL_eq]
    change (σ prim ^ r.1) * ((primU ^ eL : Kˣ) : K) = σ prim ^ ((r.1 + eL) % qm1)
    have hp_eq : primU ^ (r.1 + eL) = primU ^ ((r.1 + eL) % qm1) := by
      have hdiv : r.1 + eL = qm1 * ((r.1 + eL) / qm1) + (r.1 + eL) % qm1 := (Nat.div_add_mod _ _).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, hprim_qm1, one_pow, one_mul]
    have hpu := congrArg Units.val hp_eq
    simpa [primU, Units.val_mul, Units.val_pow_eq_pow_val, pow_add] using hpu
  have hmap_ex : ∃ (repMap : Fin n → Fin n) (eL_fn : Fin n → ℕ),
      (∀ v₀ ∈ lineReps Lb (affO bs), repMap v₀ ∈ lineReps Lb (affO bs)) ∧
      (∀ v₀ ∈ lineReps Lb (affO bs),
        (∀ r : Fin qm1, g (linePt Lb bs k prim v₀ r.1) =
          linePt Lb bs k prim (repMap v₀) ((r.1 + eL_fn v₀) % qm1)) ∧
        L (κ v₀) = (primU ^ eL_fn v₀ : Kˣ).val • κ (repMap v₀)) := by
    refine ⟨fun v₀ => if h : v₀ ∈ lineReps Lb (affO bs) then (hfac v₀ h).choose else v₀,
      fun v₀ => if h : v₀ ∈ lineReps Lb (affO bs) then (hfac v₀ h).choose_spec.choose_spec.choose else 0,
      fun v₀ h => by simp only [h, ↓reduceDIte]; exact (hfac v₀ h).choose_spec.choose,
      fun v₀ h => by simp only [h, ↓reduceDIte]; exact (hfac v₀ h).choose_spec.choose_spec.choose_spec⟩
  obtain ⟨repMap, eL_fn, hrepMap_mem, hstep_fac⟩ := hmap_ex
  have hrep_inj : Set.InjOn repMap (lineReps Lb (affO bs)).toFinset := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁' := List.mem_toFinset.1 hv₁
    have hv₂' := List.mem_toFinset.1 hv₂
    have h1 := (hstep_fac v₁ hv₁').2
    have h2 := (hstep_fac v₂ hv₂').2
    rw [heq] at h1
    have hL12 : L (κ v₁) = ((primU ^ eL_fn v₁ * (primU ^ eL_fn v₂)⁻¹ : Kˣ) : K) • L (κ v₂) := by
      rw [h1, h2, smul_smul]; simp [Units.val_mul]
    have hLinv : κ v₁ = ((primU ^ eL_fn v₁ * (primU ^ eL_fn v₂)⁻¹ : Kˣ) : K) • κ v₂ := by
      apply L.injective; rw [map_smul, hL12]
    exact (hreps.1 v₂ hv₂').2 v₁ hv₁' ⟨_, hLinv⟩
  have hrep_bij : Set.BijOn repMap (lineReps Lb (affO bs)).toFinset (lineReps Lb (affO bs)).toFinset :=
    ⟨fun v hv => List.mem_toFinset.2 (hrepMap_mem v (List.mem_toFinset.1 hv)), hrep_inj,
      Finset.surjOn_of_injOn_of_card_le _
        (fun v hv => List.mem_toFinset.2 (hrepMap_mem v (List.mem_toFinset.1 hv)))
        hrep_inj le_rfl⟩
  have hline_eval : ∀ (v₀ : Fin n) (_ : v₀ ∈ lineReps Lb (affO bs)),
      (∑ r : Fin qm1, ((famLLinePoly Lb bs k prim qm1 u w t v₀).getD r.1 ⟨[.const 0]⟩).eval
          (fun i => x (g i)) * ζ ^ r.1) =
        ζ⁻¹ ^ eL_fn v₀ *
          (∑ r : Fin qm1, ((famLLinePoly Lb bs k prim qm1 u w t (repMap v₀)).getD r.1 ⟨[.const 0]⟩).eval x *
            ζ ^ r.1) := by
    intro v₀ hv₀
    have hget : ∀ (w₀ : Fin n) (y : Fin n → ℂ) (r : Fin qm1),
        ((famLLinePoly Lb bs k prim qm1 u w t w₀).getD r.1 ⟨[.const 0]⟩).eval y =
          (vdmCurveAt (powBase n (linePt Lb bs k prim w₀ r.1)) u w t).eval y := fun w₀ y r => by
      unfold famLLinePoly
      rw [List.getD_eq_getElem _ _ (by simp [r.2])]
      simp
    have hrel_g : ∀ r : Fin qm1,
        (vdmCurveAt (powBase n (linePt Lb bs k prim v₀ r.1)) u w t).eval (fun i => x (g i)) =
          (vdmCurveAt (powBase n (g (linePt Lb bs k prim v₀ r.1))) u w t).eval x := fun r => by
      rw [eval_vdmCurveAt_powBase, eval_vdmCurveAt_powBase]
    have hrot : ∀ r : Fin qm1,
        g (linePt Lb bs k prim v₀ r.1) =
          linePt Lb bs k prim (repMap v₀) ((r.1 + eL_fn v₀) % qm1) := (hstep_fac v₀ hv₀).1
    have hmul_sum :
        (∑ r : Fin qm1, ((famLLinePoly Lb bs k prim qm1 u w t v₀).getD r.1 ⟨[.const 0]⟩).eval
            (fun i => x (g i)) * ζ ^ r.1) =
          ζ⁻¹ ^ eL_fn v₀ *
            (∑ r : Fin qm1,
              (vdmCurveAt (powBase n (linePt Lb bs k prim (repMap v₀) ((r.1 + eL_fn v₀) % qm1))) u w t).eval x *
                ζ ^ ((r.1 + eL_fn v₀) % qm1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hget v₀ (fun i => x (g i)) r, hrel_g r, hrot r]
      have hζ_mod : ζ ^ ((r.1 + eL_fn v₀) % qm1) = ζ ^ (r.1 + eL_fn v₀) := by
        have hdiv : r.1 + eL_fn v₀ = qm1 * ((r.1 + eL_fn v₀) / qm1) + (r.1 + eL_fn v₀) % qm1 :=
          (Nat.div_add_mod _ _).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]
      rw [hζ_mod, pow_add]
      calc _ = (vdmCurveAt (powBase n (linePt Lb bs k prim (repMap v₀) ((r.1 + eL_fn v₀) % qm1))) u w t).eval x *
              (ζ ^ r.1 * (ζ⁻¹ ^ eL_fn v₀ * ζ ^ eL_fn v₀)) := by
            rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow, mul_one]
        _ = _ := by ring
    rw [hmul_sum]
    apply congrArg (ζ⁻¹ ^ eL_fn v₀ * ·)
    have : NeZero qm1 := ⟨hprim_card.ne'⟩
    let shift : Fin qm1 ≃ Fin qm1 := Equiv.addRight ⟨eL_fn v₀ % qm1, Nat.mod_lt _ hprim_card⟩
    refine Fintype.sum_equiv shift _ _ fun r => ?_
    have hsval : (shift r).1 = (r.1 + eL_fn v₀) % qm1 := by
      change (r + ⟨eL_fn v₀ % qm1, Nat.mod_lt _ hprim_card⟩ : Fin qm1).1 = _
      rw [Fin.val_add]
      exact Nat.add_mod_mod _ _ _
    rw [hget (repMap v₀) x (shift r), hsval]
  simp only [List.map_map, Function.comp_def]
  rw [list_prod_toFinset _ (lineReps_nodup Lb (affO bs)),
    list_prod_toFinset _ (lineReps_nodup Lb (affO bs))]
  calc (∏ v₀ ∈ (lineReps Lb (affO bs)).toFinset,
          ∑ r : Fin qm1, ((famLLinePoly Lb bs k prim qm1 u w t v₀).getD r.1 ⟨[.const 0]⟩).eval (fun i => x (g i)) * ζ ^ r.1)
      = ∏ v₀ ∈ (lineReps Lb (affO bs)).toFinset,
          (ζ⁻¹ ^ eL_fn v₀ *
            ∑ r : Fin qm1, ((famLLinePoly Lb bs k prim qm1 u w t (repMap v₀)).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1) :=
        Finset.prod_congr rfl fun v₀ hv₀ => hline_eval v₀ (List.mem_toFinset.1 hv₀)
    _ = (∏ v₀ ∈ (lineReps Lb (affO bs)).toFinset, ζ⁻¹ ^ eL_fn v₀) *
          (∏ v₀ ∈ (lineReps Lb (affO bs)).toFinset,
            ∑ r : Fin qm1, ((famLLinePoly Lb bs k prim qm1 u w t (repMap v₀)).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1) :=
        Finset.prod_mul_distrib
    _ = ((chi (LinearEquiv.det L) : ℂˣ) : ℂ)⁻¹ *
          (∏ v₀ ∈ (lineReps Lb (affO bs)).toFinset,
            ∑ r : Fin qm1, ((famLLinePoly Lb bs k prim qm1 u w t v₀).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1) := by
        refine congrArg₂ (· * ·) ?_ ?_
        · rw [← prod_lineReps_primU_eq_det κ hι ho p e hcard he hk2 primU L repMap eL_fn hrepMap_mem
              (fun v₀ hv₀ => (hstep_fac v₀ hv₀).2),
            map_prod, Units.coe_prod, ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun v₀ _ => ?_
          rw [← hζpow, inv_pow]
        · exact Finset.prod_bij (fun v₀ _ => repMap v₀)
            (fun v₀ hv₀ => List.mem_toFinset.2 (hrepMap_mem v₀ (List.mem_toFinset.1 hv₀)))
            (fun v₁ hv₁ v₂ hv₂ h => hrep_inj hv₁ hv₂ h)
            (fun v₁ hv₁ => by
              obtain ⟨v₀, hv₀, hv0eq⟩ := hrep_bij.2.2 hv₁
              exact ⟨v₀, hv₀, hv0eq⟩)
            (fun _ _ => rfl)

lemma famLFZ_sl_inv {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {σ : FeN Lb bs → K} {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) κ)
    (ho : κ (affO bs) = 0)
    (p e : ℕ) [Fact p.Prime] [CharP K p] (hcard : Fintype.card K = p ^ e) (he : 1 ≤ e)
    (hk2 : 2 ≤ k + 2)
    {prim : FeN Lb bs} (hprim : Bse (Lb := Lb) (bs := bs) (k := k) prim)
    (hprim_ne : σ prim ≠ 0) (hprim_gen : Subgroup.zpowers (Units.mk0 (σ prim) hprim_ne) = ⊤)
    (qm1 : ℕ) (hqm1 : qm1 = Fintype.card Kˣ) (hqm2 : 2 ≤ qm1)
    {s : Perm (Fin n)} (hs : s ∈ tr κ.symm (SLV K (Fin (k + 2) → K)))
    (u w t t₀ : ℤ) (x : Fin n → ℂ) :
    ((famLFZ Lb bs k prim qm1 (lineReps Lb (affO bs)) u w t t₀).relabel s).eval x =
      (famLFZ Lb bs k prim qm1 (lineReps Lb (affO bs)) u w t t₀).eval x := by
  have hprim_card : 0 < qm1 := by omega
  obtain ⟨h, hh, rfl⟩ := hs
  obtain ⟨L, hL_det, rfl⟩ := hh
  have hL1 : LinearEquiv.det L = 1 := MonoidHom.mem_ker.1 hL_det
  rw [SLP.eval_relabel]
  have hp1_x := eval_p1ResSLP qm1 hqm2 t₀ (famLCycPoly Lb bs k prim qm1 (lineReps Lb (affO bs)) u w t) x
  have hp1_sx := eval_p1ResSLP qm1 hqm2 t₀ (famLCycPoly Lb bs k prim qm1 (lineReps Lb (affO bs)) u w t)
    (fun i => x ((permCongrHom κ.symm (linearToPerm K _ L)) i))
  change (p1ResSLP qm1 t₀ _).eval (fun i => x ((permCongrHom κ.symm (linearToPerm K _ L)) i)) =
    (p1ResSLP qm1 t₀ _).eval x
  rw [hp1_sx, hp1_x]
  have hlen : (famLCycPoly Lb bs k prim qm1 (lineReps Lb (affO bs)) u w t).length = qm1 :=
    cyclicPolyProdSLP_length hprim_card _
  refine Finset.prod_congr rfl fun ζ hζ => ?_
  have hmem : ζ ∈ (Polynomial.cyclotomic qm1 ℂ).rootSet ℂ := Set.mem_toFinset.1 hζ
  have : NeZero (qm1 : ℂ) := ⟨Nat.cast_ne_zero.2 hprim_card.ne'⟩
  have hprimZ : IsPrimitiveRoot ζ qm1 :=
    (Polynomial.isRoot_cyclotomic_iff (n := qm1) (R := ℂ) (μ := ζ)).1
      ((Polynomial.mem_rootSet.1 hmem).2)
  have hζr : ζ ^ qm1 = 1 := hprimZ.pow_eq_one
  have hζ0 : ζ ≠ 0 := hprimZ.ne_zero hprim_card.ne'
  have hrel := sl_and_gl_eval_famLCycPoly D κ hκ hι ho p e hcard he hk2 hprim hprim_ne hprim_gen qm1
    hqm1 hprim_card ((permCongrHom κ.symm) (linearToPerm K _ L)) rfl hζ0 hζr u w t x
  dsimp only at hrel
  rw [hL1, map_one, Units.val_one, inv_one, one_mul] at hrel
  rw [sum_fin_length_eq_getD hlen _ ζ, sum_fin_length_eq_getD hlen _ ζ, hrel]

/-! ### Multivariate Vandermonde polynomial separation (`poly_ne_zero_of_box 5`) -/

private lemma degreeOf_C_zero {σ : Type*} {R : Type*} [CommSemiring R] [DecidableEq σ] (i : σ) (c : R) :
    (MvPolynomial.C c : MvPolynomial σ R).degreeOf i = 0 := by
  simp

private lemma degreeOf_X_le {σ : Type*} {R : Type*} [CommSemiring R] [Nontrivial R]
    [DecidableEq σ] (i j : σ) :
    (MvPolynomial.X j : MvPolynomial σ R).degreeOf i ≤ 1 := by
  by_cases h : i = j <;> simp [MvPolynomial.degreeOf_X, h]

private lemma degreeOf_pow_le {σ : Type*} {R : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ) (P : MvPolynomial σ R) : ∀ m : ℕ, (P ^ m).degreeOf i ≤ m * P.degreeOf i
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ']
    refine (MvPolynomial.degreeOf_mul_le i P (P ^ m)).trans ?_
    have ih := degreeOf_pow_le i P m
    nlinarith

private lemma degreeOf_sum_le {σ α : Type*} {R : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ) (s : Finset α) (f : α → MvPolynomial σ R) {D : ℕ}
    (hf : ∀ a ∈ s, (f a).degreeOf i ≤ D) :
    (∑ a ∈ s, f a).degreeOf i ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_add_le i (f a) _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma degreeOf_prod_le {σ α : Type*} {R : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ) (s : Finset α) (f : α → MvPolynomial σ R) :
    (∏ a ∈ s, f a).degreeOf i ≤ ∑ a ∈ s, (f a).degreeOf i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_mul_le i (f a) _).trans (Nat.add_le_add_left ih _)

private noncomputable def cycMPoly {n : ℕ} (reps : List (Fin n)) (qm1 : ℕ)
    (ptFn : Fin n → ℕ → Fin n) (ℓv : Fin n → ℂ) (ζ : ℂ) (g : Perm (Fin n)) :
    MvPolynomial (Fin 3) ℂ :=
  ∏ v₀ ∈ reps.toFinset,
    ∑ r : Fin qm1, MvPolynomial.C (ζ ^ r.1) *
      ∑ d : Fin n, (MvPolynomial.X 0 ^ d.1 + MvPolynomial.X 2 * MvPolynomial.X 1 ^ d.1) *
        MvPolynomial.C ((ℓv (g (ptFn v₀ r.1))) ^ d.1)

private lemma eval_cycMPoly {n : ℕ} [NeZero n] (reps : List (Fin n)) (hnodup : reps.Nodup)
    (qm1 : ℕ) (hqm1 : 0 < qm1) (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (prim : FeN Lb bs) (ℓ : Fin n → ℂ) (ζ : ℂ) (hζ : ζ ^ qm1 = 1) (g : Perm (Fin n))
    (u w t : ℤ) :
    MvPolynomial.eval ![(u : ℂ), (w : ℂ), (t : ℂ)]
        (cycMPoly reps qm1 (linePt Lb bs k prim) ℓ ζ g) =
      ∑ r : Fin qm1, ((famLCycPoly Lb bs k prim qm1 reps u w t).getD r.1 ⟨[.const 0]⟩).eval
        (fun i => ℓ (g i)) * ζ ^ r.1 := by
  have hev := eval_cyclicPolyProdSLP_root hqm1
    (reps.map (famLLinePoly Lb bs k prim qm1 u w t)) (fun i => ℓ (g i)) hζ
  unfold famLCycPoly
  rw [hev]
  unfold cycMPoly
  rw [map_prod, List.map_map, list_prod_toFinset _ hnodup]
  refine Finset.prod_congr rfl fun v₀ _ => ?_
  dsimp only [Function.comp_def]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, MvPolynomial.eval_C, mul_comm (ζ ^ r.1)]
  congr 1
  have hrlt : r.1 < (famLLinePoly Lb bs k prim qm1 u w t v₀).length := by
    simp [famLLinePoly, r.2]
  rw [List.getD_eq_getElem _ _ hrlt]
  simp only [famLLinePoly, List.getElem_map, List.getElem_range]
  rw [eval_vdmCurveAt_powBase, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [map_mul, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

private lemma vandermonde_fin_zero {n : ℕ} {ℓv : Fin n → ℂ} (hinj : Function.Injective ℓv)
    {c : Fin n → ℂ} (hc : ∀ d : Fin n, ∑ i : Fin n, c i * (ℓv i) ^ d.1 = 0) :
    ∀ i : Fin n, c i = 0 := by
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde ℓv
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.2 (hinj.ne (ne_of_gt hj))
  have hvm : Matrix.vecMul c V = 0 := by
    ext d
    change ∑ i : Fin n, c i * V i d = 0
    simpa [V, Matrix.vandermonde_apply] using hc d
  have hc0 : c = 0 := by
    have := congrArg (fun v => Matrix.vecMul v V⁻¹) hvm
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv V (Ne.isUnit hdet), Matrix.vecMul_one,
      Matrix.zero_vecMul] at this
    exact this
  intro i
  exact congrFun hc0 i

private lemma cycMPoly_ne_mul {n : ℕ} [NeZero n] (reps : List (Fin n)) (_hnodup : reps.Nodup)
    (hne_reps : reps ≠ []) (qm1 : ℕ) (hqm2 : 2 ≤ qm1)
    (ptFn : Fin n → ℕ → Fin n)
    (hpt_inj : ∀ v₁ ∈ reps, ∀ v₂ ∈ reps, ∀ r₁ r₂ : Fin qm1,
      ptFn v₁ r₁.1 = ptFn v₂ r₂.1 → v₁ = v₂ ∧ r₁ = r₂)
    (ℓv : Fin n → ℂ) (hℓ_inj : Function.Injective ℓv)
    (g : Perm (Fin n)) (ζ₁ ζ₂ c : ℂ)
    (hne : ζ₁ = ζ₂ → c ≠ 1) :
    MvPolynomial.C c * cycMPoly reps qm1 ptFn ℓv ζ₁ g ≠ cycMPoly reps qm1 ptFn ℓv ζ₂ g := by
  classical
  let ℓ' : Fin n → ℂ := fun i => ℓv (g i)
  have hℓ'_inj : Function.Injective ℓ' := hℓ_inj.comp g.injective
  let Q : Fin n → ℂ → ℂ[X] := fun v₀ ζ =>
    ∑ r : Fin qm1, Polynomial.C (ζ ^ r.1) *
      ∑ d : Fin n, Polynomial.C ((ℓ' (ptFn v₀ r.1)) ^ d.1) * (Polynomial.X ^ d.1)
  have hcoeff_sum : ∀ {α : Type} (s : Finset α) (f : α → ℂ[X]) (m : ℕ),
      (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := fun s f m => by
    rw [← Polynomial.lcoeff_apply, map_sum]; rfl
  have hQ_coeff : ∀ v₀ ζ (d : Fin n),
      (Q v₀ ζ).coeff d.1 = ∑ r : Fin qm1, ζ ^ r.1 * (ℓ' (ptFn v₀ r.1)) ^ d.1 := fun v₀ ζ d => by
    simp only [Q, hcoeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb
      have : d.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro hd; exact absurd (Finset.mem_univ d) hd
  have hQ_ne : ∀ v₀ ∈ reps, ∀ ζ : ℂ, Q v₀ ζ ≠ 0 := by
    intro v₀ hv₀ ζ hq0
    have hall : ∀ d : Fin n, ∑ r : Fin qm1, ζ ^ r.1 * (ℓ' (ptFn v₀ r.1)) ^ d.1 = 0 := fun d => by
      have := congrArg (fun p : ℂ[X] => p.coeff d.1) hq0
      rwa [hQ_coeff, Polynomial.coeff_zero] at this
    let vec : Fin n → ℂ := fun i =>
      ∑ r : Fin qm1, if ptFn v₀ r.1 = i then ζ ^ r.1 else 0
    have hsum : ∀ d : Fin n, ∑ i : Fin n, vec i * (ℓ' i) ^ d.1 = 0 := fun d => by
      have hre : (∑ i : Fin n, vec i * (ℓ' i) ^ d.1) =
          ∑ r : Fin qm1, ζ ^ r.1 * (ℓ' (ptFn v₀ r.1)) ^ d.1 := by
        simp only [vec, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_eq_single (ptFn v₀ r.1)]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hre]; exact hall d
    have hvec0 := vandermonde_fin_zero hℓ'_inj hsum (ptFn v₀ 0)
    have heq1 : vec (ptFn v₀ 0) = 1 := by
      simp only [vec]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro r _ hr
        exact ite_eq_right (fun hpt => absurd ((hpt_inj v₀ hv₀ v₀ hv₀ r ⟨0, by omega⟩ hpt).2) hr)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq1] at hvec0
    exact one_ne_zero hvec0
  let lift0 : ℂ[X] →+* MvPolynomial (Fin 2) ℂ :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  let lift1 : ℂ[X] →+* MvPolynomial (Fin 2) ℂ :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
  have heval_sum : ∀ {α : Type} (s : Finset α) (f : α → ℂ[X]) (z : ℂ),
      (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := fun s f z => by
    rw [← Polynomial.coe_evalRingHom, map_sum]
  have hlift_cyc : ∀ ζ : ℂ, ∀ u w t : ℂ,
      MvPolynomial.eval ![u, w, t] (cycMPoly reps qm1 ptFn ℓv ζ g) =
        ∏ v₀ ∈ reps.toFinset, ((Q v₀ ζ).eval u + t * (Q v₀ ζ).eval w) := by
    intro ζ u w t
    unfold cycMPoly
    rw [map_prod]
    refine Finset.prod_congr rfl fun v₀ _ => ?_
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_add, map_pow, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    simp only [Q, heval_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [ℓ']
    ring
  intro hEq
  by_cases hzz : ζ₁ = ζ₂
  · subst hzz
    have hc1 : c - 1 ≠ 0 := sub_ne_zero.2 (hne rfl)
    have hmul0 : MvPolynomial.C (c - 1) * cycMPoly reps qm1 ptFn ℓv ζ₁ g = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul, hEq, sub_self]
    have hex : ∃ u : ℂ, MvPolynomial.eval ![u, 0, 0] (cycMPoly reps qm1 ptFn ℓv ζ₁ g) ≠ 0 := by
      let Pprod : ℂ[X] := ∏ v₀ ∈ reps.toFinset, Q v₀ ζ₁
      have hP0 : Pprod ≠ 0 := Finset.prod_ne_zero_iff.2 fun v₀ hv₀ =>
        hQ_ne v₀ (List.mem_toFinset.1 hv₀) ζ₁
      have hex' : ∃ u : ℂ, Pprod.eval u ≠ 0 := by
        by_contra hall; push Not at hall
        exact hP0 (Polynomial.funext fun u => by simp [hall u])
      obtain ⟨u, hu⟩ := hex'
      refine ⟨u, ?_⟩
      rw [hlift_cyc]
      simpa [Pprod, Polynomial.eval_prod] using hu
    obtain ⟨u, hu⟩ := hex
    have hev := congrArg (MvPolynomial.eval ![u, 0, 0]) hmul0
    simp only [map_mul, MvPolynomial.eval_C, map_zero, mul_eq_zero] at hev
    exact hu (hev.resolve_left hc1)
  rcases List.exists_mem_of_ne_nil reps hne_reps with ⟨v₁, hv₁⟩
  let A₁ : MvPolynomial (Fin 2) ℂ := lift0 (Q v₁ ζ₁)
  let B₁ : MvPolynomial (Fin 2) ℂ := lift1 (Q v₁ ζ₁)
  have hE0 : ∀ (u w : ℂ) (p : ℂ[X]), MvPolynomial.eval ![u, w] (lift0 p) = p.eval u := fun u w p => by
    simp only [lift0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum,
      Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum, map_mul, MvPolynomial.eval_C,
      map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero]
  have hE1 : ∀ (u w : ℂ) (p : ℂ[X]), MvPolynomial.eval ![u, w] (lift1 p) = p.eval w := fun u w p => by
    simp only [lift1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum,
      Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum, map_mul, MvPolynomial.eval_C,
      map_pow, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hB1_ne : B₁ ≠ 0 := by
    intro h0
    have hex : ∃ w : ℂ, (Q v₁ ζ₁).eval w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hQ_ne v₁ hv₁ ζ₁ (Polynomial.funext fun x => by simp [hall x])
    obtain ⟨w, hw⟩ := hex
    have hev := congrArg (MvPolynomial.eval ![0, w]) h0
    rw [show MvPolynomial.eval ![0, w] B₁ = (Q v₁ ζ₁).eval w from hE1 0 w _, map_zero] at hev
    exact hw hev
  let P2 : MvPolynomial (Fin 2) ℂ :=
    ∏ v₀ ∈ reps.toFinset, (lift0 (Q v₀ ζ₂) * B₁ - A₁ * lift1 (Q v₀ ζ₂))
  have hvanish : ∀ u w : ℂ, MvPolynomial.eval ![u, w] (P2 * B₁) = 0 := by
    intro u w
    by_cases hw : (Q v₁ ζ₁).eval w = 0
    · rw [map_mul, show MvPolynomial.eval ![u, w] B₁ = (Q v₁ ζ₁).eval w from hE1 u w _, hw, mul_zero]
    · let t := - (Q v₁ ζ₁).eval u / (Q v₁ ζ₁).eval w
      have hroot : (Q v₁ ζ₁).eval u + t * (Q v₁ ζ₁).eval w = 0 := by
        dsimp only [t]; field_simp [hw]; ring
      have hev := congrArg (MvPolynomial.eval ![u, w, t]) hEq
      rw [map_mul, MvPolynomial.eval_C, hlift_cyc, hlift_cyc] at hev
      have hLHS : ∏ v₀ ∈ reps.toFinset, ((Q v₀ ζ₁).eval u + t * (Q v₀ ζ₁).eval w) = 0 :=
        Finset.prod_eq_zero (List.mem_toFinset.2 hv₁) hroot
      rw [hLHS, mul_zero] at hev
      have hRHS : MvPolynomial.eval ![u, w] P2 =
          ((Q v₁ ζ₁).eval w) ^ reps.toFinset.card *
            ∏ v₀ ∈ reps.toFinset, ((Q v₀ ζ₂).eval u + t * (Q v₀ ζ₂).eval w) := by
        simp only [P2, map_prod, map_sub, map_mul, hE0, hE1, A₁, B₁]
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v₀ _ => ?_
        dsimp only [t]; field_simp [hw]; ring
      rw [map_mul, hRHS, ← hev, mul_zero, zero_mul]
  have hP2_0 : P2 = 0 := by
    have hPB0 : P2 * B₁ = 0 := by
      by_contra hnz
      let D := max ((P2 * B₁).degreeOf 0) ((P2 * B₁).degreeOf 1)
      obtain ⟨c2, _, hc2⟩ := poly_ne_zero_of_box 2 D (P2 * B₁) hnz fun i => by
        fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
      apply hc2
      have hfun : (fun i : Fin 2 => (c2 i : ℂ)) = ![(c2 0 : ℂ), (c2 1 : ℂ)] := by
        ext i; fin_cases i <;> rfl
      rw [hfun]
      exact hvanish (c2 0 : ℂ) (c2 1 : ℂ)
    exact (mul_eq_zero.1 hPB0).resolve_right hB1_ne
  obtain ⟨v₂, hv₂m, hv₂eq⟩ := Finset.prod_eq_zero_iff.1 hP2_0
  have hv₂ : v₂ ∈ reps := List.mem_toFinset.1 hv₂m
  have hcross : lift0 (Q v₂ ζ₂) * lift1 (Q v₁ ζ₁) = lift0 (Q v₁ ζ₁) * lift1 (Q v₂ ζ₂) :=
    sub_eq_zero.1 hv₂eq
  have hcoeff_prod : ∀ d₁ d₂ : Fin n,
      (Q v₂ ζ₂).coeff d₁.1 * (Q v₁ ζ₁).coeff d₂.1 =
        (Q v₁ ζ₁).coeff d₁.1 * (Q v₂ ζ₂).coeff d₂.1 := by
    intro d₁ d₂
    have h01 : ∀ (p q : ℂ[X]) (a b : ℕ),
        (lift0 p * lift1 q).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
          p.coeff a * q.coeff b := fun p q a b => by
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
          · intro h
            have h0 := congrFun (congrArg DFunLike.coe h) 0
            have h1 := congrFun (congrArg DFunLike.coe h) 1
            simp at h0 h1
            exact ⟨h0, h1⟩
          · rintro ⟨rfl, rfl⟩; rfl
        by_cases h : a' = a ∧ b' = b <;> simp [hiff, h]
      simp only [lift0, lift1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum,
        Polynomial.sum_def]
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
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => ?_
        simp [ha']
      · intro ha
        by_cases hca : p.coeff a = 0
        · simp [hca]
        · exact absurd (Polynomial.mem_support_iff.2 hca) ha
    have he := congrArg (fun M : MvPolynomial (Fin 2) ℂ =>
      M.coeff (Finsupp.single 0 d₁.1 + Finsupp.single 1 d₂.1)) hcross
    rwa [h01, h01] at he
  have hd0 : ∃ d₀ : Fin n, (Q v₁ ζ₁).coeff d₀.1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hq0 : Q v₁ ζ₁ = 0 := by
      ext m
      by_cases hm : m < n
      · exact hall ⟨m, hm⟩
      · have hdeg : (Q v₁ ζ₁).natDegree < n := by
          have hle : (Q v₁ ζ₁).natDegree ≤ n - 1 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            exact (Polynomial.natDegree_X_pow_le d.1).trans (by omega)
          have hnpos : 0 < n := NeZero.pos n
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact hQ_ne v₁ hv₁ ζ₁ hq0
  obtain ⟨d₀, hd₀⟩ := hd0
  let lam : ℂ := (Q v₂ ζ₂).coeff d₀.1 / (Q v₁ ζ₁).coeff d₀.1
  have hrel_d : ∀ d : Fin n, (Q v₂ ζ₂).coeff d.1 - lam * (Q v₁ ζ₁).coeff d.1 = 0 := fun d => by
    have := hcoeff_prod d d₀
    dsimp only [lam]
    field_simp [hd₀]
    linear_combination this
  let vec : Fin n → ℂ := fun i =>
    (∑ r : Fin qm1, if ptFn v₂ r.1 = i then ζ₂ ^ r.1 else 0) -
      lam * (∑ r : Fin qm1, if ptFn v₁ r.1 = i then ζ₁ ^ r.1 else 0)
  have hsum_vec : ∀ d : Fin n, ∑ i : Fin n, vec i * (ℓ' i) ^ d.1 = 0 := fun d => by
    have h1 : (∑ i : Fin n, (∑ r : Fin qm1, if ptFn v₂ r.1 = i then ζ₂ ^ r.1 else 0) * (ℓ' i) ^ d.1) =
        (Q v₂ ζ₂).coeff d.1 := by
      rw [hQ_coeff]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_eq_single (ptFn v₂ r.1)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ i : Fin n, (∑ r : Fin qm1, if ptFn v₁ r.1 = i then ζ₁ ^ r.1 else 0) * (ℓ' i) ^ d.1) =
        (Q v₁ ζ₁).coeff d.1 := by
      rw [hQ_coeff]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_eq_single (ptFn v₁ r.1)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [vec, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2]
    exact hrel_d d
  have hvec0 := vandermonde_fin_zero hℓ'_inj hsum_vec
  have hv12 : v₁ = v₂ := by
    by_contra hne_v
    have h0 := hvec0 (ptFn v₂ 0)
    dsimp only [vec] at h0
    have hs1 : (∑ r : Fin qm1, if ptFn v₂ r.1 = ptFn v₂ 0 then ζ₂ ^ r.1 else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro r _ hr
        exact ite_eq_right (fun hpt => absurd ((hpt_inj v₂ hv₂ v₂ hv₂ r ⟨0, by omega⟩ hpt).2) hr)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : (∑ r : Fin qm1, if ptFn v₁ r.1 = ptFn v₂ 0 then ζ₁ ^ r.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      exact ite_eq_right (fun hpt => absurd (hpt_inj v₁ hv₁ v₂ hv₂ r ⟨0, by omega⟩ hpt).1 hne_v)
    rw [hs1, hs2, mul_zero, sub_zero] at h0
    exact one_ne_zero h0
  subst hv12
  have hlam1 : lam = 1 := by
    have h0 := hvec0 (ptFn v₁ 0)
    dsimp only [vec] at h0
    have hs : ∀ ζ : ℂ, (∑ r : Fin qm1, if ptFn v₁ r.1 = ptFn v₁ 0 then ζ ^ r.1 else 0) = 1 := fun ζ => by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro r _ hr
        exact ite_eq_right (fun hpt => absurd ((hpt_inj v₁ hv₁ v₁ hv₁ r ⟨0, by omega⟩ hpt).2) hr)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs ζ₂, hs ζ₁, mul_one, sub_eq_zero] at h0
    exact h0.symm
  have h1 := hvec0 (ptFn v₁ 1)
  dsimp only [vec] at h1
  have hs' : ∀ ζ : ℂ, (∑ r : Fin qm1, if ptFn v₁ r.1 = ptFn v₁ 1 then ζ ^ r.1 else 0) = ζ := fun ζ => by
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro r _ hr
      exact ite_eq_right (fun hpt => absurd ((hpt_inj v₁ hv₁ v₁ hv₁ r ⟨1, by omega⟩ hpt).2) hr)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs' ζ₂, hs' ζ₁, hlam1, one_mul, sub_eq_zero] at h1
  exact hzz h1.symm

set_option maxHeartbeats 600000 in
/-- Existence of integer parameters `(u, w, t, t₀, Λ) ∈ {0..cosets.length² · n²}^5` such that
`famLThetaAt` separates all cosets in `cosets ⊆ ΓL_a(q) / SL_a(q)`. -/
lemma famL_box5_exists {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {σ : FeN Lb bs → K} {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) κ)
    (ho : κ (affO bs) = 0)
    (p e : ℕ) [Fact p.Prime] [CharP K p] (hcard : Fintype.card K = p ^ e) (he : 1 ≤ e)
    (hk2 : 2 ≤ k + 2) (hK3 : 3 ≤ Fintype.card K)
    {prim : FeN Lb bs} (hprim : Bse (Lb := Lb) (bs := bs) (k := k) prim)
    (hprim_ne : σ prim ≠ 0) (hprim_gen : Subgroup.zpowers (Units.mk0 (σ prim) hprim_ne) = ⊤)
    (qm1 : ℕ) (hqm1 : qm1 = Fintype.card Kˣ)
    (ℓv : Fin n → ℂ) (hℓ_inj : Function.Injective ℓv)
    (J_L : SLP n)
    (cosets : List (Perm (Fin n)))
    (hcosA0 : ∀ c ∈ cosets, c ∈ tr κ.symm (GammaL K (Fin (k + 2) → K)))
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ tr κ.symm (SLV K (Fin (k + 2) → K)),
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (hJ_sep : ∀ j₁ j₂ : Fin cosets.length, j₁ ≠ j₂ →
      ∀ (h₁ h₂ : Perm (Fin (k + 2) → K)),
        cosets.get j₁ = (permCongrHom κ.symm) h₁ →
        cosets.get j₂ = (permCongrHom κ.symm) h₂ →
        (∃ σ₁ σ₂ : K ≃+* K,
          (∀ r x, h₁ (r • x) = σ₁ r • h₁ x) ∧ (∀ r x, h₂ (r • x) = σ₂ r • h₂ x) ∧ σ₁ ≠ σ₂) →
        J_L.eval (fun i => ℓv (cosets.get j₁ i)) ≠ J_L.eval (fun i => ℓv (cosets.get j₂ i))) :
    ∃ (u w t t₀ Λ : ℕ),
      let B := cosets.length ^ 2 * n ^ 2
      u ≤ B ∧ w ≤ B ∧ t ≤ B ∧ t₀ ≤ B ∧ Λ ≤ B ∧
      Function.Injective (fun j : Fin cosets.length =>
        ((famLThetaAt Lb bs k prim qm1 (lineReps Lb (affO bs)) J_L u w t t₀ Λ).relabel
          (cosets.get j)).eval ℓv) := by
  classical
  let reps := lineReps Lb (affO bs)
  have hreps_nd : reps.Nodup := lineReps_nodup Lb (affO bs)
  have hqm2 : 2 ≤ qm1 := by rw [hqm1, Fintype.card_units]; omega
  have hqm1_pos : 0 < qm1 := by omega
  have hmul_eq : reps.length * qm1 = n - 1 := by
    rw [hqm1]; exact lineReps_card_mul_qm1 κ hι ho
  have hreps_pos : 1 ≤ reps.length := by
    by_contra h0
    have hr0 : reps.length = 0 := by omega
    rw [hr0, zero_mul] at hmul_eq
    have hn1 : n ≤ 1 := by omega
    have hlt : Fintype.card K ^ (k + 2) ≤ 1 := by
      have := Nat.card_congr κ
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_fun,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      rw [← this]
      exact hn1
    have h3 : 3 ≤ Fintype.card K ^ (k + 2) :=
      hK3.trans (Nat.le_self_pow (by omega) _)
    omega
  have hreps_ne : reps ≠ [] := fun h => by
    have : reps.length = 0 := by simp [h]
    omega
  let embed35 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.rename (fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin 5))
  have : NeZero (qm1 : ℂ) := ⟨Nat.cast_ne_zero.2 hqm1_pos.ne'⟩
  let Rset : Finset ℂ := ((Polynomial.cyclotomic qm1 ℂ).rootSet ℂ).toFinset
  have hR_card : Rset.card ≤ qm1 := by
    have hd : (Polynomial.cyclotomic qm1 ℂ).natDegree ≤ qm1 := by
      rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_le qm1
    have hsub := Polynomial.card_le_degree_of_subset_roots (p := Polynomial.cyclotomic qm1 ℂ)
      (Z := Rset) (fun z hz => by
        have hz' : z ∈ (Polynomial.cyclotomic qm1 ℂ).rootSet ℂ := Set.mem_toFinset.1 hz
        rw [Polynomial.mem_rootSet] at hz'
        exact (Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero qm1 ℂ)).2 hz'.2)
    exact hsub.trans hd
  have hR_prop : ∀ ζ ∈ Rset, ζ ≠ 0 ∧ ζ ^ qm1 = 1 ∧ IsPrimitiveRoot ζ qm1 := by
    intro ζ hζ
    have hmem : ζ ∈ (Polynomial.cyclotomic qm1 ℂ).rootSet ℂ := Set.mem_toFinset.1 hζ
    have hprimZ : IsPrimitiveRoot ζ qm1 :=
      (Polynomial.isRoot_cyclotomic_iff (n := qm1) (R := ℂ) (μ := ζ)).1
        ((Polynomial.mem_rootSet.1 hmem).2)
    exact ⟨hprimZ.ne_zero hqm1_pos.ne', hprimZ.pow_eq_one, hprimZ⟩
  let fzMP (g : Perm (Fin n)) : MvPolynomial (Fin 5) ℂ :=
    ∏ ζ ∈ Rset, (MvPolynomial.X 3 - embed35 (cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ g))
  let pairMP (j₁ j₂ : Fin cosets.length) : MvPolynomial (Fin 5) ℂ :=
    (fzMP (cosets.get j₁) - fzMP (cosets.get j₂)) +
      MvPolynomial.X 4 * MvPolynomial.C
        (J_L.eval (fun i => ℓv (cosets.get j₁ i)) - J_L.eval (fun i => ℓv (cosets.get j₂ i)))
  have hpair_ne : ∀ j₁ j₂ : Fin cosets.length, j₁ ≠ j₂ → pairMP j₁ j₂ ≠ 0 := by
    intro j₁ j₂ hne
    have hg1 := hcosA0 (cosets.get j₁) (List.get_mem cosets j₁)
    have hg2 := hcosA0 (cosets.get j₂) (List.get_mem cosets j₂)
    obtain ⟨h₁, ⟨σ₁, hadd₁, hsm₁⟩, h1_eq⟩ := hg1
    obtain ⟨h₂, ⟨σ₂, hadd₂, hsm₂⟩, h2_eq⟩ := hg2
    by_cases hσ : σ₁ = σ₂
    · intro h0
      let g21 : Perm (Fin n) := (cosets.get j₂)⁻¹ * cosets.get j₁
      have hg21_eq : g21 = (permCongrHom κ.symm) (h₂⁻¹ * h₁) := by
        dsimp only [g21]; rw [← h1_eq, ← h2_eq, ← map_inv, ← map_mul]; rfl
      let L21 : (Fin (k + 2) → K) ≃ₗ[K] (Fin (k + 2) → K) :=
        { toFun := fun v => h₂.symm (h₁ v)
          invFun := fun v => h₁.symm (h₂ v)
          left_inv := fun v => by simp
          right_inv := fun v => by simp
          map_add' := fun x y => by
            apply h₂.injective
            rw [Equiv.apply_symm_apply, hadd₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hadd₁]
          map_smul' := fun r x => by
            apply h₂.injective
            rw [Equiv.apply_symm_apply, RingHom.id_apply, hsm₂, Equiv.apply_symm_apply, hsm₁, hσ] }
      have hL21_perm : linearToPerm K _ L21 = h₂⁻¹ * h₁ := by ext v; rfl
      have hdet_ne : LinearEquiv.det L21 ≠ 1 := by
        intro h1
        have hmemSL : g21 ∈ tr κ.symm (SLV K (Fin (k + 2) → K)) := by
          refine ⟨linearToPerm K _ L21, ⟨L21, ?_, rfl⟩, ?_⟩
          · rw [SetLike.mem_coe, MonoidHom.mem_ker]; exact h1
          · rw [hg21_eq, hL21_perm]; rfl
        have heq12 : cosets.get j₁ = cosets.get j₂ * g21 := by simp [g21]
        exact hne (hcos_uniq j₁ j₂ g21 hmemSL heq12)
      have hcyc_rel : ∀ ζ ∈ Rset, ∃ cζ : ℂ, cζ ≠ 1 ∧
          cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ (cosets.get j₁) =
            MvPolynomial.C cζ * cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ (cosets.get j₂) := by
        intro ζ hζ
        obtain ⟨hζ0, hζ1, hζ_prim⟩ := hR_prop ζ hζ
        have hζ1' : ζ ^ Nat.card Kˣ = 1 := by rw [Nat.card_eq_fintype_card, ← hqm1]; exact hζ1
        have hζp' : IsPrimitiveRoot ζ (Nat.card Kˣ) := by
          rw [Nat.card_eq_fintype_card, ← hqm1]; exact hζ_prim
        let primU := Units.mk0 (σ prim) hprim_ne
        let chi := chiZeta primU hprim_gen ζ hζ0 hζ1'
        let cζ : ℂ := ((chi (LinearEquiv.det L21) : ℂˣ) : ℂ)⁻¹
        have hcζ1 : cζ ≠ 1 := by
          intro h1
          have hinv1 : ((chi (LinearEquiv.det L21) : ℂˣ) : ℂ) = 1 := inv_eq_one.1 h1
          exact chiZeta_ne_one_of_ne_one primU hprim_gen ζ hζ0 hζ1' hζp' hdet_ne hinv1
        refine ⟨cζ, hcζ1, ?_⟩
        let diffMP : MvPolynomial (Fin 3) ℂ :=
          cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ (cosets.get j₁) -
            MvPolynomial.C cζ * cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ (cosets.get j₂)
        by_contra hdiff_ne
        have hdiff_ne' : diffMP ≠ 0 := sub_ne_zero.2 hdiff_ne
        let D3 := max (diffMP.degreeOf 0) (max (diffMP.degreeOf 1) (diffMP.degreeOf 2))
        obtain ⟨c3, _, hc3ne⟩ := poly_ne_zero_of_box 3 D3 diffMP hdiff_ne' fun i => by
          fin_cases i
          · exact le_max_left _ _
          · exact (le_max_left _ _).trans (le_max_right _ _)
          · exact (le_max_right _ _).trans (le_max_right _ _)
        apply hc3ne
        have hev1 := eval_cycMPoly reps hreps_nd qm1 hqm1_pos Lb bs k prim ℓv ζ hζ1
          (cosets.get j₁) (c3 0) (c3 1) (c3 2)
        have hev2 := eval_cycMPoly reps hreps_nd qm1 hqm1_pos Lb bs k prim ℓv ζ hζ1
          (cosets.get j₂) (c3 0) (c3 1) (c3 2)
        have hrel := sl_and_gl_eval_famLCycPoly D κ hκ hι ho p e hcard he hk2 hprim hprim_ne hprim_gen
          qm1 hqm1 hqm1_pos (L := L21) g21 (by rw [hg21_eq, hL21_perm]) hζ0 hζ1 (c3 0) (c3 1) (c3 2)
          (fun i => ℓv (cosets.get j₂ i))
        dsimp only at hrel
        have hcomp : (fun i => ℓv (cosets.get j₂ (g21 i))) = fun i => ℓv (cosets.get j₁ i) := by
          ext i; simp [g21]
        rw [hcomp] at hrel
        have hfun3 : (fun i : Fin 3 => (c3 i : ℂ)) = ![(c3 0 : ℂ), (c3 1 : ℂ), (c3 2 : ℂ)] := by
          ext i; fin_cases i <;> rfl
        rw [hfun3]
        simp only [diffMP, map_sub, map_mul, MvPolynomial.eval_C, hev1, hev2]
        exact sub_eq_zero.2 hrel
      have hRne : Rset.Nonempty := by
        let ζ₀ := Complex.exp (2 * ↑Real.pi * Complex.I / (qm1 : ℂ))
        have hpr : IsPrimitiveRoot ζ₀ qm1 := Complex.isPrimitiveRoot_exp qm1 hqm1_pos.ne'
        refine ⟨ζ₀, Set.mem_toFinset.2 ?_⟩
        rw [Polynomial.mem_rootSet]
        exact ⟨Polynomial.cyclotomic_ne_zero qm1 ℂ, (Polynomial.isRoot_cyclotomic_iff).2 hpr⟩
      obtain ⟨ζ₁, hζ₁⟩ := hRne
      obtain ⟨cζ₁, hcζ1, hrel₁⟩ := hcyc_rel ζ₁ hζ₁
      let evalSubst : MvPolynomial (Fin 5) ℂ →+* MvPolynomial (Fin 3) ℂ :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
          if hi : i.1 < 3 then MvPolynomial.X ⟨i.1, hi⟩
          else if i.1 = 3 then cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ₁ (cosets.get j₁)
          else 0)
      have hev_embed : ∀ P : MvPolynomial (Fin 3) ℂ, evalSubst (embed35 P) = P := fun P => by
        have hhom : evalSubst.comp embed35.toRingHom = RingHom.id (MvPolynomial (Fin 3) ℂ) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [evalSubst, embed35]
          · intro i; simp [evalSubst, embed35]
        exact RingHom.congr_fun hhom P
      have hev_pair := congrArg evalSubst h0
      have hev_fz1 : evalSubst (fzMP (cosets.get j₁)) = 0 := by
        simp only [fzMP, map_prod, map_sub, hev_embed]
        refine Finset.prod_eq_zero hζ₁ ?_
        simp [evalSubst]
      have hev_x4 : evalSubst (MvPolynomial.X 4 * MvPolynomial.C
          (J_L.eval (fun i => ℓv (cosets.get j₁ i)) - J_L.eval (fun i => ℓv (cosets.get j₂ i)))) = 0 := by
        simp [evalSubst]
      dsimp only [pairMP] at hev_pair
      rw [map_add, map_sub, hev_fz1, zero_sub, hev_x4, add_zero, map_zero, neg_eq_zero] at hev_pair
      simp only [fzMP, map_prod, map_sub, hev_embed] at hev_pair
      obtain ⟨ζ₂, hζ₂, hζeq⟩ := Finset.prod_eq_zero_iff.1 hev_pair
      have hX3 : evalSubst (MvPolynomial.X 3) =
          cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ₁ (cosets.get j₁) := by
        simp [evalSubst]
      rw [hX3, hrel₁, sub_eq_zero] at hζeq
      have hpt_inj : ∀ v₁ ∈ reps, ∀ v₂ ∈ reps, ∀ r₁ r₂ : Fin qm1,
          linePt Lb bs k prim v₁ r₁.1 = linePt Lb bs k prim v₂ r₂.1 → v₁ = v₂ ∧ r₁ = r₂ := by
        have hp := (linePt_inj D κ hκ hι ho hprim hprim_ne hprim_gen).2
        intro v₁ hv₁ v₂ hv₂ r₁ r₂ hpt
        have he1 := hp v₁ hv₁ v₂ hv₂ ⟨r₁.1, hqm1 ▸ r₁.2⟩ ⟨r₂.1, hqm1 ▸ r₂.2⟩ hpt
        exact ⟨he1.1, Fin.ext (congrArg (Fin.val (n := Fintype.card Kˣ)) he1.2)⟩
      exact cycMPoly_ne_mul reps hreps_nd hreps_ne qm1 hqm2 (linePt Lb bs k prim) hpt_inj
        ℓv hℓ_inj (cosets.get j₂) ζ₁ ζ₂ cζ₁ (fun _ => hcζ1) hζeq
    · intro h0
      have hneJ := hJ_sep j₁ j₂ hne h₁ h₂ h1_eq.symm h2_eq.symm
        ⟨σ₁, σ₂, fun r x => hsm₁ r x, fun r x => hsm₂ r x, hσ⟩
      let v0 : Fin 5 → ℂ := fun _ => 0
      let v1 : Fin 5 → ℂ := fun i => if i = 4 then 1 else 0
      have hev0 := congrArg (MvPolynomial.eval v0) h0
      have hev1 := congrArg (MvPolynomial.eval v1) h0
      have hfz_indep : ∀ g, MvPolynomial.eval v1 (fzMP g) = MvPolynomial.eval v0 (fzMP g) := fun g => by
        simp only [fzMP, map_prod, map_sub, MvPolynomial.eval_X, embed35, MvPolynomial.eval_rename]
        refine Finset.prod_congr rfl fun ζ _ => ?_
        have hv3 : v1 3 = v0 3 := by simp [v0, v1]
        have hcomp : (v1 ∘ fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin 5)) =
            (v0 ∘ fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin 5)) := by
          ext i; fin_cases i <;> simp [v0, v1]
        rw [hv3, hcomp]
      have h40 : v0 4 = 0 := rfl
      have h41 : v1 4 = 1 := by simp [v1]
      simp only [pairMP, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        h40, h41, zero_mul, add_zero, one_mul, hfz_indep, map_zero] at hev0 hev1
      rw [hev0, zero_add] at hev1
      exact hneJ (sub_eq_zero.1 hev1)
  let PairT := {p : Fin cosets.length × Fin cosets.length // p.1 ≠ p.2}
  let bigMP : MvPolynomial (Fin 5) ℂ := ∏ p : PairT, pairMP p.1.1 p.1.2
  have hbig_ne : bigMP ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => hpair_ne p.1.1 p.1.2 p.2
  have hpair_deg : ∀ j₁ j₂ (i : Fin 5), (pairMP j₁ j₂).degreeOf i ≤ n ^ 2 := by
    have hfz_deg : ∀ g (i : Fin 5), (fzMP g).degreeOf i ≤ n ^ 2 := fun g i => by
      refine (degreeOf_prod_le i Rset _).trans ?_
      have hfac_d : ∀ ζ ∈ Rset,
          (MvPolynomial.X 3 - embed35 (cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ g)).degreeOf i ≤
            if i.1 < 3 then
              if i.1 = 2 then reps.length else reps.length * n
            else if i.1 = 3 then 1 else 0 := by
        intro ζ _
        refine (MvPolynomial.degreeOf_sub_le i _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.degreeOf_X]
          fin_cases i <;> simp
        · have hemb_eq : embed35 (cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ g) =
              ∏ v₀ ∈ reps.toFinset, ∑ r : Fin qm1, MvPolynomial.C (ζ ^ r.1) *
                ∑ d : Fin n, (MvPolynomial.X 0 ^ d.1 + MvPolynomial.X 2 * MvPolynomial.X 1 ^ d.1) *
                  MvPolynomial.C ((ℓv (g (linePt Lb bs k prim v₀ r.1))) ^ d.1) := by
            simp only [cycMPoly, embed35, map_prod, map_sum, map_mul, map_add, map_pow,
              MvPolynomial.rename_C, MvPolynomial.rename_X]
            rfl
          rw [hemb_eq]
          refine (degreeOf_prod_le i reps.toFinset _).trans ?_
          have hcardR : reps.toFinset.card = reps.length := List.toFinset_card_of_nodup hreps_nd
          have hsum_fac : ∀ v₀ : Fin n,
              (∑ r : Fin qm1, MvPolynomial.C (ζ ^ r.1) *
                ∑ d : Fin n, (MvPolynomial.X 0 ^ d.1 + MvPolynomial.X 2 * MvPolynomial.X 1 ^ d.1) *
                  MvPolynomial.C ((ℓv (g (linePt Lb bs k prim v₀ r.1))) ^ d.1) : MvPolynomial (Fin 5) ℂ).degreeOf i ≤
                if i.1 < 3 then (if i.1 = 2 then 1 else n) else 0 := fun v₀ => by
            refine degreeOf_sum_le i _ _ fun r _ => ?_
            refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
            rw [degreeOf_C_zero, zero_add]
            refine degreeOf_sum_le i _ _ fun d _ => ?_
            refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
            rw [degreeOf_C_zero, add_zero]
            refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
            · have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℂ).degreeOf i =
                  if i = 0 then 1 else 0 := MvPolynomial.degreeOf_X i 0
              have hp := degreeOf_pow_le i (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℂ) d.1
              rw [h0] at hp
              fin_cases i <;> simp at hp ⊢ <;> omega
            · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
              have h2 : (MvPolynomial.X 2 : MvPolynomial (Fin 5) ℂ).degreeOf i =
                  if i = 2 then 1 else 0 := MvPolynomial.degreeOf_X i 2
              have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 5) ℂ).degreeOf i =
                  if i = 1 then 1 else 0 := MvPolynomial.degreeOf_X i 1
              have hp := degreeOf_pow_le i (MvPolynomial.X 1 : MvPolynomial (Fin 5) ℂ) d.1
              rw [h1] at hp
              fin_cases i <;> simp at h2 hp ⊢ <;> omega
          calc ∑ v₀ ∈ reps.toFinset, _
              ≤ ∑ _v₀ ∈ reps.toFinset, (if i.1 < 3 then (if i.1 = 2 then 1 else n) else 0) :=
                Finset.sum_le_sum fun v₀ _ => hsum_fac v₀
            _ = reps.length * (if i.1 < 3 then (if i.1 = 2 then 1 else n) else 0) := by
                simp [hcardR]
            _ ≤ if i.1 < 3 then (if i.1 = 2 then reps.length else reps.length * n)
                else if i.1 = 3 then 1 else 0 := by
                fin_cases i <;> simp
      calc ∑ ζ ∈ Rset, _
          ≤ ∑ _ζ ∈ Rset, (if i.1 < 3 then
              if i.1 = 2 then reps.length else reps.length * n
            else if i.1 = 3 then 1 else 0) := Finset.sum_le_sum hfac_d
        _ = Rset.card * (if i.1 < 3 then
              if i.1 = 2 then reps.length else reps.length * n
            else if i.1 = 3 then 1 else 0) := by simp
        _ ≤ n ^ 2 := by
            have hRn : Rset.card ≤ qm1 := hR_card
            have h1 : qm1 * reps.length = n - 1 := by rw [mul_comm]; exact hmul_eq
            fin_cases i <;> simp
            · calc Rset.card * (reps.length * n) ≤ qm1 * (reps.length * n) :=
                    Nat.mul_le_mul_right _ hRn
                _ = (qm1 * reps.length) * n := by ring
                _ = (n - 1) * n := by rw [h1]
                _ ≤ n * n := Nat.mul_le_mul_right n (Nat.sub_le n 1)
                _ = n ^ 2 := by ring
            · calc Rset.card * (reps.length * n) ≤ qm1 * (reps.length * n) :=
                    Nat.mul_le_mul_right _ hRn
                _ = (qm1 * reps.length) * n := by ring
                _ = (n - 1) * n := by rw [h1]
                _ ≤ n * n := Nat.mul_le_mul_right n (Nat.sub_le n 1)
                _ = n ^ 2 := by ring
            · calc Rset.card * reps.length ≤ qm1 * reps.length := Nat.mul_le_mul_right _ hRn
                _ = n - 1 := h1
                _ ≤ n ^ 2 := (Nat.sub_le n 1).trans (Nat.le_self_pow (by norm_num) n)
            · calc Rset.card ≤ qm1 := hRn
                _ ≤ reps.length * qm1 := Nat.le_mul_of_pos_left qm1 hreps_pos
                _ = n - 1 := hmul_eq
                _ ≤ n ^ 2 := (Nat.sub_le n 1).trans (Nat.le_self_pow (by norm_num) n)
    intro j₁ j₂ i
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le
      ((MvPolynomial.degreeOf_sub_le i _ _).trans (max_le (hfz_deg _ i) (hfz_deg _ i))) ?_)
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [degreeOf_C_zero, add_zero]
    exact (degreeOf_X_le i 4).trans (by nlinarith [NeZero.pos n])
  have hbig_deg : ∀ i : Fin 5, bigMP.degreeOf i ≤ cosets.length ^ 2 * n ^ 2 := fun i => by
    refine (degreeOf_prod_le i Finset.univ _).trans ?_
    have hcardP : Fintype.card PairT ≤ cosets.length ^ 2 := by
      calc Fintype.card PairT ≤ Fintype.card (Fin cosets.length × Fin cosets.length) :=
            Fintype.card_subtype_le _
        _ = cosets.length ^ 2 := by simp [sq]
    calc ∑ p : PairT, (pairMP p.1.1 p.1.2).degreeOf i
        ≤ ∑ _p : PairT, n ^ 2 := Finset.sum_le_sum fun p _ => hpair_deg p.1.1 p.1.2 i
      _ = Fintype.card PairT * n ^ 2 := by simp
      _ ≤ cosets.length ^ 2 * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hcardP
  obtain ⟨c5, hc5B, hc5ne⟩ := poly_ne_zero_of_box 5 (cosets.length ^ 2 * n ^ 2) bigMP hbig_ne hbig_deg
  obtain ⟨u, hu_eq⟩ := Int.eq_ofNat_of_zero_le (hc5B 0).1
  obtain ⟨w, hw_eq⟩ := Int.eq_ofNat_of_zero_le (hc5B 1).1
  obtain ⟨t, ht_eq⟩ := Int.eq_ofNat_of_zero_le (hc5B 2).1
  obtain ⟨t₀, ht0_eq⟩ := Int.eq_ofNat_of_zero_le (hc5B 3).1
  obtain ⟨Λ, hLam_eq⟩ := Int.eq_ofNat_of_zero_le (hc5B 4).1
  have hu : u ≤ cosets.length ^ 2 * n ^ 2 := by
    have := (hc5B 0).2; rw [hu_eq] at this; exact_mod_cast this
  have hw : w ≤ cosets.length ^ 2 * n ^ 2 := by
    have := (hc5B 1).2; rw [hw_eq] at this; exact_mod_cast this
  have ht : t ≤ cosets.length ^ 2 * n ^ 2 := by
    have := (hc5B 2).2; rw [ht_eq] at this; exact_mod_cast this
  have ht0 : t₀ ≤ cosets.length ^ 2 * n ^ 2 := by
    have := (hc5B 3).2; rw [ht0_eq] at this; exact_mod_cast this
  have hLam : Λ ≤ cosets.length ^ 2 * n ^ 2 := by
    have := (hc5B 4).2; rw [hLam_eq] at this; exact_mod_cast this
  refine ⟨u, w, t, t₀, Λ, hu, hw, ht, ht0, hLam, fun j₁ j₂ heq => ?_⟩
  by_contra hne
  apply hc5ne
  simp only [bigMP, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨(j₁, j₂), hne⟩) ?_
  have hlen : (famLCycPoly Lb bs k prim qm1 reps u w t).length = qm1 :=
    cyclicPolyProdSLP_length hqm1_pos _
  have hev_fz : ∀ g : Perm (Fin n),
      MvPolynomial.eval (fun i : Fin 5 => (c5 i : ℂ)) (fzMP g) =
        ((famLFZ Lb bs k prim qm1 reps u w t t₀).relabel g).eval ℓv := fun g => by
    have hp1 := eval_p1ResSLP qm1 hqm2 t₀ (famLCycPoly Lb bs k prim qm1 reps u w t) (fun i => ℓv (g i))
    rw [SLP.eval_relabel]
    change _ = (p1ResSLP qm1 t₀ _).eval (fun i => ℓv (g i))
    rw [hp1]
    simp only [fzMP, map_prod, map_sub, MvPolynomial.eval_X]
    refine Finset.prod_congr rfl fun ζ hζ => ?_
    obtain ⟨_, hζ1, _⟩ := hR_prop ζ hζ
    have hev3 := eval_cycMPoly reps hreps_nd qm1 hqm1_pos Lb bs k prim ℓv ζ hζ1 g u w t
    have hemb : MvPolynomial.eval (fun i : Fin 5 => (c5 i : ℂ))
          (embed35 (cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ g)) =
        MvPolynomial.eval ![((u : ℤ) : ℂ), ((w : ℤ) : ℂ), ((t : ℤ) : ℂ)]
          (cycMPoly reps qm1 (linePt Lb bs k prim) ℓv ζ g) := by
      simp only [embed35, MvPolynomial.eval_rename]
      have hfun : ((fun i : Fin 5 => (c5 i : ℂ)) ∘ fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin 5)) =
          ![((u : ℤ) : ℂ), ((w : ℤ) : ℂ), ((t : ℤ) : ℂ)] := by
        ext i; fin_cases i <;> simp [hu_eq, hw_eq, ht_eq]
      rw [hfun]
    rw [ht0_eq, hemb, hev3, sum_fin_length_eq_getD hlen _ ζ]
  have hev_th : ∀ g : Perm (Fin n),
      ((famLThetaAt Lb bs k prim qm1 reps J_L u w t t₀ Λ).relabel g).eval ℓv =
        ((famLFZ Lb bs k prim qm1 reps u w t t₀).relabel g).eval ℓv +
          (Λ : ℂ) * J_L.eval (fun i => ℓv (g i)) := fun g => by
    rw [SLP.eval_relabel, SLP.eval_relabel, eval_famLThetaAt]
    simp only [Int.cast_natCast]; rfl
  simp only [pairMP, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    hev_fz]
  rw [hLam_eq, Int.cast_natCast]
  have h12 : ((famLThetaAt Lb bs k prim qm1 reps J_L u w t t₀ Λ).relabel (cosets.get j₁)).eval ℓv =
      ((famLThetaAt Lb bs k prim qm1 reps J_L u w t t₀ Λ).relabel (cosets.get j₂)).eval ℓv := heq
  rw [hev_th (cosets.get j₁), hev_th (cosets.get j₂)] at h12
  linear_combination h12

end GaloisGroups.E2E.Primitive.ComplexA4Bridge

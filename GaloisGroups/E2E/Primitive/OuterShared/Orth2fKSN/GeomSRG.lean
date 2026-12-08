import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomScheme

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Collinearity SRG Decomposition
(`OuterShared.Orth2fKSN.GeomSRG`)

This module proves the orthogonal collinearity strongly regular graph (SRG) decomposition on
`ValidOrth2fQuad` / `ValidOrth2fGeomInput`:
- `hyperbolicPerp_Q0_card` and `hyperbolicPerp_Q0_card_exact`: isotropic point counts in the
  orthogonal complement of a hyperbolic pair `(e, f)`.
- `ValidOrth2fQuad.sReps_card_mul_sub_one`: general projective point–vector correspondence.
- `ValidOrth2fGeomInput.adjS_srg`: symmetry, trace `0`, regularity `q * orthSCard (m₀ - 1) q ε`,
  and `(A - r_S I)(A - s_2 I) = μ J` for `adjSMat inp`.
- `ValidOrth2fGeomInput.b1_vs_srg_spec`: exact dimension, linear independence, and eigenspace
  identifications for `buildB1Block inp` and `buildVSBlock inp`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section CollinearitySRG

/-- Cardinality relation between isotropic vectors in `V` and in the hyperbolic orthogonal
complement `V' = perpSubmodule qs e f`. -/
theorem hyperbolicPerp_Q0_card {F V : Type*} [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V]
    (qs : Char2QuadSpace F V) {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank F V = 2 * n)
    (e f : V) (heQ : qs.Q e = 0) (hfQ : qs.Q f = 0) (hef : qs.B e f = 1) :
    let V' := perpSubmodule qs e f
    Module.finrank F V' = 2 * n - 2 ∧
      (Nat.card {v : V // qs.Q v = 0} : ℤ) =
        (Fintype.card F : ℤ) * (Nat.card {v' : V' // qs.Q v'.1 = 0} : ℤ) +
          ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (2 * n - 2) := by
  intro V'
  let _instFV : Fintype V := Fintype.ofFinite V
  let split := hyperbolicSplitEquiv qs e f heQ hfQ hef
  have hV'_dim : Module.finrank F V' = 2 * n - 2 := by
    have hcard := LinearEquiv.finrank_eq split
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim] at hcard
    dsimp only [V'] at *
    omega
  have hV'_card : Fintype.card V' = (Fintype.card F) ^ (2 * n - 2) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V'), hV'_dim]
  let nzF := {b : F // b ≠ 0}
  have heqv : {v : V // qs.Q v = 0} ≃ (F × {v' : V' // qs.Q v'.1 = 0}) ⊕ (nzF × V') :=
    { toFun := fun ⟨v, hvQ⟩ =>
        let p := split v
        if hb : p.1.2 = 0 then
          .inl (p.1.1, ⟨p.2, by
            have hv : v = p.1.1 • e + p.1.2 • f + p.2.1 := (split.left_inv v).symm
            have hQ := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef p.1.1 p.1.2 p.2
            rw [← hv, hvQ, hb, mul_zero, zero_add] at hQ
            exact hQ.symm⟩)
        else
          .inr (⟨p.1.2, hb⟩, p.2)
      invFun := fun x => match x with
        | .inl (a, ⟨v', hv'⟩) =>
          ⟨split.symm ((a, 0), v'), by
            have hsymm : split.symm ((a, 0), v') = a • e + (0 : F) • f + v'.1 := rfl
            rw [hsymm, hyperbolicSplitEquiv_Q qs e f heQ hfQ hef, mul_zero, zero_add, hv']⟩
        | .inr (⟨b, hb⟩, v') =>
          ⟨split.symm ((b⁻¹ * qs.Q v'.1, b), v'), by
            have hsymm : split.symm ((b⁻¹ * qs.Q v'.1, b), v') =
              (b⁻¹ * qs.Q v'.1) • e + b • f + v'.1 := rfl
            rw [hsymm, hyperbolicSplitEquiv_Q qs e f heQ hfQ hef, mul_right_comm,
              inv_mul_cancel₀ hb, one_mul, CharTwo.add_self_eq_zero]⟩
      left_inv := fun ⟨v, hvQ⟩ => Subtype.ext (by
        dsimp only
        by_cases hb : (split v).1.2 = 0
        · simp only [hb, ↓reduceDIte]
          have hpair : (((split v).1.1, (0 : F)), (split v).2) = split v :=
            Prod.ext (Prod.ext rfl hb.symm) rfl
          rw [hpair]; exact split.left_inv v
        · simp only [hb, ↓reduceDIte]
          have hv : v = (split v).1.1 • e + (split v).1.2 • f + (split v).2.1 :=
            (split.left_inv v).symm
          have hQ := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef
            (split v).1.1 (split v).1.2 (split v).2
          rw [← hv, hvQ] at hQ
          have hmul : (split v).1.1 * (split v).1.2 = qs.Q (split v).2.1 := by
            have hadd := congrArg (· + qs.Q (split v).2.1) hQ.symm
            simpa [add_assoc, CharTwo.add_self_eq_zero] using hadd
          have ha : (split v).1.2⁻¹ * qs.Q (split v).2.1 = (split v).1.1 := by
            rw [← hmul, mul_comm (split v).1.1, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
          have hpair : (((split v).1.2⁻¹ * qs.Q (split v).2.1, (split v).1.2), (split v).2) = split v :=
            Prod.ext (Prod.ext ha rfl) rfl
          rw [hpair]; exact split.left_inv v)
      right_inv := fun x => by
        rcases x with ⟨a, ⟨v', hv'⟩⟩ | ⟨⟨b, hb⟩, v'⟩
        · dsimp only
          have hr := split.apply_symm_apply ((a, (0 : F)), v')
          have h0 : (split (split.symm ((a, (0 : F)), v'))).1.2 = 0 := by rw [hr]
          rw [dite_eq_left h0]
          exact congrArg Sum.inl (Prod.ext (congrArg (fun p => p.1.1) hr)
            (Subtype.ext (congrArg (fun p : (F × F) × V' => p.2) hr)))
        · dsimp only
          have hr := split.apply_symm_apply ((b⁻¹ * qs.Q v'.1, b), v')
          have hne : (split (split.symm ((b⁻¹ * qs.Q v'.1, b), v'))).1.2 ≠ 0 := by rw [hr]; exact hb
          rw [dite_eq_right hne]
          exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg (fun p => p.1.2) hr))
            (congrArg (fun p : (F × F) × V' => p.2) hr)) }
  refine ⟨hV'_dim, ?_⟩
  have hcard := Fintype.card_congr heqv
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hV'_card] at hcard
  have hnz : Fintype.card nzF = Fintype.card F - 1 := by
    simp [nzF]
  rw [hnz] at hcard
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hz := congrArg (Nat.cast (R := ℤ)) hcard
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_pow, Nat.cast_one] at hz
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hz

/-- Exact isotropic point and nonzero-vector count on the perpendicular of a hyperbolic pair
when `n ≥ 2`. -/
theorem hyperbolicPerp_Q0_card_exact {F V : Type*} [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V]
    (qs : Char2QuadSpace F V) {n : ℕ} (hn : 2 ≤ n) (hdim : Module.finrank F V = 2 * n)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hQ0 : (Nat.card {v : V // qs.Q v = 0} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * n - 1) +
        ε * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (n - 1))
    (e f : V) (heQ : qs.Q e = 0) (hfQ : qs.Q f = 0) (hef : qs.B e f = 1) :
    let V' := perpSubmodule qs e f
    let q := Fintype.card F
    Module.finrank F V' = 2 * (n - 1) ∧
      (Nat.card {v' : V' // qs.Q v'.1 = 0} : ℤ) =
        (q : ℤ) ^ (2 * (n - 1) - 1) + ε * ((q : ℤ) - 1) * (q : ℤ) ^ (n - 2) ∧
      (Nat.card {v' : V' // v' ≠ 0 ∧ qs.Q v'.1 = 0} : ℤ) =
        ((q : ℤ) - 1) * orthSCard (n - 1) q ε := by
  intro V' q
  let _instFV : Fintype V := Fintype.ofFinite V
  obtain ⟨hdim', hrel⟩ := hyperbolicPerp_Q0_card qs (by omega) hdim e f heQ hfQ hef
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_ne : (q : ℤ) ≠ 0 := by omega
  have hq_pow1 : (q : ℤ) ^ (2 * n - 1) = (q : ℤ) * (q : ℤ) ^ (2 * n - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hq_pow2 : (q : ℤ) ^ (2 * n - 2) = (q : ℤ) * (q : ℤ) ^ (2 * (n - 1) - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hq_pow3 : (q : ℤ) ^ (n - 1) = (q : ℤ) * (q : ℤ) ^ (n - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hmul : (q : ℤ) * (Nat.card {v' : V' // qs.Q v'.1 = 0} : ℤ) =
      (q : ℤ) * ((q : ℤ) ^ (2 * (n - 1) - 1) + ε * ((q : ℤ) - 1) * (q : ℤ) ^ (n - 2)) := by
    rw [hQ0, hq_pow1, hq_pow2, hq_pow3] at hrel
    linarith
  have hQ0' : (Nat.card {v' : V' // qs.Q v'.1 = 0} : ℤ) =
      (q : ℤ) ^ (2 * (n - 1) - 1) + ε * ((q : ℤ) - 1) * (q : ℤ) ^ (n - 2) :=
    mul_left_cancel₀ hq_ne hmul
  have hnz_eq : {v' : V' // qs.Q v'.1 = 0} ≃ Unit ⊕ {v' : V' // v' ≠ 0 ∧ qs.Q v'.1 = 0} :=
    { toFun := fun ⟨v', hv'⟩ => if h0 : v' = 0 then .inl () else .inr ⟨v', h0, hv'⟩
      invFun := fun x => match x with
        | .inl () => ⟨0, by simpa using qs.Q_smul 0 0⟩
        | .inr ⟨v', _, hv'⟩ => ⟨v', hv'⟩
      left_inv := fun ⟨v', _⟩ => by
        by_cases h0 : v' = 0
        · subst h0; simp
        · simp [h0]
      right_inv := fun x => by
        rcases x with ⟨⟩ | ⟨v', h0, _⟩
        · simp
        · simp [h0] }
  have hnz_card : (Nat.card {v' : V' // v' ≠ 0 ∧ qs.Q v'.1 = 0} : ℤ) =
      (Nat.card {v' : V' // qs.Q v'.1 = 0} : ℤ) - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) (Fintype.card_congr hnz_eq)
    rw [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one] at h
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    linarith
  refine ⟨by rw [hdim']; omega, hQ0', ?_⟩
  rw [hnz_card, hQ0']
  have hS := orthSCard_mul_sub_one (n - 1) q ε hε (by omega) hq2
  have h_pow_mul : (q : ℤ) ^ (n - 1) * (q : ℤ) ^ (n - 2) = (q : ℤ) ^ (2 * (n - 1) - 1) := by
    rw [← pow_add]; congr 1; omega
  have he2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  rw [show ((n - 1) - 1) = n - 2 by omega] at hS
  rw [mul_comm ((q : ℤ) - 1), hS]
  rw [hq_pow3] at h_pow_mul ⊢
  nlinarith [h_pow_mul, he2]

/-- Projective point-vector correspondence for any scalar-invariant predicate `P` on `F^{2m₀}`. -/
theorem ValidOrth2fQuad.sReps_card_mul_sub_one {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (P : (Fin (2 * inp.m₀) → F2qCarrier inp.ops) → Prop)
    (hP : ∀ c : F2qCarrier inp.ops, c ≠ 0 → ∀ v, P (c • v) ↔ P v) :
    let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
    Fintype.card {s : Fin inp.sReps.length // P (fun k => ⟨inp.sReps[s] k⟩)} * (inp.q - 1) =
      Fintype.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // v ≠ 0 ∧ qs.Q v = 0 ∧ P v} := by
  intro qs
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  let S_P := {s : Fin inp.sReps.length // P (fun k => (⟨inp.sReps[s] k⟩ : F2qCarrier inp.ops))}
  let nzC := {c : F2qCarrier inp.ops // c ≠ 0}
  let V_P := {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // v ≠ 0 ∧ qs.Q v = 0 ∧ P v}
  have hbij : V_P ≃ S_P × nzC :=
    { toFun := fun x =>
        let sr := findSRepForVec hv hF x.1 x.2.1 x.2.2.1
        let hc := sRepCoeffOfProjEqB hv.hops hF inp.sReps[sr.1] x.1 sr.2
        have hPs : P (fun k => (⟨inp.sReps[sr.1] k⟩ : F2qCarrier inp.ops)) := by
          have h1 : P x.1 := x.2.2.2
          rw [hc.2.2] at h1
          exact (hP hc.1 hc.2.1 _).1 h1
        (⟨sr.1, hPs⟩, ⟨hc.1, hc.2.1⟩)
      invFun := fun ⟨⟨s, hsP⟩, ⟨c, hc⟩⟩ =>
        ⟨c • (fun k => (⟨inp.sReps[s] k⟩ : F2qCarrier inp.ops)),
         fun h0 => by
           obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[s] (List.getElem_mem s.2)
           have hk0' : (⟨inp.sReps[s] k0⟩ : F2qCarrier inp.ops) ≠ 0 := fun hz0 =>
             hk0 (congrArg F2qCarrier.val (hz0.trans hz))
           have hck := congrFun h0 k0
           change c * (⟨inp.sReps[s] k0⟩ : F2qCarrier inp.ops) = 0 at hck
           exact hk0' ((mul_eq_zero.1 hck).resolve_left hc),
         by
           rw [qs.Q_smul, (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).2
             (hv.hsReps_mem_sing inp.sReps[s] (List.getElem_mem s.2)), mul_zero],
         (hP c hc _).2 hsP⟩
      left_inv := fun ⟨v, hv_ne, hvQ, hvP⟩ => Subtype.ext (by
        dsimp only
        let sr := findSRepForVec hv hF v hv_ne hvQ
        exact (sRepCoeffOfProjEqB hv.hops hF inp.sReps[sr.1] v sr.2).2.2.symm)
      right_inv := fun ⟨⟨s, hsP⟩, ⟨c, hc⟩⟩ => by
        dsimp only
        let v : Fin (2 * inp.m₀) → F2qCarrier inp.ops :=
          c • (fun k => (⟨inp.sReps[s] k⟩ : F2qCarrier inp.ops))
        have hv_ne : v ≠ 0 := fun h0 => by
          obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[s] (List.getElem_mem s.2)
          have hk0' : (⟨inp.sReps[s] k0⟩ : F2qCarrier inp.ops) ≠ 0 := fun hz0 =>
            hk0 (congrArg F2qCarrier.val (hz0.trans hz))
          have hck := congrFun h0 k0
          change c * (⟨inp.sReps[s] k0⟩ : F2qCarrier inp.ops) = 0 at hck
          exact hk0' ((mul_eq_zero.1 hck).resolve_left hc)
        have hvQ : qs.Q v = 0 := by
          rw [qs.Q_smul, (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).2
            (hv.hsReps_mem_sing inp.sReps[s] (List.getElem_mem s.2)), mul_zero]
        let sr := findSRepForVec hv hF v hv_ne hvQ
        let hc1 := sRepCoeffOfProjEqB hv.hops hF inp.sReps[sr.1] v sr.2
        have hv_val : (fun k => (⟨(v k).val⟩ : F2qCarrier inp.ops)) =
            c • (fun k => ⟨inp.sReps[s] k⟩) := rfl
        have hcd := hv.sRep_unique_of_smul hF sr.1 s hc1.1 c hc1.2.1 hc (hc1.2.2.symm.trans hv_val)
        exact Prod.ext (Subtype.ext hcd.1) (Subtype.ext hcd.2) }
  have hcard := Fintype.card_congr hbij
  rw [Fintype.card_prod] at hcard
  have hnz : Fintype.card nzC = inp.q - 1 := by
    simp [nzC, f2qCarrier_card]
  rw [hnz] at hcard
  exact hcard.symm

theorem ValidOrth2fQuad.sReps_natCard_mul_sub_one_of_equiv {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {S_sub B : Type*}
    (P : (Fin (2 * inp.m₀) → F2qCarrier inp.ops) → Prop)
    (hP : ∀ c : F2qCarrier inp.ops, c ≠ 0 → ∀ v, P (c • v) ↔ P v)
    (eS : S_sub ≃ {s : Fin inp.sReps.length // P (fun k => ⟨inp.sReps[s] k⟩)})
    (eB : {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops //
      v ≠ 0 ∧ (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q v = 0 ∧ P v} ≃ B) :
    Nat.card S_sub * (inp.q - 1) = Nat.card B := by
  rw [Nat.card_congr eS, ← Nat.card_congr eB, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hv.sReps_card_mul_sub_one hF P hP

/-- Entrywise formula for `buildAdjSInt inp`. -/
theorem buildAdjSInt_entry (inp : Orth2fGeomInput) (i j : Fin inp.sReps.length) :
    ((buildAdjSInt inp).getD i.1 []).getD j.1 0 =
      if i ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[j] = inp.ops.zero then
        1
      else 0 := by
  have hi_len : i.1 < (buildAdjSInt inp).length := by
    simp [buildAdjSInt, buildAdjS]
  rw [List.getD_eq_getElem _ _ hi_len]
  have hrow_len : j.1 < ((buildAdjSInt inp)[i.1]'hi_len).length := by
    simp [buildAdjSInt, buildAdjS]
  rw [List.getD_eq_getElem _ _ hrow_len]
  simp only [buildAdjSInt, buildAdjS, List.getElem_map, List.getElem_finRange,
    Bool.and_eq_true, decide_eq_true_eq]
  change (if i ≠ j ∧ evalPolarF2q inp.ops inp.qMat
      (inp.sReps.getD i.1 (fun _ => inp.ops.zero))
      (inp.sReps.getD j.1 (fun _ => inp.ops.zero)) = inp.ops.zero then 1 else 0) = _
  rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2]
  rfl

/-- Complex collinearity adjacency matrix `Adj_S` of `ValidOrth2fQuad`. -/
def adjSMat (inp : Orth2fGeomInput) : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
  Matrix.of fun i j => (((buildAdjSInt inp).getD i.1 []).getD j.1 0 : ℂ)

private theorem s_ne_iff_not_smul {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    (i s : Fin inp.sReps.length) :
    s ≠ i ↔ ∀ a : F2qCarrier inp.ops,
      (fun k => (⟨inp.sReps[s] k⟩ : F2qCarrier inp.ops)) ≠
        a • (fun k => (⟨inp.sReps[i] k⟩ : F2qCarrier inp.ops)) := by
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have hs_nz : (fun k => (⟨inp.sReps[s] k⟩ : F2qCarrier inp.ops)) ≠ 0 := fun h0 => by
    obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[s] (List.getElem_mem s.2)
    have hk0' : (⟨inp.sReps[s] k0⟩ : F2qCarrier inp.ops) = 0 := congrFun h0 k0
    rw [hz] at hk0'; exact hk0 (congrArg F2qCarrier.val hk0')
  constructor
  · intro hne a ha
    have ha0 : a ≠ 0 := fun h0 => by rw [h0, zero_smul] at ha; exact hs_nz ha
    have heq := (hv.sRep_unique_of_smul hF s i 1 a one_ne_zero ha0 (by simpa using ha)).1
    exact hne heq
  · intro h hsi
    subst hsi
    exact h 1 (by simp)

theorem valid_Q0_card {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] :
    let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
    (Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 0} : ℤ) =
      (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (2 * inp.m₀ - 1) +
        inp.ε * ((Fintype.card (F2qCarrier inp.ops) : ℤ) - 1) *
          (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (inp.m₀ - 1) := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have heqv : {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 0} ≃
      {v : Fin (2 * inp.m₀) → Fin inp.q // evalQuadF2q inp.ops inp.qMat v = inp.ops.zero} :=
    { toFun := fun ⟨v, hvQ⟩ => ⟨fun k => (v k).val, (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).1 hvQ⟩
      invFun := fun ⟨v, hvQ⟩ => ⟨fun k => ⟨v k⟩, (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).2 hvQ⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  dsimp only
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, f2qCarrier_card]
  exact (congrArg (Nat.cast (R := ℤ)) (Fintype.card_congr (Equiv.refl _))).trans hv.hsing_card

private theorem quad_perp_span_card {F V : Type*} [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] (qs : Char2QuadSpace F V)
    (e₁ f₁ : V) (he₁_Q : qs.Q e₁ = 0) (hf₁_Q : qs.Q f₁ = 0) (hef₁ : qs.B e₁ f₁ = 1) :
    Nat.card {v : V // v ≠ 0 ∧ qs.Q v = 0 ∧ (∀ a : F, v ≠ a • e₁) ∧ qs.B e₁ v = 0} =
      Fintype.card F *
        Nat.card {v' : perpSubmodule qs e₁ f₁ // v' ≠ 0 ∧ qs.Q v'.1 = 0} := by
  let _instFV : Fintype V := Fintype.ofFinite V
  let V' := perpSubmodule qs e₁ f₁
  let split := hyperbolicSplitEquiv qs e₁ f₁ he₁_Q hf₁_Q hef₁
  have heqv : {v : V // v ≠ 0 ∧ qs.Q v = 0 ∧ (∀ a : F, v ≠ a • e₁) ∧ qs.B e₁ v = 0} ≃
      F × {v' : V' // v' ≠ 0 ∧ qs.Q v'.1 = 0} :=
    { toFun := fun ⟨_, _, hvQ, hv_not_span, hvB⟩ =>
        let p := split _
        have hb0 : p.1.2 = 0 := by change qs.B _ e₁ = 0; rw [qs.B_symm]; exact hvB
        have hv'_ne : p.2 ≠ 0 := fun h0 => by
          have hv_eq : _ = p.1.1 • e₁ + p.1.2 • f₁ + p.2.1 := (split.left_inv _).symm
          rw [hb0, zero_smul, add_zero, h0, ZeroMemClass.coe_zero, add_zero] at hv_eq
          exact hv_not_span p.1.1 hv_eq
        have hv'_Q : qs.Q p.2.1 = 0 := by
          have hv_eq : _ = p.1.1 • e₁ + p.1.2 • f₁ + p.2.1 := (split.left_inv _).symm
          have hQ := hyperbolicSplitEquiv_Q qs e₁ f₁ he₁_Q hf₁_Q hef₁ p.1.1 p.1.2 p.2
          rw [← hv_eq, hvQ, hb0, mul_zero, zero_add] at hQ
          exact hQ.symm
        (p.1.1, ⟨p.2, hv'_ne, hv'_Q⟩)
      invFun := fun ⟨a, ⟨v', hv'_ne, hv'_Q⟩⟩ =>
        ⟨split.symm ((a, 0), v'),
         fun h0 => hv'_ne (Subtype.ext (by
           have hr := congrArg (fun p : (F × F) × V' => p.2.1) (split.apply_symm_apply ((a, (0 : F)), v'))
           have h0' : split (split.symm ((a, (0 : F)), v')) = split 0 := by rw [h0]
           have h0'' : (split (split.symm ((a, (0 : F)), v'))).2.1 = 0 := by rw [h0', map_zero]; rfl
           exact hr.symm.trans h0'')),
         by
           have hsymm : split.symm ((a, (0 : F)), v') = a • e₁ + (0 : F) • f₁ + v'.1 := rfl
           rw [hsymm, hyperbolicSplitEquiv_Q qs e₁ f₁ he₁_Q hf₁_Q hef₁, mul_zero, zero_add, hv'_Q],
         fun c hc => hv'_ne (Subtype.ext (by
           have hsp := congrArg split hc
           have hc' : split (c • e₁) = ((c, (0 : F)), 0) := by
             have hsymm : c • e₁ = split.symm ((c, (0 : F)), 0) := by
               change c • e₁ = c • e₁ + (0 : F) • f₁ + 0; simp
             rw [hsymm, split.apply_symm_apply]
           rw [split.apply_symm_apply, hc'] at hsp
           exact congrArg Subtype.val (congrArg Prod.snd hsp))),
         by
           have hsymm : split.symm ((a, (0 : F)), v') = a • e₁ + (0 : F) • f₁ + v'.1 := rfl
           rw [hsymm, qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
             qs.B_self, hef₁, v'.2.1]
           simp⟩
      left_inv := fun ⟨v, _, _, _, hvB⟩ => Subtype.ext (by
        dsimp only
        have hb0 : (split v).1.2 = 0 := by change qs.B v e₁ = 0; rw [qs.B_symm]; exact hvB
        have hpair : (((split v).1.1, (0 : F)), (split v).2) = split v :=
          Prod.ext (Prod.ext rfl hb0.symm) rfl
        rw [hpair]; exact split.symm_apply_apply v)
      right_inv := fun ⟨a, ⟨v', _, _⟩⟩ => by
        dsimp only
        have hr := split.apply_symm_apply ((a, (0 : F)), v')
        exact Prod.ext (congrArg (fun p => p.1.1) hr) (Subtype.ext (congrArg (fun p => p.2) hr)) }
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr heqv, Fintype.card_prod]

private theorem quad_perp2_card {F V : Type*} [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] (qs : Char2QuadSpace F V)
    (e₁ e₂ : V) (he₁_Q : qs.Q e₁ = 0) (he₂_Q : qs.Q e₂ = 0) (he₁₂ : qs.B e₁ e₂ = 1) :
    Nat.card {v : V // v ≠ 0 ∧ qs.Q v = 0 ∧ qs.B e₁ v = 0 ∧ qs.B e₂ v = 0} =
      Nat.card {v' : perpSubmodule qs e₁ e₂ // v' ≠ 0 ∧ qs.Q v'.1 = 0} := by
  let _instFV : Fintype V := Fintype.ofFinite V
  let V' := perpSubmodule qs e₁ e₂
  let split := hyperbolicSplitEquiv qs e₁ e₂ he₁_Q he₂_Q he₁₂
  have heqv : {v : V // v ≠ 0 ∧ qs.Q v = 0 ∧ qs.B e₁ v = 0 ∧ qs.B e₂ v = 0} ≃
      {v' : V' // v' ≠ 0 ∧ qs.Q v'.1 = 0} :=
    { toFun := fun ⟨v, hv_ne, hvQ, hvB1, hvB2⟩ =>
        let p := split v
        have ha0 : p.1.1 = 0 := by change qs.B v e₂ = 0; rw [qs.B_symm]; exact hvB2
        have hb0 : p.1.2 = 0 := by change qs.B v e₁ = 0; rw [qs.B_symm]; exact hvB1
        ⟨p.2,
          fun h0 => by
            have hv_eq : v = p.1.1 • e₁ + p.1.2 • e₂ + p.2.1 := (split.left_inv v).symm
            rw [ha0, hb0, zero_smul, zero_smul, add_zero, h0, ZeroMemClass.coe_zero, add_zero] at hv_eq
            exact hv_ne hv_eq,
          by
            have hv_eq : v = p.1.1 • e₁ + p.1.2 • e₂ + p.2.1 := (split.left_inv v).symm
            have hQ := hyperbolicSplitEquiv_Q qs e₁ e₂ he₁_Q he₂_Q he₁₂ p.1.1 p.1.2 p.2
            rw [← hv_eq, hvQ, ha0, zero_mul, zero_add] at hQ
            exact hQ.symm⟩
      invFun := fun ⟨v', hv'_ne, hv'_Q⟩ =>
        ⟨v'.1, fun h0 => hv'_ne (Subtype.ext h0), hv'_Q, v'.2.1, v'.2.2⟩
      left_inv := fun ⟨v, _, _, hvB1, hvB2⟩ => Subtype.ext (by
        dsimp only
        have ha0 : (split v).1.1 = 0 := by change qs.B v e₂ = 0; rw [qs.B_symm]; exact hvB2
        have hb0 : (split v).1.2 = 0 := by change qs.B v e₁ = 0; rw [qs.B_symm]; exact hvB1
        have hv_eq : v = (split v).1.1 • e₁ + (split v).1.2 • e₂ + (split v).2.1 :=
          (split.left_inv v).symm
        conv_rhs => rw [hv_eq]
        rw [ha0, hb0, zero_smul, zero_smul, zero_add, zero_add])
      right_inv := fun ⟨v', _, _⟩ => Subtype.ext (Subtype.ext (by
        dsimp only
        have hsymm : v'.1 = (0 : F) • e₁ + (0 : F) • e₂ + v'.1 := by simp
        conv_lhs => rw [hsymm]
        exact congrArg (fun p : (F × F) × V' => p.2.1) (split.apply_symm_apply ((0, 0), v')))) }
  exact Nat.card_congr heqv

private theorem quad_perp2_iso_card {F V : Type*} [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] (qs : Char2QuadSpace F V)
    (e₁ f₁ e₂ : V) (he₁_ne : e₁ ≠ 0) (he₂_ne : e₂ ≠ 0)
    (he₁_Q : qs.Q e₁ = 0) (hf₁_Q : qs.Q f₁ = 0) (hef₁ : qs.B e₁ f₁ = 1)
    (he₂_Q : qs.Q e₂ = 0) (he₁₂ : qs.B e₁ e₂ = 0)
    (he₂_not_span : ∀ a : F, e₂ ≠ a • e₁)
    {e₂' f₂' : perpSubmodule qs e₁ f₁}
    (he₂_decomp : e₂ = (hyperbolicSplitEquiv qs e₁ f₁ he₁_Q hf₁_Q hef₁ e₂).1.1 • e₁ + e₂'.1)
    (he₂'_Q : (restrictQuadSpace qs (perpSubmodule qs e₁ f₁)).Q e₂' = 0)
    (hf₂'_Q : (restrictQuadSpace qs (perpSubmodule qs e₁ f₁)).Q f₂' = 0)
    (hef₂' : (restrictQuadSpace qs (perpSubmodule qs e₁ f₁)).B e₂' f₂' = 1) :
    let V' := perpSubmodule qs e₁ f₁
    let qs' := restrictQuadSpace qs V'
    let V'' := perpSubmodule qs' e₂' f₂'
    1 + ((Fintype.card F - 1) + (Fintype.card F - 1)) +
      Nat.card {v : V // v ≠ 0 ∧ qs.Q v = 0 ∧
        (∀ a : F, v ≠ a • e₁) ∧ (∀ d : F, v ≠ d • e₂) ∧ qs.B e₁ v = 0 ∧ qs.B e₂ v = 0} =
      Fintype.card F * (Fintype.card F * Nat.card {v'' : V'' // qs'.Q v''.1 = 0}) := by
  intro V' qs' V''
  let _instFV : Fintype V := Fintype.ofFinite V
  let split1 := hyperbolicSplitEquiv qs e₁ f₁ he₁_Q hf₁_Q hef₁
  let split2 := hyperbolicSplitEquiv qs' e₂' f₂' he₂'_Q hf₂'_Q hef₂'
  let c₀ := (split1 e₂).1.1
  let nzC := {c : F // c ≠ 0}
  let V_all := {v : V // qs.Q v = 0 ∧ qs.B e₁ v = 0 ∧ qs.B e₂ v = 0}
  let V_P := {v : V // v ≠ 0 ∧ qs.Q v = 0 ∧
    (∀ a : F, v ≠ a • e₁) ∧ (∀ d : F, v ≠ d • e₂) ∧ qs.B e₁ v = 0 ∧ qs.B e₂ v = 0}
  have hpart : V_all ≃ (Unit ⊕ (nzC ⊕ nzC)) ⊕ V_P :=
    { toFun := fun ⟨v, hvQ, hvB1, hvB2⟩ =>
        if h0 : v = 0 then .inl (.inl ())
        else if h1 : ∃ a : F, v = a • e₁ then
          let a := Classical.choose h1
          have ha : v = a • e₁ := Classical.choose_spec h1
          .inl (.inr (.inl ⟨a, fun ha0 => h0 (by rw [ha, ha0, zero_smul])⟩))
        else if h2 : ∃ d : F, v = d • e₂ then
          let d := Classical.choose h2
          have hd : v = d • e₂ := Classical.choose_spec h2
          .inl (.inr (.inr ⟨d, fun hd0 => h0 (by rw [hd, hd0, zero_smul])⟩))
        else
          .inr ⟨v, h0, hvQ, fun a ha => h1 ⟨a, ha⟩, fun d hd => h2 ⟨d, hd⟩, hvB1, hvB2⟩
      invFun := fun x => match x with
        | .inl (.inl ()) =>
          ⟨0, by simpa using qs.Q_smul 0 0,
            by simpa using qs.B_smul_right (0 : F) e₁ 0,
            by simpa using qs.B_smul_right (0 : F) e₂ 0⟩
        | .inl (.inr (.inl ⟨a, _⟩)) =>
          ⟨a • e₁, by rw [qs.Q_smul, he₁_Q, mul_zero],
            by rw [qs.B_smul_right, qs.B_self, mul_zero],
            by rw [qs.B_smul_right, qs.B_symm, he₁₂, mul_zero]⟩
        | .inl (.inr (.inr ⟨d, _⟩)) =>
          ⟨d • e₂, by rw [qs.Q_smul, he₂_Q, mul_zero],
            by rw [qs.B_smul_right, he₁₂, mul_zero],
            by rw [qs.B_smul_right, qs.B_self, mul_zero]⟩
        | .inr ⟨v, _, hvQ, _, _, hvB1, hvB2⟩ => ⟨v, hvQ, hvB1, hvB2⟩
      left_inv := fun ⟨v, _, _, _⟩ => Subtype.ext (by
        dsimp only
        by_cases h0 : v = 0
        · simp [h0]
        · simp only [h0, ↓reduceDIte]
          by_cases h1 : ∃ a : F, v = a • e₁
          · simp only [h1, ↓reduceDIte]; exact (Classical.choose_spec h1).symm
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : ∃ d : F, v = d • e₂
            · simp only [h2, ↓reduceDIte]; exact (Classical.choose_spec h2).symm
            · simp [h2])
      right_inv := fun x => by
        rcases x with (⟨⟩ | ⟨⟨a, ha⟩ | ⟨d, hd⟩⟩) | ⟨v, hv0, _, h1, h2, _, _⟩
        · simp
        · have hae_ne : a • e₁ ≠ 0 := fun h => ha ((smul_eq_zero.1 h).resolve_right he₁_ne)
          simp only [hae_ne, ↓reduceDIte]
          have hex : ∃ a' : F, a • e₁ = a' • e₁ := ⟨a, rfl⟩
          simp only [hex, ↓reduceDIte]
          congr 1; congr 1; congr 1
          apply Subtype.ext
          have hspec := Classical.choose_spec hex
          have hzero : (a - Classical.choose hex) • e₁ = 0 := by
            rw [sub_smul, ← hspec, sub_self]
          exact ((smul_eq_zero.1 hzero).resolve_right he₁_ne |> sub_eq_zero.1).symm
        · have hde_ne : d • e₂ ≠ 0 := fun h => hd ((smul_eq_zero.1 h).resolve_right he₂_ne)
          have hnot1 : ¬ ∃ a : F, d • e₂ = a • e₁ := fun ⟨a, ha⟩ => by
            apply he₂_not_span (d⁻¹ * a)
            calc e₂ = d⁻¹ • (d • e₂) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
              _ = d⁻¹ • (a • e₁) := by rw [ha]
              _ = (d⁻¹ * a) • e₁ := by rw [smul_smul]
          simp only [hde_ne, hnot1, ↓reduceDIte]
          have hex : ∃ d' : F, d • e₂ = d' • e₂ := ⟨d, rfl⟩
          simp only [hex, ↓reduceDIte]
          congr 1; congr 1; congr 1
          apply Subtype.ext
          have hspec := Classical.choose_spec hex
          have hzero : (d - Classical.choose hex) • e₂ = 0 := by
            rw [sub_smul, ← hspec, sub_self]
          exact ((smul_eq_zero.1 hzero).resolve_right he₂_ne |> sub_eq_zero.1).symm
        · have hn1 : ¬ ∃ a : F, v = a • e₁ := fun ⟨a, ha⟩ => h1 a ha
          have hn2 : ¬ ∃ d : F, v = d • e₂ := fun ⟨d, hd⟩ => h2 d hd
          simp [hv0, hn1, hn2] }
  have hV_all_eqv : V_all ≃ F × F × {v'' : V'' // qs'.Q v''.1 = 0} :=
    { toFun := fun ⟨v, hvQ, hvB1, hvB2⟩ =>
        let p1 := split1 v
        have hb1 : p1.1.2 = 0 := by change qs.B v e₁ = 0; rw [qs.B_symm]; exact hvB1
        have hv1_Q : qs'.Q p1.2 = 0 := by
          have hv_eq : v = p1.1.1 • e₁ + p1.1.2 • f₁ + p1.2.1 := (split1.left_inv v).symm
          have hQ := hyperbolicSplitEquiv_Q qs e₁ f₁ he₁_Q hf₁_Q hef₁ p1.1.1 p1.1.2 p1.2
          rw [← hv_eq, hvQ, hb1, mul_zero, zero_add] at hQ
          exact hQ.symm
        have hv1_B2 : qs'.B e₂' p1.2 = 0 := by
          have hv_eq : v = p1.1.1 • e₁ + p1.1.2 • f₁ + p1.2.1 := (split1.left_inv v).symm
          rw [hb1, zero_smul, add_zero] at hv_eq
          change qs.B e₂'.1 p1.2.1 = 0
          have hb_e2e1 : qs.B e₂'.1 e₁ = 0 := by rw [qs.B_symm]; exact e₂'.2.1
          have hb_e1p2 : qs.B e₁ p1.2.1 = 0 := p1.2.2.1
          have h0 := hvB2
          rw [hv_eq, he₂_decomp] at h0
          simp only [qs.B_add_left, qs.B_add_right, qs.B_smul_left, qs.B_smul_right,
            qs.B_self, hb_e1p2, hb_e2e1, mul_zero, add_zero, zero_add] at h0
          exact h0
        let p2 := split2 p1.2
        have hb2 : p2.1.2 = 0 := by change qs'.B p1.2 e₂' = 0; rw [qs'.B_symm]; exact hv1_B2
        have hv''_Q : qs'.Q p2.2.1 = 0 := by
          have hv'_eq : p1.2 = p2.1.1 • e₂' + p2.1.2 • f₂' + p2.2.1 := (split2.left_inv p1.2).symm
          have hQ := hyperbolicSplitEquiv_Q qs' e₂' f₂' he₂'_Q hf₂'_Q hef₂' p2.1.1 p2.1.2 p2.2
          rw [← hv'_eq, hv1_Q, hb2, mul_zero, zero_add] at hQ
          exact hQ.symm
        (p1.1.1, p2.1.1, ⟨p2.2, hv''_Q⟩)
      invFun := fun ⟨a, x, ⟨v'', hv''_Q⟩⟩ =>
        let v' : V' := split2.symm ((x, 0), v'')
        ⟨split1.symm ((a, 0), v'),
         by
           have hv'_Q : qs'.Q v' = 0 := by
             have hsymm : v' = x • e₂' + (0 : F) • f₂' + v''.1 := rfl
             rw [hsymm, hyperbolicSplitEquiv_Q qs' e₂' f₂' he₂'_Q hf₂'_Q hef₂', mul_zero, zero_add, hv''_Q]
           have hsymm1 : split1.symm ((a, (0 : F)), v') = a • e₁ + (0 : F) • f₁ + v'.1 := rfl
           rw [hsymm1, hyperbolicSplitEquiv_Q qs e₁ f₁ he₁_Q hf₁_Q hef₁, mul_zero, zero_add]
           exact hv'_Q,
         by
           have hsymm1 : split1.symm ((a, (0 : F)), v') = a • e₁ + (0 : F) • f₁ + v'.1 := rfl
           rw [hsymm1, qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
             qs.B_self, hef₁, v'.2.1]; simp,
         by
           have hv'_B2 : qs'.B e₂' v' = 0 := by
             have hsymm : v' = x • e₂' + (0 : F) • f₂' + v''.1 := rfl
             rw [hsymm, qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
               qs'.B_self, hef₂', v''.2.1]; simp
           have hsymm1 : split1.symm ((a, (0 : F)), v') = a • e₁ + (0 : F) • f₁ + v'.1 := rfl
           have hb_e2e1 : qs.B e₂'.1 e₁ = 0 := by rw [qs.B_symm]; exact e₂'.2.1
           have hb_e1v' : qs.B e₁ v'.1 = 0 := v'.2.1
           rw [hsymm1, zero_smul, add_zero, he₂_decomp]
           simp only [qs.B_add_left, qs.B_add_right, qs.B_smul_left, qs.B_smul_right,
             qs.B_self, hb_e1v', hb_e2e1, mul_zero, add_zero, zero_add]
           exact hv'_B2⟩
      left_inv := fun ⟨v, hvQ, hvB1, hvB2⟩ => Subtype.ext (by
        dsimp only
        have hb1 : (split1 v).1.2 = 0 := by change qs.B v e₁ = 0; rw [qs.B_symm]; exact hvB1
        have hv1_B2 : qs'.B e₂' (split1 v).2 = 0 := by
          have hv_eq : v = (split1 v).1.1 • e₁ + (split1 v).1.2 • f₁ + (split1 v).2.1 :=
            (split1.left_inv v).symm
          rw [hb1, zero_smul, add_zero] at hv_eq
          change qs.B e₂'.1 (split1 v).2.1 = 0
          have hb_e2e1 : qs.B e₂'.1 e₁ = 0 := by rw [qs.B_symm]; exact e₂'.2.1
          have hb_e1p2 : qs.B e₁ (split1 v).2.1 = 0 := (split1 v).2.2.1
          have h0 := hvB2
          rw [hv_eq, he₂_decomp] at h0
          simp only [qs.B_add_left, qs.B_add_right, qs.B_smul_left, qs.B_smul_right,
            qs.B_self, hb_e1p2, hb_e2e1, mul_zero, add_zero, zero_add] at h0
          exact h0
        have hb2 : (split2 (split1 v).2).1.2 = 0 := by
          change qs'.B (split1 v).2 e₂' = 0; rw [qs'.B_symm]; exact hv1_B2
        have hpair2 : (((split2 (split1 v).2).1.1, (0 : F)),
            (split2 (split1 v).2).2) = split2 (split1 v).2 :=
          Prod.ext (Prod.ext rfl hb2.symm) rfl
        have h_inner : split2.symm (((split2 (split1 v).2).1.1, (0 : F)),
            (split2 (split1 v).2).2) = (split1 v).2 := by
          rw [hpair2]; exact split2.symm_apply_apply _
        have hpair1 : (((split1 v).1.1, (0 : F)),
            split2.symm (((split2 (split1 v).2).1.1, (0 : F)),
              (split2 (split1 v).2).2)) = split1 v := by
          rw [h_inner]; exact Prod.ext (Prod.ext rfl hb1.symm) rfl
        rw [hpair1]; exact split1.symm_apply_apply v)
      right_inv := fun ⟨a, x, ⟨v'', hv''_Q⟩⟩ => by
        dsimp only
        have hr1 := split1.apply_symm_apply ((a, (0 : F)), split2.symm ((x, (0 : F)), v''))
        have hr2 := split2.apply_symm_apply ((x, (0 : F)), v'')
        refine Prod.ext (congrArg (fun p => p.1.1) hr1) (Prod.ext ?_ (Subtype.ext ?_))
        · have h2 := congrArg (fun p => (split2 p.2).1.1) hr1
          rw [hr2] at h2; exact h2
        · have h2 := congrArg (fun p => (split2 p.2).2) hr1
          rw [hr2] at h2; exact h2 }
  have h1 := Fintype.card_congr hpart
  have h2 := Fintype.card_congr hV_all_eqv
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at h1
  rw [Fintype.card_prod, Fintype.card_prod] at h2
  have hnz : Fintype.card nzC = Fintype.card F - 1 := by simp [nzC]
  rw [hnz] at h1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h1.symm.trans h2

private theorem adjS_row_card {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (i : Fin inp.sReps.length) :
    (Fintype.card {s : Fin inp.sReps.length //
      s ≠ i ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[s] = inp.ops.zero} : ℤ) =
      (inp.q : ℤ) * orthSCard (inp.m₀ - 1) inp.q inp.ε := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have hB : ∀ u, (∀ v, qs.B u v = 0) → u = 0 := fun u hu => by
    have h0 := hv.hB_nondeg u fun v => congrArg F2qCarrier.val ((hu v).trans hz)
    funext k; rw [congrFun h0 k, ← hz]; rfl
  let e₁ : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun k => ⟨inp.sReps[i] k⟩
  have he₁_ne : e₁ ≠ 0 := fun h0 => by
    obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[i] (List.getElem_mem i.2)
    have hk0' : (⟨inp.sReps[i] k0⟩ : F2qCarrier inp.ops) = 0 := congrFun h0 k0
    rw [hz] at hk0'; exact hk0 (congrArg F2qCarrier.val hk0')
  have he₁_Q : qs.Q e₁ = 0 :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).2 (hv.hsReps_mem_sing _ (List.getElem_mem i.2))
  obtain ⟨f₁, hf₁_Q, hef₁⟩ := complete_hyperbolic_pair qs hB he₁_ne he₁_Q
  let P : (Fin (2 * inp.m₀) → F2qCarrier inp.ops) → Prop :=
    fun v => (∀ a : F2qCarrier inp.ops, v ≠ a • e₁) ∧ qs.B e₁ v = 0
  have hP : ∀ c : F2qCarrier inp.ops, c ≠ 0 → ∀ v, P (c • v) ↔ P v := fun c hc v => by
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun a ha => ?_, ?_⟩
    · exact h1 (c * a) (by rw [mul_smul, ha])
    · rw [qs.B_smul_right] at h2; exact (mul_eq_zero.1 h2).resolve_left hc
    · apply h1 (c⁻¹ * a)
      calc v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = c⁻¹ • (a • e₁) := by rw [ha]
        _ = (c⁻¹ * a) • e₁ := by rw [smul_smul]
    · rw [qs.B_smul_right, h2, mul_zero]
  have hS_eqv : {s : Fin inp.sReps.length //
      s ≠ i ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[s] = inp.ops.zero} ≃
      {s : Fin inp.sReps.length // P (fun k => ⟨inp.sReps[s] k⟩)} :=
    { toFun := fun ⟨s, hs⟩ =>
        ⟨s, (s_ne_iff_not_smul hv hF i s).1 hs.1,
          (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 hs.2⟩
      invFun := fun ⟨s, hs⟩ =>
        ⟨s, (s_ne_iff_not_smul hv hF i s).2 hs.1,
          (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).1 hs.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hV_card := quad_perp_span_card qs e₁ f₁ he₁_Q hf₁_Q hef₁
  have hQ0_V := valid_Q0_card hv hF
  have hdimV : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
      2 * inp.m₀ := by simp
  obtain ⟨_, _, hV'_nz⟩ :=
    hyperbolicPerp_Q0_card_exact qs hv.hm_ge2 hdimV hv.hε hQ0_V e₁ f₁ he₁_Q hf₁_Q hef₁
  have hmul_nat : Nat.card {s : Fin inp.sReps.length //
      s ≠ i ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[s] = inp.ops.zero} * (inp.q - 1) =
      Fintype.card (F2qCarrier inp.ops) *
        Nat.card {v' : perpSubmodule qs e₁ f₁ // v' ≠ 0 ∧ qs.Q v'.1 = 0} := by
    have h1 := hv.sReps_natCard_mul_sub_one_of_equiv hF P hP hS_eqv (Equiv.refl _)
    exact h1.trans hV_card
  rw [← Nat.card_eq_fintype_card]
  rw [f2qCarrier_card] at hmul_nat hV'_nz
  have hmulZ := congrArg (Nat.cast (R := ℤ)) hmul_nat
  have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one, hV'_nz] at hmulZ
  have hq1_ne : (inp.q : ℤ) - 1 ≠ 0 := by have := hv.hq_ge2; omega
  exact mul_right_cancel₀ hq1_ne (by linarith)

private theorem adjS_nonadj_common_card {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (i j : Fin inp.sReps.length)
    (hij : i ≠ j) (hBne : evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[j] ≠ inp.ops.zero) :
    (Fintype.card {t : Fin inp.sReps.length //
      (i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero) ∧
      (t ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[j] = inp.ops.zero)} : ℤ) =
      orthSCard (inp.m₀ - 1) inp.q inp.ε := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  let e₁ : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun k => ⟨inp.sReps[i] k⟩
  let s₂ : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun k => ⟨inp.sReps[j] k⟩
  have he₁_Q : qs.Q e₁ = 0 :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).2 (hv.hsReps_mem_sing _ (List.getElem_mem i.2))
  have hs₂_Q : qs.Q s₂ = 0 :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).2 (hv.hsReps_mem_sing _ (List.getElem_mem j.2))
  have hB12_ne : qs.B e₁ s₂ ≠ 0 := fun h0 =>
    hBne ((toChar2QuadSpace_B_eq_zero_iff hv.hops hF inp.sReps[i] inp.sReps[j]).1 h0)
  let e₂ : Fin (2 * inp.m₀) → F2qCarrier inp.ops := (qs.B e₁ s₂)⁻¹ • s₂
  have he₂_Q : qs.Q e₂ = 0 := by rw [qs.Q_smul, hs₂_Q, mul_zero]
  have he₁₂ : qs.B e₁ e₂ = 1 := by rw [qs.B_smul_right, inv_mul_cancel₀ hB12_ne]
  let P : (Fin (2 * inp.m₀) → F2qCarrier inp.ops) → Prop :=
    fun v => qs.B e₁ v = 0 ∧ qs.B e₂ v = 0
  have hP : ∀ c : F2qCarrier inp.ops, c ≠ 0 → ∀ v, P (c • v) ↔ P v := fun c hc v => by
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
    · rw [qs.B_smul_right] at h1; exact (mul_eq_zero.1 h1).resolve_left hc
    · rw [qs.B_smul_right] at h2; exact (mul_eq_zero.1 h2).resolve_left hc
    · rw [qs.B_smul_right, h1, mul_zero]
    · rw [qs.B_smul_right, h2, mul_zero]
  have hS_eqv : {t : Fin inp.sReps.length //
      (i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero) ∧
      (t ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[j] = inp.ops.zero)} ≃
      {t : Fin inp.sReps.length // P (fun k => ⟨inp.sReps[t] k⟩)} :=
    { toFun := fun ⟨t, ⟨_, hBt1⟩, ⟨_, hBt2⟩⟩ =>
        ⟨t, (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 hBt1, by
          have h2 : qs.B s₂ (fun k => ⟨inp.sReps[t] k⟩) = 0 := by
            rw [qs.B_symm]; exact (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 hBt2
          rw [qs.B_smul_left, h2, mul_zero]⟩
      invFun := fun ⟨t, h1, h2⟩ =>
        have hti : i ≠ t := fun h => by
          subst h; rw [qs.B_symm, he₁₂] at h2; exact one_ne_zero h2
        have htj : t ≠ j := fun h => by
          subst h
          have h1' : qs.B e₁ e₂ = 0 := by
            change qs.B e₁ ((qs.B e₁ s₂)⁻¹ • s₂) = 0
            rw [qs.B_smul_right, h1, mul_zero]
          rw [he₁₂] at h1'; exact one_ne_zero h1'
        have hBt2 : qs.B (fun k => ⟨inp.sReps[t] k⟩) s₂ = 0 := by
          rw [qs.B_symm]
          have h2' : (qs.B e₁ s₂)⁻¹ * qs.B s₂ (fun k => ⟨inp.sReps[t] k⟩) = 0 := by
            simpa [e₂, qs.B_smul_left] using h2
          exact (mul_eq_zero.1 h2').resolve_left (inv_ne_zero hB12_ne)
        ⟨t, ⟨hti, (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).1 h1⟩,
          ⟨htj, (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).1 hBt2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hV_card := quad_perp2_card qs e₁ e₂ he₁_Q he₂_Q he₁₂
  have hQ0_V := valid_Q0_card hv hF
  have hdimV : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
      2 * inp.m₀ := by simp
  obtain ⟨_, _, hV'_nz⟩ :=
    hyperbolicPerp_Q0_card_exact qs hv.hm_ge2 hdimV hv.hε hQ0_V e₁ e₂ he₁_Q he₂_Q he₁₂
  have hmul_nat : Nat.card {t : Fin inp.sReps.length //
      (i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero) ∧
      (t ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[j] = inp.ops.zero)} * (inp.q - 1) =
      Nat.card {v' : perpSubmodule qs e₁ e₂ // v' ≠ 0 ∧ qs.Q v'.1 = 0} := by
    have h1 := hv.sReps_natCard_mul_sub_one_of_equiv hF P hP hS_eqv (Equiv.refl _)
    exact h1.trans hV_card
  rw [← Nat.card_eq_fintype_card]
  rw [f2qCarrier_card] at hV'_nz
  have hmulZ := congrArg (Nat.cast (R := ℤ)) hmul_nat
  have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
  rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one, hV'_nz] at hmulZ
  have hq1_ne : (inp.q : ℤ) - 1 ≠ 0 := by have := hv.hq_ge2; omega
  exact mul_right_cancel₀ hq1_ne (by linarith)

private theorem adjS_adj_V''_card {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (e₁ f₁ : Fin (2 * inp.m₀) → F2qCarrier inp.ops)
    (he₁_Q : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q e₁ = 0)
    (hf₁_Q : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q f₁ = 0)
    (hef₁ : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B e₁ f₁ = 1)
    (e₂' f₂' : perpSubmodule (toChar2QuadSpace inp.ops inp.qMat hv.hops hF) e₁ f₁)
    (he₂'_Q : (restrictQuadSpace (toChar2QuadSpace inp.ops inp.qMat hv.hops hF)
      (perpSubmodule (toChar2QuadSpace inp.ops inp.qMat hv.hops hF) e₁ f₁)).Q e₂' = 0)
    (hf₂'_Q : (restrictQuadSpace (toChar2QuadSpace inp.ops inp.qMat hv.hops hF)
      (perpSubmodule (toChar2QuadSpace inp.ops inp.qMat hv.hops hF) e₁ f₁)).Q f₂' = 0)
    (hef₂' : (restrictQuadSpace (toChar2QuadSpace inp.ops inp.qMat hv.hops hF)
      (perpSubmodule (toChar2QuadSpace inp.ops inp.qMat hv.hops hF) e₁ f₁)).B e₂' f₂' = 1) :
    (Nat.card {v'' : perpSubmodule (restrictQuadSpace (toChar2QuadSpace inp.ops inp.qMat hv.hops hF)
        (perpSubmodule (toChar2QuadSpace inp.ops inp.qMat hv.hops hF) e₁ f₁)) e₂' f₂' //
        (restrictQuadSpace (toChar2QuadSpace inp.ops inp.qMat hv.hops hF)
          (perpSubmodule (toChar2QuadSpace inp.ops inp.qMat hv.hops hF) e₁ f₁)).Q v''.1 = 0} : ℤ) =
      if inp.m₀ = 2 then 1 else 1 + ((inp.q : ℤ) - 1) * orthSCard (inp.m₀ - 2) inp.q inp.ε := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  let V' := perpSubmodule qs e₁ f₁
  let qs' := restrictQuadSpace qs V'
  let V'' := perpSubmodule qs' e₂' f₂'
  have hQ0_V := valid_Q0_card hv hF
  have hdimV : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
      2 * inp.m₀ := by simp
  obtain ⟨hdimV', hQ0_V', _⟩ :=
    hyperbolicPerp_Q0_card_exact qs hv.hm_ge2 hdimV hv.hε hQ0_V e₁ f₁ he₁_Q hf₁_Q hef₁
  by_cases hm2 : inp.m₀ = 2
  · rw [ite_eq_left_iff.2 fun h => absurd hm2 h]
    have hdimV'2 : Module.finrank (F2qCarrier inp.ops) V' = 2 * 1 := by
      change Module.finrank (F2qCarrier inp.ops) (perpSubmodule qs e₁ f₁) = 2 * 1
      rw [hdimV', hm2]
    obtain ⟨hdimV'', _⟩ := hyperbolicPerp_Q0_card qs' (le_refl 1) hdimV'2 e₂' f₂' he₂'_Q hf₂'_Q hef₂'
    have hV''_sub : Fintype.card V'' = 1 := by
      rw [Module.card_eq_pow_finrank (K := F2qCarrier inp.ops) (V := V''),
        show Module.finrank (F2qCarrier inp.ops) V'' = 0 from hdimV'', pow_zero]
    have hsub : Subsingleton V'' :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [hV''_sub])
    have heq0 : {v'' : V'' // qs'.Q v''.1 = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun () => ⟨0, by simpa using qs'.Q_smul 0 0⟩
        left_inv := fun ⟨v'', _⟩ => Subtype.ext (Subsingleton.elim _ _)
        right_inv := fun () => rfl }
    rw [Nat.card_congr heq0, (Nat.card_unique : Nat.card Unit = 1), Nat.cast_one]
  · rw [ite_eq_right_iff.2 fun h => absurd h hm2]
    have hm3 : 3 ≤ inp.m₀ := by have := hv.hm_ge2; omega
    have hQ0_V'' : (Nat.card {v' : V' // qs'.Q v' = 0} : ℤ) =
        (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (2 * (inp.m₀ - 1) - 1) +
          inp.ε * ((Fintype.card (F2qCarrier inp.ops) : ℤ) - 1) *
            (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (inp.m₀ - 1 - 1) := by
      simpa [qs', restrictQuadSpace, f2qCarrier_card,
        show inp.m₀ - 2 = inp.m₀ - 1 - 1 by omega] using hQ0_V'
    obtain ⟨_, _, hnz''⟩ :=
      hyperbolicPerp_Q0_card_exact qs' (by omega) hdimV' hv.hε hQ0_V'' e₂' f₂' he₂'_Q hf₂'_Q hef₂'
    have hnz_eq : {v'' : V'' // qs'.Q v''.1 = 0} ≃ Unit ⊕ {v'' : V'' // v'' ≠ 0 ∧ qs'.Q v''.1 = 0} :=
      { toFun := fun ⟨v'', hv''⟩ => if h0 : v'' = 0 then .inl () else .inr ⟨v'', h0, hv''⟩
        invFun := fun x => match x with
          | .inl () => ⟨0, by simpa using qs'.Q_smul 0 0⟩
          | .inr ⟨v'', _, hv''⟩ => ⟨v'', hv''⟩
        left_inv := fun ⟨v'', _⟩ => by by_cases h0 : v'' = 0 <;> simp [h0]
        right_inv := fun x => by
          rcases x with ⟨⟩ | ⟨v'', h0, _⟩
          · simp
          · simp [h0] }
    have hc := congrArg (Nat.cast (R := ℤ)) ((Nat.card_congr hnz_eq).trans Nat.card_sum)
    rw [(Nat.card_unique : Nat.card Unit = 1), Nat.cast_add, Nat.cast_one] at hc
    rw [f2qCarrier_card, show inp.m₀ - 1 - 1 = inp.m₀ - 2 by omega] at hnz''
    rw [hc, hnz'']

private theorem adjS_adj_common_card {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (i j : Fin inp.sReps.length)
    (hij : i ≠ j) (hB0 : evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[j] = inp.ops.zero) :
    (Fintype.card {t : Fin inp.sReps.length //
      (i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero) ∧
      (t ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[j] = inp.ops.zero)} : ℤ) =
      ((inp.q : ℤ) - 1) + (inp.q : ℤ) ^ 2 *
        (if inp.m₀ = 2 then 0 else orthSCard (inp.m₀ - 2) inp.q inp.ε) := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have hB : ∀ u, (∀ v, qs.B u v = 0) → u = 0 := fun u hu => by
    have h0 := hv.hB_nondeg u fun v => congrArg F2qCarrier.val ((hu v).trans hz)
    funext k; rw [congrFun h0 k, ← hz]; rfl
  let e₁ : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun k => ⟨inp.sReps[i] k⟩
  let e₂ : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun k => ⟨inp.sReps[j] k⟩
  have he₁_ne : e₁ ≠ 0 := fun h0 => by
    obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[i] (List.getElem_mem i.2)
    have hk0' : e₁ k0 = 0 := congrFun h0 k0
    rw [hz] at hk0'; exact hk0 (congrArg F2qCarrier.val hk0')
  have he₂_ne : e₂ ≠ 0 := fun h0 => by
    obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[j] (List.getElem_mem j.2)
    have hk0' : e₂ k0 = 0 := congrFun h0 k0
    rw [hz] at hk0'; exact hk0 (congrArg F2qCarrier.val hk0')
  have he₁_Q : qs.Q e₁ = 0 :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).2 (hv.hsReps_mem_sing _ (List.getElem_mem i.2))
  have he₂_Q : qs.Q e₂ = 0 :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).2 (hv.hsReps_mem_sing _ (List.getElem_mem j.2))
  have he₁₂ : qs.B e₁ e₂ = 0 := (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 hB0
  have he₂_not_span : ∀ a : F2qCarrier inp.ops, e₂ ≠ a • e₁ := (s_ne_iff_not_smul hv hF i j).1 hij.symm
  obtain ⟨f₁, hf₁_Q, hef₁⟩ := complete_hyperbolic_pair qs hB he₁_ne he₁_Q
  let V' := perpSubmodule qs e₁ f₁
  let split1 := hyperbolicSplitEquiv qs e₁ f₁ he₁_Q hf₁_Q hef₁
  let c₀ := (split1 e₂).1.1
  let e₂' : V' := (split1 e₂).2
  have hb0_e₂ : (split1 e₂).1.2 = 0 := by change qs.B e₂ e₁ = 0; rw [qs.B_symm]; exact he₁₂
  have he₂_decomp : e₂ = c₀ • e₁ + e₂'.1 := by
    have hv_eq : e₂ = c₀ • e₁ + (split1 e₂).1.2 • f₁ + e₂'.1 := (split1.left_inv e₂).symm
    rwa [hb0_e₂, zero_smul, add_zero] at hv_eq
  have he₂'_ne : e₂' ≠ 0 := fun h0 => by
    apply he₂_not_span c₀
    rw [he₂_decomp, h0, ZeroMemClass.coe_zero, add_zero]
  let qs' := restrictQuadSpace qs V'
  have he₂'_Q : qs'.Q e₂' = 0 := by
    have hQ := hyperbolicSplitEquiv_Q qs e₁ f₁ he₁_Q hf₁_Q hef₁ c₀ (split1 e₂).1.2 e₂'
    have hv_eq : e₂ = c₀ • e₁ + (split1 e₂).1.2 • f₁ + e₂'.1 := (split1.left_inv e₂).symm
    rw [← hv_eq, he₂_Q, hb0_e₂, mul_zero, zero_add] at hQ
    exact hQ.symm
  have hB' : ∀ u : V', (∀ v : V', qs'.B u v = 0) → u = 0 :=
    perpSubmodule_nondeg qs hB e₁ f₁ he₁_Q hf₁_Q hef₁
  obtain ⟨f₂', hf₂'_Q, hef₂'⟩ := complete_hyperbolic_pair qs' hB' he₂'_ne he₂'_Q
  let V'' := perpSubmodule qs' e₂' f₂'
  let P : (Fin (2 * inp.m₀) → F2qCarrier inp.ops) → Prop :=
    fun v => (∀ a : F2qCarrier inp.ops, v ≠ a • e₁) ∧ (∀ d : F2qCarrier inp.ops, v ≠ d • e₂) ∧
      qs.B e₁ v = 0 ∧ qs.B e₂ v = 0
  have hP : ∀ c : F2qCarrier inp.ops, c ≠ 0 → ∀ v, P (c • v) ↔ P v := fun c hc v => by
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨fun a ha => ?_, fun d hd => ?_, ?_, ?_⟩
    · exact h1 (c * a) (by rw [mul_smul, ha])
    · exact h2 (c * d) (by rw [mul_smul, hd])
    · rw [qs.B_smul_right] at h3; exact (mul_eq_zero.1 h3).resolve_left hc
    · rw [qs.B_smul_right] at h4; exact (mul_eq_zero.1 h4).resolve_left hc
    · apply h1 (c⁻¹ * a)
      calc v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = c⁻¹ • (a • e₁) := by rw [ha]
        _ = (c⁻¹ * a) • e₁ := by rw [smul_smul]
    · apply h2 (c⁻¹ * d)
      calc v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = c⁻¹ • (d • e₂) := by rw [hd]
        _ = (c⁻¹ * d) • e₂ := by rw [smul_smul]
    · rw [qs.B_smul_right, h3, mul_zero]
    · rw [qs.B_smul_right, h4, mul_zero]
  have hS_eqv : {t : Fin inp.sReps.length //
      (i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero) ∧
      (t ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[j] = inp.ops.zero)} ≃
      {t : Fin inp.sReps.length // P (fun k => ⟨inp.sReps[t] k⟩)} :=
    { toFun := fun ⟨t, ⟨hti, hBt1⟩, ⟨htj, hBt2⟩⟩ =>
        ⟨t, (s_ne_iff_not_smul hv hF i t).1 hti.symm,
          (s_ne_iff_not_smul hv hF j t).1 htj,
          (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 hBt1,
          by rw [qs.B_symm]; exact (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 hBt2⟩
      invFun := fun ⟨t, h1, h2, h3, h4⟩ =>
        ⟨t, ⟨((s_ne_iff_not_smul hv hF i t).2 h1).symm,
            (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).1 h3⟩,
          ⟨(s_ne_iff_not_smul hv hF j t).2 h2,
            by rw [← toChar2QuadSpace_B_eq_zero_iff hv.hops hF]; rw [qs.B_symm]; exact h4⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsum_nat := quad_perp2_iso_card qs e₁ f₁ e₂ he₁_ne he₂_ne he₁_Q hf₁_Q hef₁ he₂_Q he₁₂
    he₂_not_span he₂_decomp he₂'_Q hf₂'_Q hef₂'
  have hV''_card := adjS_adj_V''_card hv hF e₁ f₁ he₁_Q hf₁_Q hef₁ e₂' f₂' he₂'_Q hf₂'_Q hef₂'
  have hmul_nat : Nat.card {t : Fin inp.sReps.length //
      (i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero) ∧
      (t ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[j] = inp.ops.zero)} * (inp.q - 1) =
      Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // v ≠ 0 ∧ qs.Q v = 0 ∧
        (∀ a : F2qCarrier inp.ops, v ≠ a • e₁) ∧ (∀ d : F2qCarrier inp.ops, v ≠ d • e₂) ∧
        qs.B e₁ v = 0 ∧ qs.B e₂ v = 0} :=
    hv.sReps_natCard_mul_sub_one_of_equiv hF P hP hS_eqv
      { toFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
        invFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hsum_nat' : 1 + ((inp.q - 1) + (inp.q - 1)) +
      Nat.card {t : Fin inp.sReps.length //
        (i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero) ∧
        (t ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[j] = inp.ops.zero)} * (inp.q - 1) =
      inp.q * (inp.q * Nat.card {v'' : V'' // qs'.Q v''.1 = 0}) := by
    rw [hmul_nat]
    have h1 := hsum_nat
    rw [f2qCarrier_card] at h1
    exact h1
  rw [← Nat.card_eq_fintype_card]
  have hsumZ := congrArg (Nat.cast (R := ℤ)) hsum_nat'
  have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub hq1, Nat.cast_one,
    Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, hV''_card] at hsumZ
  have hq1_ne : (inp.q : ℤ) - 1 ≠ 0 := by have := hv.hq_ge2; omega
  apply mul_right_cancel₀ hq1_ne
  by_cases hm2 : inp.m₀ = 2
  · rw [ite_eq_left_iff.2 fun h => absurd hm2 h] at hsumZ
    rw [ite_eq_left_iff.2 fun h => absurd hm2 h]
    exact (eq_sub_of_add_eq' hsumZ).trans (by ring)
  · rw [ite_eq_right_iff.2 fun h => absurd h hm2] at hsumZ
    rw [ite_eq_right_iff.2 fun h => absurd h hm2]
    exact (eq_sub_of_add_eq' hsumZ).trans (by ring)

/-- Full SRG identity `(A - r_S I)(A - s_2 I) = μ J` and regularity for `adjSMat inp`. -/
theorem ValidOrth2fGeomInput.adjS_srg {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp) :
    let A := adjSMat inp
    let J := allOnesMat inp.sReps.length ℂ
    Aᵀ = A ∧ A.trace = 0 ∧
      A * J = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J ∧
      (A - ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) • 1) *
        (A - ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) • 1) =
        (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ) • J := by
  intro A J
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  have hA_entry : ∀ i j : Fin inp.sReps.length, A i j =
      if i ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[j] = inp.ops.zero then 1 else 0 :=
    fun i j => by
      dsimp only [A, adjSMat, Matrix.of_apply]
      rw [buildAdjSInt_entry]
      split_ifs <;> simp
  have hSymm : Aᵀ = A := by
    ext i j
    simp only [Matrix.transpose_apply, hA_entry, ne_comm, evalPolarF2q_comm]
  have htr : A.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, hA_entry, ne_eq, not_true_eq_false, false_and,
      ↓reduceIte, Finset.sum_const_zero]
  have hrow_sum : ∀ i : Fin inp.sReps.length, (∑ t : Fin inp.sReps.length, A i t) =
      (inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ) := fun i => by
    have hsum : (∑ t : Fin inp.sReps.length, A i t) =
        (Fintype.card {t : Fin inp.sReps.length //
          t ≠ i ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero} : ℂ) := by
      simp_rw [hA_entry, ne_comm (a := i)]
      simp only [Finset.sum_boole, Nat.cast_inj]
      rw [← Fintype.card_subtype]
    rw [hsum]
    exact_mod_cast adjS_row_card hv.toValidOrth2fQuad rfl i
  have hreg : A * J = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J := by
    ext i j
    simp only [Matrix.mul_apply, J, allOnesMat, Matrix.of_apply, mul_one, Matrix.smul_apply,
      smul_eq_mul, hrow_sum i]
  have hq2 : 2 ≤ inp.q := hv.hq_ge2
  have hm2 : 2 ≤ inp.m₀ := hv.hm_ge2
  have hq1_ne : (inp.q : ℤ) - 1 ≠ 0 := by omega
  let rS : ℤ := inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1
  let s2 : ℤ := -inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1
  let μ : ℤ := orthSCard (inp.m₀ - 1) inp.q inp.ε
  have hsrg_diag : (inp.q : ℤ) * μ + rS * s2 = μ := by
    apply mul_right_cancel₀ hq1_ne
    have hS := orthSCard_mul_sub_one (inp.m₀ - 1) inp.q inp.ε hv.hε (by omega) hq2
    rw [show inp.m₀ - 1 - 1 = inp.m₀ - 2 by omega] at hS
    have hqm1 : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
      rw [← pow_succ']; congr 1; omega
    have h1 : (rS * s2) * ((inp.q : ℤ) - 1) =
        -(orthSCard (inp.m₀ - 1) inp.q inp.ε * ((inp.q : ℤ) - 1)) * ((inp.q : ℤ) - 1) := by
      rw [hS]
      dsimp only [rS, s2]
      rw [hqm1]
      rcases hv.hε with h | h <;> rw [h] <;> ring
    dsimp only [μ] at h1 ⊢
    linarith
  have hsrg_adj : (((inp.q : ℤ) - 1) + (inp.q : ℤ) ^ 2 *
      (if inp.m₀ = 2 then 0 else orthSCard (inp.m₀ - 2) inp.q inp.ε)) - (rS + s2) = μ := by
    apply mul_right_cancel₀ hq1_ne
    have hS1 := orthSCard_mul_sub_one (inp.m₀ - 1) inp.q inp.ε hv.hε (by omega) hq2
    rw [show inp.m₀ - 1 - 1 = inp.m₀ - 2 by omega] at hS1
    by_cases hm_eq2 : inp.m₀ = 2
    · have hε_p : inp.ε = 1 := by
        rcases hv.hm_bridge with h | h
        · omega
        · exact h.2
      simp only [hm_eq2, ↓reduceIte, mul_zero, add_zero]
      dsimp only [μ, rS, s2]
      rw [hε_p, hm_eq2] at hS1 ⊢
      norm_num at hS1
      have hμ2 : orthSCard 1 inp.q 1 = 2 := by
        apply mul_right_cancel₀ hq1_ne
        rw [hS1]; ring
      rw [hμ2]; ring
    · have hm3 : 3 ≤ inp.m₀ := by omega
      have hS2 := orthSCard_mul_sub_one (inp.m₀ - 2) inp.q inp.ε hv.hε (by omega) hq2
      rw [show inp.m₀ - 2 - 1 = inp.m₀ - 3 by omega] at hS2
      simp only [hm_eq2, ↓reduceIte]
      have hqm1 : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
        rw [← pow_succ']; congr 1; omega
      have hqm2 : (inp.q : ℤ) ^ (inp.m₀ - 2) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 3) := by
        rw [← pow_succ']; congr 1; omega
      have hexp : ((((inp.q : ℤ) - 1) + (inp.q : ℤ) ^ 2 * orthSCard (inp.m₀ - 2) inp.q inp.ε) -
          (rS + s2)) * ((inp.q : ℤ) - 1) =
          ((inp.q : ℤ) - 1) ^ 2 + (inp.q : ℤ) ^ 2 * (orthSCard (inp.m₀ - 2) inp.q inp.ε * ((inp.q : ℤ) - 1)) -
            (rS + s2) * ((inp.q : ℤ) - 1) := by ring
      rw [hexp, hS2]
      dsimp only [μ]
      rw [hS1]
      dsimp only [rS, s2]
      rw [hqm1, hqm2]
      rcases hv.hε with h | h <;> rw [h] <;> ring
  have hsrg : (A - (rS : ℂ) • 1) * (A - (s2 : ℂ) • 1) = (μ : ℂ) • J := by
    ext i j
    have hAA : (A * A) i j =
        (Fintype.card {t : Fin inp.sReps.length //
          (i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero) ∧
          (t ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[j] = inp.ops.zero)} : ℂ) := by
      simp only [Matrix.mul_apply, hA_entry]
      have hprod : ∀ t : Fin inp.sReps.length,
          (if i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero then
              (1 : ℂ) else 0) *
            (if t ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[j] = inp.ops.zero then
              1 else 0) =
          if (i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero) ∧
              (t ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[j] = inp.ops.zero) then
            1 else 0 := fun t => by split_ifs <;> simp_all
      simp_rw [hprod]
      simp only [Finset.sum_boole, Nat.cast_inj]
      rw [← Fintype.card_subtype]
    have hL : ((A - (rS : ℂ) • 1) * (A - (s2 : ℂ) • 1)) i j =
        (A * A) i j - ((rS : ℂ) + (s2 : ℂ)) * A i j + if i = j then (rS : ℂ) * (s2 : ℂ) else 0 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      split_ifs with h <;> simp [h] <;> ring
    rw [hL, Matrix.smul_apply, smul_eq_mul]
    simp only [J, allOnesMat, Matrix.of_apply, mul_one]
    by_cases hij : i = j
    · subst hij
      have hAi : A i i = 0 := by rw [hA_entry]; simp
      have hdiag : (A * A) i i = (inp.q : ℂ) * (μ : ℂ) := by
        rw [← hrow_sum i, hAA]
        have hsum2 : (∑ t : Fin inp.sReps.length, A i t) =
            (Fintype.card {t : Fin inp.sReps.length //
              t ≠ i ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero} : ℂ) := by
          simp_rw [hA_entry, ne_comm (a := i)]
          simp only [Finset.sum_boole, Nat.cast_inj]
          rw [← Fintype.card_subtype]
        rw [hsum2]
        have heqv : {t : Fin inp.sReps.length //
            (i ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero) ∧
            (t ≠ i ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[t] inp.sReps[i] = inp.ops.zero)} ≃
            {t : Fin inp.sReps.length //
              t ≠ i ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[t] = inp.ops.zero} :=
          { toFun := fun ⟨t, ⟨_, h⟩, _⟩ => ⟨t, ne_comm.1 ‹_›, h⟩
            invFun := fun ⟨t, h1, h2⟩ => ⟨t, ⟨h1.symm, h2⟩, ⟨h1, by rw [evalPolarF2q_comm]; exact h2⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.card_congr heqv]
      rw [hdiag, hAi, mul_zero, sub_zero]
      simp only [↓reduceIte]
      exact_mod_cast hsrg_diag
    · simp only [hij, ↓reduceIte, add_zero]
      by_cases hB0 : evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[j] = inp.ops.zero
      · have hA1 : A i j = 1 := by rw [hA_entry, ite_eq_left]; exact ⟨hij, hB0⟩
        have hAA_adj := congrArg (Int.cast (R := ℂ))
          (adjS_adj_common_card hv.toValidOrth2fQuad rfl i j hij hB0)
        rw [hAA, hA1, mul_one]
        push_cast at hAA_adj ⊢
        rw [hAA_adj]
        exact_mod_cast hsrg_adj
      · have hA0 : A i j = 0 := by
          rw [hA_entry, ite_eq_right]
          intro h'; exact absurd h'.2 hB0
        have hAA_non := congrArg (Int.cast (R := ℂ))
          (adjS_nonadj_common_card hv.toValidOrth2fQuad rfl i j hij hB0)
        rw [hAA, hA0, mul_zero, sub_zero]
        exact hAA_non
  exact ⟨hSymm, htr, hreg, hsrg⟩

/-- Complete SRG basis specification for `buildB1Block inp` and `buildVSBlock inp` on
`ValidOrth2fGeomInput`. -/
theorem ValidOrth2fGeomInput.b1_vs_srg_spec {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp) :
    let B₁ := buildB1Block inp
    let VS := buildVSBlock inp
    let A := adjSMat inp
    let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
    let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
    let J := allOnesMat inp.sReps.length ℂ
    let PS : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
      (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))
    B₁.length = (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat ∧
      VS.length = (orthDS inp.m₀ inp.q inp.ε).toNat ∧
      LinearIndependent ℂ (fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
        ((B₁[i].getD j.1 0 : ℤ) : ℂ)) ∧
      Submodule.span ℂ (Set.range fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
        ((B₁[i].getD j.1 0 : ℤ) : ℂ)) = LinearMap.ker PS.toLin' ∧
      LinearIndependent ℂ (fun i : Fin VS.length => fun j : Fin inp.sReps.length =>
        ((VS[i].getD j.1 0 : ℤ) : ℂ)) ∧
      Submodule.span ℂ (Set.range fun i : Fin VS.length => fun j : Fin inp.sReps.length =>
        ((VS[i].getD j.1 0 : ℤ) : ℂ)) = LinearMap.range PS.toLin' := by
  have hS_eq := hv.toValidOrth2fQuad.sReps_length_eq
  have hS_pos : 0 < inp.sReps.length := by
    have hmul := orthSCard_mul_sub_one inp.m₀ inp.q inp.ε hv.hε (by have := hv.hm_ge2; omega) hv.hq_ge2
    have hpos : 0 < ((inp.q : ℤ) ^ inp.m₀ - inp.ε) * ((inp.q : ℤ) ^ (inp.m₀ - 1) + inp.ε) := by
      have hm2 := hv.hm_ge2
      have hq2 := hv.hq_ge2
      have h1 : (2 : ℤ) ≤ (inp.q : ℤ) ^ (inp.m₀ - 1) := by
        have : (2 : ℤ) ≤ (inp.q : ℤ) := by omega
        calc (2 : ℤ) ≤ (inp.q : ℤ) ^ 1 := by simpa
          _ ≤ (inp.q : ℤ) ^ (inp.m₀ - 1) := pow_le_pow_right₀ (by omega) (by omega)
      have h2 : (4 : ℤ) ≤ (inp.q : ℤ) ^ inp.m₀ := by
        calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
          _ ≤ (inp.q : ℤ) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
          _ ≤ (inp.q : ℤ) ^ inp.m₀ := pow_le_pow_right₀ (by omega) hm2
      rcases hv.hε with h | h <;> rw [h] <;> nlinarith
    have hq1_pos : (0 : ℤ) < (inp.q : ℤ) - 1 := by have := hv.hq_ge2; omega
    nlinarith
  obtain ⟨hSymm, htr, hreg, hsrg⟩ := hv.adjS_srg
  exact buildB1Block_srg_spec inp hv.hm_bridge hv.hq_ge2 hv.hε hS_eq hS_pos (adjSMat inp)
    (fun _ _ => rfl) hSymm htr hreg hsrg

end CollinearitySRG

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomInter
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCompStep
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCompFib

/-!
# Family `G3` `grassDescent` & `flagKExtractPure` Completeness (`PhaseD_AS.G3Flag.RecogComp`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (LR IsLineIso VYHolds vyB vyB_iff)
open scoped LinearAlgebra.Projectivization Matrix

private def flagKExtractPtsPure {n NK : ℕ} (F1 F2 : Fin NK → List (Fin n)) (G1 G2 : CompGraph NK) :
    Option (Σ M : ℕ, ℕ × (Fin M → List (Fin n)) × (Fin M → List (Fin n))) :=
  if isCompleteGraphB G1 && isCompleteGraphB G2 then
    some ⟨NK, 1, F1, F2⟩
  else if isStrictGrassB G1 && isStrictGrassB G2 then
    match grassDescent G1, grassDescent G2 with
    | some ⟨q1, M1, lines1, psi1⟩, some ⟨q2, M2, lines2, psi2⟩ =>
      match verifyGrassB G1 q1 M1 lines1 psi1, verifyGrassB G2 q2 M2 lines2 psi2 with
      | some (d1, k1), some (d2, k2) =>
        if hEq : q1 = q2 ∧ d1 = d2 ∧ k1 = k2 ∧ M1 = M2 then
          let B1 : Fin M1 → List (Fin n) := fun P =>
            canonFinList ((List.finRange NK).flatMap fun u => if P ∈ psi1 u then F1 u else [])
          let B2 : Fin M1 → List (Fin n) := fun Q =>
            canonFinList ((List.finRange NK).flatMap fun w =>
              if Fin.cast hEq.2.2.2 Q ∈ psi2 w then F2 w else [])
          some ⟨M1, k1, B1, B2⟩
        else none
      | _, _ => none
    | _, _ => none
  else none

private def flagKExtractTailPure {n : ℕ}
    (pts? : Option (Σ M : ℕ, ℕ × (Fin M → List (Fin n)) × (Fin M → List (Fin n)))) :
    Option (FlagKData n) :=
  match pts? with
  | none => none
  | some ⟨M, k, B_PG, B_PGstar⟩ =>
    if hM : 0 < M then
      if 3 * M ≤ n then
        let cnt (P Q : Fin M) : ℕ := (interFinList (B_PG P) (B_PGstar Q)).length
        let allVals := (List.finRange M).flatMap fun P => (List.finRange M).map fun Q => cnt P Q
        let vals := allVals.eraseDups
        match vals with
        | [v1, v2] =>
          let n1 := (allVals.filter (· == v1)).length
          let n2 := (allVals.filter (· == v2)).length
          if 0 < n1 && 0 < n2 && n1 != n2 then
            let cMin := if n1 < n2 then v1 else v2
            let incPG : Fin M → Fin M → Bool := fun P Q => cnt P Q == cMin
            let linePG : Fin M → Fin M → Fin M → Bool := fun x y z =>
              (x != y) && (List.finRange M).all fun Q => !incPG x Q || !incPG y Q || incPG z Q
            let D : FlagKData n := ⟨M, hM, k, B_PG, B_PGstar, incPG, linePG, cMin⟩
            let incNd := ((List.finRange n).map fun r => canonFinList (D.inc r)).Nodup
            if isInjectiveSubsetsB D.B_all && incNd then some D else none
          else none
        | _ => none
      else none
    else none

private theorem flagKExtractPure_eq_tail {n NK : ℕ} {Γ : GraphData}
    {F1 F2 : Fin NK → List (Fin n)} {G1 G2 : CompGraph NK}
    (hext : extractFibersPure n Γ = some ⟨NK, F1, F2, G1, G2⟩) :
    flagKExtractPure n Γ = flagKExtractTailPure (flagKExtractPtsPure F1 F2 G1 G2) := by
  unfold flagKExtractPure; rw [hext]; dsimp only
  unfold flagKExtractTailPure flagKExtractPtsPure
  cases hc : (isCompleteGraphB G1 && isCompleteGraphB G2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hs : (isStrictGrassB G1 && isStrictGrassB G2)
    · rfl
    · simp only [↓reduceIte]
      cases h1 : grassDescent G1 with
      | none => rfl
      | some a1 =>
        rcases a1 with ⟨q1, M1, lines1, psi1⟩
        cases h2 : grassDescent G2 with
        | none => rfl
        | some a2 =>
          rcases a2 with ⟨q2, M2, lines2, psi2⟩
          dsimp only
          cases v1 : verifyGrassB G1 q1 M1 lines1 psi1 with
          | none => rfl
          | some p1 =>
            rcases p1 with ⟨d1, k1⟩
            cases v2 : verifyGrassB G2 q2 M2 lines2 psi2 with
            | none => rfl
            | some p2 =>
              rcases p2 with ⟨d2, k2⟩
              dsimp only
              by_cases hEq : q1 = q2 ∧ d1 = d2 ∧ k1 = k2 ∧ M1 = M2
              · rw [dite_eq_left hEq]; rfl
              · rw [dite_eq_right hEq]
  · simp only [↓reduceIte]; rfl

private def vgFilter {M : ℕ} (lines : List (List (Fin M))) (x y : Fin M) : List (List (Fin M)) :=
  lines.filter fun l => decide (x ∈ l) && decide (y ∈ l)

private def vgMem {M : ℕ} (z : Fin M) (L : List (Fin M)) : Bool :=
  decide (z ∈ L)

private def vgNodupB {M : ℕ} (l : List (Fin M)) : Bool :=
  decide l.Nodup

private theorem verifyGrassB_eq_of_parts {N q M d r : ℕ} {G : CompGraph N}
    {lines : List (List (Fin M))} {psiTop : Fin N → List (Fin M)}
    (hbase : (!isPrimePowerB q || decide (M < 4)) = false)
    (hls : (!lines.isEmpty && lines.all fun l => l.length == q + 1 && vgNodupB l) = true)
    (huniq : ((List.finRange M).all fun x => (List.finRange M).all fun y =>
      x == y || (match vgFilter lines x y with | [l] => some l | _ => none).isSome) = true)
    (hvy : vyB (fun x y z => if x == y then false else
      match (match vgFilter lines x y with | [l] => some l | _ => none) with
      | some l => vgMem z l | none => false) = true)
    (hcandsD : ((List.range (M + 1)).filter fun d' => decide (4 ≤ d') && (qBinom q d' 1 == M)) = [d])
    (hclosed : ((List.finRange N).all fun v =>
      let pv := canonFinList (psiTop v)
      !pv.isEmpty && pv.all fun x => pv.all fun y =>
        x == y || match (match vgFilter lines x y with | [l] => some l | _ => none) with
          | some l => l.all fun z => vgMem z pv | none => false) = true)
    (hinj : ((List.finRange N).all fun u => (List.finRange N).all fun w =>
      u == w || !(canonFinList (psiTop u) == canonFinList (psiTop w))) = true)
    (hmatchK : (((List.range (d - 1)).filter fun k => decide (2 ≤ k)).find? fun k =>
      qBinom q d k == N &&
      (List.finRange N).all (fun v => (canonFinList (psiTop v)).length == qBinom q k 1) &&
      (List.finRange N).all (fun u => (List.finRange N).all fun w =>
        G.adj u w == (u != w && (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length == qBinom q (k - 1) 1))) = some r) :
    verifyGrassB G q M lines psiTop = some (d, r) := by
  unfold verifyGrassB
  dsimp only [vgNodupB, vgFilter, vgMem] at hls huniq hvy hclosed
  rw [ite_eq_right (by rw [hbase]; decide)]
  rw [ite_eq_right (by rw [hls]; decide)]
  dsimp only
  rw [ite_eq_right (by
    intro h; rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
    rcases h with h | h
    · rw [Bool.eq_false_iff] at h; apply h
      conv_rhs => rw [← huniq]
      congr 1
    · rw [Bool.eq_false_iff] at h; apply h
      conv_rhs => rw [← hvy]
      congr 1), hcandsD]
  dsimp only
  rw [hinj, hmatchK, Bool.and_true]
  split
  · rename_i _ _ _ _ heq; rw [Option.some.inj heq]
  · rename_i hne
    exfalso; refine hne r ?_ rfl
    conv_rhs => rw [← hclosed]
    congr 1

section RecogComp

set_option maxHeartbeats 600000 in
open Classical in
/-- Full `grassDescent` + `verifyGrassB` completeness on `JqGraph K d r` (`2 ≤ r`, `2 * r < d`, `4 ≤ d`). -/
theorem grassDescent_Jq_complete (p : ℕ) [Fact p.Prime] {e d : ℕ} (he : 1 ≤ e) (hd4 : 4 ≤ d) :
    ∀ (r : ℕ) (_ : 2 ≤ r) (_ : 2 * r < d) {m : ℕ}
      (ev : Fin m ≃ { U : Submodule (GaloisField p e) (Fin d → GaloisField p e) // Module.finrank (GaloisField p e) U = r }),
      let K := GaloisField p e
      let G := JqGraph K ev
      isStrictGrassB G = true ∧
      ∃ (M : ℕ) (lines : List (List (Fin M))) (psiTop : Fin m → List (Fin M))
        (ePt : Fin M ≃ ℙ K (Fin d → K)),
        grassDescent G = some ⟨p ^ e, M, lines, psiTop⟩ ∧
        verifyGrassB G (p ^ e) M lines psiTop = some (d, r) ∧
        lines.Nodup ∧
        (∀ l, l ∈ lines ↔ ∃ W : Submodule K (Fin d → K), Module.finrank K W = 2 ∧
          l = (List.finRange M).filter fun P => decide ((ePt P).submodule ≤ W)) ∧
        (∀ u P, P ∈ psiTop u ↔ (ePt P).submodule ≤ (ev u).1) := by
  classical
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hq_eq : Fintype.card K = p ^ e := by rw [Fintype.card_eq_nat_card]; exact GaloisField.card p e (by omega)
  have hq2 : 2 ≤ p ^ e := hq_eq ▸ Fintype.one_lt_card
  -- Helper: `verifyGrassB` succeeds whenever `lines` is nodup = all projective lines and `psiTop u = { P | ePt P ≤ ev u }`!
  have hverify : ∀ {r m M : ℕ} (hr : 2 ≤ r) (h2r : 2 * r < d)
      (ev : Fin m ≃ { U : Submodule K (Fin d → K) // Module.finrank K U = r })
      (ePt : Fin M ≃ ℙ K (Fin d → K))
      (lines : List (List (Fin M))) (psiTop : Fin m → List (Fin M)),
      lines.Nodup →
      (∀ l, l ∈ lines ↔ ∃ W : Submodule K (Fin d → K), Module.finrank K W = 2 ∧
        l = (List.finRange M).filter fun P => decide ((ePt P).submodule ≤ W)) →
      (∀ u P, P ∈ psiTop u ↔ (ePt P).submodule ≤ (ev u).1) →
      verifyGrassB (JqGraph K ev) (p ^ e) M lines psiTop = some (d, r) := by
    intro r m M hr h2r ev ePt lines psiTop hlines_nd hlines hpsi
    have hM_eq : M = qBinom (p ^ e) d 1 := by
      have := Nat.card_congr ePt
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom, hq_eq] at this; exact this
    have hm_eq : m = qBinom (p ^ e) d r := by
      have := Nat.card_congr ev
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_grassmann_eq_qBinom, hq_eq] at this; exact this
    have hM4 : 4 ≤ M := by
      rw [hM_eq]; calc 4 ≤ 2 ^ 2 := by norm_num
        _ ≤ (p ^ e) ^ 2 := Nat.pow_le_pow_left hq2 2
        _ ≤ ∑ j ∈ Finset.range d, (p ^ e) ^ j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
        _ = qBinom (p ^ e) d 1 := (qBinom_one_eq_sum _ _).symm
    have hsub_len : ∀ (W : Submodule K (Fin d → K)) (s : ℕ), Module.finrank K W = s →
        ((List.finRange M).filter fun P => decide ((ePt P).submodule ≤ W)).length = qBinom (p ^ e) s 1 := fun W s hW => by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
      let eW : (Fin s → K) ≃ₗ[K] W := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hW])
      let _ : Fintype (ℙ K (Fin s → K)) := Fintype.ofFinite _
      have hcard := card_PG_eq_qBinom K s; rw [hq_eq] at hcard; rw [← hcard, Nat.card_eq_fintype_card]
      have h1 : ((List.finRange M).filter fun P => decide ((ePt P).submodule ≤ W)).toFinset.card =
          Fintype.card { P : Fin M // (ePt P).submodule ≤ W } := by rw [Fintype.card_subtype]; congr 1; ext P; simp
      rw [h1]; exact Fintype.card_congr
        { toFun := fun ⟨P, hP⟩ =>
            Projectivization.mk K (eW.symm ⟨(ePt P).rep, hP (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)⟩)
              (fun h => (ePt P).rep_ne_zero (congrArg Subtype.val (eW.symm.injective (h.trans (map_zero eW.symm).symm))))
          invFun := fun R =>
            ⟨ePt.symm (Projectivization.mk K (eW R.rep).1 (fun h => R.rep_ne_zero (eW.injective (Subtype.ext (h.trans (congrArg Subtype.val (map_zero eW)).symm))))), by
              rw [Equiv.apply_symm_apply, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]; exact (eW R.rep).2⟩
          left_inv := fun ⟨P, hP⟩ => Subtype.ext (ePt.injective (by
            dsimp only; rw [Equiv.apply_symm_apply]
            refine Eq.trans ?_ (Projectivization.mk_rep (ePt P))
            rw [Projectivization.mk_eq_mk_iff]
            have hrep := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep
              (Projectivization.mk K (eW.symm ⟨(ePt P).rep, hP (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)⟩)
                (fun h => (ePt P).rep_ne_zero (congrArg Subtype.val (eW.symm.injective (h.trans (map_zero eW.symm).symm))))))
            obtain ⟨c, hc⟩ := hrep
            refine ⟨c, ?_⟩
            have h2 := congrArg (fun v => (eW v).1) hc
            simpa [Units.smul_def, map_smul, LinearEquiv.apply_symm_apply] using h2))
          right_inv := fun R => by
            dsimp only
            refine Eq.trans ?_ (Projectivization.mk_rep R)
            rw [Projectivization.mk_eq_mk_iff]
            let P0 : ℙ K (Fin d → K) := Projectivization.mk K (eW R.rep).1
              (fun h => R.rep_ne_zero (eW.injective (Subtype.ext (h.trans (congrArg Subtype.val (map_zero eW)).symm))))
            have hP0_le : P0.submodule ≤ W := by
              rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]; exact (eW R.rep).2
            have hrep := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P0)
            obtain ⟨c, hc⟩ := hrep
            refine ⟨c, ?_⟩
            have hc' : (c : K) • eW R.rep = ⟨P0.rep, hP0_le (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)⟩ :=
              Subtype.ext hc
            have h2 := congrArg eW.symm hc'
            rw [map_smul, LinearEquiv.symm_apply_apply] at h2
            simpa [Units.smul_def, Equiv.apply_symm_apply] using h2 }
    have hline_len : ∀ W : Submodule K (Fin d → K), Module.finrank K W = 2 →
        ((List.finRange M).filter fun P => decide ((ePt P).submodule ≤ W)).length = p ^ e + 1 := fun W hW => by
      rw [hsub_len W 2 hW, qBinom_one_eq_sum]; simp [Finset.sum_range_succ]; omega
    have hline_of_xy : ∀ x y : Fin M, x ≠ y →
        vgFilter lines x y =
          [(List.finRange M).filter fun P => decide ((ePt P).submodule ≤ (ePt x).submodule ⊔ (ePt y).submodule)] := by
      intro x y hxy
      have hdim2 : Module.finrank K ((ePt x).submodule ⊔ (ePt y).submodule : Submodule K (Fin d → K)) = 2 := by
        have hinf : (ePt x).submodule ⊓ (ePt y).submodule = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro v ⟨hvx, hvy⟩
          by_contra hv0; apply hxy; apply ePt.injective
          have hvx' : v ∈ Submodule.span K {(ePt x).rep} := by rw [← Projectivization.submodule_eq]; exact hvx
          have hvy' : v ∈ Submodule.span K {(ePt y).rep} := by rw [← Projectivization.submodule_eq]; exact hvy
          rw [Submodule.mem_span_singleton] at hvx' hvy'
          obtain ⟨cx, hcx⟩ := hvx'; obtain ⟨cy, hcy⟩ := hvy'
          have hcx0 : cx ≠ 0 := fun h => hv0 (by rw [← hcx, h, zero_smul])
          have hcy0 : cy ≠ 0 := fun h => hv0 (by rw [← hcy, h, zero_smul])
          rw [← Projectivization.mk_rep (ePt x), ← Projectivization.mk_rep (ePt y), Projectivization.mk_eq_mk_iff]
          exact ⟨Units.mk0 (cx⁻¹ * cy) (mul_ne_zero (inv_ne_zero hcx0) hcy0), by
            change (cx⁻¹ * cy) • (ePt y).rep = (ePt x).rep; rw [mul_smul, hcy, ← hcx, inv_smul_smul₀ hcx0]⟩
        have hdim_pt : ∀ P : ℙ K (Fin d → K), Module.finrank K P.submodule = 1 := fun P => by
          rw [Projectivization.submodule_eq, finrank_span_singleton P.rep_ne_zero]
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ePt x).submodule (ePt y).submodule
        rw [hinf, finrank_bot, add_zero, hdim_pt, hdim_pt] at h1; omega
      set L0 := (List.finRange M).filter fun P => decide ((ePt P).submodule ≤ (ePt x).submodule ⊔ (ePt y).submodule)
      have hL0_mem : L0 ∈ vgFilter lines x y := by
        rw [vgFilter, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨(hlines L0).2 ⟨_, hdim2, rfl⟩, List.mem_filter.2 ⟨List.mem_finRange x, decide_eq_true le_sup_left⟩,
          List.mem_filter.2 ⟨List.mem_finRange y, decide_eq_true le_sup_right⟩⟩
      have hall_eq : ∀ l ∈ vgFilter lines x y, l = L0 := fun l hl => by
        rw [vgFilter, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hl
        obtain ⟨W, hW, rfl⟩ := (hlines l).1 hl.1
        have hxW : (ePt x).submodule ≤ W := of_decide_eq_true (List.mem_filter.1 hl.2.1).2
        have hyW : (ePt y).submodule ≤ W := of_decide_eq_true (List.mem_filter.1 hl.2.2).2
        have hWeq : (ePt x).submodule ⊔ (ePt y).submodule = W :=
          Submodule.eq_of_le_of_finrank_eq (sup_le hxW hyW) (by rw [hdim2, hW])
        rw [← hWeq]
      have hnd_f : (vgFilter lines x y).Nodup := hlines_nd.filter _
      cases hf : vgFilter lines x y with
      | nil => rw [hf] at hL0_mem; cases hL0_mem
      | cons a rest =>
        have ha : a = L0 := hall_eq a (hf ▸ List.mem_cons_self)
        subst ha; cases rest with
        | nil => rfl
        | cons b rest' =>
          have hb : b = L0 := hall_eq b (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hf, hb, List.nodup_cons] at hnd_f; exact absurd List.mem_cons_self hnd_f.1
    have hbase : (!isPrimePowerB (p ^ e) || decide (M < 4)) = false := by
      simp [isPrimePowerB_of_prime_pow (Fact.out (p := p.Prime)) he, show ¬ M < 4 by omega]
    have hlineSized : (!lines.isEmpty && lines.all fun l => l.length == p ^ e + 1 && vgNodupB l) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
        beq_iff_eq, vgNodupB, decide_eq_true_eq]
      refine ⟨?_, fun l hl => by obtain ⟨W, hW, rfl⟩ := (hlines l).1 hl; exact ⟨hline_len W hW, (List.nodup_finRange M).filter _⟩⟩
      have h01 : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      have hne := hline_of_xy ⟨0, by omega⟩ ⟨1, by omega⟩ h01
      intro hnil; rw [vgFilter, hnil] at hne; simp at hne
    set lb : Fin M → Fin M → Fin M → Bool := fun x y z =>
      if x == y then false else match (match vgFilter lines x y with | [l] => some l | _ => none) with
        | some l => vgMem z l | none => false
    have hLineIso_lb : IsLineIso (LR lb) OnLine ePt := by
      intro x y z hxy; simp only [LR, lb, beq_iff_eq, hxy, ↓reduceIte, hline_of_xy x y hxy,
        vgMem, decide_eq_true_eq, List.mem_filter, List.mem_finRange, true_and]; rfl
    have huniq : ((List.finRange M).all fun x => (List.finRange M).all fun y =>
        x == y || (match vgFilter lines x y with | [l] => some l | _ => none).isSome) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq]
      intro x y; by_cases hxy : x = y
      · exact Or.inl hxy
      · right; rw [hline_of_xy x y hxy]; rfl
    have hvy : vyB lb = true := (vyB_iff lb).2 (hLineIso_lb.vy_iff.2 Geometry.vy_proj)
    have hcandsD : ((List.range (M + 1)).filter fun d' => decide (4 ≤ d') && (qBinom (p ^ e) d' 1 == M)) = [d] := by
      have hd_le_M : d ≤ M := by
        rw [hM_eq, qBinom_one_eq_sum]
        calc d = ∑ _j ∈ Finset.range d, 1 := by simp
          _ ≤ ∑ j ∈ Finset.range d, (p ^ e) ^ j := Finset.sum_le_sum fun j _ => Nat.one_le_pow j _ (by omega)
      have hmem : d ∈ (List.range (M + 1)).filter fun d' => decide (4 ≤ d') && (qBinom (p ^ e) d' 1 == M) :=
        List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simp [hd4, hM_eq]⟩
      have hall : ∀ d' ∈ (List.range (M + 1)).filter (fun d' => decide (4 ≤ d') && (qBinom (p ^ e) d' 1 == M)), d' = d := by
        intro d' hd'; simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hd'
        exact (qBinom_one_strictMono hq2).injective (hd'.2.2.trans hM_eq)
      have hnd := (List.nodup_range (n := M + 1)).filter (fun d' => decide (4 ≤ d') && (qBinom (p ^ e) d' 1 == M))
      cases hc : (List.range (M + 1)).filter fun d' => decide (4 ≤ d') && (qBinom (p ^ e) d' 1 == M) with
      | nil => rw [hc] at hmem; cases hmem
      | cons a l =>
        have ha := hall a (hc ▸ List.mem_cons_self); subst ha
        cases l with
        | nil => rfl
        | cons b l' =>
          have hb := hall b (hc ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hc, hb, List.nodup_cons] at hnd; exact absurd List.mem_cons_self hnd.1
    have hpsiSorted : ∀ u : Fin m, canonFinList (psiTop u) = (List.finRange M).filter fun P => decide ((ePt P).submodule ≤ (ev u).1) := fun u => by
      unfold canonFinList; congr 1; funext P; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact hpsi u P
    have hpsiClosed : ((List.finRange m).all fun v =>
        let pv := canonFinList (psiTop v)
        !pv.isEmpty && pv.all fun x => pv.all fun y =>
          x == y || match (match vgFilter lines x y with | [l] => some l | _ => none) with
            | some l => l.all fun z => vgMem z pv | none => false) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, Bool.or_eq_true, beq_iff_eq, hpsiSorted, vgMem]
      intro v; refine ⟨?_, fun x hx y hy => ?_⟩
      · have hpos : 0 < ((List.finRange M).filter fun P => decide ((ePt P).submodule ≤ (ev v).1)).length := by
          rw [hsub_len (ev v).1 r (ev v).2]; exact qBinom_pos_of_le hq2 (by omega)
        exact List.ne_nil_of_length_pos hpos
      · by_cases hxy : x = y
        · exact Or.inl hxy
        · right; rw [hline_of_xy x y hxy]; simp only [List.all_eq_true, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq] at hx hy ⊢
          intro z hz; exact hz.trans (sup_le hx hy)
    have hpsiInj : ((List.finRange m).all fun u => (List.finRange m).all fun w =>
        u == w || !(canonFinList (psiTop u) == canonFinList (psiTop w))) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
        Bool.not_eq_true', beq_eq_false_iff_ne, hpsiSorted]
      intro u w; by_cases huw : u = w
      · exact Or.inl huw
      · right; intro heq; apply huw; apply ev.injective; apply Subtype.ext; ext v
        by_cases hv : v = 0
        · simp [hv]
        · let P := ePt.symm (Projectivization.mk K v hv)
          have hmem := congrArg (P ∈ ·) heq
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, P,
            Equiv.apply_symm_apply, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hmem
          exact Iff.of_eq hmem
    have hmatchK : (((List.range (d - 1)).filter fun k => decide (2 ≤ k)).find? fun k =>
        qBinom (p ^ e) d k == m &&
        (List.finRange m).all (fun v => (canonFinList (psiTop v)).length == qBinom (p ^ e) k 1) &&
        (List.finRange m).all (fun u => (List.finRange m).all fun w =>
          (JqGraph K ev).adj u w == (u != w && (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length == qBinom (p ^ e) (k - 1) 1))) = some r := by
      have hpred : ∀ k : ℕ, (qBinom (p ^ e) d k == m &&
          (List.finRange m).all (fun v => (canonFinList (psiTop v)).length == qBinom (p ^ e) k 1) &&
          (List.finRange m).all (fun u => (List.finRange m).all fun w =>
            (JqGraph K ev).adj u w == (u != w && (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length == qBinom (p ^ e) (k - 1) 1))) = true ↔ k = r := by
        intro k; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies, hpsiSorted]
        constructor
        · rintro ⟨⟨_, hlen⟩, _⟩
          have hmpos : 0 < m := by rw [hm_eq]; exact qBinom_pos_of_le hq2 (by omega)
          have h0 := hlen ⟨0, hmpos⟩
          rw [hsub_len (ev ⟨0, hmpos⟩).1 r (ev ⟨0, hmpos⟩).2] at h0
          exact ((qBinom_one_strictMono hq2).injective h0).symm
        · rintro rfl
          refine ⟨⟨hm_eq.symm, fun v => hsub_len (ev v).1 k (ev v).2⟩, fun u w => ?_⟩
          rw [Bool.eq_iff_iff]
          simp only [JqGraph, interFinList, Bool.and_eq_true, bne_iff_ne, ne_eq,
            decide_eq_true_eq, beq_iff_eq]
          refine and_congr_right fun _ => ?_
          have hfilt : ((List.finRange M).filter fun P => decide ((ePt P).submodule ≤ (ev u).1)).filter
              (fun P => decide (P ∈ (List.finRange M).filter fun P => decide ((ePt P).submodule ≤ (ev w).1))) =
              (List.finRange M).filter fun P => decide ((ePt P).submodule ≤ (ev u).1 ⊓ (ev w).1) := by
            rw [List.filter_filter]; congr 1; funext P; simp [List.mem_filter, Bool.and_comm]
          rw [hfilt, hsub_len ((ev u).1 ⊓ (ev w).1) _ rfl]
          exact ⟨fun h => by rw [h], fun h => (qBinom_one_strictMono hq2).injective h⟩
      rcases hf : ((List.range (d - 1)).filter fun k => decide (2 ≤ k)).find? _ with _ | k'
      · exfalso
        have hn := List.find?_eq_none.1 hf r (List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true hr⟩)
        exact hn ((hpred r).2 rfl)
      · exact congrArg some ((hpred k').1 (List.find?_some (p := fun k =>
          qBinom (p ^ e) d k == m &&
          (List.finRange m).all (fun v => (canonFinList (psiTop v)).length == qBinom (p ^ e) k 1) &&
          (List.finRange m).all (fun u => (List.finRange m).all fun w =>
            (JqGraph K ev).adj u w == (u != w && (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length == qBinom (p ^ e) (k - 1) 1))) hf))
    exact verifyGrassB_eq_of_parts hbase hlineSized huniq hvy hcandsD hpsiClosed hpsiInj hmatchK
  -- Now prove `grassDescent_Jq_complete` by induction on `r` (`r = 2` base, `r + 1` step)!
  intro r; induction r with
  | zero => intro hr; omega
  | succ r ih =>
    intro hr h2r m ev
    have hnot_comp : isCompleteGraphB (JqGraph K ev) = false := by
      rw [Bool.eq_false_iff]; intro hc
      simp only [isCompleteGraphB, JqGraph, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
      -- Two disjoint `r + 1`-spaces exist since `2 * (r + 1) < d`, giving `dim(U ∩ W) = 0 ≠ r`!
      let U₁ : Submodule K (Fin d → K) := Submodule.span K (Set.range fun j : Fin (r + 1) => (Pi.single ⟨0 + j.1, by omega⟩ (1 : K) : Fin d → K))
      let U₂ : Submodule K (Fin d → K) := Submodule.span K (Set.range fun j : Fin (r + 1) => (Pi.single ⟨r + 1 + j.1, by omega⟩ (1 : K) : Fin d → K))
      have hli : ∀ off (hoff : off + (r + 1) ≤ d), LinearIndependent K (fun j : Fin (r + 1) => (Pi.single ⟨off + j.1, by omega⟩ (1 : K) : Fin d → K)) := by
        intro off hoff; rw [Fintype.linearIndependent_iff]; intro c hc' j
        have hj := congrFun hc' ⟨off + j.1, by omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        rw [Finset.sum_eq_single j] at hj
        · simpa using hj
        · intro i _ hij; simp [Pi.single_eq_of_ne (show (⟨off + j.1, by omega⟩ : Fin d) ≠ ⟨off + i.1, by omega⟩ by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; exact hij (Fin.ext (by omega)))]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hU1 : Module.finrank K U₁ = r + 1 := by rw [finrank_span_eq_card (hli 0 (by omega)), Fintype.card_fin]
      have hU2 : Module.finrank K U₂ = r + 1 := by rw [finrank_span_eq_card (hli (r + 1) (by omega)), Fintype.card_fin]
      have hinf : U₁ ⊓ U₂ = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro v ⟨h1, h2⟩; ext i
        have h10 : ∀ x ∈ U₁, ∀ j : Fin d, r + 1 ≤ j.1 → x j = 0 := fun x hx j hj => by
          refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun c _ _ ha => by simp [ha]) hx
          rintro _ ⟨t, rfl⟩; exact Pi.single_eq_of_ne (show j ≠ ⟨0 + t.1, by omega⟩ by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) 1
        have h20 : ∀ x ∈ U₂, ∀ j : Fin d, j.1 < r + 1 → x j = 0 := fun x hx j hj => by
          refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun c _ _ ha => by simp [ha]) hx
          rintro _ ⟨t, rfl⟩; exact Pi.single_eq_of_ne (show j ≠ ⟨r + 1 + t.1, by omega⟩ by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) 1
        by_cases hi : i.1 < r + 1
        · exact h20 v h2 i hi
        · exact h10 v h1 i (by omega)
      let u1 := ev.symm ⟨U₁, hU1⟩; let u2 := ev.symm ⟨U₂, hU2⟩
      rcases hc u1 u2 with heq | ⟨_, hdim⟩
      · have hU12 : U₁ = U₂ := congrArg Subtype.val (ev.symm.injective heq)
        rw [hU12, inf_idem] at hinf; rw [hinf, finrank_bot] at hU2; omega
      · dsimp only [u1, u2] at hdim; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hdim
        change Module.finrank K (U₁ ⊓ U₂ : Submodule K (Fin d → K)) = r + 1 - 1 at hdim
        rw [hinf, finrank_bot] at hdim; omega
    obtain ⟨hstr, m', S, G', ev', hstep, hm'_lt, hS_iff, hG'_eq⟩ := grassStep_Jq_complete p he hr h2r ev
    have hstep_strict : isStrictGrassB (JqGraph K ev) = if isCompleteGraphB G' then true else isStrictGrassB G' := by
      conv_lhs => unfold isStrictGrassB
      have hstrK : isStrictGrassStepB (JqGraph K ev) = true := hstr
      rw [ite_eq_right (by simp [hnot_comp]), ite_eq_right (by rw [hstrK]; decide), hstep]; dsimp only; rw [dite_eq_left hm'_lt]
    dsimp only; rw [hstep_strict]
    by_cases hr1 : r = 1
    · subst hr1
      -- Base case `r + 1 = 2`: `G' = JqGraph K ev'` (`dim 1`) IS complete!
      have hG'_comp : isCompleteGraphB G' = true := by
        rw [hG'_eq]; simp only [isCompleteGraphB, JqGraph, List.all_eq_true, List.mem_finRange,
          true_implies, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        intro u w; by_cases huw : u = w
        · exact Or.inl huw
        · right; refine ⟨huw, ?_⟩
          have hlt : (ev' u).1 ⊓ (ev' w).1 < (ev' u).1 := lt_of_le_of_ne inf_le_left fun h => huw
            (ev'.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (h ▸ inf_le_right) (by rw [(ev' u).2, (ev' w).2]))))
          have := Submodule.finrank_lt_finrank_of_lt hlt; rw [(ev' u).2] at this; omega
      rw [ite_eq_left hG'_comp]
      have hdesc_base : grassDescent (JqGraph K ev) =
          some ⟨p ^ e, m', ((List.finRange m).map fun v => (List.finRange m').filter fun p => decide (v ∈ S p)).eraseDups,
            fun v => (List.finRange m').filter fun p => decide (v ∈ S p)⟩ := by
        conv_lhs => unfold grassDescent
        rw [ite_eq_right (by simp [hnot_comp]), hstep]; dsimp only; rw [dite_eq_left hm'_lt, ite_eq_left hG'_comp]
      have hmk : ∀ (U : Submodule K (Fin d → K)), Module.finrank K U = 1 → ∃ v ∈ U, v ≠ 0 := fun U hU => by
        by_contra h; push Not at h; rw [(Submodule.eq_bot_iff U).2 h, finrank_bot] at hU; omega
      let ePt : Fin m' ≃ ℙ K (Fin d → K) := ev'.trans
        { toFun := fun x => Projectivization.mk K (Classical.choose (hmk x.1 x.2)) (Classical.choose_spec (hmk x.1 x.2)).2
          invFun := fun P => ⟨P.submodule, by rw [Projectivization.submodule_eq]; exact finrank_span_singleton P.rep_ne_zero⟩
          left_inv := fun ⟨U, hU⟩ => Subtype.ext (by
            dsimp only; rw [Projectivization.submodule_mk]
            exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 (Classical.choose_spec (hmk U hU)).1)
              (by rw [finrank_span_singleton (Classical.choose_spec (hmk U hU)).2, hU]))
          right_inv := fun P => by
            dsimp only; refine Eq.trans ?_ (Projectivization.mk_rep P); rw [Projectivization.mk_eq_mk_iff]
            have hP1 : Module.finrank K P.submodule = 1 := by
              rw [Projectivization.submodule_eq]; exact finrank_span_singleton P.rep_ne_zero
            have hv : Classical.choose (hmk P.submodule hP1) ∈ Submodule.span K {P.rep} := by
              rw [← Projectivization.submodule_eq]; exact (Classical.choose_spec (hmk P.submodule hP1)).1
            rw [Submodule.mem_span_singleton] at hv
            obtain ⟨c, hc⟩ := hv
            exact ⟨Units.mk0 c (fun h0 => (Classical.choose_spec (hmk P.submodule hP1)).2 (by rw [← hc, h0, zero_smul])),
              by rw [Units.smul_def, Units.val_mk0]; exact hc⟩ }
      have hePt_sub : ∀ P : Fin m', (ePt P).submodule = (ev' P).1 := fun P => by
        dsimp only [ePt, Equiv.trans_apply, Equiv.coe_fn_mk]; rw [Projectivization.submodule_mk]
        exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 (Classical.choose_spec (hmk (ev' P).1 (ev' P).2)).1)
          (by rw [finrank_span_singleton (Classical.choose_spec (hmk (ev' P).1 (ev' P).2)).2, (ev' P).2])
      have hpsi_eq : ∀ u : Fin m, ((List.finRange m').filter fun P => decide (u ∈ S P)) =
          (List.finRange m').filter fun P => decide ((ePt P).submodule ≤ (ev u).1) := fun u => by
        congr 1; funext P; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hS_iff, hePt_sub]
      have hlines_base : ∀ l, l ∈ ((List.finRange m).map fun u => (List.finRange m').filter fun P => decide (u ∈ S P)).eraseDups ↔
          ∃ W : Submodule K (Fin d → K), Module.finrank K W = 2 ∧
            l = (List.finRange m').filter fun P => decide ((ePt P).submodule ≤ W) := by
        intro l; rw [List.mem_eraseDups, List.mem_map]; constructor
        · rintro ⟨u, -, rfl⟩; exact ⟨(ev u).1, (ev u).2, hpsi_eq u⟩
        · rintro ⟨W, hW, rfl⟩; exact ⟨ev.symm ⟨W, hW⟩, List.mem_finRange _, by simpa using hpsi_eq (ev.symm ⟨W, hW⟩)⟩
      refine ⟨rfl, m', _, _, ePt, hdesc_base, hverify (by omega) h2r ev ePt _ _ (g3_nodup_eraseDups _ _ le_rfl) hlines_base
        (fun u P => by rw [hpsi_eq u, List.mem_filter]; simp),
        g3_nodup_eraseDups _ _ le_rfl, hlines_base, fun u P => by rw [hpsi_eq u, List.mem_filter]; simp⟩
    · -- Recursive step `r ≥ 2`: `G' = JqGraph K ev'` has `2 ≤ r` and `2 * r < d`!
      have hr2 : 2 ≤ r := by omega
      obtain ⟨hstr', M, lines', psi', ePt, hdesc', hver', hlines'_nd, hlines', hpsi'⟩ := ih hr2 (by omega) ev'
      have hG'_notcomp : isCompleteGraphB G' = false := by
        rw [hG'_eq]; by_contra hc; rw [Bool.eq_false_iff, not_not] at hc
        unfold isStrictGrassB at hstr'; rw [ite_eq_left hc] at hstr'; cases hstr'
      rw [ite_eq_right (by simp [hG'_notcomp]), hG'_eq]
      have hdesc_rec : grassDescent (JqGraph K ev) =
          some ⟨p ^ e, M, lines', fun v => canonFinList ((List.finRange m').flatMap fun s => if v ∈ S s then psi' s else [])⟩ := by
        conv_lhs => unfold grassDescent
        rw [ite_eq_right (by simp [hnot_comp]), hstep]; dsimp only
        rw [dite_eq_left hm'_lt, ite_eq_right (by simp [hG'_notcomp]), hG'_eq, hdesc']
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hpsiTop_iff : ∀ u P, P ∈ canonFinList ((List.finRange m').flatMap fun s => if u ∈ S s then psi' s else []) ↔
          (ePt P).submodule ≤ (ev u).1 := fun u P => by
        simp only [canonFinList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_flatMap]
        constructor
        · rintro ⟨s, hs⟩; split_ifs at hs with hu
          · exact ((hpsi' s P).1 hs).trans ((hS_iff s u).1 hu)
          · cases hs
        · intro hPu
          -- Extend 1-space `(ePt P).submodule ≤ (ev u).1` to an `r`-subspace `A ≤ (ev u).1`!
          obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl (ePt P).submodule
          let C : Submodule K (Fin d → K) := C0 ⊓ (ev u).1
          have hPC_sup : (ePt P).submodule ⊔ C = (ev u).1 := le_antisymm (sup_le hPu inf_le_right) fun x hx => by
            have hxtop : x ∈ (ePt P).submodule ⊔ C0 := by rw [hC0.sup_eq_top]; trivial
            obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxtop
            exact Submodule.add_mem_sup ha ⟨hb, by have h1 := (ev u).1.sub_mem hx (hPu ha); rwa [add_sub_cancel_left] at h1⟩
          have hPC_inf : (ePt P).submodule ⊓ C = ⊥ :=
            le_bot_iff.1 ((inf_le_inf_left _ inf_le_left).trans hC0.inf_eq_bot.le)
          have hPdim : Module.finrank K (ePt P).submodule = 1 := by
            rw [Projectivization.submodule_eq, finrank_span_singleton (ePt P).rep_ne_zero]
          have hCdim : Module.finrank K C = r := by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ePt P).submodule C
            have hevu : Module.finrank K (ev u).1 = r + 1 := (ev u).2
            rw [hPC_sup, hPC_inf, finrank_bot, add_zero, hPdim, hevu] at h1
            change r + 1 = 1 + Module.finrank K C at h1; omega
          let bC := Module.finBasis K C
          let R : Submodule K (Fin d → K) := Submodule.span K (Set.range fun j : Fin (r - 1) => (bC ⟨j.1, by omega⟩).1)
          have hR_le : R ≤ C := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bC _).2)
          have hRdim : Module.finrank K R = r - 1 := by
            have hli : LinearIndependent K (fun j : Fin (r - 1) => (bC ⟨j.1, by omega⟩).1) :=
              (bC.linearIndependent.comp (fun j : Fin (r - 1) => (⟨j.1, by omega⟩ : Fin (Module.finrank K C)))
                (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))).map' C.subtype (Submodule.ker_subtype _)
            rw [finrank_span_eq_card hli, Fintype.card_fin]
          let A : Submodule K (Fin d → K) := (ePt P).submodule ⊔ R
          have hAdim : Module.finrank K A = r := by
            have hinf : (ePt P).submodule ⊓ R = ⊥ := le_bot_iff.1 ((inf_le_inf_left _ hR_le).trans hPC_inf.le)
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ePt P).submodule R
            rw [hinf, finrank_bot, add_zero, hPdim, hRdim] at h1
            change Module.finrank K A = 1 + (r - 1) at h1; omega
          let s := ev'.symm ⟨A, hAdim⟩
          have hs_eq : (ev' s).1 = A := by simp [s]
          have hAu : A ≤ (ev u).1 := sup_le hPu (hR_le.trans inf_le_right)
          have hPA : (ePt P).submodule ≤ A := le_sup_left
          refine ⟨s, ?_⟩
          rw [ite_eq_left ((hS_iff s u).2 (hs_eq ▸ hAu))]
          exact (hpsi' s P).2 (hs_eq ▸ hPA)
      exact ⟨hstr', M, lines', _, ePt, hdesc_rec,
        hverify (by omega) h2r ev ePt lines' _ hlines'_nd hlines' hpsiTop_iff,
        hlines'_nd, hlines', hpsiTop_iff⟩


set_option maxHeartbeats 600000 in
/-- Full completeness of `flagKExtractPure` on the canonical `E₁` orbital graph of `FlagGeom K d k isAnti`. -/
theorem flagKExtractPure_complete (p : ℕ) [Fact p.Prime] {e d k n : ℕ} [NeZero d]
    (he : 1 ≤ e) (hd : 3 ≤ d) (hk : 1 ≤ k) (h2k : 2 * k < d) (isAnti : Bool)
    (eF : Fin n ≃ FlagGeom (GaloisField p e) d k isAnti)
    (Γ : GraphData) (hN : Γ.N = n)
    (hΓ : ∀ u v : Fin n, Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v) = true ↔ flagE1Rel (eF u) (eF v)) :
    let K := GaloisField p e
    ∃ (D : FlagKData n) (swapped : Bool)
      (ePG ePGstar : Fin D.M ≃ ℙ K (Fin d → K)),
      let eF' : Fin n ≃ FlagGeom K d k isAnti := if swapped then eF.trans (flagDual K (by omega) isAnti) else eF
      flagKExtractPure n Γ = some D ∧
      D.k = k ∧
      (∀ P r, r ∈ D.B_PG P ↔ (ePG P).submodule ≤ (eF' r).1.1) ∧
      (∀ Q r, r ∈ D.B_PGstar Q ↔ (eF' r).1.2 ≤ dotPerp (ePGstar Q).submodule) ∧
      (∀ P Q, D.incPG P Q = true ↔ dotInc (ePG P) (ePGstar Q)) ∧
      (∀ x y z, D.linePG x y z = true ↔ x ≠ y ∧ OnLine (ePG x) (ePG y) (ePG z)) := by
  classical
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hq_eq : Fintype.card K = p ^ e := by rw [Fintype.card_eq_nat_card]; exact GaloisField.card p e (by omega)
  have hq2 : 2 ≤ p ^ e := hq_eq ▸ Fintype.one_lt_card
  obtain ⟨NK, F1, F2, G1, G2, swapped, ev1, ev2, hext, hF1_nd, _, hF1, hF2, hG1, hG2⟩ :=
    extractFibersPure_complete p he hk h2k isAnti eF Γ hN hΓ
  let eF' : Fin n ≃ FlagGeom K d k isAnti := if swapped then eF.trans (flagDual K (by omega) isAnti) else eF
  -- Step 1: Produce `pts? = some ⟨M, k, B_PG, B_PGstar⟩` with `ePG, ePGstar` and `(B_PG P).Nodup`!
  have hpts : ∃ (M : ℕ) (B_PG B_PGstar : Fin M → List (Fin n))
      (ePG ePGstar : Fin M ≃ ℙ K (Fin d → K)),
      flagKExtractPtsPure F1 F2 G1 G2 = some ⟨M, k, B_PG, B_PGstar⟩ ∧
      (∀ P, (B_PG P).Nodup) ∧
      (∀ P r, r ∈ B_PG P ↔ (ePG P).submodule ≤ (eF' r).1.1) ∧
      (∀ Q r, r ∈ B_PGstar Q ↔ (eF' r).1.2 ≤ dotPerp (ePGstar Q).submodule) := by
    unfold flagKExtractPtsPure
    by_cases hk1 : k = 1
    · subst hk1
      have hcomp_of : ∀ {m : ℕ} (ev : Fin m ≃ { U : Submodule K (Fin d → K) // Module.finrank K U = 1 }),
          isCompleteGraphB (JqGraph K ev) = true := fun ev => by
        simp only [isCompleteGraphB, JqGraph, List.all_eq_true, List.mem_finRange, true_implies,
          Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        intro u w; by_cases huw : u = w
        · exact Or.inl huw
        · right; refine ⟨huw, ?_⟩
          have hlt : (ev u).1 ⊓ (ev w).1 < (ev u).1 := lt_of_le_of_ne inf_le_left fun h => huw
            (ev.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (h ▸ inf_le_right) (by rw [(ev u).2, (ev w).2]))))
          have := Submodule.finrank_lt_finrank_of_lt hlt; rw [(ev u).2] at this; omega
      have h12 : (isCompleteGraphB G1 && isCompleteGraphB G2) = true := by
        rw [hG1, hG2, hcomp_of ev1, hcomp_of ev2]; rfl
      rw [ite_eq_left h12]
      let mkPt : { U : Submodule K (Fin d → K) // Module.finrank K U = 1 } ≃ ℙ K (Fin d → K) :=
        { toFun := fun ⟨U, hU⟩ =>
            have hne : ∃ v ∈ U, v ≠ 0 := by by_contra h; push Not at h; rw [(Submodule.eq_bot_iff U).2 h, finrank_bot] at hU; omega
            Projectivization.mk K (Classical.choose hne) (Classical.choose_spec hne).2
          invFun := fun P => ⟨P.submodule, by rw [Projectivization.submodule_eq]; exact finrank_span_singleton P.rep_ne_zero⟩
          left_inv := fun ⟨U, hU⟩ => Subtype.ext (by
            dsimp only; rw [Projectivization.submodule_mk]
            have hne : ∃ v ∈ U, v ≠ 0 := by by_contra h; push Not at h; rw [(Submodule.eq_bot_iff U).2 h, finrank_bot] at hU; omega
            exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 (Classical.choose_spec hne).1)
              (by rw [finrank_span_singleton (Classical.choose_spec hne).2, hU]))
          right_inv := fun P => by
            dsimp only; refine Eq.trans ?_ (Projectivization.mk_rep P); rw [Projectivization.mk_eq_mk_iff]
            have hne : ∃ v ∈ P.submodule, v ≠ 0 := ⟨P.rep, by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _, P.rep_ne_zero⟩
            have hv : Classical.choose hne ∈ Submodule.span K {P.rep} := by
              rw [← Projectivization.submodule_eq]; exact (Classical.choose_spec hne).1
            rw [Submodule.mem_span_singleton] at hv
            obtain ⟨c, hc⟩ := hv
            exact ⟨Units.mk0 c (fun h0 => (Classical.choose_spec hne).2 (by rw [← hc, h0, zero_smul])), hc⟩ }
      have hmk_sub : ∀ U : { U : Submodule K (Fin d → K) // Module.finrank K U = 1 }, (mkPt U).submodule = U.1 := fun U => by
        dsimp only [mkPt, Equiv.coe_fn_mk]; rw [Projectivization.submodule_mk]
        have hne : ∃ v ∈ U.1, v ≠ 0 := by
          by_contra h; push Not at h
          have hU2 := U.2; rw [(Submodule.eq_bot_iff U.1).2 h, finrank_bot] at hU2; omega
        exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 (Classical.choose_spec hne).1)
          (by rw [finrank_span_singleton (Classical.choose_spec hne).2, U.2])
      refine ⟨NK, F1, F2, ev1.trans mkPt, ev2.trans mkPt, rfl, hF1_nd, ?_, ?_⟩
      · intro P r; rw [hF1 P r, Equiv.trans_apply, hmk_sub]
        exact ⟨fun h => h ▸ le_rfl, fun h => (Submodule.eq_of_le_of_finrank_eq h (by rw [(ev1 P).2, (eF' r).2.1])).symm⟩
      · intro Q r; rw [hF2 Q r, Equiv.trans_apply, hmk_sub]
        exact ⟨fun h => h ▸ le_rfl, fun h => Submodule.eq_of_le_of_finrank_eq h (by rw [(eF' r).2.2.1, finrank_dotPerp, (ev2 Q).2])⟩
    · have hk2 : 2 ≤ k := by omega
      have hd4 : 4 ≤ d := by omega
      obtain ⟨hstr1, M1, lines1, psi1, ePG, hdesc1, hver1, -, -, hpsi1⟩ := grassDescent_Jq_complete p he hd4 k hk2 h2k ev1
      obtain ⟨hstr2, M2, lines2, psi2, ePGstar0, hdesc2, hver2, -, -, hpsi2⟩ := grassDescent_Jq_complete p he hd4 k hk2 h2k ev2
      have hnotcomp1 : isCompleteGraphB G1 = false := by
        rw [hG1]; by_contra hc; rw [Bool.eq_false_iff, not_not] at hc
        unfold isStrictGrassB at hstr1; rw [ite_eq_left hc] at hstr1; cases hstr1
      have hcond1 : ¬(isCompleteGraphB G1 && isCompleteGraphB G2) = true := by simp [hnotcomp1]
      have hcond2 : (isStrictGrassB G1 && isStrictGrassB G2) = true := by simp [hG1, hG2, hstr1, hstr2]
      rw [ite_eq_right hcond1, ite_eq_left hcond2, hG1, hG2, hdesc1, hdesc2]; dsimp only; rw [hver1, hver2]; dsimp only
      have hM12 : M1 = M2 := by
        have h1 := Nat.card_congr ePG; have h2 := Nat.card_congr ePGstar0
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 h2; omega
      rw [dite_eq_left ⟨rfl, rfl, rfl, hM12⟩]
      let ePGstar : Fin M1 ≃ ℙ K (Fin d → K) := (finCongr hM12).trans ePGstar0
      refine ⟨M1, _, _, ePG, ePGstar, rfl, (fun _ => (List.nodup_finRange n).filter _), ?_, ?_⟩
      · intro P r
        simp only [canonFinList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_flatMap]
        constructor
        · rintro ⟨u, hu⟩; split_ifs at hu with hP
          · rw [(hF1 u r).1 hu]; exact (hpsi1 u P).1 hP
          · cases hu
        · intro hPr
          let u := ev1.symm ⟨(eF' r).1.1, (eF' r).2.1⟩
          refine ⟨u, ?_⟩
          rw [ite_eq_left ((hpsi1 u P).2 (by simpa [u] using hPr)), hF1 u r]; simp [u]; rfl
      · intro Q r
        simp only [canonFinList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_flatMap]
        constructor
        · rintro ⟨w, hw⟩; split_ifs at hw with hQ
          · rw [(hF2 w r).1 hw]; exact dotPerp_antitone ((hpsi2 w (Fin.cast hM12 Q)).1 hQ)
          · cases hw
        · intro hQr
          have hQp : (ePGstar Q).submodule ≤ dotPerp (eF' r).1.2 := fun x hx w hw => by
            rw [dotBilin_symm]; exact hQr hw x hx
          let w := ev2.symm ⟨dotPerp (eF' r).1.2, by rw [finrank_dotPerp, (eF' r).2.2.1]; omega⟩
          refine ⟨w, ?_⟩
          rw [ite_eq_left ((hpsi2 w (Fin.cast hM12 Q)).2 (by simpa [w, ePGstar] using hQp)), hF2 w r]
          simp [w, dotPerp_dotPerp]; rfl
  -- Step 2: Unfold `flagKExtractPure n Γ` and verify `3 * M ≤ n`, `vals`, `incPG`, `linePG`, injectivity, and `incNd`!
  rw [flagKExtractPure_eq_tail hext]
  obtain ⟨M, B_PG, B_PGstar, ePG, ePGstar, hpts_eq, hB1_nd, hB1, hB2⟩ := hpts
  rw [hpts_eq]; unfold flagKExtractTailPure; dsimp only
  have hM_eq : M = qBinom (p ^ e) d 1 := by
    have h := Nat.card_congr ePG; rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom, hq_eq] at h; exact h
  have hM_pos : 0 < M := by rw [hM_eq]; exact qBinom_pos_of_le hq2 (by omega)
  have h3M_le : 3 * M ≤ n := by
    have h1 := Nat.card_congr ePG; have h2 := Nat.card_congr eF
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 h2
    rw [h1, h2]; exact three_mul_card_PG_le_card_flagGeom K hk h2k isAnti
  rw [dite_eq_left hM_pos, ite_eq_left h3M_le]
  obtain ⟨cInc, cNon, hc_ne, hcnt_eq, hQ_counts⟩ := flagK_inter_card_iff K hd hk h2k isAnti
  set cnt : Fin M → Fin M → ℕ := fun P Q => (interFinList (B_PG P) (B_PGstar Q)).length
  have hcnt_f : ∀ P Q : Fin M, cnt P Q = if dotInc (ePG P) (ePGstar Q) then cInc else cNon := fun P Q => by
    rw [← hcnt_eq (ePG P) (ePGstar Q)]
    change (interFinList (B_PG P) (B_PGstar Q)).length = _
    unfold interFinList
    rw [← List.toFinset_card_of_nodup ((hB1_nd P).filter _)]
    have h1 : ((B_PG P).filter fun x => decide (x ∈ B_PGstar Q)).toFinset.card =
        Fintype.card { r : Fin n // (ePG P).submodule ≤ (eF' r).1.1 ∧ (eF' r).1.2 ≤ dotPerp (ePGstar Q).submodule } := by
      rw [Fintype.card_subtype]; congr 1; ext r
      simp [hB1, hB2]
    rw [h1, Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun ⟨r, hr⟩ => ⟨eF' r, hr⟩
        invFun := fun ⟨x, hx⟩ => ⟨eF'.symm x, by simpa using hx⟩
        left_inv := fun ⟨r, _⟩ => Subtype.ext (eF'.symm_apply_apply r)
        right_inv := fun ⟨x, _⟩ => Subtype.ext (eF'.apply_symm_apply x) }
  set allVals := (List.finRange M).flatMap fun P => (List.finRange M).map fun Q => cnt P Q
  have hall_mem : ∀ v ∈ allVals, v = cInc ∨ v = cNon := fun v hv => by
    rw [List.mem_flatMap] at hv; obtain ⟨P, -, hv⟩ := hv
    rw [List.mem_map] at hv; obtain ⟨Q, -, rfl⟩ := hv
    rw [hcnt_f P Q]; split_ifs <;> simp
  have hcount_val : ∀ (b : Bool),
      (allVals.filter (· == if b then cInc else cNon)).length =
        M * if b then qBinom (p ^ e) (d - 1) 1 else (p ^ e) ^ (d - 1) := fun b => by
    have hflat : (allVals.filter (· == if b then cInc else cNon)).length =
        ∑ P : Fin M, (((List.finRange M).map fun Q => cnt P Q).filter (· == if b then cInc else cNon)).length := by
      simp only [allVals, List.filter_flatMap, List.length_flatMap]
      rw [← List.sum_toFinset _ (List.nodup_finRange M), List.toFinset_finRange]
    rw [hflat]
    have hrow : ∀ P : Fin M,
        (((List.finRange M).map fun Q => cnt P Q).filter (· == if b then cInc else cNon)).length =
          if b then qBinom (p ^ e) (d - 1) 1 else (p ^ e) ^ (d - 1) := fun P => by
      rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
      obtain ⟨hI, hN, _, _⟩ := hQ_counts (ePG P)
      rw [hq_eq] at hI hN
      have hcard : ((List.finRange M).filter ((· == if b then cInc else cNon) ∘ fun Q => cnt P Q)).toFinset.card =
          Fintype.card { Q : Fin M // if b then dotInc (ePG P) (ePGstar Q) else ¬ dotInc (ePG P) (ePGstar Q) } := by
        rw [Fintype.card_subtype]; congr 1; ext Q
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Function.comp_apply,
          beq_iff_eq, hcnt_f P Q, Finset.mem_filter, Finset.mem_univ]
        cases b <;> by_cases h : dotInc (ePG P) (ePGstar Q) <;> simp [h, hc_ne, hc_ne.symm]
      rw [hcard]
      cases b
      · let _ : Fintype { Q : ℙ K (Fin d → K) // ¬ dotInc (ePG P) Q } := Fintype.ofFinite _
        rw [← hN, Nat.card_eq_fintype_card]
        exact Fintype.card_congr
          { toFun := fun ⟨Q, hQ⟩ => ⟨ePGstar Q, hQ⟩
            invFun := fun ⟨Q, hQ⟩ => ⟨ePGstar.symm Q, by simpa using hQ⟩
            left_inv := fun ⟨Q, _⟩ => Subtype.ext (ePGstar.symm_apply_apply Q)
            right_inv := fun ⟨Q, _⟩ => Subtype.ext (ePGstar.apply_symm_apply Q) }
      · let _ : Fintype { Q : ℙ K (Fin d → K) // dotInc (ePG P) Q } := Fintype.ofFinite _
        rw [← hI, Nat.card_eq_fintype_card]
        exact Fintype.card_congr
          { toFun := fun ⟨Q, hQ⟩ => ⟨ePGstar Q, hQ⟩
            invFun := fun ⟨Q, hQ⟩ => ⟨ePGstar.symm Q, by simpa using hQ⟩
            left_inv := fun ⟨Q, _⟩ => Subtype.ext (ePGstar.symm_apply_apply Q)
            right_inv := fun ⟨Q, _⟩ => Subtype.ext (ePGstar.apply_symm_apply Q) }
    rw [Finset.sum_congr rfl fun P _ => hrow P, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨_, _, hI_pos, hI_lt⟩ := hQ_counts (ePG ⟨0, hM_pos⟩)
  rw [hq_eq] at hI_pos hI_lt
  have hInc_len : (allVals.filter (· == cInc)).length = M * qBinom (p ^ e) (d - 1) 1 := hcount_val true
  have hNon_len : (allVals.filter (· == cNon)).length = M * (p ^ e) ^ (d - 1) := hcount_val false
  have hInc_mem : cInc ∈ allVals.eraseDups := by
    rw [List.mem_eraseDups]
    have hpos : 0 < (allVals.filter (· == cInc)).length := by rw [hInc_len]; exact Nat.mul_pos hM_pos hI_pos
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
    rw [List.mem_filter, beq_iff_eq] at hx; exact hx.2 ▸ hx.1
  have hNon_mem : cNon ∈ allVals.eraseDups := by
    rw [List.mem_eraseDups]
    have hpos : 0 < (allVals.filter (· == cNon)).length := by rw [hNon_len]; exact Nat.mul_pos hM_pos (by omega)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
    rw [List.mem_filter, beq_iff_eq] at hx; exact hx.2 ▸ hx.1
  have hvals_eq : allVals.eraseDups = [cInc, cNon] ∨ allVals.eraseDups = [cNon, cInc] := by
    have hnd := g3_nodup_eraseDups _ allVals le_rfl
    cases hv : allVals.eraseDups with
    | nil => rw [hv] at hInc_mem; cases hInc_mem
    | cons a rest =>
      rcases hall_mem a ((List.mem_eraseDups).1 (hv ▸ List.mem_cons_self)) with rfl | rfl
      · cases rest with
        | nil => rw [hv] at hNon_mem; simp [hc_ne.symm] at hNon_mem
        | cons b rest' =>
          rcases hall_mem b ((List.mem_eraseDups).1 (hv ▸ List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
          · rw [hv, List.nodup_cons] at hnd; exact absurd List.mem_cons_self hnd.1
          · cases rest' with
            | nil => exact Or.inl rfl
            | cons c _ =>
              rw [hv, List.nodup_cons, List.nodup_cons] at hnd
              rcases hall_mem c ((List.mem_eraseDups).1 (hv ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) with rfl | rfl
              · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnd.1
              · exact absurd List.mem_cons_self hnd.2.1
      · cases rest with
        | nil => rw [hv] at hInc_mem; simp [hc_ne] at hInc_mem
        | cons b rest' =>
          rcases hall_mem b ((List.mem_eraseDups).1 (hv ▸ List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
          · cases rest' with
            | nil => exact Or.inr rfl
            | cons c _ =>
              rw [hv, List.nodup_cons, List.nodup_cons] at hnd
              rcases hall_mem c ((List.mem_eraseDups).1 (hv ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) with rfl | rfl
              · exact absurd List.mem_cons_self hnd.2.1
              · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnd.1
          · rw [hv, List.nodup_cons] at hnd; exact absurd List.mem_cons_self hnd.1
  have hInc_lt_Non : (allVals.filter (· == cInc)).length < (allVals.filter (· == cNon)).length := by
    rw [hInc_len, hNon_len]; exact Nat.mul_lt_mul_of_pos_left hI_lt hM_pos
  have hInc_pos' : 0 < (allVals.filter (· == cInc)).length := by rw [hInc_len]; exact Nat.mul_pos hM_pos hI_pos
  -- Both branches of `vals` select `cMin = cInc`!
  have hinc_iff : ∀ P Q : Fin M, (cnt P Q == cInc) = true ↔ dotInc (ePG P) (ePGstar Q) := fun P Q => by
    rw [beq_iff_eq, hcnt_f P Q]; by_cases h : dotInc (ePG P) (ePGstar Q) <;> simp [h, hc_ne.symm]
  have hline_iff : ∀ x y z : Fin M,
      ((x != y) && (List.finRange M).all fun Q => !(cnt x Q == cInc) || !(cnt y Q == cInc) || (cnt z Q == cInc)) = true ↔
        x ≠ y ∧ OnLine (ePG x) (ePG y) (ePG z) := fun x y z => by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, hinc_iff]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      have hz : (ePG z).rep ∈ dotPerp (dotPerp ((ePG x).submodule ⊔ (ePG y).submodule)) := by
        intro q hq
        by_cases hq0 : q = 0
        · rw [hq0, map_zero]
        · let Q := ePGstar.symm (Projectivization.mk K q hq0)
          have hQx : dotInc (ePG x) (ePGstar Q) := by
            rw [← Projectivization.mk_rep (ePG x)]; simp only [Q, Equiv.apply_symm_apply, dotInc_mk_iff]
            rw [dotBilin_symm]
            exact hq (ePG x).rep (Submodule.mem_sup_left (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _))
          have hQy : dotInc (ePG y) (ePGstar Q) := by
            rw [← Projectivization.mk_rep (ePG y)]; simp only [Q, Equiv.apply_symm_apply, dotInc_mk_iff]
            rw [dotBilin_symm]
            exact hq (ePG y).rep (Submodule.mem_sup_right (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _))
          rcases h Q with (h1 | h2) | h3
          · exact absurd hQx h1
          · exact absurd hQy h2
          · dsimp only [Q] at h3; rw [Equiv.apply_symm_apply, ← Projectivization.mk_rep (ePG z), dotInc_mk_iff, dotBilin_apply] at h3
            exact h3
      rw [dotPerp_dotPerp] at hz
      rw [OnLine, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]; exact hz
    · intro hline Q
      by_cases hx : dotInc (ePG x) (ePGstar Q)
      · by_cases hy : dotInc (ePG y) (ePGstar Q)
        · right
          have hsub : (ePG x).submodule ⊔ (ePG y).submodule ≤ dotPerp (ePGstar Q).submodule :=
            sup_le (by rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]; intro w hw
                       rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hw
                       obtain ⟨c, rfl⟩ := hw; rw [LinearMap.BilinForm.smul_right, hx, mul_zero])
                   (by rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]; intro w hw
                       rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hw
                       obtain ⟨c, rfl⟩ := hw; rw [LinearMap.BilinForm.smul_right, hy, mul_zero])
          exact (hline.trans hsub) (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
            (ePGstar Q).rep (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
        · exact Or.inl (Or.inr hy)
      · exact Or.inl (Or.inl hx)
  -- Helper: given distinct `P₁ ≠ P₂ : ℙ K (Fin d → K)`, there is a `k`-space `U` with `P₁ ≤ U` and `¬ P₂ ≤ U`!
  have hex_k_sep : ∀ P₁ P₂ : ℙ K (Fin d → K), P₁ ≠ P₂ →
      ∃ U : Submodule K (Fin d → K), Module.finrank K U = k ∧ P₁.submodule ≤ U ∧ ¬ P₂.submodule ≤ U := by
    intro P₁ P₂ hne
    have hinf : P₁.submodule ⊓ P₂.submodule = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro v ⟨h1, h2⟩; by_contra hv; apply hne
      have h1' : v ∈ Submodule.span K {P₁.rep} := by rw [← Projectivization.submodule_eq]; exact h1
      have h2' : v ∈ Submodule.span K {P₂.rep} := by rw [← Projectivization.submodule_eq]; exact h2
      rw [Submodule.mem_span_singleton] at h1' h2'
      obtain ⟨c1, hc1⟩ := h1'; obtain ⟨c2, hc2⟩ := h2'
      have hc10 : c1 ≠ 0 := fun h => hv (by rw [← hc1, h, zero_smul])
      have hc20 : c2 ≠ 0 := fun h => hv (by rw [← hc2, h, zero_smul])
      rw [← Projectivization.mk_rep P₁, ← Projectivization.mk_rep P₂, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 (c1⁻¹ * c2) (mul_ne_zero (inv_ne_zero hc10) hc20), by
        change (c1⁻¹ * c2) • P₂.rep = P₁.rep; rw [mul_smul, hc2, ← hc1, inv_smul_smul₀ hc10]⟩
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (P₁.submodule ⊔ P₂.submodule)
    have hdim_pt : ∀ P : ℙ K (Fin d → K), Module.finrank K P.submodule = 1 := fun P => by
      rw [Projectivization.submodule_eq, finrank_span_singleton P.rep_ne_zero]
    have h12 : Module.finrank K (P₁.submodule ⊔ P₂.submodule : Submodule K (Fin d → K)) = 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq P₁.submodule P₂.submodule
      rw [hinf, finrank_bot, add_zero, hdim_pt, hdim_pt] at h
      exact h
    have hCdim : Module.finrank K C = d - 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (P₁.submodule ⊔ P₂.submodule) C
      rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, h12] at h; omega
    let bC := Module.finBasis K C
    let R : Submodule K (Fin d → K) := Submodule.span K (Set.range fun j : Fin (k - 1) => (bC ⟨j.1, by omega⟩).1)
    have hRle : R ≤ C := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bC _).2)
    have hRdim : Module.finrank K R = k - 1 := by
      have hli : LinearIndependent K (fun j : Fin (k - 1) => (bC ⟨j.1, by omega⟩).1) :=
        (bC.linearIndependent.comp (fun j : Fin (k - 1) => (⟨j.1, by omega⟩ : Fin (Module.finrank K C)))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))).map' C.subtype (Submodule.ker_subtype _)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hinfR : P₁.submodule ⊓ R = ⊥ := le_bot_iff.1 ((inf_le_inf le_sup_left hRle).trans hC.inf_eq_bot.le)
    refine ⟨P₁.submodule ⊔ R, ?_, le_sup_left, ?_⟩
    · have h := Submodule.finrank_sup_add_finrank_inf_eq P₁.submodule R
      rw [hinfR, finrank_bot, add_zero, hdim_pt, hRdim] at h
      omega
    · intro hle
      have hmem : P₂.rep ∈ P₁.submodule ⊔ R := hle (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
      obtain ⟨v1, hv1, r, hr, heq⟩ := Submodule.mem_sup.1 hmem
      have hr0 : r ∈ (P₁.submodule ⊔ P₂.submodule) ⊓ C :=
        ⟨by have : r = P₂.rep - v1 := by rw [← heq]; abel
            rw [this]; exact (P₁.submodule ⊔ P₂.submodule).sub_mem
              (Submodule.mem_sup_right (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _))
              (Submodule.mem_sup_left hv1), hRle hr⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hr0; rw [hr0, add_zero] at heq
      have hbot : P₂.rep ∈ P₁.submodule ⊓ P₂.submodule :=
        ⟨heq ▸ hv1, by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _⟩
      rw [hinf, Submodule.mem_bot] at hbot; exact P₂.rep_ne_zero hbot
  -- Helper: for any `P, Q : ℙ K (Fin d → K)`, there is `x ∈ FlagGeom` with `P ≤ x.1.1` and `¬ x.1.2 ≤ Q^⊥`!
  have hex_PQ_diff : ∀ P Q : ℙ K (Fin d → K),
      ∃ x : FlagGeom K d k isAnti, P.submodule ≤ x.1.1 ∧ ¬ x.1.2 ≤ dotPerp Q.submodule := by
    intro P Q
    have hQdim : Module.finrank K (dotPerp Q.submodule) = d - 1 := by
      rw [finrank_dotPerp, Projectivization.submodule_eq, finrank_span_singleton Q.rep_ne_zero]
    obtain ⟨v0, hv0⟩ : ∃ v : Fin d → K, v ∉ dotPerp Q.submodule := by
      by_contra h; push Not at h
      have htop : dotPerp Q.submodule = ⊤ := Submodule.eq_top_iff'.2 h
      rw [htop, finrank_top, Module.finrank_fin_fun] at hQdim; omega
    -- Pick `v ∉ Q^⊥` AND `v ∉ P.submodule` (if `v0 ∈ P.submodule`, add any nonzero `w0 ∈ Q^⊥`)!
    have hv_ex : ∃ v : Fin d → K, v ∉ dotPerp Q.submodule ∧ v ∉ P.submodule := by
      by_cases hvP : v0 ∈ P.submodule
      · have hQpos : 0 < Module.finrank K (dotPerp Q.submodule) := by omega
        let bQ := Module.finBasis K (dotPerp Q.submodule)
        let w0 : Fin d → K := (bQ ⟨0, hQpos⟩).1
        have hw0_ne : w0 ≠ 0 := fun h => bQ.ne_zero ⟨0, hQpos⟩ (Subtype.ext h)
        have hw0_Q : w0 ∈ dotPerp Q.submodule := (bQ ⟨0, hQpos⟩).2
        refine ⟨v0 + w0, fun h => hv0 (by simpa using (dotPerp Q.submodule).sub_mem h hw0_Q), fun h => ?_⟩
        have hw0_P : w0 ∈ P.submodule := by simpa using P.submodule.sub_mem h hvP
        have hP_le : P.submodule ≤ dotPerp Q.submodule := by
          have heq := Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hw0_P)
            (by rw [finrank_span_singleton hw0_ne, Projectivization.submodule_eq, finrank_span_singleton P.rep_ne_zero])
          rw [← heq, Submodule.span_singleton_le_iff_mem]; exact hw0_Q
        exact hv0 (hP_le hvP)
      · exact ⟨v0, hv0, hvP⟩
    obtain ⟨v, hvQ, hvP⟩ := hv_ex
    have hv_ne : v ≠ 0 := fun h => hvQ (h ▸ (dotPerp Q.submodule).zero_mem)
    have hPneV : P ≠ Projectivization.mk K v hv_ne := fun h => hvP (by
      rw [h, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _)
    obtain ⟨U, hUdim, hPU, hvnotU⟩ := hex_k_sep P (Projectivization.mk K v hv_ne) hPneV
    have hvnotU' : v ∉ U := fun h => hvnotU (by rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]; exact h)
    have hUinfV : U ⊓ (K ∙ v) = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨hxU, hxV⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxV
      by_cases hc : c = 0; · simp [hc]
      · exact absurd (by simpa [hc] using U.smul_mem c⁻¹ hxU) hvnotU'
    have hUv_dim : Module.finrank K (U ⊔ (K ∙ v) : Submodule K (Fin d → K)) = k + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ v)
      rw [hUinfV, finrank_bot, add_zero, hUdim, finrank_span_singleton hv_ne] at h; omega
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (U ⊔ (K ∙ v))
    have hCdim : Module.finrank K C = d - k - 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ (K ∙ v)) C
      rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, hUv_dim] at h; omega
    cases isAnti
    · let bC := Module.finBasis K C
      let R : Submodule K (Fin d → K) := Submodule.span K (Set.range fun j : Fin (d - 2 * k - 1) => (bC ⟨j.1, by omega⟩).1)
      have hRle : R ≤ C := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bC _).2)
      have hRdim : Module.finrank K R = d - 2 * k - 1 := by
        have hli : LinearIndependent K (fun j : Fin (d - 2 * k - 1) => (bC ⟨j.1, by omega⟩).1) :=
          (bC.linearIndependent.comp (fun j : Fin (d - 2 * k - 1) => (⟨j.1, by omega⟩ : Fin (Module.finrank K C)))
            (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))).map' C.subtype (Submodule.ker_subtype _)
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      let W := (U ⊔ (K ∙ v)) ⊔ R
      have hWdim : Module.finrank K W = d - k := by
        have hinf : (U ⊔ (K ∙ v)) ⊓ R = ⊥ := le_bot_iff.1 ((inf_le_inf_left _ hRle).trans hC.inf_eq_bot.le)
        have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ (K ∙ v)) R
        rw [hinf, finrank_bot, add_zero, hUv_dim, hRdim] at h
        change Module.finrank K W + 0 = (k + 1) + (d - 2 * k - 1) at h; omega
      exact ⟨⟨(U, W), hUdim, hWdim, le_sup_left.trans le_sup_left⟩, hPU, fun hle =>
        hvQ (hle (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))⟩
    · let W := C ⊔ (K ∙ v)
      have hCinfV : C ⊓ (K ∙ v) = ⊥ := le_bot_iff.1 ((inf_le_inf_left C le_sup_right).trans hC.symm.inf_eq_bot.le)
      have hWdim : Module.finrank K W = d - k := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq C (K ∙ v)
        rw [hCinfV, finrank_bot, add_zero, hCdim, finrank_span_singleton hv_ne] at h
        change Module.finrank K W + 0 = (d - k - 1) + 1 at h; omega
      have hUinfW : U ⊓ W = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro x ⟨hxU, hxW⟩
        obtain ⟨c0, hc0, _, hv', rfl⟩ := Submodule.mem_sup.1 hxW
        obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.1 hv'
        have hc00 : c0 ∈ (U ⊔ (K ∙ v)) ⊓ C :=
          ⟨by have : c0 = (c0 + c1 • v) - c1 • v := by abel
              rw [this]; exact (U ⊔ (K ∙ v)).sub_mem (Submodule.mem_sup_left hxU)
                (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))), hc0⟩
        rw [hC.inf_eq_bot, Submodule.mem_bot] at hc00
        rw [hc00, zero_add] at hxU ⊢
        by_cases hc1 : c1 = 0
        · simp [hc1]
        · exact absurd (by simpa [hc1] using U.smul_mem c1⁻¹ hxU) hvnotU'
      exact ⟨⟨(U, W), hUdim, hWdim, hUinfW⟩, hPU, fun hle =>
        hvQ (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))⟩
  have hex_flag_U : ∀ U : Submodule K (Fin d → K), Module.finrank K U = k →
      ∃ x : FlagGeom K d k isAnti, x.1.1 = U := by
    intro U hUdim
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
    have hCdim : Module.finrank K C = d - k := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U C
      rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, hUdim] at h; omega
    cases isAnti
    · let bC := Module.finBasis K C
      let R : Submodule K (Fin d → K) := Submodule.span K (Set.range fun j : Fin (d - 2 * k) => (bC ⟨j.1, by omega⟩).1)
      have hRle : R ≤ C := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bC _).2)
      have hRdim : Module.finrank K R = d - 2 * k := by
        have hli : LinearIndependent K (fun j : Fin (d - 2 * k) => (bC ⟨j.1, by omega⟩).1) :=
          (bC.linearIndependent.comp (fun j : Fin (d - 2 * k) => (⟨j.1, by omega⟩ : Fin (Module.finrank K C)))
            (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))).map' C.subtype (Submodule.ker_subtype _)
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hWdim : Module.finrank K (U ⊔ R : Submodule K (Fin d → K)) = d - k := by
        have hinf : U ⊓ R = ⊥ := le_bot_iff.1 ((inf_le_inf_left U hRle).trans hC.inf_eq_bot.le)
        have h := Submodule.finrank_sup_add_finrank_inf_eq U R
        rw [hinf, finrank_bot, add_zero, hUdim, hRdim] at h
        change Module.finrank K (U ⊔ R : Submodule K (Fin d → K)) + 0 = k + (d - 2 * k) at h; omega
      exact ⟨⟨(U, U ⊔ R), hUdim, hWdim, le_sup_left⟩, rfl⟩
    · exact ⟨⟨(U, C), hUdim, hCdim, hC.inf_eq_bot⟩, rfl⟩
  -- Finish the final `isInjectiveSubsetsB` and `incNd` check and return `D`!
  have hcheck : ∀ (incPG : Fin M → Fin M → Bool) (linePG : Fin M → Fin M → Fin M → Bool) (cMin : ℕ),
      (∀ P Q, incPG P Q = true ↔ dotInc (ePG P) (ePGstar Q)) →
      (∀ x y z, linePG x y z = true ↔ x ≠ y ∧ OnLine (ePG x) (ePG y) (ePG z)) →
      let D : FlagKData n := ⟨M, hM_pos, k, B_PG, B_PGstar, incPG, linePG, cMin⟩
      (isInjectiveSubsetsB D.B_all && ((List.finRange n).map fun r => canonFinList (D.inc r)).Nodup) = true := by
    intro incPG linePG cMin _ _
    let D : FlagKData n := ⟨M, hM_pos, k, B_PG, B_PGstar, incPG, linePG, cMin⟩
    rw [Bool.and_eq_true]
    constructor
    · simp only [isInjectiveSubsetsB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
        beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro i j; by_cases hij : i = j
      · exact Or.inl hij
      · right; intro heq; apply hij
        by_cases hi : i.1 < M <;> by_cases hj : j.1 < M
        · have hPi : ePG ⟨i.1, hi⟩ = ePG ⟨j.1, hj⟩ := by
            by_contra hne
            obtain ⟨U, hUdim, h1, h2⟩ := hex_k_sep (ePG ⟨i.1, hi⟩) (ePG ⟨j.1, hj⟩) hne
            obtain ⟨x, hxU⟩ := hex_flag_U U hUdim
            have hm := Iff.of_eq (congrArg (eF'.symm x ∈ ·) heq)
            simp only [mem_normSubset, FlagKData.B_all, dite_eq_left hi, dite_eq_left hj, hB1, Equiv.apply_symm_apply, hxU] at hm
            exact h2 (hm.1 h1)
          exact Fin.ext (show i.1 = j.1 from congrArg (fun x : Fin M => x.1) (ePG.injective hPi))
        · exfalso
          obtain ⟨x, hx1, hx2⟩ := hex_PQ_diff (ePG ⟨i.1, hi⟩) (ePGstar ⟨j.1 - M, by omega⟩)
          have hm := Iff.of_eq (congrArg (eF'.symm x ∈ ·) heq)
          simp only [mem_normSubset, FlagKData.B_all, dite_eq_left hi, dite_eq_right hj, hB1, hB2, Equiv.apply_symm_apply] at hm
          exact hx2 (hm.1 hx1)
        · exfalso
          obtain ⟨x, hx1, hx2⟩ := hex_PQ_diff (ePG ⟨j.1, hj⟩) (ePGstar ⟨i.1 - M, by omega⟩)
          have hm := Iff.of_eq (congrArg (eF'.symm x ∈ ·) heq)
          simp only [mem_normSubset, FlagKData.B_all, dite_eq_right hi, dite_eq_left hj, hB1, hB2, Equiv.apply_symm_apply] at hm
          exact hx2 (hm.2 hx1)
        · have hQi : ePGstar ⟨i.1 - M, by omega⟩ = ePGstar ⟨j.1 - M, by omega⟩ := by
            by_contra hne
            obtain ⟨U, hUdim, h1, h2⟩ := hex_k_sep (ePGstar ⟨i.1 - M, by omega⟩) (ePGstar ⟨j.1 - M, by omega⟩) hne
            obtain ⟨x', hx'U⟩ := hex_flag_U U hUdim
            let x := flagDual K (by omega) isAnti x'
            have hxW : x.1.2 = dotPerp U := by simp [x, flagDual, hx'U]
            have hm := Iff.of_eq (congrArg (eF'.symm x ∈ ·) heq)
            simp only [mem_normSubset, FlagKData.B_all, dite_eq_right hi, dite_eq_right hj, hB2, Equiv.apply_symm_apply, hxW] at hm
            have hle1 : dotPerp U ≤ dotPerp (ePGstar ⟨i.1 - M, by omega⟩).submodule := dotPerp_antitone h1
            have hle2 := hm.1 hle1
            have hle3 := dotPerp_antitone hle2
            rw [dotPerp_dotPerp, dotPerp_dotPerp] at hle3
            exact h2 hle3
          have hval : i.1 - M = j.1 - M := congrArg (fun x : Fin M => x.1) (ePGstar.injective hQi)
          exact Fin.ext (by omega)
    · rw [decide_eq_true_eq, List.nodup_map_iff_inj_on (List.nodup_finRange n)]
      intro r1 _ r2 _ heq; apply eF'.injective
      refine flag_inc_unique ?_ ?_
      · intro P
        let j : Fin (2 * M) := inl2M M (ePG.symm P)
        have hm := Iff.of_eq (congrArg (j ∈ ·) heq)
        simp only [canonFinList, FlagKData.inc, FlagKData.B_all, j, inl2M, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, (ePG.symm P).2, ↓reduceDIte, hB1, Fin.eta, Equiv.apply_symm_apply] at hm
        exact hm
      · intro Q
        let j : Fin (2 * M) := inr2M M (ePGstar.symm Q)
        have hm := Iff.of_eq (congrArg (j ∈ ·) heq)
        simp only [canonFinList, FlagKData.inc, FlagKData.B_all, j, inr2M, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, show ¬ M + (ePGstar.symm Q).1 < M by omega,
          ↓reduceDIte, show M + (ePGstar.symm Q).1 - M = (ePGstar.symm Q).1 by omega, hB2, Fin.eta, Equiv.apply_symm_apply] at hm
        exact hm
  rcases hvals_eq with hv | hv
  · rw [hv]; dsimp only
    have hcond : (0 < (allVals.filter (· == cInc)).length && 0 < (allVals.filter (· == cNon)).length &&
        (allVals.filter (· == cInc)).length != (allVals.filter (· == cNon)).length) = true := by
      simp [hInc_pos', show 0 < (allVals.filter (· == cNon)).length by omega, ne_of_lt hInc_lt_Non]
    rw [ite_eq_left hcond, ite_eq_left hInc_lt_Non]
    rw [ite_eq_left (hcheck _ _ cInc hinc_iff hline_iff)]
    exact ⟨⟨M, hM_pos, k, B_PG, B_PGstar, _, _, cInc⟩, swapped, ePG, ePGstar, rfl, rfl, hB1, hB2, hinc_iff, hline_iff⟩
  · rw [hv]; dsimp only
    have hcond : (0 < (allVals.filter (· == cNon)).length && 0 < (allVals.filter (· == cInc)).length &&
        (allVals.filter (· == cNon)).length != (allVals.filter (· == cInc)).length) = true := by
      simp [hInc_pos', show 0 < (allVals.filter (· == cNon)).length by omega, ne_of_gt hInc_lt_Non]
    rw [ite_eq_left hcond, ite_eq_right (not_lt.2 hInc_lt_Non.le)]
    rw [ite_eq_left (hcheck _ _ cInc hinc_iff hline_iff)]
    exact ⟨⟨M, hM_pos, k, B_PG, B_PGstar, _, _, cInc⟩, swapped, ePG, ePGstar, rfl, rfl, hB1, hB2, hinc_iff, hline_iff⟩

end RecogComp

end GaloisGroups.E2E.Primitive


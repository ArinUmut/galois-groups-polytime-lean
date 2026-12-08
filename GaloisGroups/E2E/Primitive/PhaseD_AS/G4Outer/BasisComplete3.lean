import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.BasisComplete2

/-!
# Basis Builder Completeness: Orthogonal Witt (`PhaseD_AS.G4Outer.BasisComplete3`)

Proves `buildOrthWitt?_complete` for `VerifiedProjPolarGeom`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA

noncomputable section

private theorem normOrthAniso?_complete_aux {p fDeg q d : ℕ} [Fact p.Prime]
    (he : 1 ≤ fDeg) (hq : p ^ fDeg = q) {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (qMat : Fin d → Fin d → Fin q)
    (hyp anisoRaw : List (Fin d → Fin q)) (han_le : anisoRaw.length ≤ 2)
    (hLI_aniso : let _ : Field (FFCarrier q ops) := ops.toField hOps
      let K := GaloisField p fDeg
      LinearIndependent K (fun i : Fin anisoRaw.length => fun k : Fin d => eF ⟨(anisoRaw[i.1]'i.2) k⟩))
    (hhyp_aniso_orth : let _ : Field (FFCarrier q ops) := ops.toField hOps
      let K := GaloisField p fDeg
      let ρ : Fin q → K := fun x => eF ⟨x⟩
      let B := QuadraticMap.polarBilin (quadFormOfMat ρ qMat)
      ∀ (i : Fin hyp.length) (j : Fin anisoRaw.length),
        B (fun k => ρ ((hyp[i.1]'i.2) k)) (fun k => ρ ((anisoRaw[j.1]'j.2) k)) = 0)
    (hWa_nd : let _ : Field (FFCarrier q ops) := ops.toField hOps
      let K := GaloisField p fDeg
      let ρ : Fin q → K := fun x => eF ⟨x⟩
      let B := QuadraticMap.polarBilin (quadFormOfMat ρ qMat)
      let Wa := Submodule.span K (Set.range (fun i : Fin anisoRaw.length => fun k : Fin d => ρ ((anisoRaw[i.1]'i.2) k)))
      ∀ u ∈ Wa, (∀ v ∈ Wa, B u v = 0) → u = 0)
    (hWa_aniso : let _ : Field (FFCarrier q ops) := ops.toField hOps
      let K := GaloisField p fDeg
      let ρ : Fin q → K := fun x => eF ⟨x⟩
      let Q := quadFormOfMat ρ qMat
      let Wa := Submodule.span K (Set.range (fun i : Fin anisoRaw.length => fun k : Fin d => ρ ((anisoRaw[i.1]'i.2) k)))
      anisoRaw.length = 2 → ∀ v ∈ Wa, Q v = 0 → v = 0) :
    ∃ aniso : List (Fin d → Fin q),
      normOrthAniso? ops p qMat anisoRaw = some aniso ∧
      aniso.length = anisoRaw.length ∧
      LinearIndependent (GaloisField p fDeg) (fun i : Fin aniso.length => fun k : Fin d => (fun x => eF ⟨x⟩) ((aniso[i.1]'i.2) k)) ∧
      (∀ i : Fin hyp.length, ∀ j : Fin aniso.length,
        QuadraticMap.polarBilin (quadFormOfMat (fun x => eF ⟨x⟩) qMat)
          (fun k => (fun x => eF ⟨x⟩) ((hyp[i.1]'i.2) k))
          (fun k => (fun x => eF ⟨x⟩) ((aniso[j.1]'j.2) k)) = 0) ∧
      (match aniso with
       | [] => True
       | [v₀] => p ≠ 2 ∧ quadFormOfMat (fun x => eF ⟨x⟩) qMat (fun k => (fun x => eF ⟨x⟩) (v₀ k)) ≠ 0
       | [v₀, v₁] =>
         if p = 2 then
           quadFormOfMat (fun x => eF ⟨x⟩) qMat (fun k => (fun x => eF ⟨x⟩) (v₀ k)) = 1 ∧
           QuadraticMap.polarBilin (quadFormOfMat (fun x => eF ⟨x⟩) qMat)
             (fun k => (fun x => eF ⟨x⟩) (v₀ k)) (fun k => (fun x => eF ⟨x⟩) (v₁ k)) = 1 ∧
           quadFormOfMat (fun x => eF ⟨x⟩) qMat (fun k => (fun x => eF ⟨x⟩) (v₁ k)) ≠ 0 ∧
           ∀ c : GaloisField p fDeg,
             quadFormOfMat (fun x => eF ⟨x⟩) qMat (fun k => (fun x => eF ⟨x⟩) (v₀ k) + c * (fun x => eF ⟨x⟩) (v₁ k)) ≠ 0
         else
           quadFormOfMat (fun x => eF ⟨x⟩) qMat (fun k => (fun x => eF ⟨x⟩) (v₀ k)) ≠ 0 ∧
           quadFormOfMat (fun x => eF ⟨x⟩) qMat (fun k => (fun x => eF ⟨x⟩) (v₁ k)) ≠ 0 ∧
           QuadraticMap.polarBilin (quadFormOfMat (fun x => eF ⟨x⟩) qMat)
             (fun k => (fun x => eF ⟨x⟩) (v₀ k)) (fun k => (fun x => eF ⟨x⟩) (v₁ k)) = 0 ∧
           ∀ y : GaloisField p fDeg,
             y * y * quadFormOfMat (fun x => eF ⟨x⟩) qMat (fun k => (fun x => eF ⟨x⟩) (v₀ k)) ≠
               -quadFormOfMat (fun x => eF ⟨x⟩) qMat (fun k => (fun x => eF ⟨x⟩) (v₁ k))
       | _ :: _ :: _ :: _ => False) := by
  classical
  letI : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let _ : Fintype K := Fintype.ofFinite K
  let ρ : Fin q → K := fun x => eF ⟨x⟩
  let Q := quadFormOfMat ρ qMat
  let B := QuadraticMap.polarBilin Q
  have hevalQ : ∀ u : Fin d → Fin q, ρ (evalQuadMat ops d qMat u) = Q (fun k => ρ (u k)) :=
    evalQuadMat_eq hOps eF qMat
  have hevalB : ∀ u v : Fin d → Fin q, ρ (evalPolarQuadMat ops qMat u v) =
      B (fun k => ρ (u k)) (fun k => ρ (v k)) :=
    evalPolarQuadMat_eq ops hOps eF qMat
  rcases anisoRaw with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, t3⟩⟩⟩
  · refine ⟨[], by dsimp [normOrthAniso?], rfl,
      Fintype.linearIndependent_iff.2 (fun _ _ i => Fin.elim0 i),
      fun _ j => Fin.elim0 j, trivial⟩
  · have hv0_nz : (fun k => ρ (v₀ k)) ≠ 0 := fun h0 => by
      let c0 : Fin [v₀].length → K := Pi.single ⟨0, by simp⟩ 1
      have hLI' := Fintype.linearIndependent_iff.1 hLI_aniso c0 (by
        dsimp only [List.length_cons, List.length_nil]
        rw [Fin.sum_univ_one]; ext k
        have hc0 : c0 ⟨0, by simp⟩ = 1 := Pi.single_eq_same _ _
        change (c0 ⟨0, by simp⟩ • (fun k => ρ (([v₀][0]'(by simp)) k))) k = 0
        rw [hc0, one_smul, List.getElem_cons_zero]
        exact congrFun h0 k) ⟨0, by simp⟩
      simp [c0] at hLI'
    have hB00_nz : B (fun k => ρ (v₀ k)) (fun k => ρ (v₀ k)) ≠ 0 := fun h0 => by
      apply hv0_nz; apply hWa_nd (fun k => ρ (v₀ k)) (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩)
      intro w hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨c, rfl⟩ := hw
      dsimp only [List.length_cons, List.length_nil]
      rw [Fin.sum_univ_one]
      change (B (fun k => ρ (v₀ k))) (c 0 • fun k => ρ (([v₀][0]'(by simp)) k)) = 0
      rw [map_smul, smul_eq_mul, List.getElem_cons_zero, h0, mul_zero]
    have hp2 : p ≠ 2 := fun hp2 => by
      have hchar2 : CharP K 2 := by subst hp2; exact inferInstance
      apply hB00_nz
      rw [show B = QuadraticMap.polarBilin Q from rfl, polar_self_eq, CharTwo.two_eq_zero, zero_mul]
    have hQ0 : Q (fun k => ρ (v₀ k)) ≠ 0 := fun h0 => by
      apply hB00_nz; rw [show B = QuadraticMap.polarBilin Q from rfl, polar_self_eq, h0, mul_zero]
    refine ⟨[v₀], ?_, rfl, hLI_aniso, fun i j => ?_, ⟨hp2, hQ0⟩⟩
    · dsimp only [normOrthAniso?]; rw [ite_eq_right_iff.2 fun h => absurd (beq_iff_eq.1 h) hp2]
    · have hj := hhyp_aniso_orth i ⟨0, by simp⟩
      simpa [Fin.fin_one_eq_zero j] using hj
  · have hWa_an := hWa_aniso rfl
    have hv0_nz : (fun k => ρ (v₀ k)) ≠ 0 := fun h0 => by
      let c0 : Fin [v₀, v₁].length → K := Pi.single ⟨0, by simp⟩ 1
      have hLI' := Fintype.linearIndependent_iff.1 hLI_aniso c0 (by
        dsimp only [List.length_cons, List.length_nil]
        rw [Fin.sum_univ_two]; ext k
        have hc00 : c0 ⟨0, by simp⟩ = 1 := Pi.single_eq_same _ _
        have hc01 : c0 ⟨1, by simp⟩ = 0 :=
          Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this) _
        change (c0 ⟨0, by simp⟩ • (fun k => ρ (([v₀, v₁][0]'(by simp)) k)) +
          c0 ⟨1, by simp⟩ • (fun k => ρ (([v₀, v₁][1]'(by simp)) k))) k = 0
        rw [hc00, hc01, one_smul, zero_smul, add_zero, List.getElem_cons_zero]
        exact congrFun h0 k) ⟨0, by simp⟩
      simp [c0] at hLI'
    have hv1_nz : (fun k => ρ (v₁ k)) ≠ 0 := fun h0 => by
      let c0 : Fin [v₀, v₁].length → K := Pi.single ⟨1, by simp⟩ 1
      have hLI' := Fintype.linearIndependent_iff.1 hLI_aniso c0 (by
        dsimp only [List.length_cons, List.length_nil]
        rw [Fin.sum_univ_two]; ext k
        have hc00 : c0 ⟨0, by simp⟩ = 0 :=
          Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this) _
        have hc01 : c0 ⟨1, by simp⟩ = 1 := Pi.single_eq_same _ _
        change (c0 ⟨0, by simp⟩ • (fun k => ρ (([v₀, v₁][0]'(by simp)) k)) +
          c0 ⟨1, by simp⟩ • (fun k => ρ (([v₀, v₁][1]'(by simp)) k))) k = 0
        rw [hc00, hc01, zero_smul, one_smul, zero_add, List.getElem_cons_succ, List.getElem_cons_zero]
        exact congrFun h0 k) ⟨1, by simp⟩
      simp [c0] at hLI'
    have hQv0_nz : Q (fun k => ρ (v₀ k)) ≠ 0 := fun h0 =>
      hv0_nz (hWa_an _ (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩) h0)
    have hQv1_nz : Q (fun k => ρ (v₁ k)) ≠ 0 := fun h0 =>
      hv1_nz (hWa_an _ (Submodule.subset_span ⟨⟨1, by simp⟩, rfl⟩) h0)
    by_cases hp2 : p = 2
    · have hchar2 : CharP K 2 := by rw [← hp2]; exact inferInstance
      obtain ⟨s₀, hs0_eq, hs0_sq⟩ := ffSqrt?_spec he hq hp2 hOps eF (evalQuadMat ops d qMat v₀)
      have hs0_ne : s₀ ≠ ops.zero := fun h0 => by
        apply hQv0_nz
        change ρ s₀ * ρ s₀ = ρ (evalQuadMat ops d qMat v₀) at hs0_sq
        rw [← hevalQ, ← hs0_sq, h0]
        change (eF 0) * (eF 0) = 0; rw [map_zero, zero_mul]
      have hs0K_ne : ρ s₀ ≠ 0 := fun h0 =>
        hs0_ne (congrArg FFCarrier.val (eF.injective (h0.trans (map_zero eF).symm)))
      let w₀ := ffVecSmul ops (ops.inv s₀) v₀
      have hw0_K : (fun k => ρ (w₀ k)) = (ρ s₀)⁻¹ • (fun k => ρ (v₀ k)) := by
        ext k; simp only [w₀, ρ, Pi.smul_apply, smul_eq_mul]
        rw [ffVecSmul_eq hOps eF, inv_eF_eq hOps eF hs0_ne]
      have hQw0 : Q (fun k => ρ (w₀ k)) = 1 := by
        change ρ s₀ * ρ s₀ = ρ (evalQuadMat ops d qMat v₀) at hs0_sq
        rw [hw0_K, QuadraticMap.map_smul, smul_eq_mul, ← hevalQ, ← hs0_sq]
        change (ρ s₀)⁻¹ * (ρ s₀)⁻¹ * (ρ s₀ * ρ s₀) = 1
        field_simp [hs0K_ne]
      let bw := evalPolarQuadMat ops qMat w₀ v₁
      have hbw_ne : bw ≠ ops.zero := fun h0 => by
        have hB01 : B (fun k => ρ (w₀ k)) (fun k => ρ (v₁ k)) = 0 := by
          rw [← hevalB]; change ρ bw = 0; rw [h0]; exact map_zero eF
        have hw0_mem : (fun k => ρ (w₀ k)) ∈ Submodule.span K (Set.range fun i : Fin [v₀, v₁].length =>
            fun k => ρ (([v₀, v₁][i.1]'i.2) k)) :=
          hw0_K ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩)
        have hB00 : B (fun k => ρ (w₀ k)) (fun k => ρ (w₀ k)) = 0 := by
          rw [show B = QuadraticMap.polarBilin Q from rfl, polar_self_eq, CharTwo.two_eq_zero, zero_mul]
        have hw0_orth : ∀ u ∈ Submodule.span K (Set.range fun i : Fin [v₀, v₁].length =>
            fun k => ρ (([v₀, v₁][i.1]'i.2) k)), B (fun k => ρ (w₀ k)) u = 0 := fun u hu => by
          refine Submodule.span_induction (p := fun x _ => B (fun k => ρ (w₀ k)) x = 0) ?_
            (map_zero _) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
            (fun c x _ hx => by rw [map_smul, smul_eq_mul, hx, mul_zero]) hu
          rintro _ ⟨⟨idx, hidx⟩, rfl⟩
          rcases idx with _ | _ | m
          · have h0_eq : ((fun i : Fin [v₀, v₁].length => fun k => ρ (([v₀, v₁][i.1]'i.2) k)) ⟨0, hidx⟩) =
                ρ s₀ • (fun k => ρ (w₀ k)) := by
              simp only [List.getElem_cons_zero, hw0_K, smul_smul, mul_inv_cancel₀ hs0K_ne, one_smul]
            rw [h0_eq, map_smul, smul_eq_mul, hB00, mul_zero]
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact hB01
          · simp at hidx
        have hw0_z := hWa_nd _ hw0_mem hw0_orth
        rw [hw0_z, map_zero] at hQw0; exact one_ne_zero hQw0.symm
      have hbwK_ne : ρ bw ≠ 0 := fun h0 =>
        hbw_ne (congrArg FFCarrier.val (eF.injective (h0.trans (map_zero eF).symm)))
      let w₁ := ffVecSmul ops (ops.inv bw) v₁
      have hw1_K : (fun k => ρ (w₁ k)) = (ρ bw)⁻¹ • (fun k => ρ (v₁ k)) := by
        ext k; simp only [w₁, ρ, Pi.smul_apply, smul_eq_mul]
        rw [ffVecSmul_eq hOps eF, inv_eF_eq hOps eF hbw_ne]
      have hnorm_eq : normOrthAniso? ops p qMat [v₀, v₁] = some [w₀, w₁] := by
        dsimp only [normOrthAniso?]
        rw [ite_eq_left_iff.2 fun h => absurd (beq_iff_eq.2 hp2) h, hs0_eq]
        dsimp only
        rw [ite_eq_right_iff.2 fun h => absurd (beq_iff_eq.1 h) hs0_ne]
        exact ite_eq_right_iff.2 fun h => absurd (beq_iff_eq.1 h) hbw_ne
      have hLI_w : LinearIndependent K (fun i : Fin [w₀, w₁].length =>
          fun k : Fin d => ρ (([w₀, w₁][i.1]'i.2) k)) := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        let c' : Fin [v₀, v₁].length → K := fun j =>
          if j.1 = 0 then c 0 * (ρ s₀)⁻¹ else c 1 * (ρ bw)⁻¹
        have hc' : (∑ j : Fin [v₀, v₁].length, c' j • fun k => ρ (([v₀, v₁][j.1]'j.2) k)) = 0 := by
          rw [← hc]; dsimp only [List.length_cons, List.length_nil]
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [c', List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one,
            ↓reduceIte, one_ne_zero, hw0_K, hw1_K, smul_smul]
        have hLI' := Fintype.linearIndependent_iff.1 hLI_aniso c' hc'
        fin_cases i
        · exact mul_right_cancel₀ (inv_ne_zero hs0K_ne) (by simpa [c'] using hLI' ⟨0, by simp⟩)
        · exact mul_right_cancel₀ (inv_ne_zero hbwK_ne) (by simpa [c'] using hLI' ⟨1, by simp⟩)
      refine ⟨[w₀, w₁], hnorm_eq, rfl, hLI_w, fun i j => ?_, ?_⟩
      · rcases j with ⟨_ | _ | _, hj⟩
        · change B (fun k => ρ ((hyp[i.1]'i.2) k)) (fun k => ρ (w₀ k)) = 0
          rw [hw0_K, map_smul, smul_eq_mul]
          have h00 : B (fun k => ρ ((hyp[i.1]'i.2) k)) (fun k => ρ (v₀ k)) = 0 :=
            hhyp_aniso_orth i ⟨0, by simp⟩
          rw [h00, mul_zero]
        · change B (fun k => ρ ((hyp[i.1]'i.2) k)) (fun k => ρ (w₁ k)) = 0
          rw [hw1_K, map_smul, smul_eq_mul]
          have h01 : B (fun k => ρ ((hyp[i.1]'i.2) k)) (fun k => ρ (v₁ k)) = 0 :=
            hhyp_aniso_orth i ⟨1, by simp⟩
          rw [h01, mul_zero]
        · simp at hj
      · dsimp only; rw [if_pos hp2]
        have hBw01 : B (fun k => ρ (w₀ k)) (fun k => ρ (w₁ k)) = 1 := by
          rw [hw1_K, map_smul, smul_eq_mul]
          change (ρ bw)⁻¹ * (B (fun k => ρ (w₀ k)) (fun k => ρ (v₁ k))) = 1
          rw [← hevalB w₀ v₁, inv_mul_cancel₀ hbwK_ne]
        have hQw1_nz : Q (fun k => ρ (w₁ k)) ≠ 0 := by
          rw [hw1_K, QuadraticMap.map_smul, smul_eq_mul]
          exact mul_ne_zero (mul_ne_zero (inv_ne_zero hbwK_ne) (inv_ne_zero hbwK_ne)) hQv1_nz
        refine ⟨hQw0, hBw01, hQw1_nz, fun c h0 => ?_⟩
        have hw_mem : (fun k => ρ (w₀ k) + c * ρ (w₁ k)) ∈ Submodule.span K (Set.range
            fun i : Fin [v₀, v₁].length => fun k => ρ (([v₀, v₁][i.1]'i.2) k)) := by
          have heq : (fun k => ρ (w₀ k) + c * ρ (w₁ k)) =
              (ρ s₀)⁻¹ • (fun k => ρ (v₀ k)) + (c * (ρ bw)⁻¹) • (fun k => ρ (v₁ k)) := by
            ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h0k := congrFun hw0_K k; have h1k := congrFun hw1_K k
            simp only [Pi.smul_apply, smul_eq_mul] at h0k h1k
            rw [h0k, h1k]; ring
          rw [heq]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by simp⟩, rfl⟩))
        have hw_z := hWa_an _ hw_mem h0
        have hLI' := Fintype.linearIndependent_iff.1 hLI_w ![1, c] (by
          dsimp only [List.length_cons, List.length_nil]
          rw [Fin.sum_univ_two]; ext k; simp [congrFun hw_z k]) 0
        exact one_ne_zero hLI'
    · have htwo_ne : (2 : K) ≠ 0 := fun h2 => by
        have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h2)
        rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with hp1 | hp2'
        · exact ‹Fact p.Prime›.out.ne_one hp1
        · exact hp2 hp2'
      let qv0 := evalQuadMat ops d qMat v₀
      let twoQv0 := ops.add qv0 qv0
      have htwoQv0_K : ρ twoQv0 = 2 * Q (fun k => ρ (v₀ k)) := by
        change eF (⟨qv0⟩ + ⟨qv0⟩) = _; rw [map_add]
        change ρ qv0 + ρ qv0 = _
        rw [hevalQ]; ring
      have htwoQv0_ne : twoQv0 ≠ ops.zero := fun h0 => by
        have h0' := htwoQv0_K
        have hz : ρ ops.zero = 0 := map_zero eF
        rw [h0, hz] at h0'
        exact (mul_ne_zero htwo_ne hQv0_nz) h0'.symm
      let coeff := ops.mul (evalPolarQuadMat ops qMat v₀ v₁) (ops.inv twoQv0)
      have hcoeff_K : ρ coeff = B (fun k => ρ (v₀ k)) (fun k => ρ (v₁ k)) * (2 * Q (fun k => ρ (v₀ k)))⁻¹ := by
        change eF (⟨evalPolarQuadMat ops qMat v₀ v₁⟩ * ⟨ops.inv twoQv0⟩) = _
        rw [map_mul, inv_eF_eq hOps eF htwoQv0_ne]
        change ρ (evalPolarQuadMat ops qMat v₀ v₁) * (ρ twoQv0)⁻¹ = _
        rw [hevalB, htwoQv0_K]
      let w₁ := ffVecSub ops v₁ (ffVecSmul ops coeff v₀)
      have hw1_K : (fun k => ρ (w₁ k)) = (fun k => ρ (v₁ k)) - ρ coeff • (fun k => ρ (v₀ k)) := by
        ext k; simp only [w₁, ρ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [ffVecSub_eq hOps eF, ffVecSmul_eq hOps eF]
      have hnorm_eq : normOrthAniso? ops p qMat [v₀, v₁] = some [v₀, w₁] := by
        dsimp only [normOrthAniso?]
        rw [ite_eq_right_iff.2 fun h => absurd (beq_iff_eq.1 h) hp2]
        exact ite_eq_right_iff.2 fun h => absurd (beq_iff_eq.1 h) htwoQv0_ne
      have hLI_w : LinearIndependent K (fun i : Fin [v₀, w₁].length =>
          fun k : Fin d => ρ (([v₀, w₁][i.1]'i.2) k)) := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        let c' : Fin [v₀, v₁].length → K := fun j =>
          if j.1 = 0 then c 0 - c 1 * ρ coeff else c 1
        have hc' : (∑ j : Fin [v₀, v₁].length, c' j • fun k => ρ (([v₀, v₁][j.1]'j.2) k)) = 0 := by
          rw [← hc]; dsimp only [List.length_cons, List.length_nil]
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [c', List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one,
            ↓reduceIte, one_ne_zero, hw1_K, smul_sub, smul_smul]; module
        have hLI' := Fintype.linearIndependent_iff.1 hLI_aniso c' hc'
        have hc1 : c 1 = 0 := by simpa [c'] using hLI' ⟨1, by simp⟩
        have hc0 : c 0 = 0 := by
          have := hLI' ⟨0, by simp⟩
          simp [c', hc1] at this; exact this
        fin_cases i
        · exact hc0
        · exact hc1
      refine ⟨[v₀, w₁], hnorm_eq, rfl, hLI_w, fun i j => ?_, ?_⟩
      · rcases j with ⟨_ | _ | _, hj⟩
        · exact hhyp_aniso_orth i ⟨0, by simp⟩
        · change B (fun k => ρ ((hyp[i.1]'i.2) k)) (fun k => ρ (w₁ k)) = 0
          rw [hw1_K, map_sub, map_smul, smul_eq_mul]
          have h01 : B (fun k => ρ ((hyp[i.1]'i.2) k)) (fun k => ρ (v₁ k)) = 0 :=
            hhyp_aniso_orth i ⟨1, by simp⟩
          have h00 : B (fun k => ρ ((hyp[i.1]'i.2) k)) (fun k => ρ (v₀ k)) = 0 :=
            hhyp_aniso_orth i ⟨0, by simp⟩
          rw [h01, h00, mul_zero, sub_zero]
        · simp at hj
      · dsimp only; rw [if_neg hp2]
        have hBw1_nz : (fun k => ρ (w₁ k)) ≠ 0 := fun h0 => by
          have hLI' := Fintype.linearIndependent_iff.1 hLI_w ![0, 1] (by
            dsimp only [List.length_cons, List.length_nil]
            rw [Fin.sum_univ_two]; simp [h0]) 1
          simp at hLI'
        have hQw1_nz : Q (fun k => ρ (w₁ k)) ≠ 0 := fun h0 => by
          apply hBw1_nz; apply hWa_an _ _ h0
          rw [hw1_K]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨1, by simp⟩, rfl⟩)
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩))
        have hBv0w1 : B (fun k => ρ (v₀ k)) (fun k => ρ (w₁ k)) = 0 := by
          rw [hw1_K, map_sub, map_smul, smul_eq_mul, show B = QuadraticMap.polarBilin Q from rfl,
            polar_self_eq, hcoeff_K, mul_assoc,
            inv_mul_cancel₀ (mul_ne_zero htwo_ne hQv0_nz), mul_one, sub_self]
        refine ⟨hQv0_nz, hQw1_nz, hBv0w1, fun y hy => ?_⟩
        have hw_nz : y • (fun k => ρ (v₀ k)) + (fun k => ρ (w₁ k)) ≠ 0 := fun h0 => by
          have hLI' := Fintype.linearIndependent_iff.1 hLI_w ![y, 1] (by
            dsimp only [List.length_cons, List.length_nil]
            rw [Fin.sum_univ_two]; simp [h0]) 1
          simp at hLI'
        have hw_mem : y • (fun k => ρ (v₀ k)) + (fun k => ρ (w₁ k)) ∈
            Submodule.span K (Set.range fun i : Fin [v₀, v₁].length =>
              fun k => ρ (([v₀, v₁][i.1]'i.2) k)) := by
          rw [hw1_K]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩))
            (Submodule.sub_mem _ (Submodule.subset_span ⟨⟨1, by simp⟩, rfl⟩)
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩)))
        have hQne := fun h0 => hw_nz (hWa_an _ hw_mem h0)
        apply hQne
        rw [QuadraticMap.map_add Q (y • fun k => ρ (v₀ k)) (fun k => ρ (w₁ k)),
          QuadraticMap.map_smul Q y (fun k => ρ (v₀ k)), smul_eq_mul,
          show QuadraticMap.polar Q (y • fun k => ρ (v₀ k)) (fun k => ρ (w₁ k)) =
            y * B (fun k => ρ (v₀ k)) (fun k => ρ (w₁ k)) by
            change QuadraticMap.polarBilin Q (y • _) _ = _
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul],
          hBv0w1, mul_zero, add_zero, hy, neg_add_cancel]
  · simp at han_le

theorem buildOrthWitt?_complete {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hkind : D.kind = .orth) :
    ∃ res, buildOrthWitt? D.ops D.p D.d D.formMat = some res := by
  classical
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let _ : Fintype K := Fintype.ofFinite K
  let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
  have hspec := G.hKindSpec
  rw [hkind] at hspec; dsimp only at hspec
  rcases hspec with ⟨_, _, hQnd, _, _, _⟩
  let Q := quadFormOfMat ρ D.formMat
  let B := QuadraticMap.polarBilin Q
  have hB_comm : ∀ x y : Fin D.d → K, B x y = B y x := fun x y => QuadraticMap.polar_comm Q x y
  have hevalQ : ∀ u : Fin D.d → Fin D.q, ρ (evalQuadMat D.ops D.d D.formMat u) = Q (fun k => ρ (u k)) :=
    evalQuadMat_eq G.hOps G.eF D.formMat
  have hevalB : ∀ u v : Fin D.d → Fin D.q,
      ρ (evalPolarQuadMat D.ops D.formMat u v) = B (fun k => ρ (u k)) (fun k => ρ (v k)) :=
    evalPolarQuadMat_eq D.ops G.hOps G.eF D.formMat
  have hloop : ∀ (fuel : ℕ) (rem : List (Fin D.d → Fin D.q)),
      rem.length ≤ 2 * fuel + 1 →
      LinearIndependent K (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)) →
      (let W := Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))
       ∀ u ∈ W, (∀ v ∈ W, B u v = 0) → u = 0) →
      (buildOrthWittLoop D.ops D.formMat fuel rem).1.length % 2 = 0 ∧
      (buildOrthWittLoop D.ops D.formMat fuel rem).2.length ≤ 2 ∧
      (buildOrthWittLoop D.ops D.formMat fuel rem).1.length + (buildOrthWittLoop D.ops D.formMat fuel rem).2.length = rem.length ∧
      (∀ i : Fin (buildOrthWittLoop D.ops D.formMat fuel rem).1.length,
        (fun k => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).1[i.1]'i.2) k)) ∈
          Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))) ∧
      (∀ i : Fin (buildOrthWittLoop D.ops D.formMat fuel rem).2.length,
        (fun k => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).2[i.1]'i.2) k)) ∈
          Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))) ∧
      LinearIndependent K (fun i : Fin (buildOrthWittLoop D.ops D.formMat fuel rem).1.length =>
        fun k : Fin D.d => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).1[i.1]'i.2) k)) ∧
      LinearIndependent K (fun i : Fin (buildOrthWittLoop D.ops D.formMat fuel rem).2.length =>
        fun k : Fin D.d => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).2[i.1]'i.2) k)) ∧
      (∀ k : ℕ, (hk : 2 * k + 1 < (buildOrthWittLoop D.ops D.formMat fuel rem).1.length) →
        Q (fun j => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).1[2 * k]'(by omega)) j)) = 0 ∧
        Q (fun j => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).1[2 * k + 1]'hk) j)) = 0 ∧
        B (fun j => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).1[2 * k]'(by omega)) j))
          (fun j => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).1[2 * k + 1]'hk) j)) = 1) ∧
      (∀ i j : Fin (buildOrthWittLoop D.ops D.formMat fuel rem).1.length,
        B (fun k => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).1[i.1]'i.2) k))
          (fun k => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).1[j.1]'j.2) k)) =
          if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0) ∧
      (∀ i : Fin (buildOrthWittLoop D.ops D.formMat fuel rem).1.length,
        ∀ j : Fin (buildOrthWittLoop D.ops D.formMat fuel rem).2.length,
        B (fun k => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).1[i.1]'i.2) k))
          (fun k => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).2[j.1]'j.2) k)) = 0) ∧
      (∀ u ∈ Submodule.span K (Set.range (fun i : Fin (buildOrthWittLoop D.ops D.formMat fuel rem).2.length =>
          fun k : Fin D.d => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).2[i.1]'i.2) k))),
        (∀ v ∈ Submodule.span K (Set.range (fun i : Fin (buildOrthWittLoop D.ops D.formMat fuel rem).2.length =>
          fun k : Fin D.d => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).2[i.1]'i.2) k))), B u v = 0) → u = 0) ∧
      ((buildOrthWittLoop D.ops D.formMat fuel rem).2.length = 2 →
        ∀ v ∈ Submodule.span K (Set.range (fun i : Fin (buildOrthWittLoop D.ops D.formMat fuel rem).2.length =>
          fun k : Fin D.d => ρ (((buildOrthWittLoop D.ops D.formMat fuel rem).2[i.1]'i.2) k))),
          Q v = 0 → v = 0) := by
    intro fuel; induction fuel with
    | zero =>
      intro rem hlen hLI hW_nd
      have hloop0 : buildOrthWittLoop D.ops D.formMat 0 rem = ([], rem) := rfl
      suffices h : ∀ res : List (Fin D.d → Fin D.q) × List (Fin D.d → Fin D.q), res = ([], rem) →
          res.1.length % 2 = 0 ∧ res.2.length ≤ 2 ∧ res.1.length + res.2.length = rem.length ∧
          (∀ i : Fin res.1.length, (fun k => ρ ((res.1[i.1]'i.2) k)) ∈
            Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))) ∧
          (∀ i : Fin res.2.length, (fun k => ρ ((res.2[i.1]'i.2) k)) ∈
            Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))) ∧
          LinearIndependent K (fun i : Fin res.1.length => fun k : Fin D.d => ρ ((res.1[i.1]'i.2) k)) ∧
          LinearIndependent K (fun i : Fin res.2.length => fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k)) ∧
          (∀ k : ℕ, (hk : 2 * k + 1 < res.1.length) →
            Q (fun j => ρ ((res.1[2 * k]'(by omega)) j)) = 0 ∧
            Q (fun j => ρ ((res.1[2 * k + 1]'hk) j)) = 0 ∧
            B (fun j => ρ ((res.1[2 * k]'(by omega)) j)) (fun j => ρ ((res.1[2 * k + 1]'hk) j)) = 1) ∧
          (∀ i j : Fin res.1.length,
            B (fun k => ρ ((res.1[i.1]'i.2) k)) (fun k => ρ ((res.1[j.1]'j.2) k)) =
              if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0) ∧
          (∀ i : Fin res.1.length, ∀ j : Fin res.2.length,
            B (fun k => ρ ((res.1[i.1]'i.2) k)) (fun k => ρ ((res.2[j.1]'j.2) k)) = 0) ∧
          (∀ u ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
              fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))),
            (∀ v ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
              fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))), B u v = 0) → u = 0) ∧
          (res.2.length = 2 →
            ∀ v ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
              fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))), Q v = 0 → v = 0) by
        exact h _ hloop0
      rintro _ rfl
      have hlen1 : rem.length ≤ 1 := Nat.le_trans hlen (by decide)
      refine ⟨by simp, by dsimp only; omega, by simp,
        fun i => Fin.elim0 i, fun i => Submodule.subset_span ⟨i, rfl⟩,
        Fintype.linearIndependent_iff.2 (fun _ _ i => Fin.elim0 i), hLI, fun k hk => by simp at hk,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, hW_nd, fun h2 => by dsimp only at h2 ⊢; omega⟩
    | succ fuel ih =>
      intro rem hlen hLI hW_nd
      by_cases hlt2 : rem.length < 2
      · have hloop_eq : buildOrthWittLoop D.ops D.formMat (fuel + 1) rem = ([], rem) := by
          unfold buildOrthWittLoop; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd hlt2 h]
        suffices h : ∀ res : List (Fin D.d → Fin D.q) × List (Fin D.d → Fin D.q), res = ([], rem) →
            res.1.length % 2 = 0 ∧ res.2.length ≤ 2 ∧ res.1.length + res.2.length = rem.length ∧
            (∀ i : Fin res.1.length, (fun k => ρ ((res.1[i.1]'i.2) k)) ∈
              Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))) ∧
            (∀ i : Fin res.2.length, (fun k => ρ ((res.2[i.1]'i.2) k)) ∈
              Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))) ∧
            LinearIndependent K (fun i : Fin res.1.length => fun k : Fin D.d => ρ ((res.1[i.1]'i.2) k)) ∧
            LinearIndependent K (fun i : Fin res.2.length => fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k)) ∧
            (∀ k : ℕ, (hk : 2 * k + 1 < res.1.length) →
              Q (fun j => ρ ((res.1[2 * k]'(by omega)) j)) = 0 ∧
              Q (fun j => ρ ((res.1[2 * k + 1]'hk) j)) = 0 ∧
              B (fun j => ρ ((res.1[2 * k]'(by omega)) j)) (fun j => ρ ((res.1[2 * k + 1]'hk) j)) = 1) ∧
            (∀ i j : Fin res.1.length,
              B (fun k => ρ ((res.1[i.1]'i.2) k)) (fun k => ρ ((res.1[j.1]'j.2) k)) =
                if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0) ∧
            (∀ i : Fin res.1.length, ∀ j : Fin res.2.length,
              B (fun k => ρ ((res.1[i.1]'i.2) k)) (fun k => ρ ((res.2[j.1]'j.2) k)) = 0) ∧
            (∀ u ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
                fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))),
              (∀ v ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
                fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))), B u v = 0) → u = 0) ∧
            (res.2.length = 2 →
              ∀ v ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
                fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))), Q v = 0 → v = 0) by
          exact h _ hloop_eq
        rintro _ rfl
        refine ⟨by simp, Nat.le_of_lt hlt2, by simp, fun i => Fin.elim0 i, fun i => Submodule.subset_span ⟨i, rfl⟩,
          Fintype.linearIndependent_iff.2 (fun _ _ i => Fin.elim0 i), hLI, fun k hk => by simp at hk,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, hW_nd, fun h2 => absurd h2 (Nat.ne_of_lt hlt2)⟩
      · obtain ⟨hfs_sound, hfs_3, hfs_2⟩ := findSingularInSpan3?_spec G.hOps G.eF D.formMat rem hLI
        cases hfind_e : findSingularInSpan3? D.ops D.formMat rem with
        | none =>
          have hlen_le2 : rem.length ≤ 2 := by by_contra h3; exact absurd (hfs_3 (by omega)) (by rw [hfind_e]; simp)
          have hlen2 : rem.length = 2 := by omega
          have hloop_eq : buildOrthWittLoop D.ops D.formMat (fuel + 1) rem = ([], rem) := by
            unfold buildOrthWittLoop; dsimp only
            rw [ite_eq_right_iff.2 fun h => absurd h hlt2, hfind_e]
          suffices h : ∀ res : List (Fin D.d → Fin D.q) × List (Fin D.d → Fin D.q), res = ([], rem) →
              res.1.length % 2 = 0 ∧ res.2.length ≤ 2 ∧ res.1.length + res.2.length = rem.length ∧
              (∀ i : Fin res.1.length, (fun k => ρ ((res.1[i.1]'i.2) k)) ∈
                Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))) ∧
              (∀ i : Fin res.2.length, (fun k => ρ ((res.2[i.1]'i.2) k)) ∈
                Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))) ∧
              LinearIndependent K (fun i : Fin res.1.length => fun k : Fin D.d => ρ ((res.1[i.1]'i.2) k)) ∧
              LinearIndependent K (fun i : Fin res.2.length => fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k)) ∧
              (∀ k : ℕ, (hk : 2 * k + 1 < res.1.length) →
                Q (fun j => ρ ((res.1[2 * k]'(by omega)) j)) = 0 ∧
                Q (fun j => ρ ((res.1[2 * k + 1]'hk) j)) = 0 ∧
                B (fun j => ρ ((res.1[2 * k]'(by omega)) j)) (fun j => ρ ((res.1[2 * k + 1]'hk) j)) = 1) ∧
              (∀ i j : Fin res.1.length,
                B (fun k => ρ ((res.1[i.1]'i.2) k)) (fun k => ρ ((res.1[j.1]'j.2) k)) =
                  if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0) ∧
              (∀ i : Fin res.1.length, ∀ j : Fin res.2.length,
                B (fun k => ρ ((res.1[i.1]'i.2) k)) (fun k => ρ ((res.2[j.1]'j.2) k)) = 0) ∧
              (∀ u ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
                  fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))),
                (∀ v ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
                  fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))), B u v = 0) → u = 0) ∧
              (res.2.length = 2 →
                ∀ v ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
                  fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))), Q v = 0 → v = 0) by
            exact h _ hloop_eq
          rintro _ rfl
          refine ⟨by simp, by omega, by simp, fun i => Fin.elim0 i, fun i => Submodule.subset_span ⟨i, rfl⟩,
            Fintype.linearIndependent_iff.2 (fun _ _ i => Fin.elim0 i), hLI, fun k hk => by simp at hk,
            fun i => Fin.elim0 i, fun i => Fin.elim0 i, hW_nd, fun _ => hfs_2 hlen2 hfind_e⟩
        | some e =>
          obtain ⟨heK_mem, heK_nz, hQe⟩ := hfs_sound e hfind_e
          let eK : Fin D.d → K := fun k => ρ (e k)
          let W := Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))
          have hBee_self : B eK eK = 0 := by rw [show B = QuadraticMap.polarBilin Q from rfl, polar_self_eq, hQe, mul_zero]
          have hex_f : ∃ fRaw ∈ rem, B eK (fun k => ρ (fRaw k)) ≠ 0 := by
            by_contra hnone; push Not at hnone
            have hW_orth : ∀ v ∈ W, B eK v = 0 := fun v hv => by
              refine Submodule.span_induction (p := fun x _ => B eK x = 0) ?_ (map_zero _)
                (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
                (fun c x _ hx => by rw [map_smul, smul_eq_mul, hx, mul_zero]) hv
              rintro _ ⟨⟨idx, hidx⟩, rfl⟩; exact hnone _ (List.getElem_mem hidx)
            exact heK_nz (hW_nd eK heK_mem hW_orth)
          obtain ⟨fRaw, hfRaw_mem, hfRaw_ne⟩ := hex_f
          have hfind_f : ∃ fRaw' ∈ rem,
              (rem.find? fun f => evalPolarQuadMat D.ops D.formMat e f != D.ops.zero) = some fRaw' := by
            have hok : (evalPolarQuadMat D.ops D.formMat e fRaw != D.ops.zero) = true := by
              simp only [bne_iff_ne, ne_eq]
              intro h0; apply hfRaw_ne; rw [← hevalB, h0]; exact map_zero G.eF
            rcases hres : rem.find? fun f => evalPolarQuadMat D.ops D.formMat e f != D.ops.zero with _ | fRaw'
            · exfalso; exact List.find?_eq_none.1 hres fRaw hfRaw_mem hok
            · exact ⟨fRaw', List.mem_of_find?_eq_some hres, rfl⟩
          obtain ⟨fRaw', hfRaw'_mem, hfind_f_eq⟩ := hfind_f
          have hpredf := List.find?_some (p := fun f => evalPolarQuadMat D.ops D.formMat e f != D.ops.zero) hfind_f_eq
          let bef := evalPolarQuadMat D.ops D.formMat e fRaw'
          have hbef_ne : bef ≠ D.ops.zero := by simpa [bne_iff_ne] using hpredf
          have hbefK_ne : ρ bef ≠ 0 := fun h0 =>
            hbef_ne (congrArg FFCarrier.val (G.eF.injective (h0.trans (map_zero G.eF).symm)))
          let f1 := ffVecSmul D.ops (D.ops.inv bef) fRaw'
          let f := ffVecSub D.ops f1 (ffVecSmul D.ops (evalQuadMat D.ops D.d D.formMat f1) e)
          let f1K : Fin D.d → K := fun k => ρ (f1 k)
          let fK : Fin D.d → K := fun k => ρ (f k)
          have hf1K_eq : f1K = (ρ bef)⁻¹ • (fun k => ρ (fRaw' k)) := by
            have hinv := inv_eF_eq G.hOps G.eF hbef_ne
            ext k; simp only [f1K, f1, ρ, Pi.smul_apply, smul_eq_mul]
            rw [ffVecSmul_eq G.hOps G.eF, hinv]
          have hf1K_mem : f1K ∈ W := by
            rw [hf1K_eq]; apply W.smul_mem
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfRaw'_mem
            exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
          have hfK_eq : fK = f1K - Q f1K • eK := by
            ext k; simp only [fK, f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            change G.eF ⟨ffVecSub _ _ _ k⟩ = _
            rw [ffVecSub_eq G.hOps G.eF]
            rw [ffVecSmul_eq G.hOps G.eF (c := evalQuadMat D.ops D.d D.formMat f1)]
            change ρ (f1 k) - ρ (evalQuadMat D.ops D.d D.formMat f1) * ρ (e k) = _
            rw [hevalQ]
          have hfK_mem : fK ∈ W := hfK_eq ▸ W.sub_mem hf1K_mem (W.smul_mem _ heK_mem)
          have hBef1 : B eK f1K = 1 := by
            rw [hf1K_eq, map_smul, smul_eq_mul, ← hevalB e fRaw', mul_comm, mul_inv_cancel₀ hbefK_ne]
          have hBef : B eK fK = 1 := by
            rw [hfK_eq, map_sub, map_smul, smul_eq_mul, hBef1, hBee_self, mul_zero, sub_zero]
          have hBfe : B fK eK = 1 := by rw [hB_comm]; exact hBef
          have hQf : Q fK = 0 := by
            rw [hfK_eq, quad_sub_eq, show QuadraticMap.polarBilin Q f1K eK = B f1K eK from rfl,
              hB_comm f1K eK, hBef1, hQe, mul_one, mul_zero, add_zero, sub_self]
          have hBff_self : B fK fK = 0 := by rw [show B = QuadraticMap.polarBilin Q from rfl, polar_self_eq, hQf, mul_zero]
          let proj := rem.map fun u =>
            let c1 := evalPolarQuadMat D.ops D.formMat u f
            let c2 := evalPolarQuadMat D.ops D.formMat u e
            ffVecSub D.ops (ffVecSub D.ops u (ffVecSmul D.ops c1 e)) (ffVecSmul D.ops c2 f)
          let projV : Fin proj.length → (Fin D.d → K) := fun i k => ρ ((proj[i.1]'i.2) k)
          have hproj_eq : ∀ (j : Fin rem.length),
              projV ⟨j.1, by simp [proj]⟩ =
                (fun k => ρ ((rem[j.1]'j.2) k)) - B (fun k => ρ ((rem[j.1]'j.2) k)) fK • eK -
                  B (fun k => ρ ((rem[j.1]'j.2) k)) eK • fK := fun j => by
            ext k; simp only [projV, proj, List.getElem_map, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            change G.eF ⟨ffVecSub _ _ _ k⟩ = _
            rw [ffVecSub_eq G.hOps G.eF, ffVecSub_eq G.hOps G.eF,
              ffVecSmul_eq G.hOps G.eF, ffVecSmul_eq G.hOps G.eF]
            change ρ _ - ρ (evalPolarQuadMat _ _ _ f) * ρ (e k) -
              ρ (evalPolarQuadMat _ _ _ e) * ρ (f k) = _
            rw [hevalB, hevalB]
          have hproj_mem_W : ∀ i : Fin proj.length, projV i ∈ W := fun i => by
            have hj : i.1 < rem.length := by simpa [proj] using i.2
            have heq := hproj_eq ⟨i.1, hj⟩
            change projV i = _ at heq; rw [heq]
            exact W.sub_mem (W.sub_mem (Submodule.subset_span ⟨⟨i.1, hj⟩, rfl⟩)
              (W.smul_mem _ heK_mem)) (W.smul_mem _ hfK_mem)
          have hproj_orth : ∀ i : Fin proj.length, B (projV i) eK = 0 ∧ B (projV i) fK = 0 := fun i => by
            have hj : i.1 < rem.length := by simpa [proj] using i.2
            have heq := hproj_eq ⟨i.1, hj⟩
            change projV i = _ at heq; rw [heq]
            constructor
            · simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
                hBee_self, hBfe]; ring
            · simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
                hBff_self, hBef]; ring
          let W' : Submodule K (Fin D.d → K) :=
            { carrier := {w | w ∈ W ∧ B w eK = 0 ∧ B w fK = 0}
              add_mem' := fun ⟨hx, hx1, hx2⟩ ⟨hy, hy1, hy2⟩ =>
                ⟨W.add_mem hx hy, by simp [map_add, hx1, hy1], by simp [map_add, hx2, hy2]⟩
              zero_mem' := ⟨W.zero_mem, by simp, by simp⟩
              smul_mem' := fun c _ ⟨hx, hx1, hx2⟩ =>
                ⟨W.smul_mem c hx, by simp [map_smul, hx1], by simp [map_smul, hx2]⟩ }
          have hspan_proj_eq : Submodule.span K (Set.range projV) = W' := by
            refine le_antisymm ?_ ?_
            · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨hproj_mem_W i, hproj_orth i⟩
            · intro w ⟨hwW, hwe, hwf⟩
              rw [Submodule.mem_span_range_iff_exists_fun] at hwW
              obtain ⟨c, hc⟩ := hwW
              let pSum := ∑ j : Fin rem.length, c j • projV ⟨j.1, by simpa [proj] using j.2⟩
              have hpSum_orth : B pSum eK = 0 ∧ B pSum fK = 0 := by
                constructor
                · simp only [pSum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
                  exact Finset.sum_eq_zero fun j _ => by rw [(hproj_orth _).1, mul_zero]
                · simp only [pSum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
                  exact Finset.sum_eq_zero fun j _ => by rw [(hproj_orth _).2, mul_zero]
              have hw_sub : ∃ c₁ c₂ : K, w - pSum = c₁ • eK + c₂ • fK := by
                have hdiff : ∀ j : Fin rem.length,
                    (fun k => ρ ((rem[j.1]'j.2) k)) - projV ⟨j.1, by simpa [proj] using j.2⟩ =
                    B (fun k => ρ ((rem[j.1]'j.2) k)) fK • eK +
                    B (fun k => ρ ((rem[j.1]'j.2) k)) eK • fK := fun j => by
                  rw [hproj_eq j]; module
                refine ⟨∑ j : Fin rem.length, c j * B (fun k => ρ ((rem[j.1]'j.2) k)) fK,
                  ∑ j : Fin rem.length, c j * B (fun k => ρ ((rem[j.1]'j.2) k)) eK, ?_⟩
                calc w - pSum
                    = ∑ j : Fin rem.length, c j •
                        ((fun k => ρ ((rem[j.1]'j.2) k)) - projV ⟨j.1, by simpa [proj] using j.2⟩) := by
                      rw [← hc, ← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
                  _ = _ := by
                      simp_rw [hdiff, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
              obtain ⟨c₁, c₂, hdiff_eq⟩ := hw_sub
              have hc1 : c₁ = 0 := by
                have h1 := congrArg (fun x => B x fK) hdiff_eq
                simp only [map_sub, LinearMap.sub_apply, hwf, hpSum_orth.2, sub_self,
                  map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
                  hBef, hBff_self, mul_one, mul_zero, add_zero] at h1
                exact h1.symm
              have hc2 : c₂ = 0 := by
                have h1 := congrArg (fun x => B x eK) hdiff_eq
                simp only [map_sub, LinearMap.sub_apply, hwe, hpSum_orth.1, sub_self,
                  map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
                  hBfe, hBee_self, mul_one, mul_zero, zero_add] at h1
                exact h1.symm
              rw [hc1, hc2, zero_smul, zero_smul, add_zero, sub_eq_zero] at hdiff_eq
              rw [hdiff_eq]
              exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
          have hW_dim : Module.finrank K W = rem.length := by
            rw [finrank_span_eq_card hLI, Fintype.card_fin]
          have hW'_nd : ∀ u ∈ W', (∀ v ∈ W', B u v = 0) → u = 0 := by
            intro u ⟨huW, hue, huf⟩ hu_orth
            refine hW_nd u huW fun v hvW => ?_
            let v' := v - B v fK • eK - B v eK • fK
            have hv'_mem : v' ∈ W' := ⟨W.sub_mem (W.sub_mem hvW (W.smul_mem _ heK_mem))
              (W.smul_mem _ hfK_mem),
              by simp only [v', map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
                smul_eq_mul, hBee_self, hBfe]; ring,
              by simp only [v', map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
                smul_eq_mul, hBff_self, hBef]; ring⟩
            have huv' := hu_orth v' hv'_mem
            simp only [v', map_sub, map_smul, smul_eq_mul] at huv'
            rw [hue, huf, mul_zero, mul_zero, sub_zero, sub_zero] at huv'
            exact huv'
          have hW'_dim : Module.finrank K W' + 2 = rem.length := by
            let splitMap : W →ₗ[K] (K × K) × W' :=
              { toFun := fun ⟨w, hw⟩ =>
                  ((B w fK, B w eK), ⟨w - B w fK • eK - B w eK • fK,
                    ⟨W.sub_mem (W.sub_mem hw (W.smul_mem _ heK_mem)) (W.smul_mem _ hfK_mem),
                     by simp [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
                       smul_eq_mul, hBee_self, hBfe],
                     by simp [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
                       smul_eq_mul, hBff_self, hBef]⟩⟩)
                map_add' := fun ⟨u, _⟩ ⟨v, _⟩ => by
                  refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_) <;>
                    simp [map_add, LinearMap.add_apply] <;> module
                map_smul' := fun c ⟨u, _⟩ => by
                  refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_) <;>
                    simp [map_smul, LinearMap.smul_apply, smul_eq_mul] <;> module }
            have hsplit_bij : Function.Bijective splitMap := by
              constructor
              · intro ⟨u, hu⟩ ⟨v, hv⟩ h
                have h1 : B u fK = B v fK := by simpa [splitMap] using congrArg (fun z => z.1.1) h
                have h2 : B u eK = B v eK := by simpa [splitMap] using congrArg (fun z => z.1.2) h
                have h3 : u - B u fK • eK - B u eK • fK = v - B v fK • eK - B v eK • fK := by
                  simpa [splitMap] using congrArg (fun z => z.2.1) h
                exact Subtype.ext (calc u
                    = (u - B u fK • eK - B u eK • fK) + B u fK • eK + B u eK • fK := by module
                  _ = (v - B v fK • eK - B v eK • fK) + B v fK • eK + B v eK • fK := by rw [h3, h1, h2]
                  _ = v := by module)
              · rintro ⟨⟨a, b⟩, w', hw', hw'e, hw'f⟩
                refine ⟨⟨w' + a • eK + b • fK, W.add_mem (W.add_mem hw' (W.smul_mem _ heK_mem))
                  (W.smul_mem _ hfK_mem)⟩, ?_⟩
                refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_) <;> dsimp [splitMap]
                · simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                    smul_eq_mul, hw'f, hBff_self, hBef]
                · simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                    smul_eq_mul, hw'e, hBee_self, hBfe]
                · simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                    smul_eq_mul, hw'e, hw'f, hBee_self, hBff_self, hBef, hBfe]; module
            have hfin_eq := (LinearEquiv.ofBijective splitMap hsplit_bij).finrank_eq
            rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hW_dim] at hfin_eq
            omega
          let nextRem := ffBasisExtract D.ops proj
          have hnext := ffBasisExtract_spec G.hOps G.eF proj
          have hnext_span : Submodule.span K (Set.range (fun i : Fin nextRem.length =>
              fun k : Fin D.d => ρ ((nextRem[i.1]'i.2) k))) = W' := hnext.2.1.trans hspan_proj_eq
          have hnext_len : nextRem.length + 2 = rem.length := by
            have h1 := finrank_span_eq_card hnext.1
            rw [Fintype.card_fin, hnext_span] at h1
            linarith
          have hnext_le : nextRem.length ≤ 2 * fuel + 1 := by linarith
          have hnext_nd : ∀ u ∈ Submodule.span K (Set.range (fun i : Fin nextRem.length =>
              fun k : Fin D.d => ρ ((nextRem[i.1]'i.2) k))),
              (∀ v ∈ Submodule.span K (Set.range (fun i : Fin nextRem.length =>
                fun k : Fin D.d => ρ ((nextRem[i.1]'i.2) k))), B u v = 0) → u = 0 := by
            rw [hnext_span]; exact hW'_nd
          have hrec := ih nextRem hnext_le hnext.1 hnext_nd
          set recRes := buildOrthWittLoop D.ops D.formMat fuel nextRem
          have hloop_eq : buildOrthWittLoop D.ops D.formMat (fuel + 1) rem =
              (e :: f :: recRes.1, recRes.2) := by
            unfold buildOrthWittLoop; dsimp only
            rw [ite_eq_right_iff.2 fun h => absurd h hlt2, hfind_e]; dsimp only
            rw [hfind_f_eq]
          suffices h : ∀ res : List (Fin D.d → Fin D.q) × List (Fin D.d → Fin D.q),
              res = (e :: f :: recRes.1, recRes.2) →
              res.1.length % 2 = 0 ∧ res.2.length ≤ 2 ∧ res.1.length + res.2.length = rem.length ∧
              (∀ i : Fin res.1.length, (fun k => ρ ((res.1[i.1]'i.2) k)) ∈
                Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))) ∧
              (∀ i : Fin res.2.length, (fun k => ρ ((res.2[i.1]'i.2) k)) ∈
                Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)))) ∧
              LinearIndependent K (fun i : Fin res.1.length => fun k : Fin D.d => ρ ((res.1[i.1]'i.2) k)) ∧
              LinearIndependent K (fun i : Fin res.2.length => fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k)) ∧
              (∀ k : ℕ, (hk : 2 * k + 1 < res.1.length) →
                Q (fun j => ρ ((res.1[2 * k]'(by omega)) j)) = 0 ∧
                Q (fun j => ρ ((res.1[2 * k + 1]'hk) j)) = 0 ∧
                B (fun j => ρ ((res.1[2 * k]'(by omega)) j)) (fun j => ρ ((res.1[2 * k + 1]'hk) j)) = 1) ∧
              (∀ i j : Fin res.1.length,
                B (fun k => ρ ((res.1[i.1]'i.2) k)) (fun k => ρ ((res.1[j.1]'j.2) k)) =
                  if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0) ∧
              (∀ i : Fin res.1.length, ∀ j : Fin res.2.length,
                B (fun k => ρ ((res.1[i.1]'i.2) k)) (fun k => ρ ((res.2[j.1]'j.2) k)) = 0) ∧
              (∀ u ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
                  fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))),
                (∀ v ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
                  fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))), B u v = 0) → u = 0) ∧
              (res.2.length = 2 →
                ∀ v ∈ Submodule.span K (Set.range (fun i : Fin res.2.length =>
                  fun k : Fin D.d => ρ ((res.2[i.1]'i.2) k))), Q v = 0 → v = 0) by
            exact h _ hloop_eq
          rintro _ rfl
          have hrec_mod : recRes.1.length % 2 = 0 := hrec.1
          have hrec_sum : recRes.1.length + recRes.2.length = nextRem.length := hrec.2.2.1
          have hrec1_W' : ∀ i : Fin recRes.1.length, (fun k => ρ ((recRes.1[i.1]'i.2) k)) ∈ W' := fun i => by
            rw [← hnext_span]; exact hrec.2.2.2.1 i
          have hrec2_W' : ∀ i : Fin recRes.2.length, (fun k => ρ ((recRes.2[i.1]'i.2) k)) ∈ W' := fun i => by
            rw [← hnext_span]; exact hrec.2.2.2.2.1 i
          refine ⟨by dsimp only [List.length_cons]; omega, hrec.2.1,
            by dsimp only [List.length_cons]; omega, ?_, ?_, ?_,
            hrec.2.2.2.2.2.2.1, ?_, ?_, ?_, hrec.2.2.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2.2⟩
          · intro i; rcases i with ⟨_ | _ | m, hi⟩
            · exact heK_mem
            · exact hfK_mem
            · exact (hrec1_W' ⟨m, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩).1
          · intro i; exact (hrec2_W' i).1
          · rw [Fintype.linearIndependent_iff]; intro c hc i
            let sE := ∑ m : Fin recRes.1.length,
              c ⟨m.1 + 2, Nat.succ_lt_succ (Nat.succ_lt_succ m.2)⟩ • (fun k => ρ ((recRes.1[m.1]'m.2) k))
            have hsum_split : (∑ m : Fin (e :: f :: recRes.1).length,
                c m • (fun k => ρ (((e :: f :: recRes.1)[m.1]'m.2) k))) =
                c ⟨0, by simp⟩ • eK + c ⟨1, by simp⟩ • fK + sE := by
              dsimp only [List.length_cons, sE]
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
              simp only [List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, eK, fK, add_assoc]; rfl
            rw [hsum_split] at hc
            have hsE_W' : sE ∈ W' := Submodule.sum_mem _ fun m _ => W'.smul_mem _ (hrec1_W' m)
            have hc0 : c ⟨0, by simp⟩ = 0 := by
              have h1 := congrArg (fun x => B x fK) hc
              simp only [map_zero, LinearMap.zero_apply, map_add, map_smul, LinearMap.add_apply,
                LinearMap.smul_apply, smul_eq_mul, hsE_W'.2.2, hBef, hBff_self, mul_one, mul_zero,
                add_zero] at h1
              exact h1
            have hc1 : c ⟨1, by simp⟩ = 0 := by
              have h1 := congrArg (fun x => B x eK) hc
              simp only [map_zero, LinearMap.zero_apply, map_add, map_smul, LinearMap.add_apply,
                LinearMap.smul_apply, smul_eq_mul, hsE_W'.2.1, hBfe, hBee_self, mul_one, mul_zero,
                zero_add, add_zero] at h1
              exact h1
            have hsE0 : sE = 0 := by
              rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc; exact hc
            have hLI' := Fintype.linearIndependent_iff.1 hrec.2.2.2.2.2.1
              (fun m : Fin recRes.1.length => c ⟨m.1 + 2, Nat.succ_lt_succ (Nat.succ_lt_succ m.2)⟩) hsE0
            rcases i with ⟨_ | _ | m, hi⟩
            · exact hc0
            · exact hc1
            · exact hLI' ⟨m, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩
          · intro k hk
            cases k with
            | zero => exact ⟨hQe, hQf, hBef⟩
            | succ k' =>
              have hk' : 2 * k' + 1 < recRes.1.length := by simp at hk; omega
              exact hrec.2.2.2.2.2.2.2.1 k' hk'
          · intro i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
            match i, j with
            | 0, 0 =>
              simp only [List.getElem_cons_zero, Nat.zero_div, true_and, ne_eq,
                not_true_eq_false, ↓reduceIte]; exact hBee_self
            | 0, 1 =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.zero_div,
                show (1 : ℕ) / 2 = 0 from rfl, true_and, ne_eq, zero_ne_one, not_false_eq_true,
                ↓reduceIte]; exact hBef
            | 0, mj + 2 =>
              have h1 := (hrec1_W' ⟨mj, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)⟩).2.1
              let vmj : Fin D.d → K := fun k => ρ ((recRes.1[mj]'(Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))) k)
              have h1' : B eK vmj = 0 := by rw [hB_comm]; exact h1
              dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
              change B eK vmj = _
              rw [h1', ite_eq_right_iff.2 (fun h => by omega)]
            | 1, 0 =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.zero_div,
                show (1 : ℕ) / 2 = 0 from rfl, true_and, ne_eq, one_ne_zero, not_false_eq_true,
                ↓reduceIte]; exact hBfe
            | 1, 1 =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, show (1 : ℕ) / 2 = 0 from rfl,
                true_and, ne_eq, not_true_eq_false, ↓reduceIte]; exact hBff_self
            | 1, mj + 2 =>
              have h1 := (hrec1_W' ⟨mj, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)⟩).2.2
              let vmj : Fin D.d → K := fun k => ρ ((recRes.1[mj]'(Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))) k)
              have h1' : B fK vmj = 0 := by rw [hB_comm]; exact h1
              dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
              change B fK vmj = _
              rw [h1', ite_eq_right_iff.2 (fun h => by omega)]
            | mi + 2, 0 =>
              have h1 := (hrec1_W' ⟨mi, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩).2.1
              dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
              change B (fun k => ρ ((recRes.1[mi]'(Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))) k)) eK = _
              rw [h1, ite_eq_right_iff.2 (fun h => by omega)]
            | mi + 2, 1 =>
              have h1 := (hrec1_W' ⟨mi, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩).2.2
              dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
              change B (fun k => ρ ((recRes.1[mi]'(Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))) k)) fK = _
              rw [h1, ite_eq_right_iff.2 (fun h => by omega)]
            | mi + 2, mj + 2 =>
              dsimp only [List.getElem_cons_succ]
              have hij := hrec.2.2.2.2.2.2.2.2.1
                ⟨mi, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩
                ⟨mj, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)⟩
              dsimp only at hij ⊢; rw [hij]
              have hiff : (mi / 2 = mj / 2 ∧ (⟨mi, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩ :
                    Fin recRes.1.length) ≠ ⟨mj, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)⟩) ↔
                  ((mi + 2) / 2 = (mj + 2) / 2 ∧
                    (⟨mi + 2, hi⟩ : Fin (e :: f :: recRes.1).length) ≠ ⟨mj + 2, hj⟩) :=
                ⟨fun ⟨h1, h2⟩ => ⟨by omega, fun h => h2 (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)))⟩,
                 fun ⟨h1, h2⟩ => ⟨by omega, fun h => h2 (Fin.ext (congrArg (· + 2) (congrArg Fin.val h)))⟩⟩
              simp only [hiff]
          · intro i j; rcases i with ⟨_ | _ | m, hi⟩
            · have h1 := (hrec2_W' j).2.1
              rw [hB_comm]; exact h1
            · have h1 := (hrec2_W' j).2.2
              rw [hB_comm]; exact h1
            · exact hrec.2.2.2.2.2.2.2.2.2.1 ⟨m, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)⟩ j
  have hinit := stdVec_linearIndependent_and_span_top G.hOps G.eF (d := D.d)
  let init := (List.finRange D.d).map (ffStdVec D.ops D.d)
  have hres := hloop (D.d / 2) init (by rw [hinit.1]; omega) hinit.2.1 (fun u _ hu =>
    hQnd.1 u fun v => hu v (by rw [hinit.2.2]; trivial))
  set raw := buildOrthWittLoop D.ops D.formMat (D.d / 2) init
  set hyp := raw.1
  set anisoRaw := raw.2
  have hhyp_even : hyp.length % 2 = 0 := hres.1
  have hlen_sum : hyp.length + anisoRaw.length = init.length := hres.2.2.1
  obtain ⟨aniso, han_eq, han_len, hLI_aniso', hhyp_aniso', han_spec⟩ :=
    normOrthAniso?_complete_aux G.he G.hq G.hOps G.eF D.formMat hyp anisoRaw hres.2.1
      hres.2.2.2.2.2.2.1 hres.2.2.2.2.2.2.2.2.2.1 hres.2.2.2.2.2.2.2.2.2.2.1
      hres.2.2.2.2.2.2.2.2.2.2.2
  have hlen_all : (hyp ++ aniso).length = D.d := by
    rw [List.length_append, han_len, hlen_sum, hinit.1]
  have hLI_all : LinearIndependent K (fun i : Fin (hyp ++ aniso).length =>
      fun k : Fin D.d => ρ (((hyp ++ aniso)[i.1]'i.2) k)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    let s1 := ∑ m : Fin hyp.length, c ⟨m.1, by simp only [List.length_append]; omega⟩ •
      (fun k => ρ ((hyp[m.1]'m.2) k))
    let s2 := ∑ m : Fin aniso.length, c ⟨hyp.length + m.1, by simp only [List.length_append]; omega⟩ •
      (fun k => ρ ((aniso[m.1]'m.2) k))
    have hsplit : (∑ m : Fin (hyp ++ aniso).length,
        c m • fun k => ρ (((hyp ++ aniso)[m.1]'m.2) k)) = s1 + s2 := by
      have hlen_app : (hyp ++ aniso).length = hyp.length + aniso.length := List.length_append
      have hsum_eq := Equiv.sum_comp (finCongr hlen_app.symm)
        (fun m : Fin (hyp ++ aniso).length => c m • fun k => ρ (((hyp ++ aniso)[m.1]'m.2) k))
      rw [← hsum_eq, Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun m _ => ?_
      · congr 1; ext k; congr 1
        have hidx : ((finCongr hlen_app.symm) (Fin.castAdd aniso.length m)).1 = m.1 := rfl
        have hm_lt := m.2
        have hel : (hyp ++ aniso)[((finCongr hlen_app.symm) (Fin.castAdd aniso.length m)).1]'(by
            simp only [List.length_append, hidx]; omega) = hyp[m.1]'m.2 := by
          simp_rw [hidx]; exact List.getElem_append_left m.2
        exact congrArg (fun v => v k) hel
      · congr 1; ext k; congr 1
        have hidx : ((finCongr hlen_app.symm) (Fin.natAdd hyp.length m)).1 = hyp.length + m.1 := rfl
        have hm_lt := m.2
        have hel : (hyp ++ aniso)[((finCongr hlen_app.symm) (Fin.natAdd hyp.length m)).1]'(by
            simp only [List.length_append, hidx]; omega) = aniso[m.1]'m.2 := by
          simp_rw [hidx]
          exact (List.getElem_append_right (Nat.le_add_right hyp.length m.1)).trans
            (by simp only [Nat.add_sub_cancel_left])
        exact congrArg (fun v => v k) hel
    have hs1_0 : ∀ j : Fin hyp.length, B (fun k => ρ ((hyp[j.1]'j.2) k)) s2 = 0 := fun j => by
      simp only [s2, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun m _ => by rw [hhyp_aniso' j m, mul_zero]
    have hs1_eq : ∀ j : Fin hyp.length, B (fun k => ρ ((hyp[j.1]'j.2) k)) s1 = 0 := fun j => by
      have h0 := congrArg (B (fun k => ρ ((hyp[j.1]'j.2) k))) (hsplit.symm.trans hc)
      rw [map_zero, map_add, hs1_0 j, add_zero] at h0
      exact h0
    have hhyp_coeffs : ∀ j : Fin hyp.length, c ⟨j.1, by simp only [List.length_append]; omega⟩ = 0 := fun j => by
      have hj_lt := j.2
      let j' : Fin hyp.length := if hje : j.1 % 2 = 0 then ⟨j.1 + 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
      have hj'_val : j'.1 = if j.1 % 2 = 0 then j.1 + 1 else j.1 - 1 := by
        dsimp [j']; split_ifs <;> rfl
      have hj'_eq := hs1_eq j'
      simp only [s1, map_sum, map_smul, smul_eq_mul] at hj'_eq
      have hj'j : B (fun k => ρ ((hyp[j'.1]'j'.2) k)) (fun k => ρ ((hyp[j.1]'j.2) k)) = 1 := by
        rw [hres.2.2.2.2.2.2.2.2.1 j' j]
        split_ifs with hc
        · rfl
        · exfalso; apply hc
          refine ⟨by rw [hj'_val]; split_ifs <;> omega, ?_⟩
          intro heq; have heqv := congrArg Fin.val heq
          rw [hj'_val] at heqv; split_ifs at heqv <;> omega
      rw [Finset.sum_eq_single j] at hj'_eq
      · rwa [hj'j, mul_one] at hj'_eq
      · intro m _ hm
        have hm0 : B (fun k => ρ ((hyp[j'.1]'j'.2) k)) (fun k => ρ ((hyp[m.1]'m.2) k)) = 0 := by
          rw [hres.2.2.2.2.2.2.2.2.1 j' m]
          split_ifs with hc
          · exfalso; apply hm; ext
            have hnev : j'.1 ≠ m.1 := fun h => hc.2 (Fin.ext h)
            have hdiv := hc.1
            rw [hj'_val] at hdiv hnev; split_ifs at hdiv hnev <;> omega
          · rfl
        rw [hm0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hs1_zero : s1 = 0 := Finset.sum_eq_zero fun m _ => by rw [hhyp_coeffs m, zero_smul]
    have hs2_zero : s2 = 0 := by
      have := hsplit.symm.trans hc; rwa [hs1_zero, zero_add] at this
    have han_coeffs := Fintype.linearIndependent_iff.1 hLI_aniso'
      (fun m : Fin aniso.length => c ⟨hyp.length + m.1, by simp only [List.length_append]; omega⟩) hs2_zero
    by_cases hi : i.1 < hyp.length
    · exact hhyp_coeffs ⟨i.1, hi⟩
    · have hi_lt : i.1 < hyp.length + aniso.length := by rw [← List.length_append]; exact i.2
      have := han_coeffs ⟨i.1 - hyp.length, by omega⟩
      simpa [show hyp.length + (i.1 - hyp.length) = i.1 by omega] using this
  have hrank : matRank D.ops D.d ((hyp ++ aniso).map Array.ofFn) = D.d :=
    full_rank_of_indep_list G.hOps G.eF (hyp ++ aniso) hlen_all hLI_all
  have hzero_K : ρ D.ops.zero = 0 := map_zero G.eF
  have hv_true : verifyOrthWittB D.ops D.p D.d D.formMat hyp aniso = true := by
    unfold verifyOrthWittB
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, List.mem_finRange, true_implies]
    refine ⟨⟨⟨⟨⟨⟨⟨hhyp_even, by omega⟩, hlen_all⟩, hrank⟩, fun k hk => ?_⟩, fun i j => ?_⟩,
        fun h hh a ha => ?_⟩, ?_⟩
    · have hk' : 2 * k + 1 < hyp.length := by omega
      have hpair := hres.2.2.2.2.2.2.2.1 k hk'
      rw [List.getD_eq_getElem _ _ (by omega : 2 * k < hyp.length),
        List.getD_eq_getElem _ _ hk']
      refine ⟨⟨congrArg FFCarrier.val (G.eF.injective ((hevalQ _).trans (hpair.1.trans (map_zero G.eF).symm))),
        congrArg FFCarrier.val (G.eF.injective ((hevalQ _).trans (hpair.2.1.trans (map_zero G.eF).symm)))⟩,
        congrArg FFCarrier.val (G.eF.injective ((hevalB _ _).trans (hpair.2.2.trans
          ((congrArg G.eF (show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl)).trans (map_one G.eF)).symm)))⟩
    · rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2]
      have hij := hres.2.2.2.2.2.2.2.2.1 i j
      split_ifs with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        rw [if_pos hcond] at hij
        rw [beq_iff_eq]
        exact congrArg FFCarrier.val (G.eF.injective ((hevalB _ _).trans (hij.trans
          ((congrArg G.eF (show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl)).trans (map_one G.eF)).symm)))
      · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        rw [if_neg hcond] at hij
        rw [beq_iff_eq]
        exact congrArg FFCarrier.val (G.eF.injective ((hevalB _ _).trans (hij.trans (map_zero G.eF).symm)))
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hh
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact congrArg FFCarrier.val (G.eF.injective ((hevalB _ _).trans
        ((hhyp_aniso' ⟨i, hi⟩ ⟨j, hj⟩).trans (map_zero G.eF).symm)))
    · cases aniso with
      | nil => trivial
      | cons v₀ t =>
        cases t with
        | nil =>
          dsimp only at han_spec ⊢
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          exact ⟨han_spec.1, fun h0 => han_spec.2 (by rw [← hevalQ, h0, hzero_K])⟩
        | cons v₁ t2 =>
          cases t2 with
          | nil =>
            dsimp only at han_spec ⊢
            by_cases hp2 : D.p = 2
            · rw [if_pos hp2] at han_spec
              rw [if_pos hp2]
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
                List.all_eq_true, List.mem_finRange, true_implies]
              refine ⟨⟨⟨congrArg FFCarrier.val (G.eF.injective ((hevalQ v₀).trans (han_spec.1.trans
                ((congrArg G.eF (show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl)).trans (map_one G.eF)).symm))),
                congrArg FFCarrier.val (G.eF.injective ((hevalB v₀ v₁).trans (han_spec.2.1.trans
                ((congrArg G.eF (show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl)).trans (map_one G.eF)).symm)))⟩,
                fun h0 => han_spec.2.2.1 (by rw [← hevalQ, h0, hzero_K])⟩,
                fun c h0 => han_spec.2.2.2 (ρ c) (by
                  have hev := hevalQ (ffVecAdd D.ops v₀ (ffVecSmul D.ops c v₁))
                  rw [h0, hzero_K] at hev
                  have hv' : (fun k => ρ (ffVecAdd D.ops v₀ (ffVecSmul D.ops c v₁) k)) =
                      fun k => ρ (v₀ k) + ρ c * ρ (v₁ k) := by
                    ext k; simp only [ρ]; rw [ffVecAdd_eq G.hOps G.eF, ffVecSmul_eq G.hOps G.eF]
                  rw [hv'] at hev; exact hev.symm)⟩
            · rw [if_neg hp2] at han_spec
              rw [if_neg hp2]
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
                List.any_eq_false, List.mem_finRange, true_implies]
              refine ⟨⟨⟨fun h0 => han_spec.1 (by rw [← hevalQ, h0, hzero_K]),
                fun h0 => han_spec.2.1 (by rw [← hevalQ, h0, hzero_K])⟩,
                congrArg FFCarrier.val (G.eF.injective ((hevalB v₀ v₁).trans (han_spec.2.2.1.trans (map_zero G.eF).symm)))⟩,
                fun y hy => han_spec.2.2.2 (ρ y) (by
                  have heq := congrArg (fun z : Fin D.q => ρ z) hy
                  change G.eF (⟨y⟩ * ⟨y⟩ * ⟨evalQuadMat D.ops D.d D.formMat v₀⟩) = G.eF ⟨D.ops.neg _⟩ at heq
                  rw [map_mul, map_mul, checkFieldOps_neg_eq G.hOps, map_neg] at heq
                  change ρ y * ρ y * ρ (evalQuadMat D.ops D.d D.formMat v₀) =
                    -(ρ (evalQuadMat D.ops D.d D.formMat v₁)) at heq
                  rw [hevalQ, hevalQ] at heq
                  exact heq)⟩
          | cons _ _ => simp at han_len; have := hres.2.1; omega
  exact ⟨(hyp, aniso), by
    unfold buildOrthWitt?; dsimp only
    rw [show (buildOrthWittLoop D.ops D.formMat (D.d / 2) ((List.finRange D.d).map (ffStdVec D.ops D.d))).2 =
      anisoRaw from rfl, han_eq]
    dsimp only
    rw [show (buildOrthWittLoop D.ops D.formMat (D.d / 2) ((List.finRange D.d).map (ffStdVec D.ops D.d))).1 =
      hyp from rfl, if_pos hv_true]⟩

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

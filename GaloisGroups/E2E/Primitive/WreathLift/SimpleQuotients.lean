import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsRec

/-!
# Cost Bound for Recursive Simple Quotient Enumeration (`findSimpleQuotientsP`)

Proves `cost_findSimpleQuotientsAuxP` and `cost_findSimpleQuotientsP`, establishing the
complexity bound `K * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K` for
`findSimpleQuotientsP`.
-/

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv GaloisGroups.E2E.Primitive

/-! ## Cost bound `K * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K` -/

section Cost

theorem cost_findSimpleQuotientsAuxP {O : GOracle} (hO : Level0Spec O) :
    ∃ (Ks C E F : ℕ), 2 ≤ E ∧ 1 ≤ F ∧
      ∀ (fuel d : ℕ) (gGens : List (Perm (Fin d))) (target : SimpleTarget),
        d ≤ fuel →
        (findSimpleQuotientsAuxP fuel d gGens target).cost O ≤
          Ks * (d + gGens.length + 2) ^ Ks +
          C * 2 ^ (E * d) * (target.qDeg + d + 2) ^ F := by
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Ko, hKo⟩ := cost_computeOrbitsP hO
  obtain ⟨Kbs, hKbs⟩ := cost_findBlockSystemP hO
  obtain ⟨Kp, hKp⟩ := cost_primitiveSimpleQuotientsP hO
  obtain ⟨Kst, hKst⟩ := cost_pointStabChainP hO
  obtain ⟨Kbk, hKbk⟩ := cost_computeBlockKernelP hO
  obtain ⟨Kpb, hKpb⟩ := cost_pullbackQuotMapP hO
  obtain ⟨Kl, hKl⟩ := cost_liftNormalSimpleQuotP hO
  let E : ℕ := max Kp 2
  let F : ℕ := max (2 * Ks + 4) (max (2 * Ko + 2) (max (2 * Kbs + 2)
    (max (2 * Kp + 2) (max (2 * Kst + 4) (max (2 * Kbk + 2)
      (max (2 * Kpb + 4) (2 * Kl + 4)))))))
  let M : ℕ := Ko * 2 ^ Ko + Kbs * 2 ^ Kbs + Kp * 4 ^ Kp + Kst * 4 ^ Kst +
    Kbk * 2 ^ Kbk + Kpb * 8 ^ Kpb + Kpb * 8 ^ Kpb + Kl * 6 ^ Kl + Ks * 2 ^ Ks + Ks * 2 ^ Ks + 16
  let C : ℕ := 2 * M
  refine ⟨Ks, C, E, F, le_max_right _ _, by dsimp only [F]; omega, ?_⟩
  have hE2 : 2 ≤ E := le_max_right _ _
  have hKp_E : Kp ≤ E := le_max_left _ _
  have hF_Ks : 2 * Ks + 2 ≤ F := by dsimp only [F]; omega
  have hF_Ko : 2 * Ko ≤ F := by dsimp only [F]; omega
  have hF_Kbs : 2 * Kbs ≤ F := by dsimp only [F]; omega
  have hF_Kp : 2 * Kp ≤ F := by dsimp only [F]; omega
  have hF_Kst : 2 * Kst + 2 ≤ F := by dsimp only [F]; omega
  have hF_Kbk : 2 * Kbk ≤ F := by dsimp only [F]; omega
  have hF_Kpb : 2 * Kpb + 2 ≤ F := by dsimp only [F]; omega
  have hF_Kl : 2 * Kl + 2 ≤ F := by dsimp only [F]; omega
  intro fuel
  induction fuel with
  | zero =>
    intro d gGens target _
    simp [findSimpleQuotientsAuxP]
  | succ fuel' ih =>
    intro d gGens target hle
    dsimp only [findSimpleQuotientsAuxP]
    by_cases hd : 2 ≤ d
    · rw [dite_eq_left hd, Prog.cost_bind]
      have hc_sims : (simsReduceP gGens).cost O ≤ Ks * (d + gGens.length + 2) ^ Ks :=
        hKs d gGens
      set reds := (simsReduceP gGens).run O
      have hreds_len : reds.length ≤ d * d := (simsReduceP_spec O gGens).2
      set X : ℕ := target.qDeg + d + 2
      have hX1 : 1 ≤ X := by dsimp only [X]; omega
      have hdX : d ≤ X := by dsimp only [X]; omega
      have hc_orb : (computeOrbitsP d reds).cost O ≤ (Ko * 2 ^ Ko) * X ^ F := by
        have harg : d + reds.length + 2 ≤ 2 * X ^ 2 := by
          have := poly_sq_bound_two target.qDeg d hd
          dsimp only [X]; omega
        calc (computeOrbitsP d reds).cost O
            ≤ Ko * (d + reds.length + 2) ^ Ko := hKo d reds
          _ ≤ Ko * (2 * X ^ 2) ^ Ko := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
          _ = (Ko * 2 ^ Ko) * X ^ (2 * Ko) := by rw [mul_pow, ← pow_mul]; ring
          _ ≤ (Ko * 2 ^ Ko) * X ^ F := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hF_Ko)
      rw [Prog.cost_bind]
      set orbs := (computeOrbitsP d reds).run O
      have horbs_spec := computeOrbitsP_spec O (by omega : 1 ≤ d) reds
      by_cases horbs : 2 ≤ orbs.length
      · rw [dite_eq_left horbs, Prog.cost_bind, Prog.cost_pure', add_zero]
        set bigOrbs := orbs.filter fun pts => decide (2 ≤ pts.length)
        have hbig_elem : ∀ pts ∈ bigOrbs,
            2 ≤ pts.length ∧ pts.length < d ∧ pts.length ≤ fuel' := by
          intro pts hpts
          obtain ⟨hm, hdec⟩ := List.mem_filter.1 hpts
          have hp2 : 2 ≤ pts.length := of_decide_eq_true hdec
          have hplt : pts.length < d := calc
            pts.length < (orbs.map List.length).sum := mem_lt_map_length_sum_of_two_le horbs
              (fun o ho => List.length_pos_of_ne_nil (horbs_spec.2.1 o ho).1) hm
            _ = d := horbs_spec.2.2.2.2
          exact ⟨hp2, hplt, by omega⟩
        have hbig_len : bigOrbs.length ≤ X := by
          have hsum_big : (bigOrbs.map List.length).sum ≤ d :=
            (filter_map_length_sum_le _ orbs).trans_eq horbs_spec.2.2.2.2
          have h2len : 2 * bigOrbs.length ≤ (bigOrbs.map List.length).sum := by
            have aux : ∀ l : List (List (Fin d)), (∀ x ∈ l, 2 ≤ x.length) →
                2 * l.length ≤ (l.map List.length).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons a t ih_l =>
                have ha := hl a List.mem_cons_self
                have ht := ih_l fun x hx => hl x (List.mem_cons_of_mem _ hx)
                simp only [List.length_cons, List.map_cons, List.sum_cons]
                omega
            exact aux bigOrbs fun pts hpts => (hbig_elem pts hpts).1
          omega
        let P_poly : ℕ :=
          (Kst * 4 ^ Kst + Ks * 2 ^ Ks + Kpb * 8 ^ Kpb) * X ^ (F - 1)
        let stepFn : List (Fin d) → GProg (List (SimpleQuotCand d target)) := fun pts => do
          let cGens ← pointStabChainP d reds pts
          let subGens := reds.map (restrictPerm pts)
          let subCands ← findSimpleQuotientsAuxP fuel' pts.length subGens target
          subCands.mapM (pullbackQuotMapP d pts.length reds cGens (restrictPerm pts) target)
        have hstep_cost : ∀ pts ∈ bigOrbs,
            (stepFn pts).cost O ≤ P_poly + C * 2 ^ (E * pts.length) * X ^ F := by
          intro pts hpts
          obtain ⟨hpts2, hpts_lt, hpts_fuel⟩ := hbig_elem pts hpts
          have hc1 : (pointStabChainP d reds pts).cost O ≤ (Kst * 4 ^ Kst) * X ^ (F - 1) := by
            have harg : d + reds.length + pts.length + 2 ≤ 4 * X ^ 2 := by
              have hpb := poly_sq_bound 1 2 target.qDeg d hd
              dsimp only [X] at hpb ⊢; omega
            calc (pointStabChainP d reds pts).cost O
                ≤ Kst * (d + reds.length + pts.length + 2) ^ Kst := hKst d reds pts
              _ ≤ Kst * (4 * X ^ 2) ^ Kst := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
              _ = (Kst * 4 ^ Kst) * X ^ (2 * Kst) := by rw [mul_pow, ← pow_mul]; ring
              _ ≤ (Kst * 4 ^ Kst) * X ^ (F - 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
          set cGens := (pointStabChainP d reds pts).run O
          have hcGens_len : cGens.length ≤ d * d := (pointStabChainP_spec O d reds pts).2
          set subGens := reds.map (restrictPerm pts)
          have hsubGens_len : subGens.length ≤ d * d := by simpa [subGens] using hreds_len
          have hih_pts := ih pts.length subGens target hpts_fuel
          have hX_pts : target.qDeg + pts.length + 2 ≤ X := by dsimp only [X]; omega
          have hih_bound : (findSimpleQuotientsAuxP fuel' pts.length subGens target).cost O ≤
              (Ks * 2 ^ Ks) * X ^ (F - 1) + C * 2 ^ (E * pts.length) * X ^ F := by
            have h1 : Ks * (pts.length + subGens.length + 2) ^ Ks ≤ (Ks * 2 ^ Ks) * X ^ (F - 1) := by
              have harg : pts.length + subGens.length + 2 ≤ 2 * X ^ 2 := by
                have hpb := poly_sq_bound_two target.qDeg d hd
                dsimp only [X] at hpb ⊢; omega
              calc Ks * (pts.length + subGens.length + 2) ^ Ks
                  ≤ Ks * (2 * X ^ 2) ^ Ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                _ = (Ks * 2 ^ Ks) * X ^ (2 * Ks) := by rw [mul_pow, ← pow_mul]; ring
                _ ≤ (Ks * 2 ^ Ks) * X ^ (F - 1) :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
            have h2 : C * 2 ^ (E * pts.length) * (target.qDeg + pts.length + 2) ^ F ≤
                C * 2 ^ (E * pts.length) * X ^ F :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX_pts F)
            exact hih_pts.trans (Nat.add_le_add h1 h2)
          set subCands := (findSimpleQuotientsAuxP fuel' pts.length subGens target).run O
          have hsub_snd := findSimpleQuotientsAuxP_sound_and_count O fuel' pts.length subGens target hpts_fuel
          have hsub_len : subCands.length ≤ X := by
            have : subCands.length ≤ pts.length / 2 := hsub_snd.2
            omega
          let pbFn := pullbackQuotMapP d pts.length reds cGens (restrictPerm pts) target
          have hc3 : (subCands.mapM pbFn).cost O ≤ (Kpb * 8 ^ Kpb) * X ^ (F - 1) := by
            have hper : ∀ sc ∈ subCands, (pbFn sc).cost O ≤ (Kpb * 8 ^ Kpb) * X ^ (2 * Kpb) := by
              intro sc hsc
              have hsc_v := (hsub_snd.1 sc hsc).1
              have hsc_d : sc.diagGens.length ≤ 2 * (pts.length * pts.length) + 2 := by
                have hraw := (hsub_snd.1 sc hsc).2
                rwa [Nat.mul_assoc] at hraw
              have hsc_k : sc.kerGens.length ≤ pts.length * pts.length := hsc_v.1
              have hpsq : pts.length * pts.length ≤ d * d := Nat.mul_le_mul hpts_lt.le hpts_lt.le
              have harg : d + pts.length + target.qDeg + reds.length + cGens.length +
                  sc.kerGens.length + sc.diagGens.length + 2 ≤ 8 * X ^ 2 := by
                have hpb := poly_sq_bound 5 2 target.qDeg d hd
                dsimp only [X] at hpb ⊢
                linarith only [hpb, hreds_len, hcGens_len, hsc_k, hsc_d, hpsq, hpts_lt]
              calc (pbFn sc).cost O
                  ≤ Kpb * (d + pts.length + target.qDeg + reds.length + cGens.length +
                      sc.kerGens.length + sc.diagGens.length + 2) ^ Kpb :=
                    hKpb d pts.length reds cGens (restrictPerm pts) target sc
                _ ≤ Kpb * (8 * X ^ 2) ^ Kpb := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                _ = (Kpb * 8 ^ Kpb) * X ^ (2 * Kpb) := by rw [mul_pow, ← pow_mul]; ring
            calc (subCands.mapM pbFn).cost O
                ≤ subCands.length * ((Kpb * 8 ^ Kpb) * X ^ (2 * Kpb)) :=
                  Prog.cost_mapM_le O pbFn subCands hper
              _ ≤ X * ((Kpb * 8 ^ Kpb) * X ^ (2 * Kpb)) := Nat.mul_le_mul_right _ hsub_len
              _ = (Kpb * 8 ^ Kpb) * X ^ (2 * Kpb + 1) := by rw [pow_succ']; ring
              _ ≤ (Kpb * 8 ^ Kpb) * X ^ (F - 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
          dsimp only [stepFn]
          rw [Prog.cost_bind, Prog.cost_bind]
          dsimp only [P_poly]
          have htot := Nat.add_le_add hc1 (Nat.add_le_add hih_bound hc3)
          linarith only [htot]
        have hmap_sum' := cost_mapM_sum_le O stepFn
          (fun pts => P_poly + C * 2 ^ (E * pts.length) * X ^ F) bigOrbs hstep_cost
        have hsum_split : (bigOrbs.map fun pts => P_poly + C * 2 ^ (E * pts.length) * X ^ F).sum ≤
            bigOrbs.length * P_poly +
            C * X ^ F * ((bigOrbs.map List.length).map fun x => 2 ^ (E * x)).sum := by
          clear hstep_cost hmap_sum'
          induction bigOrbs with
          | nil => simp
          | cons a t ih_l =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            linarith only [ih_l]
        have h2pow : 2 * ((bigOrbs.map List.length).map fun x => 2 ^ (E * x)).sum ≤ 2 ^ (E * d) := by
          apply nat_two_pow_sum_le hE2 hd (bigOrbs.map List.length)
          · intro x hx; rcases List.mem_map.1 hx with ⟨pts, hpts, rfl⟩; exact (hbig_elem pts hpts).1
          · intro x hx; rcases List.mem_map.1 hx with ⟨pts, hpts, rfl⟩; exact (hbig_elem pts hpts).2.1
          · exact (filter_map_length_sum_le _ orbs).trans_eq horbs_spec.2.2.2.2
        have hC_rec : C * X ^ F * ((bigOrbs.map List.length).map fun x => 2 ^ (E * x)).sum ≤
            M * 2 ^ (E * d) * X ^ F := by
          have hCM : C = 2 * M := rfl
          calc C * X ^ F * ((bigOrbs.map List.length).map fun x => 2 ^ (E * x)).sum
              = M * X ^ F * (2 * ((bigOrbs.map List.length).map fun x => 2 ^ (E * x)).sum) := by
                rw [hCM]; ring
            _ ≤ M * X ^ F * 2 ^ (E * d) := Nat.mul_le_mul_left _ h2pow
            _ = M * 2 ^ (E * d) * X ^ F := by ring
        have hpoly_total : (Ko * 2 ^ Ko) * X ^ F + bigOrbs.length * P_poly ≤ M * 2 ^ (E * d) * X ^ F := by
          have hpow1 : 1 ≤ 2 ^ (E * d) := Nat.one_le_pow _ _ (by omega)
          have hP_mul : bigOrbs.length * P_poly ≤
              (Kst * 4 ^ Kst + Ks * 2 ^ Ks + Kpb * 8 ^ Kpb) * X ^ F := by
            calc bigOrbs.length * P_poly
                ≤ X * ((Kst * 4 ^ Kst + Ks * 2 ^ Ks + Kpb * 8 ^ Kpb) * X ^ (F - 1)) :=
                  Nat.mul_le_mul_right _ hbig_len
              _ = (Kst * 4 ^ Kst + Ks * 2 ^ Ks + Kpb * 8 ^ Kpb) * (X * X ^ (F - 1)) := by ring
              _ = (Kst * 4 ^ Kst + Ks * 2 ^ Ks + Kpb * 8 ^ Kpb) * X ^ F := by
                have hF1 : 1 ≤ F := by dsimp only [F]; omega
                have : X * X ^ (F - 1) = X ^ F := by
                  rw [← pow_succ', Nat.sub_add_cancel hF1]
                rw [this]
          have hM_ge : Ko * 2 ^ Ko + (Kst * 4 ^ Kst + Ks * 2 ^ Ks + Kpb * 8 ^ Kpb) ≤ M := by
            dsimp only [M]; omega
          calc (Ko * 2 ^ Ko) * X ^ F + bigOrbs.length * P_poly
              ≤ (Ko * 2 ^ Ko) * X ^ F + (Kst * 4 ^ Kst + Ks * 2 ^ Ks + Kpb * 8 ^ Kpb) * X ^ F :=
                Nat.add_le_add_left hP_mul _
            _ = (Ko * 2 ^ Ko + (Kst * 4 ^ Kst + Ks * 2 ^ Ks + Kpb * 8 ^ Kpb)) * X ^ F := by ring
            _ ≤ M * X ^ F := Nat.mul_le_mul_right _ hM_ge
            _ ≤ M * 2 ^ (E * d) * X ^ F := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right M hpow1)
        have hCM_sum : M * 2 ^ (E * d) * X ^ F + M * 2 ^ (E * d) * X ^ F =
            C * 2 ^ (E * d) * X ^ F := by dsimp only [C]; ring
        have hstep_b : (bigOrbs.mapM stepFn).cost O ≤
            M * 2 ^ (E * d) * X ^ F + bigOrbs.length * P_poly := by
          have h1 := hmap_sum'.trans hsum_split
          linarith only [h1, hC_rec]
        change (simsReduceP gGens).cost O + ((computeOrbitsP d reds).cost O +
            (bigOrbs.mapM stepFn).cost O) ≤ _
        have hfin := Nat.add_le_add hc_sims (Nat.add_le_add hc_orb hstep_b)
        linarith only [hfin, hpoly_total, hCM_sum]
      · rw [dite_eq_right horbs, Prog.cost_bind]
        have hc_bs : (findBlockSystemP d reds).cost O ≤ (Kbs * 2 ^ Kbs) * X ^ F := by
          have harg : d + reds.length + 2 ≤ 2 * X ^ 2 := by
            have := poly_sq_bound_two target.qDeg d hd
            dsimp only [X]; omega
          calc (findBlockSystemP d reds).cost O
              ≤ Kbs * (d + reds.length + 2) ^ Kbs := hKbs d reds
            _ ≤ Kbs * (2 * X ^ 2) ^ Kbs := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
            _ = (Kbs * 2 ^ Kbs) * X ^ (2 * Kbs) := by rw [mul_pow, ← pow_mul]; ring
            _ ≤ (Kbs * 2 ^ Kbs) * X ^ F := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hF_Kbs)
        cases hBS : (findBlockSystemP d reds).run O with
        | none =>
          simp only []
          have hc_prim : (primitiveSimpleQuotientsP d reds target).cost O ≤
              (Kp * 4 ^ Kp) * 2 ^ (E * d) * X ^ F := by
            have harg : target.qDeg + reds.length + 2 ≤ 4 * X ^ 2 := by
              have hpb := poly_sq_bound 1 0 target.qDeg d hd
              have h24 : 2 * X ^ 2 ≤ 4 * X ^ 2 := by nlinarith only
              dsimp only [X] at hpb h24 ⊢; omega
            calc (primitiveSimpleQuotientsP d reds target).cost O
                ≤ Kp * 2 ^ (Kp * d) * (target.qDeg + reds.length + 2) ^ Kp := hKp d reds target
              _ ≤ Kp * 2 ^ (E * d) * (4 * X ^ 2) ^ Kp :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
                  (Nat.mul_le_mul_right d hKp_E))) (Nat.pow_le_pow_left harg _)
              _ = (Kp * 4 ^ Kp) * 2 ^ (E * d) * X ^ (2 * Kp) := by
                rw [mul_pow, ← pow_mul]; ring
              _ ≤ (Kp * 4 ^ Kp) * 2 ^ (E * d) * X ^ F :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hF_Kp)
          have hpow1 : 1 ≤ 2 ^ (E * d) := Nat.one_le_pow _ _ (by omega)
          have hM_ge : Ko * 2 ^ Ko + Kbs * 2 ^ Kbs + Kp * 4 ^ Kp ≤ C := by
            dsimp only [C, M]; omega
          have hcomb : (Ko * 2 ^ Ko) * X ^ F + (Kbs * 2 ^ Kbs) * X ^ F +
              (Kp * 4 ^ Kp) * 2 ^ (E * d) * X ^ F ≤ C * 2 ^ (E * d) * X ^ F := by
            have h1 : (Ko * 2 ^ Ko) * X ^ F ≤ (Ko * 2 ^ Ko) * 2 ^ (E * d) * X ^ F :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hpow1)
            have h2 : (Kbs * 2 ^ Kbs) * X ^ F ≤ (Kbs * 2 ^ Kbs) * 2 ^ (E * d) * X ^ F :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hpow1)
            have h3 : (Ko * 2 ^ Ko + Kbs * 2 ^ Kbs + Kp * 4 ^ Kp) * (2 ^ (E * d) * X ^ F) ≤
                C * (2 ^ (E * d) * X ^ F) := Nat.mul_le_mul_right _ hM_ge
            linarith only [h1, h2, h3]
          have hfin := Nat.add_le_add hc_sims (Nat.add_le_add hc_orb (Nat.add_le_add hc_bs hc_prim))
          linarith only [hfin, hcomb]
        | some B =>
          cases B with
          | nil =>
            exfalso
            have hlt := (findBlockSystemP_sound O hBS).1
            simp at hlt
          | cons b0 rest =>
            simp only []
            set B := b0 :: rest
            have hsound := findBlockSystemP_sound O hBS
            have hnd := findBlockSystemP_nodup O hBS
            have htrans := transitive_of_computeOrbitsP_not_two (O := O) (by omega : 1 ≤ d) horbs
            have hblk := block_system_of_transitive hd hsound.1 hsound.2.1 hsound.2.2 hnd htrans
            have hq2 := hblk.1
            have hqd := hblk.2.1
            have hb2 := hblk.2.2.1
            have hbd := hblk.2.2.2.1
            have hq_fuel : B.length ≤ fuel' := by omega
            have hb_fuel : b0.length ≤ fuel' := by omega
            have hc_bk : (computeBlockKernelP d reds B).cost O ≤ (Kbk * 2 ^ Kbk) * X ^ F := by
              have harg : d + reds.length + 2 ≤ 2 * X ^ 2 := by
                have := poly_sq_bound_two target.qDeg d hd
                dsimp only [X]; omega
              calc (computeBlockKernelP d reds B).cost O
                  ≤ Kbk * (d + reds.length + 2) ^ Kbk := hKbk d reds B hqd.le
                _ ≤ Kbk * (2 * X ^ 2) ^ Kbk := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                _ = (Kbk * 2 ^ Kbk) * X ^ (2 * Kbk) := by rw [mul_pow, ← pow_mul]; ring
                _ ≤ (Kbk * 2 ^ Kbk) * X ^ F := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hF_Kbk)
            set kBlkGens := (computeBlockKernelP d reds B).run O
            have hk_len : kBlkGens.length ≤ d * d := (computeBlockKernelP_spec O reds hsound.2.2).2.1
            set topSubGens := reds.map (induceOnBlocks B)
            have htopGens_len : topSubGens.length ≤ d * d := by simpa [topSubGens] using hreds_len
            have hc_topRec : (findSimpleQuotientsAuxP fuel' B.length topSubGens target).cost O ≤
                (Ks * 2 ^ Ks) * X ^ F + C * 2 ^ (E * B.length) * X ^ F := by
              have hih_q := ih B.length topSubGens target hq_fuel
              have harg : B.length + topSubGens.length + 2 ≤ 2 * X ^ 2 := by
                have := poly_sq_bound_two target.qDeg d hd
                dsimp only [X]; omega
              have h1 : Ks * (B.length + topSubGens.length + 2) ^ Ks ≤ (Ks * 2 ^ Ks) * X ^ F := by
                calc Ks * (B.length + topSubGens.length + 2) ^ Ks
                    ≤ Ks * (2 * X ^ 2) ^ Ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                  _ = (Ks * 2 ^ Ks) * X ^ (2 * Ks) := by rw [mul_pow, ← pow_mul]; ring
                  _ ≤ (Ks * 2 ^ Ks) * X ^ F :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
              have h2 : C * 2 ^ (E * B.length) * (target.qDeg + B.length + 2) ^ F ≤
                  C * 2 ^ (E * B.length) * X ^ F :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [X]; omega) F)
              exact hih_q.trans (Nat.add_le_add h1 h2)
            set topSubCands := (findSimpleQuotientsAuxP fuel' B.length topSubGens target).run O
            have htop_snd := findSimpleQuotientsAuxP_sound_and_count O fuel' B.length topSubGens target hq_fuel
            have htop_len : topSubCands.length ≤ X := by
              have hdiv : topSubCands.length ≤ B.length := htop_snd.2.trans (Nat.div_le_self _ 2)
              dsimp only [X]; omega
            let topPbFn := pullbackQuotMapP d B.length reds kBlkGens (induceOnBlocks B) target
            have hc_topPb : (topSubCands.mapM topPbFn).cost O ≤ (Kpb * 8 ^ Kpb) * X ^ F := by
              have hper : ∀ sc ∈ topSubCands, (topPbFn sc).cost O ≤ (Kpb * 8 ^ Kpb) * X ^ (2 * Kpb) := by
                intro sc hsc
                have hsc_k : sc.kerGens.length ≤ B.length * B.length := (htop_snd.1 sc hsc).1.1
                have hsc_d : sc.diagGens.length ≤ 2 * (B.length * B.length) + 2 := by
                  have hraw := (htop_snd.1 sc hsc).2
                  rwa [Nat.mul_assoc] at hraw
                have hsq : B.length * B.length ≤ d * d := Nat.mul_le_mul hqd.le hqd.le
                have harg : d + B.length + target.qDeg + reds.length + kBlkGens.length +
                    sc.kerGens.length + sc.diagGens.length + 2 ≤ 8 * X ^ 2 := by
                  have hpb := poly_sq_bound 5 2 target.qDeg d hd
                  dsimp only [X] at hpb ⊢; linarith only [hpb, hqd, hreds_len, hk_len, hsc_k, hsc_d, hsq]
                calc (topPbFn sc).cost O
                    ≤ Kpb * (d + B.length + target.qDeg + reds.length + kBlkGens.length +
                        sc.kerGens.length + sc.diagGens.length + 2) ^ Kpb :=
                      hKpb d B.length reds kBlkGens (induceOnBlocks B) target sc
                  _ ≤ Kpb * (8 * X ^ 2) ^ Kpb := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                  _ = (Kpb * 8 ^ Kpb) * X ^ (2 * Kpb) := by rw [mul_pow, ← pow_mul]; ring
              calc (topSubCands.mapM topPbFn).cost O
                  ≤ topSubCands.length * ((Kpb * 8 ^ Kpb) * X ^ (2 * Kpb)) :=
                    Prog.cost_mapM_le O topPbFn topSubCands hper
                _ ≤ X * ((Kpb * 8 ^ Kpb) * X ^ (2 * Kpb)) := Nat.mul_le_mul_right _ htop_len
                _ = (Kpb * 8 ^ Kpb) * X ^ (2 * Kpb + 1) := by rw [pow_succ']; ring
                _ ≤ (Kpb * 8 ^ Kpb) * X ^ F := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
            have hc_k1 : (pointStabChainP d kBlkGens b0).cost O ≤ (Kst * 4 ^ Kst) * X ^ F := by
              have harg : d + kBlkGens.length + b0.length + 2 ≤ 4 * X ^ 2 := by
                have := poly_sq_bound 1 2 target.qDeg d hd
                dsimp only [X]; omega
              calc (pointStabChainP d kBlkGens b0).cost O
                  ≤ Kst * (d + kBlkGens.length + b0.length + 2) ^ Kst := hKst d kBlkGens b0
                _ ≤ Kst * (4 * X ^ 2) ^ Kst := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                _ = (Kst * 4 ^ Kst) * X ^ (2 * Kst) := by rw [mul_pow, ← pow_mul]; ring
                _ ≤ (Kst * 4 ^ Kst) * X ^ F :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
            set k1KerGens := (pointStabChainP d kBlkGens b0).run O
            have hk1_len : k1KerGens.length ≤ d * d := (pointStabChainP_spec O d kBlkGens b0).2
            set botSubGens := kBlkGens.map (restrictPerm b0)
            have hbotGens_len : botSubGens.length ≤ d * d := by simpa [botSubGens] using hk_len
            have hc_botRec : (findSimpleQuotientsAuxP fuel' b0.length botSubGens target).cost O ≤
                (Ks * 2 ^ Ks) * X ^ F + C * 2 ^ (E * b0.length) * X ^ F := by
              have hih_b := ih b0.length botSubGens target hb_fuel
              have harg : b0.length + botSubGens.length + 2 ≤ 2 * X ^ 2 := by
                have := poly_sq_bound_two target.qDeg d hd
                dsimp only [X]; omega
              have h1 : Ks * (b0.length + botSubGens.length + 2) ^ Ks ≤ (Ks * 2 ^ Ks) * X ^ F := by
                calc Ks * (b0.length + botSubGens.length + 2) ^ Ks
                    ≤ Ks * (2 * X ^ 2) ^ Ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                  _ = (Ks * 2 ^ Ks) * X ^ (2 * Ks) := by rw [mul_pow, ← pow_mul]; ring
                  _ ≤ (Ks * 2 ^ Ks) * X ^ F :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
              have h2 : C * 2 ^ (E * b0.length) * (target.qDeg + b0.length + 2) ^ F ≤
                  C * 2 ^ (E * b0.length) * X ^ F :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [X]; omega) F)
              exact hih_b.trans (Nat.add_le_add h1 h2)
            set botSubCands := (findSimpleQuotientsAuxP fuel' b0.length botSubGens target).run O
            have hbot_snd := findSimpleQuotientsAuxP_sound_and_count O fuel' b0.length botSubGens target hb_fuel
            have hbot_len : botSubCands.length ≤ X := by
              have hdiv : botSubCands.length ≤ b0.length := hbot_snd.2.trans (Nat.div_le_self _ 2)
              dsimp only [X]; omega
            let botPbFn := pullbackQuotMapP d b0.length kBlkGens k1KerGens (restrictPerm b0) target
            have hc_botPb : (botSubCands.mapM botPbFn).cost O ≤ (Kpb * 8 ^ Kpb) * X ^ F := by
              have hper : ∀ sc ∈ botSubCands, (botPbFn sc).cost O ≤ (Kpb * 8 ^ Kpb) * X ^ (2 * Kpb) := by
                intro sc hsc
                have hsc_k : sc.kerGens.length ≤ b0.length * b0.length := (hbot_snd.1 sc hsc).1.1
                have hsc_d : sc.diagGens.length ≤ 2 * (b0.length * b0.length) + 2 := by
                  have hraw := (hbot_snd.1 sc hsc).2
                  rwa [Nat.mul_assoc] at hraw
                have hsq : b0.length * b0.length ≤ d * d := Nat.mul_le_mul hbd.le hbd.le
                have harg : d + b0.length + target.qDeg + kBlkGens.length + k1KerGens.length +
                    sc.kerGens.length + sc.diagGens.length + 2 ≤ 8 * X ^ 2 := by
                  have hpb := poly_sq_bound 5 2 target.qDeg d hd
                  dsimp only [X] at hpb ⊢; linarith only [hpb, hbd, hk_len, hk1_len, hsc_k, hsc_d, hsq]
                calc (botPbFn sc).cost O
                    ≤ Kpb * (d + b0.length + target.qDeg + kBlkGens.length + k1KerGens.length +
                        sc.kerGens.length + sc.diagGens.length + 2) ^ Kpb :=
                      hKpb d b0.length kBlkGens k1KerGens (restrictPerm b0) target sc
                  _ ≤ Kpb * (8 * X ^ 2) ^ Kpb := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                  _ = (Kpb * 8 ^ Kpb) * X ^ (2 * Kpb) := by rw [mul_pow, ← pow_mul]; ring
              calc (botSubCands.mapM botPbFn).cost O
                  ≤ botSubCands.length * ((Kpb * 8 ^ Kpb) * X ^ (2 * Kpb)) :=
                    Prog.cost_mapM_le O botPbFn botSubCands hper
                _ ≤ X * ((Kpb * 8 ^ Kpb) * X ^ (2 * Kpb)) := Nat.mul_le_mul_right _ hbot_len
                _ = (Kpb * 8 ^ Kpb) * X ^ (2 * Kpb + 1) := by rw [pow_succ']; ring
                _ ≤ (Kpb * 8 ^ Kpb) * X ^ F := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
            set botKCands := (botSubCands.mapM
              (pullbackQuotMapP d b0.length kBlkGens k1KerGens (restrictPerm b0) target)).run O
            have hbotKCands_eq : botKCands = botSubCands.map
                (fun sc => (pullbackQuotMapP d b0.length kBlkGens k1KerGens (restrictPerm b0) target sc).run O) :=
              Prog.run_mapM O _ botSubCands
            have hbotKCands_len : botKCands.length ≤ X := by
              rw [hbotKCands_eq, List.length_map]; exact hbot_len
            have hk1Stab := pointStabChainP_spec O d kBlkGens b0
            have hC_bot_le : genGroup k1KerGens ≤ genGroup kBlkGens := by
              change genGroup ((pointStabChainP d kBlkGens b0).run O) ≤ genGroup kBlkGens
              rw [hk1Stab.1]; exact inf_le_left
            have hb0_nd : b0.Nodup := hnd b0 List.mem_cons_self
            have hb0_inv : ∀ k ∈ genGroup kBlkGens, ∀ x ∈ b0, k x ∈ b0 := fun k hk =>
              kBlk_stabilizes_blocks hsound.2.2 hk ⟨0, by simp [B]⟩
            have hHom_bot : ∀ k₁ ∈ genGroup kBlkGens, ∀ k₂ ∈ genGroup kBlkGens,
                restrictPerm b0 (k₁ * k₂) = restrictPerm b0 k₁ * restrictPerm b0 k₂ :=
              fun k₁ hk₁ k₂ hk₂ => restrictPerm_mul hb0_nd hb0_inv hk₁ hk₂
            have hKer_bot : ∀ k ∈ genGroup kBlkGens,
                restrictPerm b0 k = 1 ↔ k ∈ genGroup k1KerGens := by
              intro k hk
              change restrictPerm b0 k = 1 ↔ k ∈ genGroup ((pointStabChainP d kBlkGens b0).run O)
              have hinv_k : ∀ y ∈ b0, k y ∈ b0 ∧ k⁻¹ y ∈ b0 := fun y hy =>
                ⟨hb0_inv k hk y hy, hb0_inv k⁻¹ ((genGroup kBlkGens).inv_mem hk) y hy⟩
              rw [hk1Stab.1, Subgroup.mem_inf, restrictPerm_eq_one_iff hb0_nd hinv_k]
              constructor
              · intro hfix
                refine ⟨hk, ?_⟩
                rw [Subgroup.mem_iInf]; intro x
                rw [Subgroup.mem_iInf]; intro hx
                exact hfix x hx
              · rintro ⟨_, hfix⟩ x hx
                exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hfix x) hx
            let liftFn := liftNormalSimpleQuotP d reds kBlkGens target
            have hc_lift : (botKCands.mapM liftFn).cost O ≤ (Kl * 6 ^ Kl) * X ^ F := by
              have hper : ∀ bk ∈ botKCands, (liftFn bk).cost O ≤ (Kl * 6 ^ Kl) * X ^ (2 * Kl) := by
                intro bk hbk
                rw [hbotKCands_eq, List.mem_map] at hbk
                rcases hbk with ⟨sc, hsc, rfl⟩
                have hpb := pullbackQuotMapP_spec O hC_bot_le hHom_bot hKer_bot (hbot_snd.1 sc hsc).1
                have hbk_d : ((pullbackQuotMapP d b0.length kBlkGens k1KerGens (restrictPerm b0) target sc).run O).diagGens.length ≤
                    kBlkGens.length + d * d := hpb.2.1
                have harg : d + target.qDeg + reds.length + kBlkGens.length +
                    ((pullbackQuotMapP d b0.length kBlkGens k1KerGens (restrictPerm b0) target sc).run O).diagGens.length + 2 ≤
                    6 * X ^ 2 := by
                  have hpb' := poly_sq_bound 4 1 target.qDeg d hd
                  dsimp only [X] at hpb' ⊢; linarith only [hpb', hreds_len, hk_len, hbk_d]
                calc (liftFn _).cost O
                    ≤ Kl * (d + target.qDeg + reds.length + kBlkGens.length + _ + 2) ^ Kl :=
                      hKl d reds kBlkGens target _
                  _ ≤ Kl * (6 * X ^ 2) ^ Kl := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                  _ = (Kl * 6 ^ Kl) * X ^ (2 * Kl) := by rw [mul_pow, ← pow_mul]; ring
              calc (botKCands.mapM liftFn).cost O
                  ≤ botKCands.length * ((Kl * 6 ^ Kl) * X ^ (2 * Kl)) :=
                    Prog.cost_mapM_le O liftFn botKCands hper
                _ ≤ X * ((Kl * 6 ^ Kl) * X ^ (2 * Kl)) := Nat.mul_le_mul_right _ hbotKCands_len
                _ = (Kl * 6 ^ Kl) * X ^ (2 * Kl + 1) := by rw [pow_succ']; ring
                _ ≤ (Kl * 6 ^ Kl) * X ^ F := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
            have h2pow : 2 * (2 ^ (E * B.length) + 2 ^ (E * b0.length)) ≤ 2 ^ (E * d) := by
              have h := nat_two_pow_sum_le hE2 hd [B.length, b0.length]
                (fun x hx => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl <;> omega)
                (fun x hx => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl <;> omega)
                (by simp only [List.sum_cons, List.sum_nil, add_zero]; have hprod : B.length * b0.length = d := hblk.2.2.2.2.1; nlinarith only [hq2, hb2, hprod])
              simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h
            have hC_rec : C * 2 ^ (E * B.length) * X ^ F + C * 2 ^ (E * b0.length) * X ^ F ≤
                M * 2 ^ (E * d) * X ^ F := by
              have hCM : C = 2 * M := rfl
              calc C * 2 ^ (E * B.length) * X ^ F + C * 2 ^ (E * b0.length) * X ^ F
                  = M * X ^ F * (2 * (2 ^ (E * B.length) + 2 ^ (E * b0.length))) := by rw [hCM]; ring
                _ ≤ M * X ^ F * 2 ^ (E * d) := Nat.mul_le_mul_left _ h2pow
                _ = M * 2 ^ (E * d) * X ^ F := by ring
            have hpow1 : 1 ≤ 2 ^ (E * d) := Nat.one_le_pow _ _ (by omega)
            have hM_nonrec :
                (Ko * 2 ^ Ko) * X ^ F + (Kbs * 2 ^ Kbs) * X ^ F + (Kbk * 2 ^ Kbk) * X ^ F +
                (Ks * 2 ^ Ks) * X ^ F + (Kpb * 8 ^ Kpb) * X ^ F + (Kst * 4 ^ Kst) * X ^ F +
                (Ks * 2 ^ Ks) * X ^ F + (Kpb * 8 ^ Kpb) * X ^ F + (Kl * 6 ^ Kl) * X ^ F ≤
                M * 2 ^ (E * d) * X ^ F := by
              have hcoef : Ko * 2 ^ Ko + Kbs * 2 ^ Kbs + Kbk * 2 ^ Kbk + Ks * 2 ^ Ks +
                  Kpb * 8 ^ Kpb + Kst * 4 ^ Kst + Ks * 2 ^ Ks + Kpb * 8 ^ Kpb + Kl * 6 ^ Kl ≤ M := by
                dsimp only [M]; omega
              calc _ = (Ko * 2 ^ Ko + Kbs * 2 ^ Kbs + Kbk * 2 ^ Kbk + Ks * 2 ^ Ks +
                        Kpb * 8 ^ Kpb + Kst * 4 ^ Kst + Ks * 2 ^ Ks + Kpb * 8 ^ Kpb + Kl * 6 ^ Kl) * X ^ F := by ring
                _ ≤ M * X ^ F := Nat.mul_le_mul_right _ hcoef
                _ ≤ M * 2 ^ (E * d) * X ^ F :=
                  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right M hpow1)
            have hCM_sum : M * 2 ^ (E * d) * X ^ F + M * 2 ^ (E * d) * X ^ F =
                C * 2 ^ (E * d) * X ^ F := by dsimp only [C]; ring
            rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind,
              Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
            have hsum_all := Nat.add_le_add hc_sims (Nat.add_le_add hc_orb (Nat.add_le_add hc_bs
              (Nat.add_le_add hc_bk (Nat.add_le_add hc_topRec (Nat.add_le_add hc_topPb
              (Nat.add_le_add hc_k1 (Nat.add_le_add hc_botRec (Nat.add_le_add hc_botPb hc_lift))))))))
            linarith only [hsum_all, hC_rec, hM_nonrec, hCM_sum]
    · rw [dite_eq_right hd, Prog.cost_pure']; exact Nat.zero_le _

theorem cost_findSimpleQuotientsP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (d : ℕ) (gGens : List (Perm (Fin d))) (target : SimpleTarget),
      (findSimpleQuotientsP d gGens target).cost O ≤
        K * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K := by
  obtain ⟨Ks, C, E, F, _, _, hAux⟩ := cost_findSimpleQuotientsAuxP hO
  let K : ℕ := max (Ks + C) (max (E + 2 * F) (max (2 * Ks) F))
  refine ⟨K, fun d gGens target => ?_⟩
  by_cases hd : 2 ≤ d
  · have haux := hAux d d gGens target le_rfl
    change (findSimpleQuotientsP d gGens target).cost O ≤
      Ks * (d + gGens.length + 2) ^ Ks + C * 2 ^ (E * d) * (target.qDeg + d + 2) ^ F at haux
    have hpow_d : d + 2 ≤ 2 ^ (2 * d) := by
      have hd_pow : d ≤ 2 ^ d := Nat.lt_pow_self (by norm_num : 1 < 2) |>.le
      have h4_le : 4 ≤ 2 ^ d := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
      have h2d : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]
      nlinarith only [hd_pow, h4_le, h2d]
    have hd_Y : d + gGens.length + 2 ≤ 2 ^ (2 * d) * (target.qDeg + gGens.length + 2) := by
      have h1 : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
      nlinarith only [h1, hpow_d]
    have hX_Y : target.qDeg + d + 2 ≤ 2 ^ (2 * d) * (target.qDeg + gGens.length + 2) := by
      have h1 : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
      nlinarith only [h1, hpow_d]
    have hK_Ks : Ks ≤ K := by dsimp only [K]; omega
    have hK_F : F ≤ K := by dsimp only [K]; omega
    have hK_EF : E + 2 * F ≤ K := by dsimp only [K]; omega
    have hK_2Ks : 2 * Ks ≤ K := by dsimp only [K]; omega
    have hY1 : 1 ≤ target.qDeg + gGens.length + 2 := by omega
    have hterm1 : Ks * (d + gGens.length + 2) ^ Ks ≤
        Ks * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K := by
      calc Ks * (d + gGens.length + 2) ^ Ks
          ≤ Ks * (2 ^ (2 * d) * (target.qDeg + gGens.length + 2)) ^ Ks :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd_Y _)
        _ = Ks * 2 ^ ((2 * Ks) * d) * (target.qDeg + gGens.length + 2) ^ Ks := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ Ks * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
              (Nat.mul_le_mul_right d hK_2Ks))) (Nat.pow_le_pow_right hY1 hK_Ks)
    have hterm2 : C * 2 ^ (E * d) * (target.qDeg + d + 2) ^ F ≤
        C * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K := by
      calc C * 2 ^ (E * d) * (target.qDeg + d + 2) ^ F
          ≤ C * 2 ^ (E * d) * (2 ^ (2 * d) * (target.qDeg + gGens.length + 2)) ^ F :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX_Y _)
        _ = C * 2 ^ ((E + 2 * F) * d) * (target.qDeg + gGens.length + 2) ^ F := by
            rw [mul_pow, ← pow_mul, add_mul, pow_add]; ring
        _ ≤ C * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
              (Nat.mul_le_mul_right d hK_EF))) (Nat.pow_le_pow_right hY1 hK_F)
    calc (findSimpleQuotientsP d gGens target).cost O
        ≤ Ks * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K +
          C * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K := by omega
      _ = (Ks + C) * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K := by ring
      _ ≤ K * 2 ^ (K * d) * (target.qDeg + gGens.length + 2) ^ K :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [K]; omega))
  · have hzero : (findSimpleQuotientsP d gGens target).cost O = 0 := by
      dsimp only [findSimpleQuotientsP]
      cases d with
      | zero => simp [findSimpleQuotientsAuxP]
      | succ n =>
        dsimp only [findSimpleQuotientsAuxP]
        rw [dite_eq_right hd, Prog.cost_pure']
    rw [hzero]; exact Nat.zero_le _

end Cost

end GaloisGroups.E2E.Primitive.SimpleQuotients

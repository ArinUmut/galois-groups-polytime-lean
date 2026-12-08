import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPReduce

/-!
# Theorem 2.2 Unconditional Cost and Correctness for `ConstructInv` (`SubgroupInvSLP`)

Re-exports `constructInvPerfAuxP` and `constructInvSLPP` (from `SubgroupInvSLPReduce`) and proves:
1. Unconditional SLP well-formedness, size/degree bounds, and single-exponential runtime cost
   (`constructInvPerfAuxP_wf_cost`, `cost_constructInvSLPP`) with no `GoodInput` or `PraegerSaxl1980`
   assumptions.
2. Full Theorem 2.2 correctness (`constructInvPerfAuxP_spec`, `constructInvSLPP_spec`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core OuterShared

/-! ## 1. Unconditional `constructInvPerfAuxP_wf_cost` and `cost_constructInvSLPP` -/

section UnconditionalCost

/-- Unconditional structural invariants (`WellFormed`, `ConstBitsLe`, `gates.length`, `deg`)
and single-exponential runtime bound (`C_rec * 2 ^ (E * pts.length) * (M_amb + inSize f a + 2) ^ F`)
for `constructInvPerfAuxP`, requiring no `GoodInput` or `PraegerSaxl1980`. -/
private theorem orbs_len_le_sum {α : Type*} (l : List (List α)) (hl : ∀ x ∈ l, x ≠ []) :
    l.length ≤ (l.map List.length).sum := by
  induction l with
  | nil => simp
  | cons o os ih =>
    have ho1 : 1 ≤ o.length := List.length_pos_of_ne_nil (hl o List.mem_cons_self)
    have hrest := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem constructInvPerfAuxP_wf_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C_rec E F : ℕ, 1 ≤ E ∧
      ∀ (fuel : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_amb : ℕ)
        (gGens m1Gens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)),
        gGens.length ≤ f.natDegree * f.natDegree →
        m1Gens.length ≤ f.natDegree * f.natDegree →
        let prog := constructInvPerfAuxP f a M_amb fuel gGens m1Gens pts
        let w := prog.run O
        w.WellFormed ∧
        w.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) ∧
        w.gates.length + 3 ≤ 100 * max pts.length 1 * 6 ^ pts.length * (f.natDegree + 2) ∧
        w.deg ≤ 100 * max pts.length 1 * 6 ^ pts.length * (f.natDegree + 2) ∧
        prog.cost O ≤ C_rec * 2 ^ (E * pts.length) * (M_amb + inSize f a + 2) ^ F := by
  obtain ⟨Ko, hKo⟩ := cost_computeOrbitsP hO
  obtain ⟨Ksel, hKsel⟩ := cost_constructInvSelectOrbitP hO
  obtain ⟨Kmb, hKmb⟩ := cost_findMaximalBlocksP hO
  obtain ⟨Ksub, hKsub⟩ := cost_isSubgroupGenP hO
  obtain ⟨Kprim, hKprim⟩ := cost_constructInvPrimLeafP hO hA
  obtain ⟨Kst, hKst⟩ := cost_actionStabP hO
  obtain ⟨Ks1, hKs1⟩ := cost_constructInvStep1ReduceP hO
  obtain ⟨Ksym, hKsym⟩ := cost_symmetrizeSLPP hO hA
  obtain ⟨Ksep, hKsep⟩ := cost_sepBlockProdsP hO hA
  obtain ⟨Kbfs, hKbfs⟩ := bfsSubP_cost_uncond hO
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  let C_s2 : ℕ :=
    2 * (Kst * 4 ^ Kst) + Ks1 * 4 ^ Ks1 + Ksym * 3000 ^ Ksym + Ksep * 4 ^ Ksep +
      2 * (Kbfs * 4 ^ Kbfs) + Ksp * 6000 ^ Ksp + Ksym * 6000 ^ Ksym
  let E_s2 : ℕ := max Ks1 (max (2 * Ksym) (max (3 * Ksp) (3 * Ksym)))
  let F_s2 : ℕ := max (2 * Kst) (max (2 * Ks1) (max (3 * Ksym)
    (max (3 * Ksep) (max (2 * Kbfs) (3 * Ksp + 4)))))
  let C_loc : ℕ := Ko * 4 ^ Ko + Ksel * 6 ^ Ksel + Kmb * 4 ^ Kmb + Ksub * 4 ^ Ksub +
    Kprim * 16 ^ Kprim + C_s2 + 1
  let C_rec : ℕ := 2 * C_loc
  let E : ℕ := max E_s2 (max Kprim 1)
  let F : ℕ := max F_s2 (max (2 * Ko) (max (2 * Ksel) (max (2 * Kmb) (max (2 * Ksub) (2 * Kprim)))))
  refine ⟨C_rec, E, F, le_trans (le_max_right _ _) (le_max_right _ _), fun fuel => ?_⟩
  induction fuel with
  | zero =>
    intro f a M_amb gGens m1Gens pts _ _
    have hm := slp_const0_meas f.natDegree M_amb (max pts.length 1) pts.length (le_max_right _ _)
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, Nat.zero_le _⟩
  | succ k ih =>
    intro f a M_amb gGens m1Gens pts hglen hmlen
    let X₀ := M_amb + inSize f a + 2
    have hX1 : 1 ≤ X₀ := by omega
    have hX2 : 2 ≤ X₀ := by omega
    have hn_X : f.natDegree ≤ X₀ := (natDegree_le_inSize f a).trans (by omega)
    have hXsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide : 2 ≠ 0)
    have h4X : 4 ≤ X₀ ^ 2 := (Nat.mul_le_mul hX2 hX2).trans_eq (sq X₀).symm
    have hnsq : f.natDegree * f.natDegree ≤ X₀ ^ 2 :=
      (Nat.mul_le_mul hn_X hn_X).trans_eq (sq X₀).symm
    have hE1 : 1 ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
    by_cases hbad : pts.length < 5 ∨ f.natDegree < pts.length ∨
        f.natDegree * f.natDegree < gGens.length ∨ f.natDegree * f.natDegree < m1Gens.length
    · have hm := slp_const0_meas f.natDegree M_amb (max pts.length 1) pts.length (le_max_right _ _)
      have hrun : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O = ⟨[.const 0]⟩ := by
        simp [constructInvPerfAuxP, hbad]
      have hcost0 : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).cost O = 0 := by
        simp [constructInvPerfAuxP, hbad]
      exact ⟨hrun ▸ hm.1, hrun ▸ hm.2.1, hrun ▸ hm.2.2.1, hrun ▸ hm.2.2.2, hcost0 ▸ Nat.zero_le _⟩
    · have hr5 : 5 ≤ pts.length := by omega
      have hrn : pts.length ≤ f.natDegree := by omega
      have hmaxr : max pts.length 1 = pts.length := max_eq_left (by omega)
      have hrX : pts.length ≤ X₀ := hrn.trans hn_X
      have h12r : 1 ≤ 2 ^ (E * pts.length) := Nat.one_le_pow _ 2 (by decide)
      have hc_orb : (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O ≤
          (Ko * 4 ^ Ko) * X₀ ^ (2 * Ko) := by
        have harg : pts.length + (gGens.map (restrictPerm pts)).length + 2 ≤ 4 * X₀ ^ 2 := by
          rw [List.length_map]
          have := add4_le_4M (hrX.trans hXsq) (hglen.trans hnsq) hXsq ((by decide : 2 ≤ 4).trans h4X)
          omega
        exact (hKo pts.length _).trans ((Nat.mul_le_mul_left Ko (Nat.pow_le_pow_left harg Ko)).trans_eq
          (by rw [mul_pow, ← pow_mul]; ring))
      have hc_orb_loc : (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O ≤
          (Ko * 4 ^ Ko) * 2 ^ (E * pts.length) * X₀ ^ F :=
        aux_loc_term_le h12r hX1 le_rfl (Nat.zero_le E)
          (le_trans (le_max_left _ _) (le_max_right _ _)) (by simpa using hc_orb)
      let orbs := (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).run O
      have horb_sp := computeOrbitsP_spec O (by omega : 1 ≤ pts.length) (gGens.map (restrictPerm pts))
      have horb_len : orbs.length ≤ pts.length :=
        (orbs_len_le_sum orbs fun o ho => (horb_sp.2.1 o ho).1).trans_eq horb_sp.2.2.2.2
      by_cases h2 : 2 ≤ orbs.length
      · let oPts := (constructInvSelectOrbitP f.natDegree pts orbs gGens m1Gens).run O
        have hc_sel : (constructInvSelectOrbitP f.natDegree pts orbs gGens m1Gens).cost O ≤
            (Ksel * 6 ^ Ksel) * 2 ^ (E * pts.length) * X₀ ^ F := by
          have harg : f.natDegree + orbs.length + (orbs.map List.length).sum +
              gGens.length + m1Gens.length + 2 ≤ 6 * X₀ ^ 2 := by
            have h1 : f.natDegree ≤ X₀ ^ 2 := hn_X.trans hXsq
            have h2' : orbs.length ≤ X₀ ^ 2 := horb_len.trans (hrX.trans hXsq)
            have h3 : (orbs.map List.length).sum ≤ X₀ ^ 2 := horb_sp.2.2.2.2.symm ▸ (hrX.trans hXsq)
            have h4 : gGens.length ≤ X₀ ^ 2 := hglen.trans hnsq
            have h5 : m1Gens.length ≤ X₀ ^ 2 := hmlen.trans hnsq
            omega
          have hcb : (constructInvSelectOrbitP f.natDegree pts orbs gGens m1Gens).cost O ≤
              Ksel * 6 ^ Ksel * X₀ ^ (2 * Ksel) :=
            (hKsel f.natDegree pts orbs gGens m1Gens).trans
              ((Nat.mul_le_mul_left Ksel (Nat.pow_le_pow_left harg Ksel)).trans_eq
                (show Ksel * (6 * X₀ ^ 2) ^ Ksel = Ksel * 6 ^ Ksel * X₀ ^ (2 * Ksel) by
                  rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]))
          refine aux_loc_term_le h12r hX1 le_rfl (Nat.zero_le E) ?_ (by simpa using hcb)
          exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        by_cases hlt : oPts.length < pts.length
        · have hrec := ih f a M_amb gGens m1Gens oPts hglen hmlen
          have hmo : max oPts.length 1 ≤ pts.length := max_le hlt.le (by omega)
          have hp6 : 6 ^ oPts.length ≤ 6 ^ pts.length := Nat.pow_le_pow_right (by decide) hlt.le
          have hrec_c : (constructInvPerfAuxP f a M_amb k gGens m1Gens oPts).cost O ≤
              C_rec * 2 ^ (E * (pts.length - 1)) * X₀ ^ F :=
            hrec.2.2.2.2.trans (by gcongr; omega)
          have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O =
              (constructInvPerfAuxP f a M_amb k gGens m1Gens oPts).run O := by
            dsimp only [constructInvPerfAuxP]
            rw [dite_eq_right hbad, Prog.run_bind, dite_eq_left h2, Prog.run_bind, dite_eq_left hlt]
          have h_cost : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).cost O =
              (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
              ((constructInvSelectOrbitP f.natDegree pts orbs gGens m1Gens).cost O +
               (constructInvPerfAuxP f a M_amb k gGens m1Gens oPts).cost O) := by
            dsimp only [constructInvPerfAuxP]
            rw [dite_eq_right hbad, prog_cost_bind_subst orbs _ _ rfl]
            rw [dite_eq_left h2, prog_cost_bind_subst oPts _ _ rfl]
            rw [dite_eq_left hlt]
          have hloc_sum : (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
              (constructInvSelectOrbitP f.natDegree pts orbs gGens m1Gens).cost O ≤
              C_loc * 2 ^ (E * pts.length) * X₀ ^ F := by
            have hsum_c : Ko * 4 ^ Ko + Ksel * 6 ^ Ksel ≤ C_loc := by dsimp only [C_loc]; omega
            calc _ ≤ (Ko * 4 ^ Ko) * 2 ^ (E * pts.length) * X₀ ^ F +
                  (Ksel * 6 ^ Ksel) * 2 ^ (E * pts.length) * X₀ ^ F :=
                    Nat.add_le_add hc_orb_loc hc_sel
              _ = (Ko * 4 ^ Ko + Ksel * 6 ^ Ksel) * 2 ^ (E * pts.length) * X₀ ^ F := by ring
              _ ≤ C_loc * 2 ^ (E * pts.length) * X₀ ^ F := by gcongr
          refine ⟨h_run ▸ hrec.1, h_run ▸ hrec.2.1,
            h_run ▸ hrec.2.2.1.trans (by rw [hmaxr]; gcongr),
            h_run ▸ hrec.2.2.2.1.trans (by rw [hmaxr]; gcongr), ?_⟩
          rw [h_cost, show ∀ u v w : ℕ, u + (v + w) = (u + v) + w from fun _ _ _ => by omega]
          exact rec_cost_combine_le (by omega) hE1 rfl hloc_sum hrec_c
        · have hm := slp_const0_meas f.natDegree M_amb (max pts.length 1) pts.length (le_max_right _ _)
          have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O = ⟨[.const 0]⟩ := by
            dsimp only [constructInvPerfAuxP]
            rw [dite_eq_right hbad, Prog.run_bind, dite_eq_left h2, Prog.run_bind, dite_eq_right hlt]
            rfl
          have h_cost : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).cost O =
              (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
              (constructInvSelectOrbitP f.natDegree pts orbs gGens m1Gens).cost O := by
            dsimp only [constructInvPerfAuxP]
            rw [dite_eq_right hbad, prog_cost_bind_subst orbs _ _ rfl]
            rw [dite_eq_left h2, prog_cost_bind_subst oPts _ _ rfl]
            rw [dite_eq_right hlt]; simp
          refine ⟨h_run ▸ hm.1, h_run ▸ hm.2.1, h_run ▸ hm.2.2.1, h_run ▸ hm.2.2.2, ?_⟩
          rw [h_cost]
          have hsum_c : Ko * 4 ^ Ko + Ksel * 6 ^ Ksel ≤ C_rec := by dsimp only [C_rec, C_loc]; omega
          calc _ ≤ (Ko * 4 ^ Ko) * 2 ^ (E * pts.length) * X₀ ^ F +
                (Ksel * 6 ^ Ksel) * 2 ^ (E * pts.length) * X₀ ^ F :=
                  Nat.add_le_add hc_orb_loc hc_sel
            _ = (Ko * 4 ^ Ko + Ksel * 6 ^ Ksel) * 2 ^ (E * pts.length) * X₀ ^ F := by ring
            _ ≤ C_rec * 2 ^ (E * pts.length) * X₀ ^ F := by gcongr
      · let mb := (findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).run O
        have hc_mb : (findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O ≤
            (Kmb * 4 ^ Kmb) * 2 ^ (E * pts.length) * X₀ ^ F := by
          have harg : pts.length + (gGens.map (restrictPerm pts)).length + 2 ≤ 4 * X₀ ^ 2 := by
            rw [List.length_map]
            have := add4_le_4M (hrX.trans hXsq) (hglen.trans hnsq) hXsq ((by decide : 2 ≤ 4).trans h4X); omega
          have hcb : (findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O ≤
              Kmb * 4 ^ Kmb * X₀ ^ (2 * Kmb) :=
            (hKmb pts.length _).trans ((Nat.mul_le_mul_left Kmb (Nat.pow_le_pow_left harg Kmb)).trans_eq
              (show Kmb * (4 * X₀ ^ 2) ^ Kmb = Kmb * 4 ^ Kmb * X₀ ^ (2 * Kmb) by
                rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]))
          refine aux_loc_term_le h12r hX1 le_rfl (Nat.zero_le E) ?_ (by simpa using hcb)
          exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        have hc_comb_mb : (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
            (findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O ≤
            (Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) * 2 ^ (E * pts.length) * X₀ ^ F := by
          calc _ ≤ (Ko * 4 ^ Ko) * 2 ^ (E * pts.length) * X₀ ^ F +
                (Kmb * 4 ^ Kmb) * 2 ^ (E * pts.length) * X₀ ^ F :=
                  Nat.add_le_add hc_orb_loc hc_mb
            _ = (Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) * 2 ^ (E * pts.length) * X₀ ^ F := by ring
        cases hmb : mb with
        | none =>
          let B := pts.map fun x => [x]
          let gBGens := gGens.map (blockPermOf B)
          let m1BGens := m1Gens.map (blockPermOf B)
          have hBl : B.length = pts.length := List.length_map _
          have hBall : ∀ b ∈ B, b.length ≤ f.natDegree := fun b hb => by
            rcases List.mem_map.1 hb with ⟨x, _, rfl⟩; simp; omega
          have hwf := constructInvPrimLeafP_wf_uncond O (f := f) (a := a) (M := M_amb)
            (hBl.symm ▸ (by omega)) (hBl.symm ▸ hrn) hBall gGens gBGens m1BGens
          have hc_prim : (constructInvPrimLeafP f a M_amb B gGens gBGens m1BGens).cost O ≤
              (Kprim * 16 ^ Kprim) * 2 ^ (E * pts.length) * X₀ ^ F := by
            have harg : M_amb + gGens.length + gBGens.length + m1BGens.length + inSize f a + 2 ≤ 4 * X₀ ^ 2 := by
              have hgB : gBGens.length ≤ f.natDegree * f.natDegree := by
                dsimp [gBGens]; rw [List.length_map]; exact hglen
              have hmB : m1BGens.length ≤ f.natDegree * f.natDegree := by
                dsimp [m1BGens]; rw [List.length_map]; exact hmlen
              have hM_in : M_amb + inSize f a + 2 ≤ X₀ ^ 2 := hXsq
              omega
            have hc0 := (hKprim f a M_amb B gGens gBGens m1BGens hBall (hBl.symm ▸ hrn)).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Kprim))
            rw [mul_pow, ← pow_mul, hBl] at hc0
            have h4_16 : 4 ^ Kprim ≤ 16 ^ Kprim := Nat.pow_le_pow_left (by decide) Kprim
            have hc1 : (constructInvPrimLeafP f a M_amb B gGens gBGens m1BGens).cost O ≤
                (Kprim * 16 ^ Kprim) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Kprim) := by
              calc _ ≤ Kprim * 2 ^ (Kprim * pts.length) * (4 ^ Kprim * X₀ ^ (2 * Kprim)) := hc0
                _ = Kprim * 4 ^ Kprim * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Kprim) := by ring
                _ ≤ (Kprim * 16 ^ Kprim) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Kprim) := by gcongr
            refine aux_loc_term_le h12r hX1 le_rfl ?_ ?_ hc1
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
            · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
          have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O =
              (constructInvPrimLeafP f a M_amb B gGens gBGens m1BGens).run O := by
            dsimp only [constructInvPerfAuxP]
            rw [dite_eq_right hbad, Prog.run_bind, dite_eq_right h2, Prog.run_bind]
            have hmb' := hmb; dsimp only [mb] at hmb'; rw [hmb']
          have h_cost : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).cost O =
              (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
              ((findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O +
               (constructInvPrimLeafP f a M_amb B gGens gBGens m1BGens).cost O) := by
            dsimp only [constructInvPerfAuxP]
            rw [dite_eq_right hbad, prog_cost_bind_subst orbs _ _ rfl]
            rw [dite_eq_right h2, prog_cost_bind_subst mb _ _ rfl]
            rw [hmb]
          refine ⟨h_run ▸ hwf.1, h_run ▸ hwf.2.1,
            h_run ▸ (by simpa [hmaxr, hBl] using hwf.2.2.1),
            h_run ▸ (by simpa [hmaxr, hBl] using hwf.2.2.2), ?_⟩
          rw [h_cost, show ∀ u v w : ℕ, u + (v + w) = (u + v) + w from fun _ _ _ => by omega]
          have hsum_c : (Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) + Kprim * 16 ^ Kprim ≤ C_rec := by
            dsimp only [C_rec, C_loc]; omega
          calc _ ≤ (Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) * 2 ^ (E * pts.length) * X₀ ^ F +
                (Kprim * 16 ^ Kprim) * 2 ^ (E * pts.length) * X₀ ^ F :=
                  Nat.add_le_add hc_comb_mb hc_prim
            _ = ((Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) + Kprim * 16 ^ Kprim) * 2 ^ (E * pts.length) * X₀ ^ F := by ring
            _ ≤ C_rec * 2 ^ (E * pts.length) * X₀ ^ F := by gcongr
        | some B0 =>
          cases hB0_eq : B0.map fun b => b.map fun i => pts[i] with
          | nil =>
            have hm := slp_const0_meas f.natDegree M_amb (max pts.length 1) pts.length (le_max_right _ _)
            have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O = ⟨[.const 0]⟩ := by
              dsimp only [constructInvPerfAuxP]
              rw [dite_eq_right hbad, Prog.run_bind, dite_eq_right h2, Prog.run_bind]
              have hmb' := hmb; dsimp only [mb] at hmb'; rw [hmb']; dsimp only; rw [hB0_eq]
              rfl
            have h_cost : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).cost O =
                (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
                (findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O := by
              dsimp only [constructInvPerfAuxP]
              rw [dite_eq_right hbad, prog_cost_bind_subst orbs _ _ rfl]
              rw [dite_eq_right h2, prog_cost_bind_subst mb _ _ rfl]
              rw [hmb]; dsimp only; rw [hB0_eq]; simp
            have hsum_c : Ko * 4 ^ Ko + Kmb * 4 ^ Kmb ≤ C_rec := by dsimp only [C_rec, C_loc]; omega
            exact ⟨h_run ▸ hm.1, h_run ▸ hm.2.1, h_run ▸ hm.2.2.1, h_run ▸ hm.2.2.2,
              h_cost ▸ hc_comb_mb.trans (by gcongr)⟩
          | cons b0 rest =>
            by_cases hBok : 2 ≤ (b0 :: rest).length ∧ (b0 :: rest).length < pts.length ∧ 2 ≤ b0.length ∧
                b0.length * (b0 :: rest).length = pts.length ∧
                ((b0 :: rest).all fun b => decide (b.length ≤ pts.length)) = true
            · have h2B := hBok.1; have hB_r := hBok.2.1; have h2b := hBok.2.2.1
              have hbr := hBok.2.2.2.1
              have hBall : ∀ b ∈ b0 :: rest, b.length ≤ f.natDegree := fun b hb => by
                have hb' : decide (b.length ≤ pts.length) = true := List.all_eq_true.1 hBok.2.2.2.2 b hb
                exact (of_decide_eq_true hb').trans hrn
              have hc_sub : (isSubgroupGenP (b0 :: rest).length
                  (gGens.map (blockPermOf (b0 :: rest))) (m1Gens.map (blockPermOf (b0 :: rest)))).cost O ≤
                  (Ksub * 4 ^ Ksub) * 2 ^ (E * pts.length) * X₀ ^ F := by
                have harg : (b0 :: rest).length + (gGens.map (blockPermOf (b0 :: rest))).length +
                    (m1Gens.map (blockPermOf (b0 :: rest))).length + 2 ≤ 4 * X₀ ^ 2 := by
                  rw [List.length_map, List.length_map]
                  exact add4_le_4M (hB_r.le.trans (hrX.trans hXsq)) (hglen.trans hnsq)
                    (hmlen.trans hnsq) ((by decide : 2 ≤ 4).trans h4X)
                have hcb : (isSubgroupGenP (b0 :: rest).length
                    (gGens.map (blockPermOf (b0 :: rest))) (m1Gens.map (blockPermOf (b0 :: rest)))).cost O ≤
                    Ksub * 4 ^ Ksub * X₀ ^ (2 * Ksub) :=
                  (hKsub (b0 :: rest).length _ _).trans ((Nat.mul_le_mul_left Ksub
                    (Nat.pow_le_pow_left harg Ksub)).trans_eq
                      (show Ksub * (4 * X₀ ^ 2) ^ Ksub = Ksub * 4 ^ Ksub * X₀ ^ (2 * Ksub) by
                        rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]))
                refine aux_loc_term_le h12r hX1 le_rfl (Nat.zero_le E) ?_ (by simpa using hcb)
                exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
                  (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
              cases hbSurj : (isSubgroupGenP (b0 :: rest).length
                  (gGens.map (blockPermOf (b0 :: rest))) (m1Gens.map (blockPermOf (b0 :: rest)))).run O with
              | false =>
                have hwf := constructInvPrimLeafP_wf_uncond O (f := f) (a := a) (M := M_amb)
                  (by omega) (hB_r.le.trans hrn) hBall gGens
                  (gGens.map (blockPermOf (b0 :: rest))) (m1Gens.map (blockPermOf (b0 :: rest)))
                have hc_prim : (constructInvPrimLeafP f a M_amb (b0 :: rest) gGens
                    (gGens.map (blockPermOf (b0 :: rest)))
                    (m1Gens.map (blockPermOf (b0 :: rest)))).cost O ≤
                    (Kprim * 16 ^ Kprim) * 2 ^ (E * pts.length) * X₀ ^ F := by
                  have harg : M_amb + gGens.length + (gGens.map (blockPermOf (b0 :: rest))).length +
                      (m1Gens.map (blockPermOf (b0 :: rest))).length + inSize f a + 2 ≤ 4 * X₀ ^ 2 := by
                    rw [List.length_map, List.length_map]; omega
                  have hc0 := (hKprim f a M_amb (b0 :: rest) gGens _ _ hBall (hB_r.le.trans hrn)).trans
                    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Kprim))
                  rw [mul_pow, ← pow_mul] at hc0
                  have h2B_r : 2 ^ (Kprim * (b0 :: rest).length) ≤ 2 ^ (Kprim * pts.length) :=
                    Nat.pow_le_pow_right (by decide) (by gcongr)
                  have h4_16 : 4 ^ Kprim ≤ 16 ^ Kprim := Nat.pow_le_pow_left (by decide) Kprim
                  have hc1 : (constructInvPrimLeafP f a M_amb (b0 :: rest) gGens
                      (gGens.map (blockPermOf (b0 :: rest)))
                      (m1Gens.map (blockPermOf (b0 :: rest)))).cost O ≤
                      (Kprim * 16 ^ Kprim) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Kprim) := by
                    calc _ ≤ Kprim * 2 ^ (Kprim * (b0 :: rest).length) * (4 ^ Kprim * X₀ ^ (2 * Kprim)) := hc0
                      _ = Kprim * 4 ^ Kprim * 2 ^ (Kprim * (b0 :: rest).length) * X₀ ^ (2 * Kprim) := by ring
                      _ ≤ (Kprim * 16 ^ Kprim) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Kprim) := by gcongr
                  refine aux_loc_term_le h12r hX1 le_rfl ?_ ?_ hc1
                  · exact le_trans (le_max_left _ _) (le_max_right _ _)
                  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
                have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O =
                    (constructInvPrimLeafP f a M_amb (b0 :: rest) gGens
                      (gGens.map (blockPermOf (b0 :: rest)))
                      (m1Gens.map (blockPermOf (b0 :: rest)))).run O := by
                  dsimp only [constructInvPerfAuxP]
                  rw [dite_eq_right hbad, Prog.run_bind, dite_eq_right h2, Prog.run_bind]
                  have hmb' := hmb; dsimp only [mb] at hmb'; rw [hmb']; dsimp only; rw [hB0_eq]
                  dsimp only; rw [dite_eq_left hBok, Prog.run_bind, hbSurj]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                have h_cost : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).cost O =
                    (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
                    ((findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O +
                    ((isSubgroupGenP (b0 :: rest).length
                      (gGens.map (blockPermOf (b0 :: rest)))
                      (m1Gens.map (blockPermOf (b0 :: rest)))).cost O +
                     (constructInvPrimLeafP f a M_amb (b0 :: rest) gGens
                      (gGens.map (blockPermOf (b0 :: rest)))
                      (m1Gens.map (blockPermOf (b0 :: rest)))).cost O)) := by
                  dsimp only [constructInvPerfAuxP]
                  rw [dite_eq_right hbad, prog_cost_bind_subst orbs _ _ rfl]
                  rw [dite_eq_right h2, prog_cost_bind_subst mb _ _ rfl]
                  rw [hmb]; dsimp only; rw [hB0_eq]
                  dsimp only; rw [dite_eq_left hBok, prog_cost_bind_subst false _ _ hbSurj]
                  rfl
                have hsum_c : (Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) + Ksub * 4 ^ Ksub +
                    Kprim * 16 ^ Kprim ≤ C_rec := by
                  dsimp only [C_rec, C_loc]; omega
                refine ⟨h_run ▸ hwf.1, h_run ▸ hwf.2.1,
                  h_run ▸ (hwf.2.2.1.trans (by rw [hmaxr]; gcongr)),
                  h_run ▸ (hwf.2.2.2.trans (by rw [hmaxr]; gcongr)), ?_⟩
                rw [h_cost]
                calc _ ≤ (Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) * 2 ^ (E * pts.length) * X₀ ^ F +
                      ((Ksub * 4 ^ Ksub) * 2 ^ (E * pts.length) * X₀ ^ F +
                       (Kprim * 16 ^ Kprim) * 2 ^ (E * pts.length) * X₀ ^ F) :=
                      by rw [show ∀ a b c d : ℕ, a + (b + (c + d)) = (a + b) + (c + d) from fun _ _ _ _ => by omega]
                         exact Nat.add_le_add hc_comb_mb (Nat.add_le_add hc_sub hc_prim)
                  _ = ((Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) + Ksub * 4 ^ Ksub +
                        Kprim * 16 ^ Kprim) * 2 ^ (E * pts.length) * X₀ ^ F := by ring
                  _ ≤ C_rec * 2 ^ (E * pts.length) * X₀ ^ F := by gcongr
              | true =>
                have hrec_b0 : ∀ g' m1' : List (Perm (Fin f.natDegree)),
                    g'.length ≤ f.natDegree * f.natDegree →
                    m1'.length ≤ f.natDegree * f.natDegree →
                    let w := (constructInvPerfAuxP f a M_amb k g' m1' b0).run O
                    w.WellFormed ∧
                    w.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) ∧
                    w.gates.length + 3 ≤ 100 * b0.length * 6 ^ b0.length * (f.natDegree + 2) ∧
                    w.deg ≤ 100 * b0.length * 6 ^ b0.length * (f.natDegree + 2) ∧
                    (constructInvPerfAuxP f a M_amb k g' m1' b0).cost O ≤
                      C_rec * 2 ^ (E * b0.length) * X₀ ^ F :=
                  fun g' m1' hg' hm' => by
                    have h := ih f a M_amb g' m1' b0 hg' hm'
                    rwa [max_eq_left (by omega : 1 ≤ b0.length)] at h
                have hs2 := step2_body_wf_cost_uncond hO hA hKst hKs1 hKsym hKsep hKbfs hKsp
                  (le_rfl : _ ≤ C_s2) le_rfl le_rfl f a M_amb (constructInvPerfAuxP f a M_amb k)
                  b0 rest gGens m1Gens pts.length hrn h2B h2b hbr hBall hglen hmlen hrec_b0
                have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O =
                    (constructInvStep2BodyP f a M_amb (constructInvPerfAuxP f a M_amb k)
                      b0 rest gGens m1Gens).run O := by
                  dsimp only [constructInvPerfAuxP]
                  rw [dite_eq_right hbad, Prog.run_bind, dite_eq_right h2, Prog.run_bind]
                  have hmb' := hmb; dsimp only [mb] at hmb'; rw [hmb']; dsimp only; rw [hB0_eq]
                  dsimp only; rw [dite_eq_left hBok, Prog.run_bind, hbSurj]
                  simp only [↓reduceIte]
                have h_cost : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).cost O =
                    (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
                    ((findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O +
                    ((isSubgroupGenP (b0 :: rest).length
                      (gGens.map (blockPermOf (b0 :: rest)))
                      (m1Gens.map (blockPermOf (b0 :: rest)))).cost O +
                     (constructInvStep2BodyP f a M_amb (constructInvPerfAuxP f a M_amb k)
                       b0 rest gGens m1Gens).cost O)) := by
                  dsimp only [constructInvPerfAuxP]
                  rw [dite_eq_right hbad, prog_cost_bind_subst orbs _ _ rfl]
                  rw [dite_eq_right h2, prog_cost_bind_subst mb _ _ rfl]
                  rw [hmb]; dsimp only; rw [hB0_eq]
                  dsimp only; rw [dite_eq_left hBok, prog_cost_bind_subst true _ _ hbSurj]
                  rfl
                have hs2_loc : C_s2 * 2 ^ (E_s2 * pts.length) * X₀ ^ F_s2 ≤
                    C_s2 * 2 ^ (E * pts.length) * X₀ ^ F := by
                  have hEE : E_s2 ≤ E := le_max_left _ _
                  have hFF : F_s2 ≤ F := le_max_left _ _
                  have h2_E : 2 ^ (E_s2 * pts.length) ≤ 2 ^ (E * pts.length) :=
                    Nat.pow_le_pow_right (by decide) (by gcongr)
                  gcongr
                have hloc_sum : (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
                    (findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O +
                    (isSubgroupGenP (b0 :: rest).length (gGens.map (blockPermOf (b0 :: rest)))
                      (m1Gens.map (blockPermOf (b0 :: rest)))).cost O +
                    C_s2 * 2 ^ (E_s2 * pts.length) * X₀ ^ F_s2 ≤
                    C_loc * 2 ^ (E * pts.length) * X₀ ^ F := by
                  have hsum_c : (Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) + Ksub * 4 ^ Ksub + C_s2 ≤ C_loc := by
                    dsimp only [C_loc]; omega
                  calc _ ≤ (Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) * 2 ^ (E * pts.length) * X₀ ^ F +
                        (Ksub * 4 ^ Ksub) * 2 ^ (E * pts.length) * X₀ ^ F +
                        C_s2 * 2 ^ (E * pts.length) * X₀ ^ F :=
                        Nat.add_le_add (Nat.add_le_add hc_comb_mb hc_sub) hs2_loc
                    _ = ((Ko * 4 ^ Ko + Kmb * 4 ^ Kmb) + Ksub * 4 ^ Ksub + C_s2) *
                          2 ^ (E * pts.length) * X₀ ^ F := by ring
                    _ ≤ C_loc * 2 ^ (E * pts.length) * X₀ ^ F := by gcongr
                refine ⟨h_run ▸ hs2.1, h_run ▸ hs2.2.1,
                  h_run ▸ (by simpa [hmaxr] using hs2.2.2.1),
                  h_run ▸ (by simpa [hmaxr] using hs2.2.2.2.1), ?_⟩
                rw [h_cost]
                have hre : (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
                    ((findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O +
                    ((isSubgroupGenP (b0 :: rest).length
                      (gGens.map (blockPermOf (b0 :: rest)))
                      (m1Gens.map (blockPermOf (b0 :: rest)))).cost O +
                     (constructInvStep2BodyP f a M_amb (constructInvPerfAuxP f a M_amb k)
                       b0 rest gGens m1Gens).cost O)) ≤
                    ((computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
                     (findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O +
                     (isSubgroupGenP (b0 :: rest).length (gGens.map (blockPermOf (b0 :: rest)))
                       (m1Gens.map (blockPermOf (b0 :: rest)))).cost O +
                     C_s2 * 2 ^ (E_s2 * pts.length) * X₀ ^ F_s2) +
                    C_rec * 2 ^ (E * (pts.length - 1)) * X₀ ^ F :=
                  (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hs2.2.2.2.2 _) _) _).trans_eq
                    (by dsimp only [X₀]; ring)
                exact hre.trans (rec_cost_combine_le (by omega) hE1 rfl hloc_sum le_rfl)
            · have hm := slp_const0_meas f.natDegree M_amb (max pts.length 1) pts.length (le_max_right _ _)
              have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O = ⟨[.const 0]⟩ := by
                dsimp only [constructInvPerfAuxP]
                rw [dite_eq_right hbad, Prog.run_bind, dite_eq_right h2, Prog.run_bind]
                have hmb' := hmb; dsimp only [mb] at hmb'; rw [hmb']; dsimp only; rw [hB0_eq]
                dsimp only; rw [dite_eq_right hBok]; rfl
              have h_cost : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).cost O =
                  (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).cost O +
                  (findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).cost O := by
                dsimp only [constructInvPerfAuxP]
                rw [dite_eq_right hbad, prog_cost_bind_subst orbs _ _ rfl]
                rw [dite_eq_right h2, prog_cost_bind_subst mb _ _ rfl]
                rw [hmb]; dsimp only; rw [hB0_eq]; dsimp only; rw [dite_eq_right hBok]; simp
              have hsum_c : Ko * 4 ^ Ko + Kmb * 4 ^ Kmb ≤ C_rec := by dsimp only [C_rec, C_loc]; omega
              exact ⟨h_run ▸ hm.1, h_run ▸ hm.2.1, h_run ▸ hm.2.2.1, h_run ▸ hm.2.2.2,
                h_cost ▸ hc_comb_mb.trans (by gcongr)⟩

/-- Unconditional single-exponential cost bound for `constructInvSLPP`:
`(constructInvSLPP f a M hGens k1Gens pts).cost O ≤ K * 2 ^ (K * pts.length) * (M + hGens.length + k1Gens.length + inSize f a + 2) ^ K`,
with zero `GoodInput` or `PraegerSaxl1980` assumptions. -/
theorem cost_constructInvSLPP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (hGens k1Gens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)),
      (constructInvSLPP f a M hGens k1Gens pts).cost O ≤
        K * 2 ^ (K * pts.length) *
          (M + hGens.length + k1Gens.length + inSize f a + 2) ^ K := by
  obtain ⟨Ks1, hKs1⟩ := cost_constructInvStep1ReduceP hO
  obtain ⟨C_rec, E, F, _hE1, hAux⟩ := constructInvPerfAuxP_wf_cost hO hA
  obtain ⟨Ksym, hKsym⟩ := cost_symmetrizeSLPP hO hA
  let C : ℕ := max (Ks1 + C_rec + Ksym * 3000 ^ Ksym + 1)
    (max (Ks1 + E + 9 * F + 30 * Ksym + 18) (max Ks1 (max F (3 * Ksym))))
  refine ⟨C, fun f a M hGens k1Gens pts => ?_⟩
  let X := M + hGens.length + k1Gens.length + inSize f a + 2
  have hX1 : 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  by_cases hpts : pts.length < 5 ∨ f.natDegree < pts.length
  · have hc0 : (constructInvSLPP f a M hGens k1Gens pts).cost O = 0 := by
      simp [constructInvSLPP, hpts]
    rw [hc0]; exact Nat.zero_le _
  · have hr5 : 5 ≤ pts.length := by omega
    have hrn : pts.length ≤ f.natDegree := by omega
    have hmaxr : max pts.length 1 = pts.length := max_eq_left (by omega)
    have hn_X : f.natDegree ≤ X := (natDegree_le_inSize f a).trans (by omega)
    have hr_X : pts.length ≤ X := hrn.trans hn_X
    let M_amb := 6 ^ (3 * pts.length) * M
    let X₀ := M_amb + inSize f a + 2
    have hX0_1 : 1 ≤ X₀ := by omega
    have h6_8 : 6 ^ (3 * pts.length) ≤ 2 ^ (9 * pts.length) := by
      calc 6 ^ (3 * pts.length) ≤ 8 ^ (3 * pts.length) := Nat.pow_le_pow_left (by decide) (3 * pts.length)
        _ = (2 ^ 3) ^ (3 * pts.length) := by norm_num
        _ = 2 ^ (9 * pts.length) := by rw [← pow_mul]; ring_nf
    have hX0_X : X₀ ≤ 2 ^ (9 * pts.length) * X := by
      have h129 : 1 ≤ 2 ^ (9 * pts.length) := Nat.one_le_pow _ 2 (by decide)
      calc X₀ = 6 ^ (3 * pts.length) * M + (inSize f a + 2) := by ring
        _ ≤ 2 ^ (9 * pts.length) * M + 2 ^ (9 * pts.length) * (inSize f a + 2) :=
            Nat.add_le_add (Nat.mul_le_mul_right M h6_8) (Nat.le_mul_of_pos_left _ h129)
        _ = 2 ^ (9 * pts.length) * (M + (inSize f a + 2)) := by ring
        _ ≤ 2 ^ (9 * pts.length) * X := by gcongr; omega
    let red := (constructInvStep1ReduceP f.natDegree pts hGens k1Gens).run O
    have hred_lens := constructInvStep1ReduceP_lens_le O pts hGens k1Gens
    let w_p := (constructInvPerfAuxP f a M_amb pts.length red.gGens red.m1Gens pts).run O
    have haux := hAux pts.length f a M_amb red.gGens red.m1Gens pts hred_lens.1 hred_lens.2.1
    rw [hmaxr] at haux
    have hcost_eq : (constructInvSLPP f a M hGens k1Gens pts).cost O =
        (constructInvStep1ReduceP f.natDegree pts hGens k1Gens).cost O +
        ((constructInvPerfAuxP f a M_amb pts.length red.gGens red.m1Gens pts).cost O +
         (symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1).cost O) := by
      dsimp only [constructInvSLPP]
      rw [dite_eq_right hpts, prog_cost_bind_subst red _ _ rfl]
      rw [prog_cost_bind_subst w_p _ _ rfl]
    have hc1 : (constructInvStep1ReduceP f.natDegree pts hGens k1Gens).cost O ≤
        Ks1 * 2 ^ (C * pts.length) * X ^ C := by
      have hn_in := natDegree_le_inSize f a
      have harg : f.natDegree + hGens.length + k1Gens.length + 2 ≤ X := by dsimp only [X]; omega
      have hKsC : Ks1 ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h1 : (constructInvStep1ReduceP f.natDegree pts hGens k1Gens).cost O ≤
          Ks1 * 2 ^ (Ks1 * pts.length) * X ^ Ks1 :=
        (hKs1 f.natDegree pts hGens k1Gens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Ks1))
      exact h1.trans (by gcongr)
    have hc2 : (constructInvPerfAuxP f a M_amb pts.length red.gGens red.m1Gens pts).cost O ≤
        C_rec * 2 ^ (C * pts.length) * X ^ C := by
      have hpowF : X₀ ^ F ≤ 2 ^ (9 * F * pts.length) * X ^ F := by
        calc X₀ ^ F ≤ (2 ^ (9 * pts.length) * X) ^ F := Nat.pow_le_pow_left hX0_X F
          _ = 2 ^ (9 * pts.length * F) * X ^ F := by rw [mul_pow, ← pow_mul]
          _ = 2 ^ (9 * F * pts.length) * X ^ F := by ring_nf
      have hEF : E + 9 * F ≤ C :=
        le_trans (by omega : E + 9 * F ≤ Ks1 + E + 9 * F + 30 * Ksym + 18)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      have hFC : F ≤ C :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hpow2 : 2 ^ ((E + 9 * F) * pts.length) ≤ 2 ^ (C * pts.length) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right pts.length hEF)
      calc _ ≤ C_rec * 2 ^ (E * pts.length) * X₀ ^ F := haux.2.2.2.2
        _ ≤ C_rec * 2 ^ (E * pts.length) * (2 ^ (9 * F * pts.length) * X ^ F) := by gcongr
        _ = C_rec * 2 ^ ((E + 9 * F) * pts.length) * X ^ F := by
            rw [← mul_assoc, mul_assoc C_rec, ← pow_add, ← add_mul]
        _ ≤ C_rec * 2 ^ (C * pts.length) * X ^ C := by gcongr
    have hc3 : (symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1).cost O ≤
        (Ksym * 3000 ^ Ksym) * 2 ^ (C * pts.length) * X ^ C := by
      let P := 2 ^ (3 * pts.length) * X₀ ^ 3
      have h2_3r : 1 ≤ 2 ^ (3 * pts.length) := Nat.one_le_pow _ 2 (by decide)
      have h6_8' : 6 ^ pts.length ≤ 2 ^ (3 * pts.length) := by
        calc 6 ^ pts.length ≤ 8 ^ pts.length := Nat.pow_le_pow_left (by decide) pts.length
          _ = (2 ^ 3) ^ pts.length := by norm_num
          _ = 2 ^ (3 * pts.length) := by rw [← pow_mul]
      have hB_cb_X0 : 10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20 + 1 ≤ 20 * X₀ := by
        have hsz : Nat.size (M_amb + 2) ≤ M_amb + 2 := Nat.size_le.2 Nat.lt_two_pow_self
        have hn_in := natDegree_le_inSize f a
        dsimp only [X₀]; omega
      have hrX0 : pts.length ≤ X₀ := hrn.trans ((natDegree_le_inSize f a).trans (by omega))
      have hnX0 : f.natDegree + 2 ≤ X₀ := by have := natDegree_le_inSize f a; omega
      have hwg : w_p.gates.length ≤ 100 * 2 ^ (3 * pts.length) * X₀ ^ 2 := by
        calc w_p.gates.length ≤ 100 * pts.length * 6 ^ pts.length * (f.natDegree + 2) :=
              (Nat.le_add_right _ 3).trans haux.2.2.1
          _ ≤ 100 * X₀ * 2 ^ (3 * pts.length) * X₀ :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hrX0) h6_8') hnX0
          _ = 100 * 2 ^ (3 * pts.length) * X₀ ^ 2 := by ring
      have hwp_sz : w_p.size ≤ 2000 * P := by
        calc w_p.size ≤ w_p.gates.length * (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20 + 1) :=
              SLP.size_le_of_constBitsLe haux.2.1
          _ ≤ (100 * 2 ^ (3 * pts.length) * X₀ ^ 2) * (20 * X₀) := Nat.mul_le_mul hwg hB_cb_X0
          _ = 2000 * P := by dsimp only [P]; ring
      have hwp_dg : w_p.deg ≤ 100 * P := by
        have h1 : w_p.deg ≤ 100 * 2 ^ (3 * pts.length) * X₀ ^ 2 := by
          calc w_p.deg ≤ 100 * pts.length * 6 ^ pts.length * (f.natDegree + 2) := haux.2.2.2.1
            _ ≤ 100 * X₀ * 2 ^ (3 * pts.length) * X₀ :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hrX0) h6_8') hnX0
            _ = 100 * 2 ^ (3 * pts.length) * X₀ ^ 2 := by ring
        exact h1.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX0_1 (by decide : 2 ≤ 3))).trans_eq
          (by dsimp only [P]; ring))
      have hX0_P : X₀ ≤ P := by
        calc X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX0_1 (by decide : 3 ≠ 0)
          _ = 1 * X₀ ^ 3 := by ring
          _ ≤ P := Nat.mul_le_mul_right _ h2_3r
      have hkts_P : red.ts_K1M1.length ≤ P := by
        have h1 : red.ts_K1M1.length ≤ 6 ^ (pts.length - 1) :=
          hred_lens.2.2.1.trans (le_of_eq (max_eq_left (Nat.one_le_pow _ _ (by decide))))
        have h2 : 6 ^ (pts.length - 1) ≤ 2 ^ (3 * pts.length) :=
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le pts.length 1)).trans h6_8'
        exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hX0_1))
      have hkhk_P : red.ts_HK1.length ≤ P := by
        have h1 : red.ts_HK1.length ≤ pts.length :=
          hred_lens.2.2.2.trans (le_of_eq (max_eq_left (by omega)))
        exact (h1.trans hrX0).trans hX0_P
      have harg : M_amb + w_p.size + w_p.deg + red.ts_K1M1.length + red.ts_HK1.length +
          inSize f a + 2 ≤ 3000 * P :=
        add7_le_3000P hX0_P hwp_sz hwp_dg hkts_P hkhk_P
      have hsym := (hKsym f a M_amb w_p haux.1 red.ts_K1M1 red.ts_HK1).trans
        (Nat.mul_le_mul_left Ksym (Nat.pow_le_pow_left harg Ksym))
      rw [mul_pow] at hsym
      have hPX : P ^ Ksym ≤ 2 ^ (30 * Ksym * pts.length) * X ^ (3 * Ksym) := by
        have hX03 : X₀ ^ (3 * Ksym) ≤ 2 ^ (27 * Ksym * pts.length) * X ^ (3 * Ksym) := by
          calc X₀ ^ (3 * Ksym) ≤ (2 ^ (9 * pts.length) * X) ^ (3 * Ksym) := Nat.pow_le_pow_left hX0_X _
            _ = 2 ^ (9 * pts.length * (3 * Ksym)) * X ^ (3 * Ksym) := by rw [mul_pow, ← pow_mul]
            _ = 2 ^ (27 * Ksym * pts.length) * X ^ (3 * Ksym) := by ring_nf
        dsimp only [P]; rw [mul_pow, ← pow_mul, ← pow_mul]
        calc 2 ^ (3 * pts.length * Ksym) * X₀ ^ (3 * Ksym)
            ≤ 2 ^ (3 * pts.length * Ksym) *
                (2 ^ (27 * Ksym * pts.length) * X ^ (3 * Ksym)) := by gcongr
          _ = 2 ^ (30 * Ksym * pts.length) * X ^ (3 * Ksym) := by
              rw [← mul_assoc, ← pow_add,
                show 3 * pts.length * Ksym + 27 * Ksym * pts.length = 30 * Ksym * pts.length by ring]
      have h30C : 30 * Ksym ≤ C :=
        le_trans (by omega : 30 * Ksym ≤ Ks1 + E + 9 * F + 30 * Ksym + 18)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      have h3KC : 3 * Ksym ≤ C :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      have h2_30C : 2 ^ (30 * Ksym * pts.length) ≤ 2 ^ (C * pts.length) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right pts.length h30C)
      calc _ ≤ Ksym * (3000 ^ Ksym * P ^ Ksym) := hsym
        _ ≤ Ksym * (3000 ^ Ksym * (2 ^ (30 * Ksym * pts.length) * X ^ (3 * Ksym))) := by gcongr
        _ = (Ksym * 3000 ^ Ksym) * 2 ^ (30 * Ksym * pts.length) * X ^ (3 * Ksym) := by ring
        _ ≤ (Ksym * 3000 ^ Ksym) * 2 ^ (C * pts.length) * X ^ C := by gcongr
    have hsumC : Ks1 + C_rec + Ksym * 3000 ^ Ksym ≤ C := by
      have : Ks1 + C_rec + Ksym * 3000 ^ Ksym + 1 ≤ C := le_max_left _ _
      omega
    rw [hcost_eq]
    calc _ ≤ Ks1 * 2 ^ (C * pts.length) * X ^ C + (C_rec * 2 ^ (C * pts.length) * X ^ C +
            (Ksym * 3000 ^ Ksym) * 2 ^ (C * pts.length) * X ^ C) := Nat.add_le_add hc1 (Nat.add_le_add hc2 hc3)
      _ = (Ks1 + C_rec + Ksym * 3000 ^ Ksym) * 2 ^ (C * pts.length) * X ^ C := by ring
      _ ≤ C * 2 ^ (C * pts.length) * X ^ C := by gcongr

end UnconditionalCost

/-! ## 2. Correctness for `constructInvPerfAuxP` and `constructInvSLPP` (Theorem 2.2) -/

section Correctness

/-- Exact correctness theorem for the fueled recursive engine `constructInvPerfAuxP`:
given `GoodInput f a ℓ`, `ConstructInvPerfInput f ℓ M_amb m gGens m1Gens pts`, and `pts.length ≤ fuel`,
outputs an invariant satisfying `ConstructInvSpecOut 6 f ℓ M_amb gGens m1Gens pts`. -/
theorem constructInvPerfAuxP_spec {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980) :
    ∀ (fuel : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb m : ℕ)
      (gGens m1Gens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)),
      GoodInput f a ℓ →
      ConstructInvPerfInput f ℓ M_amb m gGens m1Gens pts →
      pts.length ≤ fuel →
      ConstructInvSpecOut 6 f ℓ M_amb gGens m1Gens pts
        ((constructInvPerfAuxP f a M_amb fuel gGens m1Gens pts).run O) := by
  obtain ⟨Kprim, hKprim⟩ := cost_constructInvPrimLeafP hO hA
  obtain ⟨Ksub, hKsub⟩ := cost_isSubgroupGenP hO
  obtain ⟨C_rec, E, F, _hE1, hAuxCost⟩ := constructInvPerfAuxP_wf_cost hO hA
  obtain ⟨C_s2, E_s2, F_s2, hS2⟩ := constructInvStep2Branch_spec hO hA hPS
  intro fuel
  induction fuel with
  | zero =>
    intro f a ℓ M_amb m gGens m1Gens pts _ hIn hfuel
    obtain ⟨hr5, _, _⟩ := constructInvPerfInput_n_pos hIn
    omega
  | succ k ih =>
    intro f a ℓ M_amb m gGens m1Gens pts hg hIn hfuel
    obtain ⟨hr5, hrn, hn0⟩ := constructInvPerfInput_n_pos hIn
    have hIn0 := hIn
    obtain ⟨hnd, hm5, hm_r, hglen, hmlen, hGGal, hM₁G, hM₁_idx, hGpts, hM₁_mul,
      M, hMM₁, hM_norm, hKer, φ, hφ_surj, hφ_ker⟩ := hIn0
    have hpts_ne : pts ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hbad : ¬ (pts.length < 5 ∨ f.natDegree < pts.length ∨
        f.natDegree * f.natDegree < gGens.length ∨ f.natDegree * f.natDegree < m1Gens.length) := by omega
    let orbs := (computeOrbitsP pts.length (gGens.map (restrictPerm pts))).run O
    have horb_sp := computeOrbitsP_spec O (by omega : 1 ≤ pts.length) (gGens.map (restrictPerm pts))
    by_cases h2 : 2 ≤ orbs.length
    · let oPts := (constructInvSelectOrbitP f.natDegree pts orbs gGens m1Gens).run O
      have ho := constructInvSelectOrbitP_spec O hm5 hnd hpts_ne hMM₁ hM₁G hM₁_idx hGpts hKer
        hM_norm φ hφ_surj hφ_ker horb_sp.1 h2 horb_sp.2.1 horb_sp.2.2.1 horb_sp.2.2.2.1
      have hlt : oPts.length < pts.length := ho.2.2.1
      have hIn' : ConstructInvPerfInput f ℓ M_amb m gGens m1Gens oPts := by
        refine ⟨ho.2.1, hm5, ho.2.2.2.1, hglen, hmlen, hGGal, hM₁G, hM₁_idx, ho.2.2.2.2.2.1, ?_,
          M, hMM₁, hM_norm, ho.2.2.2.2.2.2.2, φ, hφ_surj, hφ_ker⟩
        have h6le : 6 ^ (2 * oPts.length) ≤ 6 ^ (2 * pts.length) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact (Nat.mul_le_mul_left _ h6le).trans hM₁_mul
      have hres := ih f a ℓ M_amb m gGens m1Gens oPts hg hIn' (by omega)
      have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O =
          (constructInvPerfAuxP f a M_amb k gGens m1Gens oPts).run O := by
        dsimp only [constructInvPerfAuxP]
        rw [dite_eq_right hbad, Prog.run_bind, dite_eq_left h2, Prog.run_bind, dite_eq_left hlt]
      rw [h_run]
      refine ⟨hres.1, SLP.varsIn_mono ho.2.2.2.2.1 hres.2.1, hres.2.2.1, ?_, ?_, hres.2.2.2.2.2⟩
      · have h6 : oPts.length * 6 ^ oPts.length ≤ pts.length * 6 ^ pts.length :=
          Nat.mul_le_mul hlt.le (Nat.pow_le_pow_right (by decide) hlt.le)
        exact hres.2.2.2.1.trans (by gcongr)
      · have h6 : oPts.length * 6 ^ oPts.length ≤ pts.length * 6 ^ pts.length :=
          Nat.mul_le_mul hlt.le (Nat.pow_le_pow_right (by decide) hlt.le)
        exact hres.2.2.2.2.1.trans (by gcongr)
    · have htrans := transitive_of_orbits_lt_two horb_sp.1 horb_sp.2.1 horb_sp.2.2.2.1 h2
      have hmb_sp := findMaximalBlocksP_spec O (by omega : 2 ≤ pts.length) htrans
      let mb := (findMaximalBlocksP pts.length (gGens.map (restrictPerm pts))).run O
      cases hmb : mb with
      | none =>
        have hmb' := hmb; dsimp only [mb] at hmb'; rw [hmb'] at hmb_sp
        let B := pts.map fun x => [x]
        have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O =
            (constructInvPrimLeafP f a M_amb B gGens
              (gGens.map (blockPermOf B)) (m1Gens.map (blockPermOf B))).run O := by
          dsimp only [constructInvPerfAuxP]
          rw [dite_eq_right hbad, Prog.run_bind, dite_eq_right h2, Prog.run_bind, hmb']
        rw [h_run]
        exact (constructInvLeafBranch_mb_none hO hA hPS hKprim hg hIn hmb_sp).1
      | some B0 =>
        have hmb' := hmb; dsimp only [mb] at hmb'; rw [hmb'] at hmb_sp
        have hlift := isPtsBlockSystem_lift hpts_ne hnd hGpts rfl hmb_sp.1 hmb_sp.2.1
          hmb_sp.2.2.1 hmb_sp.2.2.2.1 hmb_sp.2.2.2.2 htrans
        obtain ⟨hIs, h2B, hB_lt, ⟨b0, rest, hB_eq, h2b, hbr, hBi⟩, hBall, hPrimB, _⟩ := hlift
        have hB_all : ((b0 :: rest).all fun b => decide (b.length ≤ pts.length)) = true := by
          rw [List.all_eq_true]
          intro b hb
          rw [decide_eq_true_eq]
          rcases List.mem_iff_getElem.1 hb with ⟨i, hi, rfl⟩
          have hb_len : (b0 :: rest)[i].length = b0.length := by
            have h := hBi ⟨i, hB_eq.symm ▸ hi⟩
            simp only [hB_eq] at h
            simpa using h
          rw [hb_len]
          nlinarith only [h2B, hbr, hB_eq]
        have hBok : 2 ≤ (b0 :: rest).length ∧ (b0 :: rest).length < pts.length ∧ 2 ≤ b0.length ∧
            b0.length * (b0 :: rest).length = pts.length ∧
            ((b0 :: rest).all fun b => decide (b.length ≤ pts.length)) = true :=
          ⟨hB_eq ▸ h2B, hB_eq ▸ hB_lt, h2b, hB_eq ▸ hbr, hB_all⟩
        have htransB : ∀ i j : Fin (b0 :: rest).length,
            ∃ g ∈ genGroup gGens, blockPermOf (b0 :: rest) g i = j :=
          blockPerm_transitive_of_onPts hnd (hB_eq ▸ hIs) hGpts rfl htrans
        cases hbSurj : (isSubgroupGenP (b0 :: rest).length
            (gGens.map (blockPermOf (b0 :: rest))) (m1Gens.map (blockPermOf (b0 :: rest)))).run O with
        | false =>
          have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O =
              (constructInvPrimLeafP f a M_amb (b0 :: rest) gGens
                (gGens.map (blockPermOf (b0 :: rest)))
                (m1Gens.map (blockPermOf (b0 :: rest)))).run O := by
            dsimp only [constructInvPerfAuxP]
            rw [dite_eq_right hbad, Prog.run_bind, dite_eq_right h2, Prog.run_bind, hmb']
            dsimp only; rw [hB_eq]; dsimp only
            rw [dite_eq_left hBok, Prog.run_bind, hbSurj]
            simp only [Bool.false_eq_true, ↓reduceIte]
          rw [h_run]
          exact (constructInvLeafBranch_kblk_le hO hA hPS hKprim hKsub hg hIn
            (hB_eq ▸ hIs) (hB_eq ▸ h2B) (hB_eq ▸ hB_lt) (fun b hb => hBall b (hB_eq ▸ hb))
            (hB_eq ▸ hPrimB) hbSurj).1
        | true =>
          have h_run : (constructInvPerfAuxP f a M_amb (k + 1) gGens m1Gens pts).run O =
              (constructInvStep2BodyP f a M_amb (constructInvPerfAuxP f a M_amb k)
                b0 rest gGens m1Gens).run O := by
            dsimp only [constructInvPerfAuxP]
            rw [dite_eq_right hbad, Prog.run_bind, dite_eq_right h2, Prog.run_bind, hmb']
            dsimp only; rw [hB_eq]; dsimp only
            rw [dite_eq_left hBok, Prog.run_bind, hbSurj]
            simp only [↓reduceIte]
          rw [h_run]
          have hrec : ∀ (g' m1' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
              pts'.length < pts.length →
              ConstructInvPerfInput f ℓ M_amb m g' m1' pts' →
              ConstructInvSpecOut 6 f ℓ M_amb g' m1' pts'
                ((constructInvPerfAuxP f a M_amb k g' m1' pts').run O) ∧
              (constructInvPerfAuxP f a M_amb k g' m1' pts').cost O ≤
                C_rec * 2 ^ (E * pts'.length) * (M_amb + inSize f a + 2) ^ F := by
            intro g' m1' pts' hpts_lt hIn'
            exact ⟨ih f a ℓ M_amb m g' m1' pts' hg hIn' (by omega),
              (hAuxCost k f a M_amb g' m1' pts' hIn'.2.2.2.1 hIn'.2.2.2.2.1).2.2.2.2⟩
          exact (hS2 C_rec E F f a ℓ M_amb m (constructInvPerfAuxP f a M_amb k)
            pts b0 rest gGens m1Gens (by omega) hg hIn (hB_eq ▸ hIs) (hB_eq ▸ h2B) h2b
            (hB_eq ▸ hbr) (fun b hb => hBall b (hB_eq ▸ hb)) htransB hbSurj hrec).1

/-- Full Theorem 2.2 correctness for `constructInvSLPP`: given `H = ⟨hGens⟩ ≤ Gal(f)` acting on
`pts` with `[H : K₁] = m ≥ 5`, `H / Core_H(K₁) ≅ A_m` or `S_m`, `[Gal(f) : K₁] ≤ M`, and `φ : H →* S_m`
onto `≥ A_m`, returns an SLP `z` with `ConstructInvSpecOut 36 f ℓ (6 ^ (3 * pts.length) * M) hGens k1Gens pts z`,
so in particular `Stab_H(z) = K₁`. -/
theorem constructInvSLPP_spec {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M m : ℕ}
    (hg : GoodInput f a ℓ) (hm : 5 ≤ m) (pts : List (Fin f.natDegree)) (hnd : pts.Nodup)
    (hGens k1Gens : List (Perm (Fin f.natDegree)))
    (hHGal : genGroup hGens ≤ GalLab f ℓ)
    (hK₁H : genGroup k1Gens ≤ genGroup hGens)
    (hK₁_idx : (genGroup k1Gens).relIndex (genGroup hGens) = m)
    (hK₁_gal : (genGroup k1Gens).relIndex (GalLab f ℓ) ≤ M)
    (hH_pts : ∀ h ∈ genGroup hGens, ∀ x ∈ pts, h x ∈ pts)
    (hKer : genGroup hGens ⊓ fixKer (.star pts) ≤ genGroup k1Gens)
    (φ : genGroup hGens →* Perm (Fin m))
    (hAlt : alternatingGroup (Fin m) ≤ φ.range)
    (hφ_ker : φ.ker.map (genGroup hGens).subtype ≤ genGroup k1Gens) :
    ConstructInvSpecOut 36 f ℓ (6 ^ (3 * pts.length) * M) hGens k1Gens pts
      ((constructInvSLPP f a M hGens k1Gens pts).run O) := by
  have hsp := constructInvStep1ReduceP_spec O hPS hm pts hnd hGens k1Gens
    hK₁H hK₁_idx hH_pts hKer φ hAlt hφ_ker
  obtain ⟨hm_r, hg_len, hm1_len, hGH, _hGnorm, _hGidx, _hHKer, hGKer, hM₁eq, hMM₁,
    hMnorm, hM₁_idx, ⟨φ_G, hφG_surj, hφG_ker⟩, htr_KM, hlen_KM, htr_AK, hhead_AK, hlen_AK⟩ := hsp
  have hr5 : 5 ≤ pts.length := hm.trans hm_r
  have hrn : pts.length ≤ f.natDegree := by simpa [Fintype.card_fin] using hnd.length_le_card
  have hpts_ok : ¬ (pts.length < 5 ∨ f.natDegree < pts.length) := by omega
  let red := (constructInvStep1ReduceP f.natDegree pts hGens k1Gens).run O
  let M_amb := 6 ^ (3 * pts.length) * M
  have hM₁_K₁ : genGroup red.m1Gens ≤ genGroup k1Gens := by rw [hM₁eq]; exact inf_le_right
  have hM₁_rel_K₁ : (genGroup red.m1Gens).relIndex (genGroup k1Gens) ≤ 6 ^ pts.length := by
    have h1 := relIndex_le_length_of_isLeftTransversal hM₁_K₁ htr_KM
    exact h1.trans (hlen_KM.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1)))
  have hM₁_gal_mul : (genGroup red.m1Gens).relIndex (GalLab f ℓ) * 6 ^ (2 * pts.length) ≤ M_amb := by
    have hK₁_gal_sub : genGroup k1Gens ≤ GalLab f ℓ := hK₁H.trans hHGal
    have hmul := Subgroup.relIndex_mul_relIndex (genGroup red.m1Gens) (genGroup k1Gens) (GalLab f ℓ)
      hM₁_K₁ hK₁_gal_sub
    have hM₁_gal : (genGroup red.m1Gens).relIndex (GalLab f ℓ) ≤ 6 ^ pts.length * M := by
      rw [← hmul]; exact Nat.mul_le_mul hM₁_rel_K₁ hK₁_gal
    calc (genGroup red.m1Gens).relIndex (GalLab f ℓ) * 6 ^ (2 * pts.length)
        ≤ (6 ^ pts.length * M) * 6 ^ (2 * pts.length) := Nat.mul_le_mul_right _ hM₁_gal
      _ = (6 ^ pts.length * 6 ^ (2 * pts.length)) * M := by ring
      _ = 6 ^ (pts.length + 2 * pts.length) * M := by rw [← pow_add]
      _ = M_amb := by dsimp [M_amb]; ring_nf
  have hIn : ConstructInvPerfInput f ℓ M_amb m red.gGens red.m1Gens pts :=
    ⟨hnd, hm, hm_r, hg_len, hm1_len, hGH.trans hHGal, hM₁eq ▸ inf_le_left, hM₁_idx,
      fun g hg x hx => hH_pts g (hGH hg) x hx, hM₁_gal_mul,
      genGroup red.gGens ⊓ φ.ker.map (genGroup hGens).subtype,
      hMM₁, hMnorm, hGKer, φ_G, hφG_surj, hφG_ker⟩
  have hwp_out := constructInvPerfAuxP_spec hO hA hPS pts.length f a ℓ M_amb m
    red.gGens red.m1Gens pts hg hIn le_rfl
  let w_p := (constructInvPerfAuxP f a M_amb pts.length red.gGens red.m1Gens pts).run O
  have hM₁_fix : ∀ w ∈ genGroup red.m1Gens, slpVal ℓ (w_p.relabel (⇑w)) = slpVal ℓ w_p := fun w hw =>
    (hwp_out.2.2.2.2.2 w (hM₁eq ▸ hw).1).2 hw
  have hStab_le : ∀ h ∈ genGroup hGens, slpVal ℓ (w_p.relabel (⇑h)) = slpVal ℓ w_p → h ∈ genGroup k1Gens :=
    constructInvStep1ReduceP_stab_le O hPS ℓ hm pts hnd hGens k1Gens hHGal hK₁H hK₁_idx
      hH_pts hKer φ hAlt hφ_ker w_p hwp_out.2.2.2.2.2
  have hK₁_idx_M : (genGroup k1Gens).relIndex (GalLab f ℓ) ≤ M_amb + 1 := by
    have h1 : 1 ≤ 6 ^ (3 * pts.length) := Nat.one_le_pow _ 6 (by decide)
    calc _ ≤ M := hK₁_gal
      _ = 1 * M := (one_mul M).symm
      _ ≤ M_amb := Nat.mul_le_mul_right M h1
      _ ≤ M_amb + 1 := Nat.le_succ _
  have hsym := symmetrizeSLPP_normStab_spec hO hg hHGal hK₁H hM₁_K₁ hK₁_idx_M htr_KM htr_AK hhead_AK
    hwp_out.1 hM₁_fix hStab_le
  have h_run : (constructInvSLPP f a M hGens k1Gens pts).run O =
      (symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1).run O := by
    simp [constructInvSLPP, hpts_ok, red, M_amb, w_p]
  have hvars : ((symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1).run O).VarsIn pts :=
    symmetrizeSLPP_varsIn O hwp_out.2.1 fun c hc x hx => hH_pts c (hK₁H (htr_KM.1 c hc)) x hx
  have hbit : bitLen ((red.ts_K1M1.length * red.ts_HK1.tail.length : ℕ) : ℤ) ≤
      10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20 := by
    have htail : red.ts_HK1.tail.length ≤ pts.length := by
      have : red.ts_HK1.tail.length ≤ red.ts_HK1.length := by
        simp only [List.length_tail]; exact Nat.sub_le _ 1
      exact this.trans (hlen_AK.trans (le_of_eq (max_eq_left (by omega))))
    exact bits_Mamb_le_of_step1 hrn hlen_KM htail
  have hmeas := constructInv_step1_meas_le hr5 hlen_KM hwp_out.2.2.2.1 hwp_out.2.2.2.2.1
  rw [h_run]
  refine ⟨hsym.1, hvars, hsym.2.2.2.1 (by omega) hbit hwp_out.2.2.1, ?_, ?_, hsym.2.2.2.2⟩
  · rw [hsym.2.1]; exact hmeas.1
  · exact hsym.2.2.1.trans hmeas.2

end Correctness

end GaloisGroups.E2E.Primitive

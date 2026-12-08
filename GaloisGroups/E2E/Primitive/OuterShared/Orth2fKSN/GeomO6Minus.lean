/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO4mThreePt

/-!
# Genuine `O⁻_6(2^f)` Base-Case Non-Vanishing for `mProjKSNMatrix`

Proves Theorem 1.4 (`M4_Attack_O6m_and_Clifford2m.md`) directly for the concrete `mProjKSNMatrix`
on any `ValidOrth2fGeomInput inp` with `inp.m₀ = 3` and `inp.ε = -1`:
1. Block decomposition of `mProjKSNMatrix` at `m₀ = 3, ε = -1` into `(q⁴) ⊕ (q² + 1)` with `A₀`
   invertible (`thm32_ker_Mproj_1SOut`, `vSubspace_o4m_eq_bot`).
2. Exact vanishing `E₀ = 0`, `D'(e_{vᵢ}) = 0`, and `D'(y_{S'})` rank `q²` (`o4m_three_point_rank_q2`).
3. `g₀`-equivariance Schur symmetry (`o6m_g0_schur_symmetry`), Artin–Schreier pullback
   (`o6m_pullback_exact`), finite-difference `(s₁, s₂) ∈ {0, 1}²`, and bounded integer witness
   non-vanishing via `o6m_nonvanishing_bounded_t`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section Part2_HelpersAndBasis

lemma polyEvalC_eq_sum_fin : ∀ (l : List ℤ) (r : ℕ), l.length ≤ r → ∀ (α : ℂ),
    (∑ m : Fin r, ((l.getD m.1 0 : ℤ) : ℂ) * α ^ m.1) =
      polyEvalC (l.map fun z : ℤ => (z : ℚ)) α
  | [], r, _, α => by
    simp [polyEvalC]
  | c :: t, 0, hl, _ => by
    simp at hl
  | c :: t, r + 1, hl, α => by
    rw [Fin.sum_univ_succ, List.map_cons, polyEvalC_cons]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, Rat.cast_intCast]
    have htail : (∑ m : Fin r, ((t.getD m.1 0 : ℤ) : ℂ) * α ^ (m.1 + 1)) =
        α * ∑ m : Fin r, ((t.getD m.1 0 : ℤ) : ℂ) * α ^ m.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ']
      ring
    rw [htail, polyEvalC_eq_sum_fin t r (Nat.succ_le_succ_iff.1 hl) α]

/-- Given two matrices `A, A'` whose rows are linearly independent and lie in the same `D`-dimensional
subspace `U` (which `A` spans), returns an invertible `L : Matrix (Fin D) (Fin D) ℂ` with
`A' = L * A`. -/
lemma exists_basis_change_of_span_eq {D M : ℕ} {U : Submodule ℂ (Fin M → ℂ)}
    {A A' : Matrix (Fin D) (Fin M) ℂ}
    (hA_ind : LinearIndependent ℂ (fun i => A i))
    (hA_span : Submodule.span ℂ (Set.range (fun i => A i)) = U)
    (hA'_ind : LinearIndependent ℂ (fun i => A' i)) (hA'_mem : ∀ i, A' i ∈ U) :
    ∃ L : Matrix (Fin D) (Fin D) ℂ, L.det ≠ 0 ∧ A' = L * A := by
  have hfinU : Module.finrank ℂ U = D := by
    rw [← hA_span, finrank_span_eq_card hA_ind, Fintype.card_fin]
  let b : Module.Basis (Fin D) ℂ U :=
    Module.Basis.mk (v := fun i => (⟨A i, hA_span ▸ Submodule.subset_span ⟨i, rfl⟩⟩ : U))
      (LinearIndependent.of_comp U.subtype hA_ind)
      (by
        rw [top_le_iff, Submodule.eq_top_iff']
        intro ⟨v, hv⟩
        have hv' : v ∈ Submodule.span ℂ (Set.range (fun i => A i)) := hA_span ▸ hv
        rw [Submodule.mem_span_range_iff_exists_fun] at hv'
        obtain ⟨c, hc⟩ := hv'
        have hsum : (∑ i : Fin D, c i • (⟨A i, hA_span ▸ Submodule.subset_span ⟨i, rfl⟩⟩ : U)) =
            ⟨v, hv⟩ := Subtype.ext (by simpa using hc)
        rw [← hsum]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hb'_indU : LinearIndependent ℂ (fun i => (⟨A' i, hA'_mem i⟩ : U)) :=
    LinearIndependent.of_comp U.subtype hA'_ind
  have hA'_span : Submodule.span ℂ (Set.range fun i => (⟨A' i, hA'_mem i⟩ : U)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hb'_indU, Fintype.card_fin, hfinU])
  let b' : Module.Basis (Fin D) ℂ U := Module.Basis.mk hb'_indU (le_of_eq hA'_span.symm)
  let L : Matrix (Fin D) (Fin D) ℂ := fun i j => b.repr ⟨A' i, hA'_mem i⟩ j
  let Linv : Matrix (Fin D) (Fin D) ℂ := fun i j => b'.repr ⟨A i, hA_span ▸ Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hmul_row : A' = L * A := by
    ext i k
    have hrep := b.sum_repr ⟨A' i, hA'_mem i⟩
    have hvec := congrArg (fun x : U => x.1 k) hrep
    rw [Matrix.mul_apply]
    dsimp only [L]
    simpa [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hvec.symm
  have hA_eq_row : A = Linv * A' := by
    ext i k
    have hrep := b'.sum_repr ⟨A i, hA_span ▸ Submodule.subset_span ⟨i, rfl⟩⟩
    have hvec := congrArg (fun x : U => x.1 k) hrep
    rw [Matrix.mul_apply]
    dsimp only [Linv]
    simpa [b', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hvec.symm
  have hLL : L * Linv = 1 := by
    have hA'_mul : (L * Linv) * A' = A' := by
      rw [Matrix.mul_assoc, ← hA_eq_row, ← hmul_row]
    ext i j
    have hrow : ∑ k : Fin D, (L * Linv) i k • A' k = A' i := by
      ext m
      have h1 := congrFun (congrFun hA'_mul i) m
      simpa [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    have huniq := Fintype.linearIndependent_iff.1 hA'_ind
      (fun k => (L * Linv) i k - (1 : Matrix (Fin D) (Fin D) ℂ) i k) (by
        simp only [sub_smul, Finset.sum_sub_distrib, hrow]
        have hsub : (∑ x : Fin D, (1 : Matrix (Fin D) (Fin D) ℂ) i x • A' x) = A' i := by
          rw [Finset.sum_eq_single i
            (fun x _ hx => by simp [Matrix.one_apply, hx.symm])
            (fun h => absurd (Finset.mem_univ i) h)]
          simp [Matrix.one_apply]
        rw [hsub, sub_self])
    exact sub_eq_zero.1 (huniq j)
  have hdet : L.det * Linv.det = 1 := by rw [← Matrix.det_mul, hLL, Matrix.det_one]
  exact ⟨L, left_ne_zero_of_mul_eq_one hdet, hmul_row⟩

/-- Extends a linearly independent `m`-tuple in an `(n + m)`-dimensional subspace `U` to an
`(n + m)`-tuple spanning `U` by induction on `n`. -/
lemma extend_indep_to_basis : ∀ {n m M : ℕ} {U : Submodule ℂ (Fin M → ℂ)},
    Module.finrank ℂ U = n + m →
    ∀ {b_bot : Fin m → (Fin M → ℂ)}, (∀ j, b_bot j ∈ U) →
    LinearIndependent ℂ b_bot →
    ∃ b_top : Fin n → (Fin M → ℂ),
      (∀ i, b_top i ∈ U) ∧ LinearIndependent ℂ (Sum.elim b_top b_bot)
  | 0, m, M, U, hdim, b_bot, hb_mem, hb_ind => by
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add] at hg
    have hg' := Fintype.linearIndependent_iff.1 hb_ind (fun j => g (.inr j)) hg
    intro k
    rcases k with i | j
    · exact Fin.elim0 i
    · exact hg' j
  | n + 1, m, M, U, hdim, b_bot, hb_mem, hb_ind => by
    have hex : ∃ w ∈ U, w ∉ Submodule.span ℂ (Set.range b_bot) := by
      by_contra h
      push_neg at h
      have hrank := Submodule.finrank_mono (show U ≤ Submodule.span ℂ (Set.range b_bot) from h)
      rw [finrank_span_eq_card hb_ind, Fintype.card_fin, hdim] at hrank
      omega
    obtain ⟨w, hwU, hw_not⟩ := hex
    let b_bot' : Fin (m + 1) → (Fin M → ℂ) := Fin.cons w b_bot
    have hb_mem' : ∀ j : Fin (m + 1), b_bot' j ∈ U := Fin.cases hwU hb_mem
    have hb_ind' : LinearIndependent ℂ b_bot' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      have hc0 : c 0 = 0 := by
        by_contra hc0
        have hw_span : w = -(c 0)⁻¹ • ∑ j : Fin m, c j.succ • b_bot j := by
          have h1 : c 0 • w = -(∑ j : Fin m, c j.succ • b_bot j) :=
            eq_neg_of_add_eq_zero_left hc
          calc w = (c 0)⁻¹ • (c 0 • w) := by
                rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
            _ = -(c 0)⁻¹ • ∑ j : Fin m, c j.succ • b_bot j := by
                rw [h1, smul_neg, neg_smul]
        exact hw_not (hw_span ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
      rw [hc0, zero_smul, zero_add] at hc
      have htail := Fintype.linearIndependent_iff.1 hb_ind (fun j => c j.succ) hc
      exact Fin.cases hc0 htail
    have hdim' : Module.finrank ℂ U = n + (m + 1) := by omega
    obtain ⟨b_top', htop_mem', h_ind'⟩ :=
      extend_indep_to_basis (n := n) (m := m + 1) hdim' hb_mem' hb_ind'
    refine ⟨Fin.cons w b_top', Fin.cases hwU htop_mem', ?_⟩
    let e : (Fin (n + 1) ⊕ Fin m) ≃ (Fin n ⊕ Fin (m + 1)) :=
      { toFun := Sum.elim (Fin.cases (.inr 0) fun i => .inl i) (fun j => .inr j.succ)
        invFun := Sum.elim (fun i => .inl i.succ) (Fin.cases (.inl 0) fun j => .inr j)
        left_inv := fun k => by
          rcases k with i | j
          · refine Fin.cases rfl (fun _ => rfl) i
          · rfl
        right_inv := fun k => by
          rcases k with i | j
          · rfl
          · refine Fin.cases rfl (fun _ => rfl) j }
    have hcomp : Sum.elim (Fin.cons w b_top') b_bot = (Sum.elim b_top' b_bot') ∘ e := by
      funext k
      rcases k with i | j
      · refine Fin.cases rfl (fun _ => rfl) i
      · rfl
    rw [hcomp]
    exact h_ind'.comp e e.injective

section GeomO6MinusSetup

variable {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
  [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
  [CharP (F2qCarrier inp.ops) 2]
include hv hF

lemma ksnTransvAct_invol (w : Fin (enumN1Vecs inp.ops inp.qMat).length) (s : Fin inp.sReps.length) :
    HypSplitData.ksnTransvAct inp w (HypSplitData.ksnTransvAct inp w s) = s := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hwQ : qs.Q (n1VecAt inp w) = 1 := (n1Equiv hv.toValidOrth2fQuad hF w).2
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  have hwQ1 : evalQuadF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w] = inp.ops.one :=
    (mem_enumN1Vecs_iff inp.ops hq_pos).1 (List.getElem_mem w.2)
  have hstep : ∀ s₀ : Fin inp.sReps.length, ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧
      sVecAt inp (HypSplitData.ksnTransvAct inp w s₀) =
        c • qs.transv (n1VecAt inp w) hwQ (sVecAt inp s₀) := fun s₀ => by
    obtain ⟨c, hc, hvec⟩ := (projEqB_iff hv.hops hF _ _).1 (hv.transvAct_proj w s₀)
    have htw := transvF2q_eq hv.hops hF (enumN1Vecs inp.ops inp.qMat)[w] inp.sReps[s₀] hwQ1
    refine ⟨c, hc, ?_⟩
    change (fun i => (⟨inp.sReps[HypSplitData.ksnTransvAct inp w s₀] i⟩ : F2qCarrier inp.ops)) = _
    change (fun i => (⟨transvF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w]
      inp.sReps[s₀] i⟩ : F2qCarrier inp.ops)) = _ at htw
    rw [htw] at hvec
    exact hvec
  obtain ⟨c₁, hc₁, h1⟩ := hstep s
  obtain ⟨c₂, hc₂, h2⟩ := hstep (HypSplitData.ksnTransvAct inp w s)
  have hvec : sVecAt inp (HypSplitData.ksnTransvAct inp w (HypSplitData.ksnTransvAct inp w s)) =
      (c₂ * c₁) • sVecAt inp s := by
    have htw2 : qs.transv (n1VecAt inp w) hwQ (qs.transv (n1VecAt inp w) hwQ (sVecAt inp s)) =
        sVecAt inp s := by
      have hdup : qs.B (sVecAt inp s) (n1VecAt inp w) • n1VecAt inp w +
          qs.B (sVecAt inp s) (n1VecAt inp w) • n1VecAt inp w = 0 :=
        funext fun i => CharTwo.add_self_eq_zero _
      rw [qs.transv_apply, qs.transv_apply, qs.B_add_left, qs.B_smul_left, qs.B_self,
        mul_zero, add_zero, add_assoc, hdup, add_zero]
    rw [h2, h1, map_smul, htw2, smul_smul]
  exact sVecAt_prop_inj hv.toValidOrth2fQuad hF (mul_ne_zero hc₂ hc₁) hvec

lemma ksnTransvAct_n1PerpVec_e1 (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hm3 : 3 ≤ inp.m₀)
    (a : F2qCarrier inp.ops) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w') ⟨d.ie, d.hie⟩ = ⟨d.ie, d.hie⟩ := by
  let qs := d.qs
  have hwQ : qs.Q (n1VecAt inp (d.n1PerpVec hm3 a w')) = 1 :=
    (n1Equiv hv.toValidOrth2fQuad hF (d.n1PerpVec hm3 a w')).2
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  have hwQ1 : evalQuadF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[d.n1PerpVec hm3 a w'] = inp.ops.one :=
    (mem_enumN1Vecs_iff inp.ops hq_pos).1 (List.getElem_mem (d.n1PerpVec hm3 a w').2)
  obtain ⟨c, hc, hvec⟩ := (projEqB_iff hv.hops hF _ _).1
    (hv.transvAct_proj (d.n1PerpVec hm3 a w') ⟨d.ie, d.hie⟩)
  have htw := transvF2q_eq hv.hops hF
    (enumN1Vecs inp.ops inp.qMat)[d.n1PerpVec hm3 a w'] (inp.sReps[d.ie]'d.hie) hwQ1
  have hB0 : qs.B d.e₁ (n1VecAt inp (d.n1PerpVec hm3 a w')) = 0 := by
    rw [d.n1PerpVec_vec hm3 a w', d.hypUnsplit_B_e₁]
  have heq : sVecAt inp (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w') ⟨d.ie, d.hie⟩) =
      c • sVecAt inp ⟨d.ie, d.hie⟩ := by
    have htr : qs.transv (n1VecAt inp (d.n1PerpVec hm3 a w')) hwQ d.e₁ = d.e₁ := by
      rw [qs.transv_apply, hB0, zero_smul, add_zero]
    change _ = c • d.e₁
    rw [← htr]
    change (fun i => (⟨inp.sReps[HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w') ⟨d.ie, d.hie⟩] i⟩ :
      F2qCarrier inp.ops)) = _
    change (fun i => (⟨transvF2q inp.ops inp.qMat
      (enumN1Vecs inp.ops inp.qMat)[d.n1PerpVec hm3 a w'] (inp.sReps[d.ie]'d.hie) i⟩ :
      F2qCarrier inp.ops)) = _ at htw
    simp only [Fin.getElem_fin] at hvec htw
    rw [htw] at hvec
    exact hvec
  exact sVecAt_prop_inj hv.toValidOrth2fQuad hF hc heq

lemma ksnTransvAct_n1PerpVec_cone (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hm3 : 3 ≤ inp.m₀)
    (a : F2qCarrier inp.ops) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length)
    (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    ∃ c2 : F2qCarrier inp.ops, c2 ≠ 0 ∧
      HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w') (d.sConePoint hm3 c s') =
        d.sConePoint hm3 (c2 * (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')))
          (HypSplitData.ksnTransvAct d.inp' w' s') := by
  let hv' : ValidOrth2fQuad d.inp' :=
    inducedHyperbolicSubInput_valid hv.toValidOrth2fQuad hm3 d.hie d.hjf d.hBef_fin
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hF' : (instF : Field (F2qCarrier d.inp'.ops)) = F2qOps.toField d.inp'.ops hv'.hops := hF
  have hwQ : d.qs.Q (n1VecAt inp (d.n1PerpVec hm3 a w')) = 1 :=
    (n1Equiv hv.toValidOrth2fQuad hF (d.n1PerpVec hm3 a w')).2
  have hwQ' : d.qs'.Q (d.n1VecAt' w') = 1 := (d.n1Equiv' hm3 w').2
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  have hwQ1 : evalQuadF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[d.n1PerpVec hm3 a w'] = inp.ops.one :=
    (mem_enumN1Vecs_iff inp.ops hq_pos).1 (List.getElem_mem (d.n1PerpVec hm3 a w').2)
  have hwQ1' : evalQuadF2q d.inp'.ops d.inp'.qMat (enumN1Vecs d.inp'.ops d.inp'.qMat)[w'] = d.inp'.ops.one :=
    (mem_enumN1Vecs_iff inp.ops hq_pos).1 (List.getElem_mem w'.2)
  obtain ⟨lam, hlam, hsc⟩ := d.sConePoint_prop hm3 c s'
  obtain ⟨c1, hc1, htr1⟩ := (projEqB_iff hv.hops hF _ _).1
    (hv.transvAct_proj (d.n1PerpVec hm3 a w') (d.sConePoint hm3 c s'))
  have hc2_ex : ∃ c2 : F2qCarrier inp.ops, c2 ≠ 0 ∧
      projEqB d.inp'.ops d.inp'.sReps[HypSplitData.ksnTransvAct d.inp' w' s']
        (transvF2q d.inp'.ops d.inp'.qMat (enumN1Vecs d.inp'.ops d.inp'.qMat)[w'] d.inp'.sReps[s'])
      = true ∧ (fun i => (⟨d.inp'.sReps[HypSplitData.ksnTransvAct d.inp' w' s'] i⟩ : F2qCarrier inp.ops)) =
        c2 • (fun i => (⟨transvF2q d.inp'.ops d.inp'.qMat
          (enumN1Vecs d.inp'.ops d.inp'.qMat)[w'] d.inp'.sReps[s'] i⟩ : F2qCarrier inp.ops)) := by
    obtain ⟨c2, hc2, htr2⟩ := (projEqB_iff hv'.hops hF' _ _).1 (hv'.transvAct_proj w' s')
    exact ⟨c2, hc2, hv'.transvAct_proj w' s', htr2⟩
  obtain ⟨c2, hc2, _, htr2⟩ := hc2_ex
  have htw := transvF2q_eq hv.hops hF
    (enumN1Vecs inp.ops inp.qMat)[d.n1PerpVec hm3 a w'] inp.sReps[d.sConePoint hm3 c s'] hwQ1
  have htw' := transvF2q_eq hv'.hops hF'
    (enumN1Vecs d.inp'.ops d.inp'.qMat)[w'] d.inp'.sReps[s'] hwQ1'
  have hsvec1 : sVecAt inp (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w') (d.sConePoint hm3 c s')) =
      c1 • (sVecAt inp (d.sConePoint hm3 c s') +
        d.qs.B (sVecAt inp (d.sConePoint hm3 c s')) (n1VecAt inp (d.n1PerpVec hm3 a w')) •
          n1VecAt inp (d.n1PerpVec hm3 a w')) := by
    rw [← d.qs.transv_apply _ hwQ]
    change (fun i => (⟨inp.sReps[HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w')
      (d.sConePoint hm3 c s')] i⟩ : F2qCarrier inp.ops)) = _
    change (fun i => (⟨transvF2q inp.ops inp.qMat
      (enumN1Vecs inp.ops inp.qMat)[d.n1PerpVec hm3 a w'] inp.sReps[d.sConePoint hm3 c s'] i⟩ :
      F2qCarrier inp.ops)) = _ at htw
    rw [htw] at htr1
    exact htr1
  have hsvec2 : d.sVecAt' (HypSplitData.ksnTransvAct d.inp' w' s') =
      c2 • (d.sVecAt' s' + d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w') := by
    rw [← d.qs'.transv_apply _ hwQ']
    change (fun i => (⟨d.inp'.sReps[HypSplitData.ksnTransvAct d.inp' w' s'] i⟩ : F2qCarrier inp.ops)) = _
    change (fun i => (⟨transvF2q d.inp'.ops d.inp'.qMat
      (enumN1Vecs d.inp'.ops d.inp'.qMat)[w'] d.inp'.sReps[s'] i⟩ : F2qCarrier inp.ops)) = _ at htw'
    simp only [Fin.getElem_fin] at htr2 htw'
    rw [htw'] at htr2
    exact htr2
  have hBsc : d.qs.B (sVecAt inp (d.sConePoint hm3 c s')) (n1VecAt inp (d.n1PerpVec hm3 a w')) =
      lam * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') := by
    rw [hsc, d.qs.B_smul_left, d.n1PerpVec_vec hm3 a w', d.hypUnsplit_B]
    ring
  obtain ⟨lam2, hlam2, hsc2⟩ := d.sConePoint_prop hm3
    (c2 * (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')))
    (HypSplitData.ksnTransvAct d.inp' w' s')
  have heq : sVecAt inp (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w') (d.sConePoint hm3 c s')) =
      (c1 * lam * c2⁻¹ * lam2⁻¹) •
        sVecAt inp (d.sConePoint hm3
          (c2 * (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')))
          (HypSplitData.ksnTransvAct d.inp' w' s')) := by
    have hcone_vec : lam2⁻¹ • sVecAt inp (d.sConePoint hm3
          (c2 * (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')))
          (HypSplitData.ksnTransvAct d.inp' w' s')) =
        c2 • d.hypUnsplit (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w'), 0,
          d.sVecAt' s' + d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w') := by
      rw [hsc2, smul_smul, inv_mul_cancel₀ hlam2, one_smul, hsvec2]
      calc d.hypUnsplit (c2 * (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')), 0,
            c2 • (d.sVecAt' s' + d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w'))
          = d.hypUnsplit (c2 * (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')), c2 * 0,
            c2 • (d.sVecAt' s' + d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w')) := by
              rw [mul_zero]
        _ = c2 • d.hypUnsplit (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w'), 0,
            d.sVecAt' s' + d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w') :=
              (d.hypUnsplit_smul _ _ _ _).symm
    have hLHS_vec : sVecAt inp (d.sConePoint hm3 c s') +
        d.qs.B (sVecAt inp (d.sConePoint hm3 c s')) (n1VecAt inp (d.n1PerpVec hm3 a w')) •
          n1VecAt inp (d.n1PerpVec hm3 a w') =
        lam • d.hypUnsplit (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w'), 0,
          d.sVecAt' s' + d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w') := by
      rw [hBsc, hsc, d.n1PerpVec_vec hm3 a w']
      have h2 : (lam * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')) • d.hypUnsplit (a, 0, d.n1VecAt' w') =
          lam • d.hypUnsplit (a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w'), 0,
            d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w') := by
        calc (lam * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')) • d.hypUnsplit (a, 0, d.n1VecAt' w')
            = lam • (d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.hypUnsplit (a, 0, d.n1VecAt' w')) :=
                (smul_smul _ _ _).symm
          _ = lam • d.hypUnsplit (d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') * a,
                d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') * 0,
                d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w') := by
                rw [d.hypUnsplit_smul]
          _ = lam • d.hypUnsplit (a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w'), 0,
                d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w') := by
                rw [mul_zero, mul_comm _ a]
      rw [h2, ← smul_add]
      congr 1
      change d.hypSplit.symm (c, 0, d.sVecAt' s') +
          d.hypSplit.symm (a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w'), 0,
            d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w') =
        d.hypSplit.symm (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w'), 0,
          d.sVecAt' s' + d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w')
      rw [← d.hypSplit.symm.map_add]
      congr 1
      simp only [Prod.mk_add_mk, add_zero]
    rw [hsvec1, hLHS_vec, smul_smul]
    calc (c1 * lam) • d.hypUnsplit (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w'), 0,
          d.sVecAt' s' + d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w')
        = ((c1 * lam * c2⁻¹) * c2) • d.hypUnsplit (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w'), 0,
          d.sVecAt' s' + d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') • d.n1VecAt' w') := by
            congr 1; field_simp [hc2]
      _ = (c1 * lam * c2⁻¹) • (lam2⁻¹ • sVecAt inp (d.sConePoint hm3
          (c2 * (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')))
          (HypSplitData.ksnTransvAct d.inp' w' s'))) := by
            rw [← smul_smul, hcone_vec]
      _ = (c1 * lam * c2⁻¹ * lam2⁻¹) • sVecAt inp (d.sConePoint hm3
          (c2 * (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')))
          (HypSplitData.ksnTransvAct d.inp' w' s')) := smul_smul _ _ _
  exact ⟨c2, hc2, sVecAt_prop_inj hv.toValidOrth2fQuad hF
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hlam) (inv_ne_zero hc2)) (inv_ne_zero hlam2)) heq⟩

lemma adjSMat_mulVec_of_sOut_zero (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀) (hm2_o4 : d.inp'.m₀ = 2) (hε_o4 : d.inp'.ε = -1)
    {b : Fin inp.sReps.length → ℂ} (hb_out : ∀ x, b (d.sOutPoint x) = 0) :
    ((adjSMat inp *ᵥ b) ⟨d.ie, d.hie⟩ =
        ∑ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length, b (d.sConePoint hm3 p.1 p.2)) ∧
    (∀ c₀ s₀', (adjSMat inp *ᵥ b) (d.sConePoint hm3 c₀ s₀') =
        b ⟨d.ie, d.hie⟩ + ∑ c ∈ Finset.univ.erase c₀, b (d.sConePoint hm3 c s₀')) ∧
    (∀ u, (adjSMat inp *ᵥ b) (d.sOutPoint u) =
        ∑ s' : Fin d.inp'.sReps.length, b (d.sConePoint hm3 (d.qs'.B u (d.sVecAt' s')) s')) := by
  let hv' := inducedHyperbolicSubInput_valid hv.toValidOrth2fQuad hm3 d.hie d.hjf d.hBef_fin
  have hadj_iff : ∀ s t : Fin inp.sReps.length,
      adjSMat inp s t = if s ≠ t ∧ d.qs.B (sVecAt inp s) (sVecAt inp t) = 0 then 1 else 0 :=
    fun s t => by
      rw [adjSMat, Matrix.of_apply, buildAdjSInt_entry]
      have hBiff : evalPolarF2q inp.ops inp.qMat inp.sReps[s] inp.sReps[t] = inp.ops.zero ↔
          d.qs.B (sVecAt inp s) (sVecAt inp t) = 0 :=
        (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).symm
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (⟨h1.1, hBiff.1 h1.2⟩) h2
      · exact absurd (⟨h2.1, hBiff.2 h2.2⟩) h1
      · rfl
  have hsum_split : ∀ s : Fin inp.sReps.length, (adjSMat inp *ᵥ b) s =
      adjSMat inp s ⟨d.ie, d.hie⟩ * b ⟨d.ie, d.hie⟩ +
        ∑ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length,
          adjSMat inp s (d.sConePoint hm3 p.1 p.2) * b (d.sConePoint hm3 p.1 p.2) := fun s => by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1]
    simp_rw [d.sHypEquiv_cone, d.sHypEquiv_out, hb_out, mul_zero, Finset.sum_const_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_split ⟨d.ie, d.hie⟩, hadj_iff, if_neg (fun h => h.1 rfl), zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hadj_iff]
    obtain ⟨lam, _, hvec⟩ := d.sConePoint_prop hm3 p.1 p.2
    have hB0 : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp (d.sConePoint hm3 p.1 p.2)) = 0 := by
      rw [hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
    rw [if_pos ⟨(d.sConePoint_ne_e1 hm3 p.1 p.2).symm, hB0⟩, one_mul]
  · intro c₀ s₀'
    rw [hsum_split (d.sConePoint hm3 c₀ s₀')]
    obtain ⟨lam0, hlam0, hvec0⟩ := d.sConePoint_prop hm3 c₀ s₀'
    have he1 : adjSMat inp (d.sConePoint hm3 c₀ s₀') ⟨d.ie, d.hie⟩ = 1 := by
      rw [hadj_iff]
      have hB0 : d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp ⟨d.ie, d.hie⟩) = 0 := by
        rw [d.qs.B_symm, hvec0, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
      exact if_pos ⟨d.sConePoint_ne_e1 hm3 c₀ s₀', hB0⟩
    rw [he1, one_mul, Fintype.sum_prod_type, Finset.sum_comm]
    congr 1
    rw [Finset.sum_eq_single s₀']
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀), hadj_iff,
        if_neg (fun h => h.1 rfl), zero_mul, zero_add]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hadj_iff]
      obtain ⟨lam, _, hvec⟩ := d.sConePoint_prop hm3 c s₀'
      have hne : d.sConePoint hm3 c₀ s₀' ≠ d.sConePoint hm3 c s₀' := fun h =>
        (Finset.ne_of_mem_erase hc) (d.sConePoint_inj hm3 h).1.symm
      have hB0 : d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀'))
          (sVecAt inp (d.sConePoint hm3 c s₀')) = 0 := by
        rw [hvec0, hvec, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, d.qs'.B_self]
        simp
      rw [if_pos ⟨hne, hB0⟩, one_mul]
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hadj_iff]
      obtain ⟨lam, hlam, hvec⟩ := d.sConePoint_prop hm3 c s'
      have hBne : d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀'))
          (sVecAt inp (d.sConePoint hm3 c s')) ≠ 0 := by
        letI : Field (F2qCarrier d.inp'.ops) := instF
        haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
        rw [hvec0, hvec, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B]
        have hB' := o4m_B_ne_zero hv' hF hm2_o4 hε_o4 hs'.symm
        change d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') ≠ 0 at hB'
        simpa using mul_ne_zero hlam0 (mul_ne_zero hlam hB')
      rw [if_neg (fun h => hBne h.2), zero_mul]
    · intro hs0'; exact absurd (Finset.mem_univ s₀') hs0'
  · intro u
    rw [hsum_split (d.sOutPoint u)]
    have he1 : adjSMat inp (d.sOutPoint u) ⟨d.ie, d.hie⟩ = 0 := by
      rw [hadj_iff]
      have hBne : d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp ⟨d.ie, d.hie⟩) ≠ 0 := by
        rw [d.qs.B_symm]; exact d.sOutPoint_sOutPred u
      rw [if_neg (fun h => hBne h.2)]
    rw [he1, zero_mul, zero_add, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_eq_single (d.qs'.B u (d.sVecAt' s'))]
    · rw [hadj_iff]
      obtain ⟨lam_u, hlu, hvu⟩ := d.sOutPoint_prop u
      obtain ⟨lam_c, hlc, hvc⟩ := d.sConePoint_prop hm3 (d.qs'.B u (d.sVecAt' s')) s'
      have hne : d.sOutPoint u ≠ d.sConePoint hm3 (d.qs'.B u (d.sVecAt' s')) s' := fun h =>
        d.sConePoint_not_sOutPred hm3 _ _ (h ▸ d.sOutPoint_sOutPred u)
      have hB0 : d.qs.B (sVecAt inp (d.sOutPoint u))
          (sVecAt inp (d.sConePoint hm3 (d.qs'.B u (d.sVecAt' s')) s')) = 0 := by
        rw [hvu, hvc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B]
        simp only [mul_zero, zero_add, mul_one, CharTwo.add_self_eq_zero]
      rw [if_pos ⟨hne, hB0⟩, one_mul]
    · intro c _ hc
      rw [hadj_iff]
      obtain ⟨lam_u, hlu, hvu⟩ := d.sOutPoint_prop u
      obtain ⟨lam_c, hlc, hvc⟩ := d.sConePoint_prop hm3 c s'
      have hBne : d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp (d.sConePoint hm3 c s')) ≠ 0 := by
        rw [hvu, hvc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B]
        have hsum_ne : (1 : F2qCarrier inp.ops) * c + d.qs'.B u (d.sVecAt' s') ≠ 0 := fun h0 => by
          rw [one_mul] at h0
          apply hc
          calc c = (c + d.qs'.B u (d.sVecAt' s')) + d.qs'.B u (d.sVecAt' s') := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = d.qs'.B u (d.sVecAt' s') := by rw [h0, zero_add]
        simpa using mul_ne_zero hlu (mul_ne_zero hlc hsum_ne)
      rw [if_neg (fun h => hBne h.2), zero_mul]
    · intro hc; exact absurd (Finset.mem_univ _) hc

noncomputable def phi0Vec (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    Fin inp.sReps.length → ℂ :=
  fun s => if s = ⟨d.ie, d.hie⟩ then (inp.q : ℂ) ^ 2 + 1 else if d.sOutPred s then 0 else 1

lemma phi0Vec_e1 (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    phi0Vec hv hF d ⟨d.ie, d.hie⟩ = (inp.q : ℂ) ^ 2 + 1 := by
  simp [phi0Vec]

lemma phi0Vec_cone (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hm3 : 3 ≤ inp.m₀)
    (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    phi0Vec hv hF d (d.sConePoint hm3 c s') = 1 := by
  simp [phi0Vec, d.sConePoint_ne_e1 hm3 c s', d.sConePoint_not_sOutPred hm3 c s']

lemma phi0Vec_out (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    phi0Vec hv hF d (d.sOutPoint u) = 0 := by
  have hne : d.sOutPoint u ≠ ⟨d.ie, d.hie⟩ := fun h => by
    have hp := d.sOutPoint_sOutPred u
    rw [h] at hp
    exact hp (by change d.qs.B d.e₁ d.e₁ = 0; exact d.qs.B_self _)
  simp [phi0Vec, hne, d.sOutPoint_sOutPred u]

lemma adjSMat_mulVec_phi0Vec (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) :
    adjSMat inp *ᵥ phi0Vec hv hF d =
      ((inp.q : ℂ) - 1) • phi0Vec hv hF d +
        ((inp.q : ℂ) ^ 2 + 1) • (fun _ : Fin inp.sReps.length => (1 : ℂ)) := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  have hm2_o4 : d.inp'.m₀ = 2 := by change inp.m₀ - 1 = 2; omega
  have hs' := o6m_sCard' d hm3 hε
  obtain ⟨he1, hcone, hout⟩ :=
    adjSMat_mulVec_of_sOut_zero hv hF d hm3_le hm2_o4 hε (phi0Vec_out hv hF d)
  ext s
  obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3_le).symm.surjective s
  rcases p with (⟨⟩ | ⟨c₀, s₀'⟩) | u
  · rw [d.sHypEquiv_e1, he1]
    simp_rw [phi0Vec_cone hv hF d hm3_le, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, f2qCarrier_card, Fintype.card_fin, hs', nsmul_eq_mul, mul_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, phi0Vec_e1]
    push_cast
    ring
  · rw [d.sHypEquiv_cone, hcone]
    have hcard_er : (Finset.univ.erase c₀ : Finset (F2qCarrier inp.ops)).card = inp.q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, f2qCarrier_card]
    simp_rw [phi0Vec_e1, phi0Vec_cone hv hF d hm3_le, Finset.sum_const, hcard_er,
      nsmul_eq_mul, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      phi0Vec_cone hv hF d hm3_le]
    rw [Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
    ring
  · rw [d.sHypEquiv_out, hout]
    simp_rw [phi0Vec_cone hv hF d hm3_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hs', nsmul_eq_mul, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      phi0Vec_out hv hF d]
    push_cast
    ring

lemma adjSMat_mulVec_liftVS_zeroSum (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {z' : Fin d.inp'.sReps.length → ℂ} (hz' : ∑ s' : Fin d.inp'.sReps.length, z' s' = 0) :
    adjSMat inp *ᵥ d.liftVS (by omega : 3 ≤ inp.m₀) z' =
      ((inp.q : ℂ) - 1) • d.liftVS (by omega : 3 ≤ inp.m₀) z' := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  have hm2_o4 : d.inp'.m₀ = 2 := by change inp.m₀ - 1 = 2; omega
  obtain ⟨he1, hcone, hout⟩ :=
    adjSMat_mulVec_of_sOut_zero hv hF d hm3_le hm2_o4 hε (d.liftVS_out hm3_le z')
  ext s
  obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3_le).symm.surjective s
  rcases p with (⟨⟩ | ⟨c₀, s₀'⟩) | u
  · rw [d.sHypEquiv_e1, he1, Fintype.sum_prod_type]
    simp_rw [d.liftVS_cone, hz', Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul,
      d.liftVS_e1, mul_zero]
  · rw [d.sHypEquiv_cone, hcone, d.liftVS_e1, zero_add]
    have hcard_er : (Finset.univ.erase c₀ : Finset (F2qCarrier inp.ops)).card = inp.q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, f2qCarrier_card]
    simp_rw [d.liftVS_cone, Finset.sum_const, hcard_er, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul,
      d.liftVS_cone]
    rw [Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
  · rw [d.sHypEquiv_out, hout]
    simp_rw [d.liftVS_cone, hz', Pi.smul_apply, smul_eq_mul, d.liftVS_out, mul_zero]

private lemma o6m_srg_ker_PS_of_A_eq (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {b : Fin inp.sReps.length → ℂ} {κ : ℂ}
    (hbA : adjSMat inp *ᵥ b = ((inp.q : ℂ) - 1) • b + κ • fun _ => 1) :
    let A := adjSMat inp
    let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
    let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
    let J := allOnesMat inp.sReps.length ℂ
    let PS : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
      (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))
    PS *ᵥ b = 0 := by
  intro A rS s2 J PS
  have hs2_eq : s2 = (inp.q : ℂ) - 1 := by
    dsimp only [s2]; rw [hm3, hε]; push_cast; ring
  obtain ⟨_, _, hreg, _⟩ := hv.adjS_srg
  have hS_one : (A * J) *ᵥ b = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) •
      (J *ᵥ b) := by
    rw [hreg, Matrix.smul_mulVec]
  have hPS_comm : (A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J) =
      ((inp.sReps.length : ℂ) • 1 - J) * (A - s2 • 1) := by
    obtain ⟨hSymm, _, _, _⟩ := hv.adjS_srg
    have hJsymm : Jᵀ = J := by ext i j; simp [J, allOnesMat]
    have hJA : J * A = A * J := by
      calc J * A = Jᵀ * Aᵀ := by rw [hJsymm, hSymm]
        _ = (A * J)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J)ᵀ := by rw [hreg]
        _ = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J := by
            rw [Matrix.transpose_smul, hJsymm]
        _ = A * J := hreg.symm
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hJA, smul_sub, smul_smul]
    rw [mul_comm (inp.sReps.length : ℂ) s2]
    abel
  have hJ_ones : J *ᵥ (fun _ : Fin inp.sReps.length => (1 : ℂ)) =
      (inp.sReps.length : ℂ) • (fun _ : Fin inp.sReps.length => (1 : ℂ)) := by
    ext i
    simp [J, allOnesMat, Matrix.mulVec, dotProduct]
  dsimp only [PS]
  change A *ᵥ b = ((inp.q : ℂ) - 1) • b + κ • fun _ => 1 at hbA
  have hAb : (A - s2 • 1) *ᵥ b = κ • fun _ => 1 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hbA, hs2_eq, add_sub_cancel_left]
  rw [hPS_comm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, hAb, Matrix.mulVec_smul, hJ_ones, smul_smul, smul_smul,
    mul_comm κ _, sub_self, smul_zero]

lemma phi0Vec_mem_ker_PS (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) :
    let A := adjSMat inp
    let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
    let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
    let J := allOnesMat inp.sReps.length ℂ
    let PS : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
      (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))
    phi0Vec hv hF d ∈ LinearMap.ker PS.toLin' := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  exact o6m_srg_ker_PS_of_A_eq hv hF d hm3 hε (adjSMat_mulVec_phi0Vec hv hF d hm3 hε)

lemma liftVS_zeroSum_mem_ker_PS (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {z' : Fin d.inp'.sReps.length → ℂ} (hz' : ∑ s' : Fin d.inp'.sReps.length, z' s' = 0) :
    let A := adjSMat inp
    let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
    let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
    let J := allOnesMat inp.sReps.length ℂ
    let PS : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
      (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))
    d.liftVS (by omega : 3 ≤ inp.m₀) z' ∈ LinearMap.ker PS.toLin' := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  refine o6m_srg_ker_PS_of_A_eq hv hF d hm3 hε (κ := 0) ?_
  rw [adjSMat_mulVec_liftVS_zeroSum hv hF d hm3 hε hz', zero_smul, add_zero]

lemma eTheta_range_sum_n1PerpVec_eq_zero (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin') :
    ∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      y (d.n1PerpVec (by omega : 3 ≤ inp.m₀) p.1 p.2) = 0 := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  have hm2_o4 : d.inp'.m₀ = 2 := by change inp.m₀ - 1 = 2; omega
  let hv' : ValidOrth2fQuad d.inp' := o6m_hv' d hm3
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hF' : (instF : Field (F2qCarrier d.inp'.ops)) = F2qOps.toField d.inp'.ops hv'.hops := hF
  obtain ⟨u, rfl⟩ := hy
  change ∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
    (eThetaCMat inp α *ᵥ u) (d.n1PerpVec hm3_le p.1 p.2) = 0
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun w₀ _ => ?_
  rw [← Finset.sum_mul]
  have hcol : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      eThetaCMat inp α (d.n1PerpVec hm3_le p.1 p.2) w₀) = 0 := by
    have hsymm : ∀ w₁ w₂, eThetaCMat inp α w₁ w₂ = eThetaCMat inp α w₂ w₁ := fun w₁ w₂ => by
      have hs := congrFun (congrFun (eThetaCMat_symm hv.toValidOrth2fQuad hp₀ hα) w₂) w₁
      simpa [Matrix.transpose_apply] using hs
    simp_rw [hsymm _ w₀]
    obtain ⟨q₀, rfl⟩ := (d.n1HypEquiv hm3_le).surjective w₀
    rcases q₀ with ⟨b₀, u₀⟩ | ⟨a₀, w₀'⟩
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      dsimp only [HypSplitData.n1HypEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
      refine Finset.sum_eq_zero fun w' _ => ?_
      let hbij : F2qCarrier inp.ops ≃ F2qCarrier inp.ops :=
        { toFun := fun a => b₀.1 * (a + d.qs'.B u₀ (d.n1VecAt' w'))
          invFun := fun k => k * b₀.1⁻¹ + d.qs'.B u₀ (d.n1VecAt' w')
          left_inv := fun a => by
            dsimp only
            rw [mul_comm b₀.1, mul_assoc, mul_inv_cancel₀ b₀.2, mul_one,
              add_assoc, CharTwo.add_self_eq_zero, add_zero]
          right_inv := fun k => by
            dsimp only
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← mul_assoc,
              mul_comm b₀.1 k, mul_assoc, mul_inv_cancel₀ b₀.2, mul_one] }
      have hterm : ∀ a : F2qCarrier inp.ops,
          eThetaCMat inp α (d.n1OutVec b₀ u₀) (d.n1PerpVec hm3_le a w') =
            eThetaVal inp hv.toValidOrth2fQuad α hF (b₀.1 * (a + d.qs'.B u₀ (d.n1VecAt' w'))) :=
        fun a => by
          have hne : d.n1OutVec b₀ u₀ ≠ d.n1PerpVec hm3_le a w' := fun h => by
            have hv_eq := congrArg (n1VecAt inp) h
            rw [d.n1OutVec_vec, d.n1PerpVec_vec] at hv_eq
            exact absurd (d.hypUnsplit_inj hv_eq).2.1 b₀.2
          rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_neg hne]
          change eThetaVal inp hv.toValidOrth2fQuad α hF
            (d.qs.B (n1VecAt inp (d.n1OutVec b₀ u₀)) (n1VecAt inp (d.n1PerpVec hm3_le a w'))) = _
          rw [d.n1OutVec_vec, d.n1PerpVec_vec, d.hypUnsplit_B, d.qs'.B_smul_left]
          refine congrArg (eThetaVal inp hv.toValidOrth2fQuad α hF) ?_
          simp only [mul_zero, zero_add]
          ring
      rw [Finset.sum_congr rfl fun a _ => hterm a]
      change (∑ a : F2qCarrier inp.ops, eThetaVal inp hv.toValidOrth2fQuad α hF (hbij a)) = 0
      rw [Fintype.sum_equiv hbij _ (eThetaVal inp hv.toValidOrth2fQuad α hF) fun _ => rfl]
      exact eVal_sum_eq_zero hv.toValidOrth2fQuad hF hp₀ hα
    · rw [Fintype.sum_prod_type]
      dsimp only [HypSplitData.n1HypEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
      let w₀'' : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length := w₀'
      have hq' : d.inp'.q = inp.q := rfl
      have hε' : d.inp'.ε = inp.ε := rfl
      have hdiag : (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
          ∑ a : F2qCarrier inp.ops, eThetaCMat inp α (d.n1PerpVec hm3_le a₀ w₀')
            (d.n1PerpVec hm3_le a w')) =
          (inp.q : ℂ) * ∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
            eThetaCMat d.inp' α w₀'' w' := by
        have hinner : ∀ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
            (∑ a : F2qCarrier inp.ops, eThetaCMat inp α (d.n1PerpVec hm3_le a₀ w₀')
              (d.n1PerpVec hm3_le a w')) = (inp.q : ℂ) * eThetaCMat d.inp' α w₀'' w' := fun w' => by
          let w'' : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length := w'
          change (∑ a : F2qCarrier inp.ops, eThetaCMat inp α (d.n1PerpVec hm3_le a₀ w₀')
            (d.n1PerpVec hm3_le a w')) = (inp.q : ℂ) * eThetaCMat d.inp' α w₀'' w''
          by_cases hw' : w₀' = w'
          · subst hw'
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀),
              buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_pos rfl,
              show eThetaCMat d.inp' α w₀'' w'' =
                  (d.inp'.q : ℂ) ^ (d.inp'.m₀ - 1) - (d.inp'.ε : ℂ) from by
                change eThetaCMat d.inp' α w₀'' w₀'' = _
                rw [buildEThetaInt_entry_eq hv' hF' hp₀ hα, if_pos rfl]]
            have hrest : (∑ a ∈ Finset.univ.erase a₀,
                eThetaCMat inp α (d.n1PerpVec hm3_le a₀ w₀') (d.n1PerpVec hm3_le a w₀')) =
                ((inp.q : ℂ) - 1) * (-(inp.ε : ℂ)) := by
              have hcard_er : (Finset.univ.erase a₀ : Finset (F2qCarrier inp.ops)).card = inp.q - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, f2qCarrier_card]
              have hterm : ∀ a ∈ Finset.univ.erase a₀,
                  eThetaCMat inp α (d.n1PerpVec hm3_le a₀ w₀') (d.n1PerpVec hm3_le a w₀') =
                    -(inp.ε : ℂ) := fun a ha => by
                have hne : d.n1PerpVec hm3_le a₀ w₀' ≠ d.n1PerpVec hm3_le a w₀' := fun h => by
                  have hv_eq := congrArg (n1VecAt inp) h
                  rw [d.n1PerpVec_vec, d.n1PerpVec_vec] at hv_eq
                  exact (Finset.ne_of_mem_erase ha).symm (d.hypUnsplit_inj hv_eq).1
                rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_neg hne]
                change eThetaVal inp hv.toValidOrth2fQuad α hF
                  (d.qs.B (n1VecAt inp (d.n1PerpVec hm3_le a₀ w₀'))
                    (n1VecAt inp (d.n1PerpVec hm3_le a w₀'))) = -(inp.ε : ℂ)
                rw [d.n1PerpVec_vec, d.n1PerpVec_vec, d.hypUnsplit_B, d.qs'.B_self]
                simp [eThetaVal_zero_eq]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_er, nsmul_eq_mul,
                Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
            rw [hrest, hq', hε', hm3, hm2_o4, hε]
            push_cast
            ring
          · have hconst : ∀ a : F2qCarrier inp.ops,
                eThetaCMat inp α (d.n1PerpVec hm3_le a₀ w₀') (d.n1PerpVec hm3_le a w') =
                  eThetaCMat d.inp' α w₀'' w'' := fun a => by
              have hne1 : d.n1PerpVec hm3_le a₀ w₀' ≠ d.n1PerpVec hm3_le a w' := fun h => by
                have hv_eq := congrArg (n1VecAt inp) h
                rw [d.n1PerpVec_vec hm3_le a₀ w₀', d.n1PerpVec_vec hm3_le a w'] at hv_eq
                exact hw' ((d.n1Equiv' hm3_le).injective (Subtype.ext (d.hypUnsplit_inj hv_eq).2.2))
              have hw'' : w₀'' ≠ w'' := fun h => hw' (Fin.ext (congrArg Fin.val h))
              rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_neg hne1,
                buildEThetaInt_entry_eq hv' hF' hp₀ hα, if_neg hw'']
              change eThetaVal inp hv.toValidOrth2fQuad α hF
                (d.qs.B (n1VecAt inp (d.n1PerpVec hm3_le a₀ w₀'))
                  (n1VecAt inp (d.n1PerpVec hm3_le a w'))) =
                eThetaVal d.inp' hv' α hF' (d.qs'.B (d.n1VecAt' w₀') (d.n1VecAt' w'))
              rw [d.n1PerpVec_vec hm3_le a₀ w₀', d.n1PerpVec_vec hm3_le a w',
                d.hypUnsplit_B]
              simp only [mul_zero, zero_add, add_zero]
              exact eThetaVal_induced_eq hv.toValidOrth2fQuad hF hm3_le d.hie d.hjf d.hBef_fin _ _
            rw [Finset.sum_congr rfl fun a _ => hconst a, Finset.sum_const, Finset.card_univ,
              f2qCarrier_card, nsmul_eq_mul]
        exact (Finset.sum_congr rfl fun w' _ => hinner w').trans
          (Finset.mul_sum (Finset.univ : Finset (Fin (enumN1Vecs inp.ops d.inp'.qMat).length))
            (fun w' => eThetaCMat d.inp' α w₀'' w') (inp.q : ℂ)).symm
      rw [Finset.sum_comm, hdiag]
      change (inp.q : ℂ) * ∑ w' : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length,
        eThetaCMat d.inp' α w₀'' w' = 0
      rw [eThetaCMat_row_sum hv' hF' hp₀ hα w₀'', mul_zero]
  rw [hcol, zero_mul]

lemma phi0Vec_dot_M_sOut_eq_zero (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin') :
    phi0Vec hv hF d ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
      (fun s : Fin inp.sReps.length => if d.sOutPred s then (1 : ℂ) else 0) *ᵥ y) = 0 := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  have hsum_y : ∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length, y w = 0 := by
    obtain ⟨u, rfl⟩ := hy
    change ∑ w, (eThetaCMat inp α *ᵥ u) w = 0
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w₀ _ => ?_
    rw [← Finset.sum_mul]
    have hsymm : ∀ w, eThetaCMat inp α w w₀ = eThetaCMat inp α w₀ w := fun w => by
      have hs := congrFun (congrFun (eThetaCMat_symm hv.toValidOrth2fQuad hp₀ hα) w₀) w
      simpa [Matrix.transpose_apply] using hs
    simp_rw [hsymm, eThetaCMat_row_sum hv.toValidOrth2fQuad hF hp₀ hα w₀, zero_mul]
  have hsum_out : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      y (d.n1OutVec p.1 p.2)) = 0 := by
    have hsplit : (∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length, y w) =
        (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
          y (d.n1OutVec p.1 p.2)) +
        ∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
          y (d.n1PerpVec hm3_le p.1 p.2) := by
      rw [← Fintype.sum_equiv (d.n1HypEquiv hm3_le) _ _ fun _ => rfl, Fintype.sum_sum_type]
      rfl
    rw [hsplit, eTheta_range_sum_n1PerpVec_eq_zero hv hF d hm3 hε hp₀ hα hy, add_zero] at hsum_y
    exact hsum_y
  simp only [dotProduct, Matrix.mulVec, mProjKSNOp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_equiv (d.n1HypEquiv hm3_le) _ _ fun _ => rfl, Fintype.sum_sum_type]
  have hite0 : ∀ (P : Prop) [Decidable P] (x : ℂ), ¬ P →
      (if P then (1 : ℂ) else 0) * x = 0 := fun _ _ _ h => by rw [if_neg h, zero_mul]
  have hperp : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      ∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
        ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le p.1 p.2) s)
          then (1 : ℂ) else 0) * y (d.n1PerpVec hm3_le p.1 p.2))) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Fintype.sum_equiv (d.sHypEquiv hm3_le).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1]
    rw [hite0 _ _ ((d.transvAct_sOut_e1 hm3_le).2 p.1 p.2), mul_zero,
      Finset.sum_eq_zero fun c _ => by
        rw [hite0 _ _ (by rw [d.sHypEquiv_cone]; exact (d.transvAct_sOut_cone hm3_le c.1 c.2).2 p.1 p.2),
          mul_zero],
      Finset.sum_eq_zero fun u _ =>
        mul_eq_zero_of_left (by rw [d.sHypEquiv_out, phi0Vec_out hv hF d u]) _,
      zero_add, add_zero]
  have hout : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      ∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
        ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2) s)
          then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) = 0 := by
    have hs' := o6m_sCard' d hm3 hε
    have hcoeff : ∀ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
          (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
        (∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
          ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2) s)
            then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) =
          ((inp.q : ℂ) * ((inp.q : ℂ) ^ 2 + 1)) * y (d.n1OutVec p.1 p.2) := fun p => by
      rw [← Fintype.sum_equiv (d.sHypEquiv hm3_le).symm _ _ fun _ => rfl,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1]
      rw [if_pos ((d.transvAct_sOut_e1 hm3_le).1 p.1 p.2), one_mul, phi0Vec_e1]
      have hout_sum : (∑ u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
          phi0Vec hv hF d ((d.sHypEquiv hm3_le).symm (Sum.inr u)) *
            ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2)
              ((d.sHypEquiv hm3_le).symm (Sum.inr u)))
              then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) = 0 :=
        Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_left (by rw [d.sHypEquiv_out, phi0Vec_out hv hF d u]) _
      have hcone_sum : (∑ cs : F2qCarrier inp.ops × Fin d.inp'.sReps.length,
          phi0Vec hv hF d ((d.sHypEquiv hm3_le).symm (Sum.inl (Sum.inr cs))) *
            ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2)
              ((d.sHypEquiv hm3_le).symm (Sum.inl (Sum.inr cs))))
              then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) =
          (((inp.q : ℂ) - 1) * ((inp.q : ℂ) ^ 2 + 1)) * y (d.n1OutVec p.1 p.2) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ s' : Fin d.inp'.sReps.length,
            (∑ c : F2qCarrier inp.ops,
              phi0Vec hv hF d ((d.sHypEquiv hm3_le).symm (Sum.inl (Sum.inr (c, s')))) *
                ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2)
                  ((d.sHypEquiv hm3_le).symm (Sum.inl (Sum.inr (c, s')))))
                  then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) =
              ((inp.q : ℂ) - 1) * y (d.n1OutVec p.1 p.2) := fun s' => by
          have hite1 : ∀ (P : Prop) [Decidable P] (x : ℂ), P →
              (if P then (1 : ℂ) else 0) * x = x := fun _ _ _ h => by rw [if_pos h, one_mul]
          have hterm : ∀ c : F2qCarrier inp.ops,
              phi0Vec hv hF d ((d.sHypEquiv hm3_le).symm (Sum.inl (Sum.inr (c, s')))) *
                ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2)
                  ((d.sHypEquiv hm3_le).symm (Sum.inl (Sum.inr (c, s')))))
                  then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2)) =
                (if c = d.qs'.B p.2 (d.sVecAt' s') then 0 else y (d.n1OutVec p.1 p.2)) := fun c => by
            rw [show phi0Vec hv hF d ((d.sHypEquiv hm3_le).symm (Sum.inl (Sum.inr (c, s')))) = 1 from
              by rw [d.sHypEquiv_cone, phi0Vec_cone hv hF d hm3_le], one_mul]
            by_cases hc : c = d.qs'.B p.2 (d.sVecAt' s')
            · rw [if_pos hc]
              exact hite0 _ _ (by rw [d.sHypEquiv_cone]; exact mt ((d.transvAct_sOut_cone hm3_le c s').1 p.1 p.2).1 (not_not.2 hc.symm))
            · rw [if_neg hc]
              exact hite1 _ _ (by rw [d.sHypEquiv_cone]; exact ((d.transvAct_sOut_cone hm3_le c s').1 p.1 p.2).2 (Ne.symm hc))
          rw [Finset.sum_congr rfl fun c _ => hterm c,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (d.qs'.B p.2 (d.sVecAt' s'))),
            if_pos rfl, zero_add]
          have hcard_er : (Finset.univ.erase (d.qs'.B p.2 (d.sVecAt' s')) :
              Finset (F2qCarrier inp.ops)).card = inp.q - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, f2qCarrier_card]
          rw [Finset.sum_congr rfl fun c hc => if_neg (Finset.ne_of_mem_erase hc),
            Finset.sum_const, hcard_er, nsmul_eq_mul,
            Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hs',
          nsmul_eq_mul]
        push_cast
        ring
      rw [hout_sum, add_zero, hcone_sum]
      ring
    simp_rw [hcoeff, ← Finset.mul_sum, hsum_out, mul_zero]
  exact (congrArg₂ (· + ·) hout hperp).trans (add_zero 0)

lemma liftVS_dot_M_sOut_eq_zero (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀)
    {z' : Fin d.inp'.sReps.length → ℂ} (hz' : ∑ s' : Fin d.inp'.sReps.length, z' s' = 0)
    (y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ) :
    d.liftVS hm3 z' ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
      (fun s : Fin inp.sReps.length => if d.sOutPred s then (1 : ℂ) else 0) *ᵥ y) = 0 := by
  simp only [dotProduct, Matrix.mulVec, mProjKSNOp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_equiv (d.n1HypEquiv hm3) _ _ fun _ => rfl, Fintype.sum_sum_type]
  have hite0 : ∀ (P : Prop) [Decidable P] (x : ℂ), ¬ P →
      (if P then (1 : ℂ) else 0) * x = 0 := fun _ _ _ h => by rw [if_neg h, zero_mul]
  have hperp : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      ∑ s : Fin inp.sReps.length, d.liftVS hm3 z' s *
        ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 p.1 p.2) s)
          then (1 : ℂ) else 0) * y (d.n1PerpVec hm3 p.1 p.2))) = 0 :=
    Finset.sum_eq_zero fun p _ => by
      rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1]
      rw [hite0 _ _ ((d.transvAct_sOut_e1 hm3).2 p.1 p.2), mul_zero,
        Finset.sum_eq_zero fun c _ => by
          rw [hite0 _ _ (by rw [d.sHypEquiv_cone]; exact (d.transvAct_sOut_cone hm3 c.1 c.2).2 p.1 p.2),
            mul_zero],
        Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_left (by rw [d.sHypEquiv_out, d.liftVS_out]) _,
        zero_add, add_zero]
  have hout : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      ∑ s : Fin inp.sReps.length, d.liftVS hm3 z' s *
        ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2) s)
          then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) = 0 :=
    Finset.sum_eq_zero fun p _ => by
      rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1]
      rw [d.liftVS_e1, zero_mul, zero_add, add_comm _ (∑ u, _),
        Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_left (by rw [d.sHypEquiv_out, d.liftVS_out]) _,
        zero_add, Fintype.sum_prod_type, Finset.sum_comm]
      have hite1 : ∀ (P : Prop) [Decidable P] (x : ℂ), P →
          (if P then (1 : ℂ) else 0) * x = x := fun _ _ _ h => by rw [if_pos h, one_mul]
      have hinner : ∀ s' : Fin d.inp'.sReps.length,
          (∑ c : F2qCarrier inp.ops, d.liftVS hm3 z' ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) *
            ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2)
              ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))))
              then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) =
            ((inp.q : ℂ) - 1) * (z' s' * y (d.n1OutVec p.1 p.2)) := fun s' => by
        have hterm : ∀ c : F2qCarrier inp.ops,
            d.liftVS hm3 z' ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) *
              ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2)
                ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))))
                then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2)) =
              (if c = d.qs'.B p.2 (d.sVecAt' s') then 0 else z' s' * y (d.n1OutVec p.1 p.2)) :=
          fun c => by
            rw [show d.liftVS hm3 z' ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) = z' s' from
              by rw [d.sHypEquiv_cone, d.liftVS_cone]]
            by_cases hc : c = d.qs'.B p.2 (d.sVecAt' s')
            · rw [if_pos hc]
              exact mul_eq_zero_of_right _
                (hite0 _ _ (by rw [d.sHypEquiv_cone]; exact mt ((d.transvAct_sOut_cone hm3 c s').1 p.1 p.2).1 (not_not.2 hc.symm)))
            · rw [if_neg hc]
              rw [hite1 _ _ (by rw [d.sHypEquiv_cone]; exact ((d.transvAct_sOut_cone hm3 c s').1 p.1 p.2).2 (Ne.symm hc))]
        rw [Finset.sum_congr rfl fun c _ => hterm c,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (d.qs'.B p.2 (d.sVecAt' s'))),
          if_pos rfl, zero_add]
        have hcard_er : (Finset.univ.erase (d.qs'.B p.2 (d.sVecAt' s')) :
            Finset (F2qCarrier inp.ops)).card = inp.q - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, f2qCarrier_card]
        rw [Finset.sum_congr rfl fun c hc => if_neg (Finset.ne_of_mem_erase hc),
          Finset.sum_const, hcard_er, nsmul_eq_mul,
          Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
      simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, hz', zero_mul, mul_zero]
  exact (congrArg₂ (· + ·) hout hperp).trans (add_zero 0)

end GeomO6MinusSetup

end Part2_HelpersAndBasis

section Part2c_BlockDecomp

lemma o6m_d0_eq (q : ℕ) (hq : 2 ≤ q) :
    (orthD0 3 q (-1)).toNat = q ^ 4 - q ^ 3 + 2 * q ^ 2 - q + 1 := by
  have hnum : ((q : ℤ) ^ 3 - (-1)) * ((q : ℤ) ^ (3 - 1) - (-1)) =
      (((q : ℤ) ^ 2 - q + 1) * ((q : ℤ) ^ 2 + 1)) * ((q : ℤ) + 1) := by ring
  have hq1 : (q : ℤ) + 1 ≠ 0 := by omega
  have hd : orthD0 3 q (-1) = ((q : ℤ) ^ 2 - q + 1) * ((q : ℤ) ^ 2 + 1) := by
    rw [orthD0, hnum, Int.mul_ediv_cancel _ hq1]
  have hd_pos : 0 ≤ orthD0 3 q (-1) := by
    rw [hd]
    have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
    nlinarith [sq_nonneg ((q : ℤ) - 1)]
  have hle1 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow (by omega) q
  have hle2 : q ≤ q ^ 4 - q ^ 3 + 2 * q ^ 2 := by omega
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg hd_pos, hd]
  push_cast [hle1, hle2]
  ring

lemma o6m_dS_eq (q : ℕ) (hq : 2 ≤ q) :
    (orthDS 3 q (-1)).toNat = q ^ 3 - q ^ 2 + q := by
  have hnum : (q : ℤ) * ((q : ℤ) ^ 3 - (-1)) * ((q : ℤ) ^ (3 - 2) + (-1)) =
      ((q : ℤ) * ((q : ℤ) ^ 2 - q + 1)) * ((q : ℤ) ^ 2 - 1) := by ring
  have hq1 : (q : ℤ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hd : orthDS 3 q (-1) = (q : ℤ) * ((q : ℤ) ^ 2 - q + 1) := by
    rw [orthDS, hnum, Int.mul_ediv_cancel _ hq1]
  have hd_pos : 0 ≤ orthDS 3 q (-1) := by
    rw [hd]
    nlinarith [sq_nonneg ((q : ℤ) - 1)]
  have hle : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg hd_pos, hd]
  push_cast [hle]
  ring

lemma o6m_dim_sum (q : ℕ) (hq : 2 ≤ q) :
    (orthD0 3 q (-1)).toNat + (orthDS 3 q (-1)).toNat = q ^ 4 + q ^ 2 + 1 := by
  rw [o6m_d0_eq q hq, o6m_dS_eq q hq]
  have h1 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow (by omega) q
  have h2 : q ≤ q ^ 4 - q ^ 3 + 2 * q ^ 2 := by omega
  have h3 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

lemma o6m_d0_ge (q : ℕ) (hq : 2 ≤ q) :
    q ^ 2 + 1 ≤ (orthD0 3 q (-1)).toNat := by
  rw [o6m_d0_eq q hq]
  have h1 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow (by omega) q
  have h2 : q ≤ q ^ 4 - q ^ 3 + 2 * q ^ 2 := by omega
  zify [h1, h2]
  have hq34 : (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 4 := by exact_mod_cast h1
  nlinarith

lemma o6m_d0_sub_add_dS (q : ℕ) (hq : 2 ≤ q) :
    ((orthD0 3 q (-1)).toNat - (q ^ 2 + 1)) + (orthDS 3 q (-1)).toNat = q ^ 4 := by
  have hsum := o6m_dim_sum q hq
  have hge := o6m_d0_ge q hq
  omega

private lemma o4m_eTheta_row_sum_zero {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
    [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
    [CharP (F2qCarrier inp'.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {y' : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ}
    (hy' : y' ∈ LinearMap.range (eThetaCMat inp' α).toLin') :
    ∑ w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length, y' w' = 0 := by
  obtain ⟨u', rfl⟩ := hy'
  change ∑ w', (eThetaCMat inp' α *ᵥ u') w' = 0
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun w₀' _ => ?_
  rw [← Finset.sum_mul]
  have hsymm : ∀ w', eThetaCMat inp' α w' w₀' = eThetaCMat inp' α w₀' w' := fun w' => by
    have hs := congrFun (congrFun (eThetaCMat_symm hv' hp₀ hα) w₀') w'
    simpa [Matrix.transpose_apply] using hs
  simp_rw [hsymm, eThetaCMat_row_sum hv' hF' hp₀ hα w₀', zero_mul]

section O6mBlockLemmas

variable {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
  [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
  [CharP (F2qCarrier inp.ops) 2]
include hv hF

lemma phi0Vec_dot_M_any_liftWTheta_eq_zero (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ}
    (hy' : y' ∈ LinearMap.range (eThetaCMat d.inp' α).toLin')
    (x : Fin inp.sReps.length → ℂ) :
    phi0Vec hv hF d ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ d.liftWTheta (by omega : 3 ≤ inp.m₀) y') = 0 := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  let hv' : ValidOrth2fQuad d.inp' := o6m_hv' d hm3
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hF' : (instF : Field (F2qCarrier d.inp'.ops)) = F2qOps.toField d.inp'.ops hv'.hops := hF
  have hsum_y' : ∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length, y' w' = 0 := by
    change ∑ w' : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length, y' w' = 0
    exact o4m_eTheta_row_sum_zero hv' hF' hp₀ hα hy'
  let C_x : ℂ := ((inp.q : ℂ) ^ 2 + 1) * x ⟨d.ie, d.hie⟩ +
    ∑ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length, x (d.sConePoint hm3_le p.1 p.2)
  have hinner_const : ∀ (a : F2qCarrier inp.ops) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length),
      (∑ s : Fin inp.sReps.length,
        phi0Vec hv hF d s * x (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le a w') s)) = C_x := by
    intro a w'
    let w := d.n1PerpVec hm3_le a w'
    have hperm_map : ∀ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length,
        ∃ q : F2qCarrier inp.ops × Fin d.inp'.sReps.length,
          HypSplitData.ksnTransvAct inp w (d.sConePoint hm3_le p.1 p.2) =
            d.sConePoint hm3_le q.1 q.2 := fun p => by
      obtain ⟨c2, _, htw⟩ := ksnTransvAct_n1PerpVec_cone hv hF d hm3_le a w' p.1 p.2
      exact ⟨(c2 * (p.1 + a * d.qs'.B (d.sVecAt' p.2) (d.n1VecAt' w')),
        HypSplitData.ksnTransvAct d.inp' w' p.2), htw⟩
    let f : F2qCarrier inp.ops × Fin d.inp'.sReps.length →
        F2qCarrier inp.ops × Fin d.inp'.sReps.length := fun p => (hperm_map p).choose
    have hf_spec : ∀ p, d.sConePoint hm3_le (f p).1 (f p).2 =
        HypSplitData.ksnTransvAct inp w (d.sConePoint hm3_le p.1 p.2) :=
      fun p => (hperm_map p).choose_spec.symm
    have hf_invol : Function.Involutive f := fun p => by
      have h1 : d.sConePoint hm3_le (f (f p)).1 (f (f p)).2 = d.sConePoint hm3_le p.1 p.2 := by
        rw [hf_spec (f p), hf_spec p, ksnTransvAct_invol hv hF]
      obtain ⟨h1', h2'⟩ := d.sConePoint_inj hm3_le h1
      exact Prod.ext h1' h2'
    let e_f : (F2qCarrier inp.ops × Fin d.inp'.sReps.length) ≃
        (F2qCarrier inp.ops × Fin d.inp'.sReps.length) := hf_invol.toPerm
    rw [← Fintype.sum_equiv (d.sHypEquiv hm3_le).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1,
      phi0Vec_e1, ksnTransvAct_n1PerpVec_e1 hv hF d hm3_le a w']
    have hout0 : (∑ u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        phi0Vec hv hF d ((d.sHypEquiv hm3_le).symm (Sum.inr u)) *
          x (HypSplitData.ksnTransvAct inp w ((d.sHypEquiv hm3_le).symm (Sum.inr u)))) = 0 :=
      Finset.sum_eq_zero fun u _ =>
        mul_eq_zero_of_left (by rw [d.sHypEquiv_out, phi0Vec_out hv hF d u]) _
    rw [hout0, add_zero]
    congr 1
    have hcone : (∑ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length,
        phi0Vec hv hF d ((d.sHypEquiv hm3_le).symm (Sum.inl (Sum.inr p))) *
          x (HypSplitData.ksnTransvAct inp w
            ((d.sHypEquiv hm3_le).symm (Sum.inl (Sum.inr p))))) =
        ∑ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length, x (d.sConePoint hm3_le (e_f p).1 (e_f p).2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [d.sHypEquiv_cone, phi0Vec_cone hv hF d hm3_le, one_mul, ← hf_spec p]
      rfl
    rw [hcone]
    exact Fintype.sum_equiv e_f _ (fun q => x (d.sConePoint hm3_le q.1 q.2)) fun _ => rfl
  simp only [dotProduct, Matrix.mulVec, mProjKSNOp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_equiv (d.n1HypEquiv hm3_le) _ _ fun _ => rfl, Fintype.sum_sum_type]
  have hout_w : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      ∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
        (x (HypSplitData.ksnTransvAct inp ((d.n1HypEquiv hm3_le) (Sum.inl p)) s) *
          d.liftWTheta hm3_le y' ((d.n1HypEquiv hm3_le) (Sum.inl p)))) = 0 :=
    Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => by
      dsimp only [HypSplitData.n1HypEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
      rw [d.liftWTheta_out, mul_zero, mul_zero]
  have hperp_w : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      ∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
        (x (HypSplitData.ksnTransvAct inp ((d.n1HypEquiv hm3_le) (Sum.inr p)) s) *
          d.liftWTheta hm3_le y' ((d.n1HypEquiv hm3_le) (Sum.inr p)))) = 0 := by
    have hterm : ∀ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        (∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
          (x (HypSplitData.ksnTransvAct inp ((d.n1HypEquiv hm3_le) (Sum.inr p)) s) *
            d.liftWTheta hm3_le y' ((d.n1HypEquiv hm3_le) (Sum.inr p)))) = C_x * y' p.2 := fun p => by
      change (∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
        (x (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le p.1 p.2) s) *
          d.liftWTheta hm3_le y' (d.n1PerpVec hm3_le p.1 p.2))) = C_x * y' p.2
      simp_rw [d.liftWTheta_perp, ← mul_assoc, ← Finset.sum_mul, hinner_const p.1 p.2]
    trans ∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length, C_x * y' p.2
    · exact Finset.sum_congr rfl fun p _ => hterm p
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, hsum_y', mul_zero, smul_zero]
  rw [hout_w, hperp_w, zero_add]

lemma liftVS_dot_M_sOut_liftWTheta_eq_zero (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀)
    (z' : Fin d.inp'.sReps.length → ℂ)
    (y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (u₀ : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.liftVS hm3 z' ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
      (fun s : Fin inp.sReps.length => if s = d.sOutPoint u₀ then (1 : ℂ) else 0) *ᵥ
        d.liftWTheta hm3 y') = 0 := by
  simp only [dotProduct, Matrix.mulVec, mProjKSNOp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Fintype.sum_equiv (d.n1HypEquiv hm3) _ _ fun _ => rfl,
    Fintype.sum_sum_type]
  have hout_w : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      ∑ s : Fin inp.sReps.length, d.liftVS hm3 z' s *
        ((if HypSplitData.ksnTransvAct inp ((d.n1HypEquiv hm3) (Sum.inl p)) s = d.sOutPoint u₀
          then (1 : ℂ) else 0) *
          d.liftWTheta hm3 y' ((d.n1HypEquiv hm3) (Sum.inl p)))) = 0 :=
    Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => by
      dsimp only [HypSplitData.n1HypEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
      rw [d.liftWTheta_out, mul_zero, mul_zero]
  have hperp_w : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      ∑ s : Fin inp.sReps.length, d.liftVS hm3 z' s *
        ((if HypSplitData.ksnTransvAct inp ((d.n1HypEquiv hm3) (Sum.inr p)) s = d.sOutPoint u₀
          then (1 : ℂ) else 0) *
          d.liftWTheta hm3 y' ((d.n1HypEquiv hm3) (Sum.inr p)))) = 0 :=
    Finset.sum_eq_zero fun p _ => by
      dsimp only [HypSplitData.n1HypEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
      rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1,
        d.liftVS_e1, zero_mul, zero_add, add_comm _ (∑ u, _),
        Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_left (by rw [d.sHypEquiv_out, d.liftVS_out]) _, zero_add]
      refine Finset.sum_eq_zero fun cs _ => ?_
      have hne : HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 p.1 p.2)
          ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr cs))) ≠ d.sOutPoint u₀ := fun h => by
        rw [d.sHypEquiv_cone] at h
        have hnot := (d.transvAct_sOut_cone hm3 cs.1 cs.2).2 p.1 p.2
        rw [h] at hnot
        exact hnot (d.sOutPoint_sOutPred u₀)
      change d.liftVS hm3 z' ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr cs))) *
          ((if HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 p.1 p.2)
              ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr cs))) = d.sOutPoint u₀
            then (1 : ℂ) else 0) * d.liftWTheta hm3 y' (d.n1PerpVec hm3 p.1 p.2)) = 0
      rw [if_neg hne, zero_mul, mul_zero]
  rw [hout_w, hperp_w, zero_add]

lemma liftVS_dot_M_sCone_liftWTheta_eq (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀)
    (z' : Fin d.inp'.sReps.length → ℂ)
    (y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (s₀' : Fin d.inp'.sReps.length) :
    d.liftVS hm3 z' ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
      (fun s : Fin inp.sReps.length => if s = d.sConePoint hm3 0 s₀' then (1 : ℂ) else 0) *ᵥ
        d.liftWTheta hm3 y') =
      (inp.q : ℂ) * (z' ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct d.inp')
        (fun s' : Fin d.inp'.sReps.length => if s' = s₀' then (1 : ℂ) else 0) *ᵥ y')) := by
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  simp only [dotProduct, Matrix.mulVec, mProjKSNOp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Fintype.sum_equiv (d.n1HypEquiv hm3) _ _ fun _ => rfl,
    Fintype.sum_sum_type]
  have hout_w : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      ∑ s : Fin inp.sReps.length, d.liftVS hm3 z' s *
        ((if HypSplitData.ksnTransvAct inp ((d.n1HypEquiv hm3) (Sum.inl p)) s =
            d.sConePoint hm3 0 s₀' then (1 : ℂ) else 0) *
          d.liftWTheta hm3 y' ((d.n1HypEquiv hm3) (Sum.inl p)))) = 0 :=
    Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => by
      dsimp only [HypSplitData.n1HypEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
      rw [d.liftWTheta_out, mul_zero, mul_zero]
  rw [hout_w, zero_add, Fintype.sum_prod_type]
  have h_a : ∀ (a : F2qCarrier inp.ops),
      (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        ∑ s : Fin inp.sReps.length, d.liftVS hm3 z' s *
          ((if HypSplitData.ksnTransvAct inp ((d.n1HypEquiv hm3) (Sum.inr (a, w'))) s =
              d.sConePoint hm3 0 s₀' then (1 : ℂ) else 0) *
            d.liftWTheta hm3 y' ((d.n1HypEquiv hm3) (Sum.inr (a, w'))))) =
        ∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
          ∑ s' : Fin d.inp'.sReps.length,
            z' s' * ((if HypSplitData.ksnTransvAct d.inp' w' s' = s₀' then (1 : ℂ) else 0) * y' w') :=
    fun a => Finset.sum_congr rfl fun w' _ => by
      dsimp only [HypSplitData.n1HypEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
      rw [d.liftWTheta_perp, ← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1,
        d.liftVS_e1, zero_mul, zero_add, add_comm _ (∑ u, _),
        Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_left (by rw [d.sHypEquiv_out, d.liftVS_out]) _,
        zero_add, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      have huniq : ∀ c : F2qCarrier inp.ops,
          d.liftVS hm3 z' ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) *
            ((if HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w')
                ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) =
                d.sConePoint hm3 0 s₀' then (1 : ℂ) else 0) * y' w') =
            if c = a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') then
              z' s' * ((if HypSplitData.ksnTransvAct d.inp' w' s' = s₀' then (1 : ℂ) else 0) * y' w')
            else 0 := fun c => by
        obtain ⟨c2, hc2, hcone_c⟩ := ksnTransvAct_n1PerpVec_cone hv hF d hm3 a w' c s'
        rw [show d.liftVS hm3 z' ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) = z' s' from
          by rw [d.sHypEquiv_cone, d.liftVS_cone]]
        by_cases hc : c = a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')
        · rw [if_pos hc]
          have h0_eq : c2 * (c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')) = 0 := by
            rw [hc, CharTwo.add_self_eq_zero, mul_zero]
          by_cases hs0 : HypSplitData.ksnTransvAct d.inp' w' s' = s₀'
          · have hpt : HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w')
                ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) = d.sConePoint hm3 0 s₀' := by
              rw [d.sHypEquiv_cone, hcone_c, h0_eq, hs0]
            rw [if_pos hpt, if_pos hs0]
          · have hpt : HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w')
                ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) ≠ d.sConePoint hm3 0 s₀' := fun h => by
              rw [d.sHypEquiv_cone, hcone_c] at h
              exact hs0 (d.sConePoint_inj hm3 h).2
            rw [if_neg hpt, if_neg hs0]
        · rw [if_neg hc]
          have hpt : HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w')
              ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) ≠ d.sConePoint hm3 0 s₀' := fun h => by
            rw [d.sHypEquiv_cone, hcone_c] at h
            have hc0 := (d.sConePoint_inj hm3 h).1
            have hadd0 : c + a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') = 0 :=
              (mul_eq_zero.1 hc0).resolve_left hc2
            exact hc (by rw [← add_zero c, ← CharTwo.add_self_eq_zero (a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w')),
              ← add_assoc, hadd0, zero_add])
          rw [if_neg hpt, zero_mul, mul_zero]
      trans ∑ c : F2qCarrier inp.ops,
          if c = a * d.qs'.B (d.sVecAt' s') (d.n1VecAt' w') then
            z' s' * ((if HypSplitData.ksnTransvAct d.inp' w' s' = s₀' then (1 : ℂ) else 0) * y' w')
          else 0
      · exact Finset.sum_congr rfl fun c _ => huniq c
      · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun a _ => h_a a, Finset.sum_const, Finset.card_univ,
    f2qCarrier_card, nsmul_eq_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Complete `O⁻_6(q)` block decomposition package for `mProjKSNMatrix` on any valid
`ValidOrth2fGeomInput inp` with `inp.m₀ = 3` and `inp.ε = -1`. -/
structure O6mKSNBlock (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) where
  d : HypSplitData inp hv.toValidOrth2fQuad hF
  p₀ : Fin d.inp'.sReps.length
  eS' : Fin (inp.q ^ 2) ≃ {s' : Fin d.inp'.sReps.length // s' ≠ p₀}
  v2Basis : Fin (inp.q ^ 2) → (Fin d.inp'.sReps.length → ℂ)
  hv2_def : ∀ k s', v2Basis k s' = if s' = (eS' k).1 then 1 else if s' = p₀ then -1 else 0
  bTop : Fin (inp.q ^ 4) → (Fin inp.sReps.length → ℂ)
  bBot : Fin (inp.q ^ 2 + 1) → (Fin inp.sReps.length → ℂ)
  hbBot_def : bBot = Fin.cases (phi0Vec hv hF d) (fun k => d.liftVS (by omega) (v2Basis k))
  wLeft : Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) →
    (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ)
  w'_row : Fin (inp.q ^ 2 + 1) → (Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
  hw'_ind : LinearIndependent ℂ w'_row
  hw'_span : Submodule.span ℂ (Set.range w'_row) = LinearMap.range (eThetaCMat d.inp' α).toLin'
  wIn : Fin (inp.q ^ 2 + 1) → (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ)
  hwIn_def : ∀ j, wIn j = d.liftWTheta (by omega) (w'_row j)
  colLeft : Fin (inp.q ^ 4) → (Fin inp.sReps.length → ℂ) → (Fin inp.sReps.length → ℂ)
  hcolLeft_lin : ∀ a (c₁ c₂ : ℂ) (x₁ x₂ : Fin inp.sReps.length → ℂ),
    colLeft a (c₁ • x₁ + c₂ • x₂) = c₁ • colLeft a x₁ + c₂ • colLeft a x₂
  hcolLeft_sOut_bot : ∀ i a, bBot i ⬝ᵥ colLeft a (fun s => if d.sOutPred s then (1 : ℂ) else 0) = 0
  eIdx : (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ≃
    Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
  P_row : Matrix (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1))
    (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ℂ
  P_col : Matrix (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1))
    (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ℂ
  hP_row_det : P_row.det ≠ 0
  hP_col_det : P_col.det ≠ 0
  A₀ : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 4)) ℂ
  A₀inv : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 4)) ℂ
  hA₀l : A₀inv * A₀ = 1
  hA₀r : A₀ * A₀inv = 1
  hA₀_def : ∀ i l, A₀ i l = bTop i ⬝ᵥ colLeft l (fun s => if d.sOutPred s then (1 : ℂ) else 0)
  hdecomp : ∀ x : Fin inp.sReps.length → ℂ,
    let B₁ := buildB1Block inp
    let VS := buildVSBlock inp
    let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
    let M := mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
      (mProjB1Mat ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
        inp.sReps.length B₁)
      (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
        (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length Wθ α)
      (mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length VS) x
    P_row * Matrix.reindex eIdx.symm eIdx.symm M * P_col =
      Matrix.fromBlocks
        (fun i l => bTop i ⬝ᵥ colLeft l x)
        (fun i j => bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ wIn j))
        (fun r l => bBot r ⬝ᵥ colLeft l x)
        (fun r j => bBot r ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ wIn j))

end O6mBlockLemmas

end Part2c_BlockDecomp

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

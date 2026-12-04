import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundLift
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompRescale

/-!
# Stage 3 Completeness Part 1: Nullspace Dimension, `c2ProjClasses`, `SL`/`Sp` Polar Recovery, and `c2CheckPolarInN1`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Generic field nullspace dimension & determinant nonvanishing -/

/-- Exact dimension of the kernel `{v : Fin d → K | ∀ row ∈ rows, ∑ j, row j * v j = 0}` equals
the number of free columns of `c2FieldRref d rows`. -/
lemma c2FieldRref_free_eq_finrank_ker {K : Type*} [Field K] [DecidableEq K]
    (d : ℕ) (rows : List (Fin d → K)) :
    let res := c2FieldRref d rows
    let freeCols := (List.finRange d).filter fun c => !(res.2.1.any (· == c))
    let Ker : Submodule K (Fin d → K) :=
      { carrier := {v | ∀ row ∈ rows, ∑ j : Fin d, row j * v j = 0}
        zero_mem' := fun _ _ => by simp
        add_mem' := fun ha hb r hr => by simp [mul_add, Finset.sum_add_distrib, ha r hr, hb r hr]
        smul_mem' := fun c v ha r hr => by
          simp only [Pi.smul_apply, smul_eq_mul]
          calc ∑ j : Fin d, r j * (c * v j) = c * ∑ j : Fin d, r j * v j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by rw [ha r hr, mul_zero] }
    freeCols.length = Module.finrank K Ker := by
  classical
  set res := c2FieldRref d rows
  set freeCols := (List.finRange d).filter fun c => !(res.2.1.any (· == c))
  let Ker : Submodule K (Fin d → K) :=
    { carrier := {v | ∀ row ∈ rows, ∑ j : Fin d, row j * v j = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun ha hb r hr => by simp [mul_add, Finset.sum_add_distrib, ha r hr, hb r hr]
      smul_mem' := fun c v ha r hr => by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin d, r j * (c * v j) = c * ∑ j : Fin d, r j * v j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [ha r hr, mul_zero] }
  have hinv := c2FieldRref_inv rows
  have hfc_nd : freeCols.Nodup := (List.nodup_finRange d).filter _
  have hfc_nmem : ∀ c ∈ freeCols, c ∉ res.2.1 := fun c hc hmem => by
    have hf := (List.mem_filter.1 hc).2; simp only [Bool.not_eq_true'] at hf
    exact Bool.false_ne_true (hf.symm.trans (List.any_eq_true.2 ⟨c, hmem, beq_self_eq_true c⟩))
  have hfc_mem : ∀ c : Fin d, c ∉ res.2.1 → c ∈ freeCols := fun c hc =>
    List.mem_filter.2 ⟨List.mem_finRange c, by
      simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.2 fun h => by
        obtain ⟨x, hx, hxe⟩ := List.any_eq_true.1 h; exact hc (beq_iff_eq.1 hxe ▸ hx)⟩
  let mkVec (fc : Fin d) : Fin d → K := fun c =>
    if c == fc then 1 else match (List.range res.1).find? fun i =>
        res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
      | none => 0 | some rowIdx => -(res.2.2.getD rowIdx (fun _ => 0) fc)
  have hmk_in : ∀ fc ∈ freeCols, mkVec fc ∈ Ker := fun fc hfc =>
    c2FieldRref_foldl_back (List.finRange d) (0, [], rows) (mkVec fc)
      (c2FieldNullVec_orth_of_inv (List.finRange d) res hinv (List.mem_finRange fc) (hfc_nmem fc hfc)
        fun x _ => List.mem_finRange x)
  have hmk_free : ∀ (fc c : Fin d), c ∈ freeCols → mkVec fc c = if c = fc then 1 else 0 := fun fc c hc => by
    dsimp only [mkVec]
    by_cases hcf : c = fc
    · subst hcf; simp
    · simp only [beq_eq_false_iff_ne.2 hcf, Bool.false_eq_true, ↓reduceIte, hcf]
      have hnone : ((List.range res.1).find? fun i =>
          res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c) = none := by
        rw [List.find?_eq_none]; intro i hi
        have hilt : i < res.2.1.length := by rw [hinv.hlen]; exact List.mem_range.1 hi
        rw [List.getD_eq_getElem _ _ hilt]; simp only [beq_iff_eq]
        exact fun heq => hfc_nmem c hc (heq ▸ List.getElem_mem hilt)
      rw [hnone]
  let basVec : Fin freeCols.length → Ker := fun i => ⟨mkVec (freeCols[i.1]'i.2), hmk_in _ (List.getElem_mem i.2)⟩
  have hind : LinearIndependent K basVec := by
    rw [Fintype.linearIndependent_iff]; intro cs hsum i
    have hval := congrFun (congrArg Subtype.val hsum) (freeCols[i.1]'i.2)
    rw [Submodule.coe_sum, Submodule.coe_zero, Finset.sum_apply] at hval
    rw [Finset.sum_eq_single i (fun j _ hj => by
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, basVec]
      rw [hmk_free _ _ (List.getElem_mem i.2), if_neg (fun h => hj (List.nodup_iff_injective_getElem.1 hfc_nd h).symm), mul_zero])
      (fun h => absurd (Finset.mem_univ i) h)] at hval
    simpa [basVec, hmk_free _ _ (List.getElem_mem i.2)] using hval
  have htop : Submodule.span K (Set.range basVec) = ⊤ := by
    rw [eq_top_iff]; intro v _
    let w : Ker := ∑ i : Fin freeCols.length, v.1 (freeCols[i.1]'i.2) • basVec i
    have hdiff : v.1 - w.1 = 0 := c2FieldRref_orth_of_free_zero rows (v.1 - w.1)
      (Ker.sub_mem v.2 w.2) fun c hc => by
        obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.1 (hfc_mem c hc)
        have hwc : w.1 c = v.1 c := by
          dsimp only [w]; rw [Submodule.coe_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin freeCols.length) (fun j _ hj => by
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, basVec]
            rw [hmk_free _ _ (hfc_mem c hc), if_neg (fun h => hj (List.nodup_iff_injective_getElem.1 hfc_nd (hci.trans h)).symm), mul_zero])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [basVec, hmk_free _ _ (hfc_mem c hc), hci]
        simp [hwc]
    have hvw : v = w := Subtype.ext (sub_eq_zero.1 hdiff)
    rw [hvw]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdim := finrank_span_eq_card hind
  rw [htop, finrank_top, Fintype.card_fin] at hdim
  exact hdim.symm

/-- Length of `c2FQNullspace F d rows` equals `finrank K_Q` of its `K_Q`-kernel. -/
lemma c2FQNullspace_length_eq_finrank_ker {p dQ d : ℕ} [Fact p.Prime]
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (rows : List (Fin d → Fin dQ → ZMod p)) :
    let K_Q := GaloisField p dQ
    let Ker : Submodule K_Q (Fin d → K_Q) :=
      { carrier := {v | ∀ row ∈ rows, ∑ j : Fin d, eF (row j) * v j = 0}
        zero_mem' := fun _ _ => by simp
        add_mem' := fun ha hb r hr => by simp [mul_add, Finset.sum_add_distrib, ha r hr, hb r hr]
        smul_mem' := fun c v ha r hr => by
          simp only [Pi.smul_apply, smul_eq_mul]
          calc ∑ j : Fin d, eF (r j) * (c * v j) = c * ∑ j : Fin d, eF (r j) * v j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by rw [ha r hr, mul_zero] }
    (c2FQNullspace F d rows).length = Module.finrank K_Q Ker := by
  classical
  let K_Q := GaloisField p dQ
  let rowsK : List (Fin d → K_Q) := rows.map fun row c => eF (row c)
  have hmap := c2FQRref_map he0 heAdd heMul heInv rows
  have hpiv : (c2FQRref F d rows).2.1 = (c2FieldRref d rowsK).2.1 := congrArg (fun s => s.2.1) hmap
  have hlen : (c2FQNullspace F d rows).length =
      ((List.finRange d).filter fun c => !((c2FieldRref d rowsK).2.1.any (· == c))).length := by
    unfold c2FQNullspace; simp [hpiv]
  rw [hlen, c2FieldRref_free_eq_finrank_ker d rowsK]
  exact congrArg (fun S : Submodule K_Q (Fin d → K_Q) => Module.finrank K_Q S)
    (Submodule.ext fun v => by simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      rowsK, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl)

/-- Length of `c2NullspaceZMod p d rows` equals `finrank (ZMod p)` of its `ZMod p`-kernel. -/
lemma c2NullspaceZMod_length_eq_finrank_ker {p d : ℕ} [Fact p.Prime] (rows : List (Fin d → ZMod p)) :
    let Ker : Submodule (ZMod p) (Fin d → ZMod p) :=
      { carrier := {v | ∀ row ∈ rows, ∑ j : Fin d, row j * v j = 0}
        zero_mem' := fun _ _ => by simp
        add_mem' := fun ha hb r hr => by simp [mul_add, Finset.sum_add_distrib, ha r hr, hb r hr]
        smul_mem' := fun c v ha r hr => by
          simp only [Pi.smul_apply, smul_eq_mul]
          calc ∑ j : Fin d, r j * (c * v j) = c * ∑ j : Fin d, r j * v j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by rw [ha r hr, mul_zero] }
    (c2NullspaceZMod p d rows).length = Module.finrank (ZMod p) Ker := by
  unfold c2NullspaceZMod; rw [c2RrefZMod_eq_field]
  simpa using c2FieldRref_free_eq_finrank_ker d rows

/-- Nonvanishing of `c2FQDet` whenever the matrix over `K_Q` has trivial right kernel. -/
lemma c2FQDet_ne_zero_of_no_orth {p dQ d : ℕ} [Fact p.Prime]
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (mat : Fin d → Fin d → Fin dQ → ZMod p)
    (hno : ∀ v : Fin d → GaloisField p dQ, v ≠ 0 → ∃ i : Fin d, ∑ j : Fin d, eF (mat i j) * v j ≠ 0) :
    c2IsZeroQ (c2FQDet F d mat) = false := by
  classical
  refine Bool.eq_false_iff.2 fun hz => ?_
  have h0 := (c2IsZeroQ_iff he0 _).1 hz
  rw [c2FQDet_map he0 he1 heAdd heMul heInv] at h0
  exact c2FieldDetStep_ne_zero_of_no_orth (List.finRange d) ((List.finRange d).map fun i j => eF (mat i j)) 1
    (List.nodup_finRange d) (by simp) one_ne_zero
    (fun _ _ j hj => absurd (List.mem_finRange j) hj)
    (fun v ⟨j0, _, hvj0⟩ => by
      obtain ⟨i, hi⟩ := hno v (fun h => hvj0 (congrFun h j0))
      exact ⟨fun j => eF (mat i j), List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hi⟩) h0

/-- Each block `B ∈ (tupleOrbBoundedP f a t ht).run O` is `Nodup` and is a complete `GalLab f ℓ`-orbit. -/
lemma c2_tupleOrbBoundedP_block_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (t : ℕ) (ht : t ≤ 6) :
    let out := (tupleOrbBoundedP f a t ht).run O
    (∀ B ∈ out, B.Nodup) ∧
    (∀ B ∈ out, ∀ x ∈ B, ∀ y : Fin t ↪ Fin f.natDegree,
      y ∈ B ↔ ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y) := by
  classical
  have ⟨hm, _, _, _⟩ := hg
  have hblk_nd : ∀ {m : ℕ} (K P : ℕ) (Ωl : List (Fin t ↪ Fin m)) (vals : List (ℚ × ℚ)) (h : ℤ[X]),
      Ωl.Nodup → ((blockFastP K P Ωl vals h).run O).Nodup := fun {m} K P Ωl vals h hΩ => by
    simp only [blockFastP, Prog.run_bind, Prog.run_mapM, Prog.run_pure']
    have hsub : List.Sublist
        ((((Ωl.zip vals).map fun p => (p.1, (closeFastP K p.2 (ansRoots O h P)).run O)).filter (·.2)).map (·.1))
        ((Ωl.zip vals).map fun p => p.1) := by
      have h1 := (List.filter_sublist (l := (Ωl.zip vals).map fun p => (p.1, (closeFastP K p.2 (ansRoots O h P)).run O))
        (p := (·.2))).map (·.1)
      simpa [List.map_map, Function.comp_def] using h1
    have hzip_sub : List.Sublist ((Ωl.zip vals).map Prod.fst) Ωl := by
      have haux : ∀ (l₁ : List (Fin t ↪ Fin m)) (l₂ : List (ℚ × ℚ)), List.Sublist ((l₁.zip l₂).map Prod.fst) l₁ := fun l₁ => by
        induction l₁ with
        | nil => intro _; simp
        | cons a as ih => intro l₂; cases l₂ with | nil => simp | cons b bs => simpa using (ih bs).cons₂ a
      exact haux Ωl vals
    exact (hsub.trans hzip_sub).nodup hΩ
  set Ωl := tupleList t f.natDegree
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set cands := (List.range (t * Ωl.length ^ 2 + 1)).map (· + 1)
  let body : ℕ → GProg (Option (ℕ × List (ℚ × ℚ) × List (ℚ × ℚ))) := fun c => do
    let mv ← injCheckFastP f a t c; pure (mv.map fun cv => (c, cv.1, cv.2))
  obtain ⟨c₀, hc₀1, hc₀2, hc₀⟩ := exists_tuple_injective ℓ t
  have hmem_c0 : c₀ ∈ cands := by
    simp only [cands, List.mem_map, List.mem_range, Ωl, length_tupleList]; exact ⟨c₀ - 1, by omega, by omega⟩
  have hsome_c0 : (body c₀).run O ≠ none := by
    simp only [body, Prog.run_bind, Prog.run_pure']
    have h1 := (injCheckFastP_spec hO hg t c₀ hc₀1).2 hc₀
    cases h : (injCheckFastP f a t c₀).run O <;> simp_all
  cases hnone : (body c₀).run O with
  | none => exact absurd hnone hsome_c0
  | some out₀ =>
    obtain ⟨out, hout⟩ := firstSomeM_isSome (g := body) hmem_c0 hnone
    obtain ⟨c, hc_mem, hc_run⟩ := firstSomeM_eq_some hout
    have hc1 : 1 ≤ c := by
      simp only [cands, List.mem_map, List.mem_range] at hc_mem
      obtain ⟨k, _, rfl⟩ := hc_mem; omega
    simp only [body, Prog.run_bind, Prog.run_pure'] at hc_run
    rcases Option.map_eq_some_iff.1 hc_run with ⟨cv, hcv, rfl⟩
    have hinj := (injCheckFastP_spec hO hg t c hc1).1 (by simp [hcv])
    have hcApprox_eq : cv.1 = (labApproxP f a (tPFast f t N c)).run O := by
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv
      split_ifs at hcv; obtain ⟨rfl⟩ := Option.some.inj hcv; rfl
    have hvals_eq : cv.2 = Ωl.map fun x => (tupleSLP c x).evalApprox (tPFast f t N c)
        fun i => ((labApproxP f a (tPFast f t N c)).run O).getD i (0, 0) := by
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv
      split_ifs at hcv; obtain ⟨rfl⟩ := Option.some.inj hcv; simp [Ωl, N]
    have hrun_top : (tupleOrbBoundedP f a t ht).run O = (orbitsWithValsFastP f a t c cv.1 cv.2).run O := by
      unfold tupleOrbBoundedP tupleOrbFastP; simp only [Prog.run_bind, run_stepsLinP]
      change (match (firstSomeM body cands).run O with
        | none => pure []
        | some (c, cApprox, vals) => orbitsWithValsFastP f a t c cApprox vals).run O = _
      rw [hout]
    set K := tKFast f t N c; set P := tPFast f t N c; set Psym := tSymPrec f t N c
    set E := Ωl.map (tupleSLP c); set cApprox := (labApproxP f a P).run O
    set cSym := (if Psym ≤ P then pure cApprox else labApproxP f a Psym).run O
    have hcSym_eq : cSym = (labApproxP f a (max P Psym)).run O := by
      dsimp only [cSym]; split_ifs with hle; · rw [max_eq_left hle]; rfl
      · rw [max_eq_right (by omega)]
    have hElen : E.length = N := by simp only [E, Ωl, List.length_map, length_tupleList, N]
    have hV : ∀ Q ∈ E, ‖slpVal ℓ Q‖ ≤ 2 ^ tV f t c := fun Q hQ => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ; rw [slpVal_tupleSLP]; exact norm_tupleVal_le hm ℓ c hc1 x
    have herr : ∀ Q ∈ E, ‖toC (Q.evalApprox Psym fun i => cSym.getD i (0, 0)) - slpVal ℓ Q‖ ≤
        ((2 : ℝ) ^ (Nat.size E.length + (tV f t c + 2) * E.length + 2))⁻¹ := fun Q hQ => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ; rw [hcSym_eq, hElen, slpVal_tupleSLP]
      exact tupleVal_err_fast hO hg c x Psym (max P Psym) (Nat.size N + (tV f t c + 2) * N + 2) (le_max_right _ _)
        (by simp only [Psym, tSymPrec]; omega)
    set R := (symPolySLPFastOfApproxP cSym Psym E).run O
    have hR := symPolySLPFastOfApproxP_spec hO hg cSym Psym (tV f t c) E (tuple_stable_slp ℓ t c) hV herr
    rw [prod_tupleList_slp] at hR
    set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
    change R.map (Int.castRingHom ℂ) = ∏ x, (Polynomial.X - Polynomial.C (v x)) at hR
    have hRm : R.Monic := Polynomial.monic_of_injective (Int.castRingHom ℂ).injective_int (by
      rw [hR]; exact Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C _)
    obtain ⟨hF1, hF2⟩ := hO.lll R hRm
    set F := ansFactorQ O R
    set valsSep := Ωl.map fun x => (tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)
    set blk : ℤ[X] → List (Fin t ↪ Fin f.natDegree) := fun h => (blockFastP K (K + 2) Ωl valsSep h).run O
    have hrun : (orbitsWithValsFastP f a t c cApprox valsSep).run O = F.map blk := by
      unfold orbitsWithValsFastP; dsimp only; rw [length_tupleList]
      by_cases hle : Psym ≤ P
      · have hc : cSym = cApprox := by simp only [cSym, hle, ↓reduceIte, Prog.run_pure']
        rw [ite_eq_left hle]; simp only [Prog.run_bind, Prog.run_pure', run_factorQP, Prog.run_mapM]
        rw [← hc]
      · have hc : cSym = (labApproxP f a Psym).run O := by simp only [cSym, hle, ↓reduceIte]
        rw [ite_eq_right hle]; simp only [Prog.run_bind, run_factorQP, Prog.run_mapM]
        rw [← hc]
    have haevalR : ∀ z : ℂ, Polynomial.aeval z R = ∏ x, (z - v x) := fun z => by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, hR, Polynomial.eval_prod]; simp
    have hroots : ∀ h ∈ F, ∀ z : ℂ, Polynomial.aeval z h = 0 → ∃ x, z = v x := fun h hh z hz => by
      obtain ⟨q, hq⟩ : h ∣ R := hF2 ▸ List.dvd_prod hh
      have h0 : Polynomial.aeval z R = 0 := by rw [hq, map_mul, hz, zero_mul]
      rw [haevalR] at h0; obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0; exact ⟨x, sub_eq_zero.1 hx⟩
    have hmemB : ∀ h ∈ F, ∀ y, y ∈ blk h ↔ Polynomial.aeval (v y) h = 0 := fun h hh y => by
      have hmbf := mem_blockFast_iff hO hg hc1 hinj (hF1 h hh).1 (hF1 h hh).2 (hroots h hh) y
      dsimp only at hmbf; simp only [blk, valsSep]; rw [mem_run_blockFastP hO]
      exact ⟨fun ⟨_, hr⟩ => hmbf.1 hr, fun hy => ⟨mem_tupleList y, hmbf.2 hy⟩⟩
    dsimp only; rw [hrun_top, hcApprox_eq, hvals_eq, hrun]
    refine ⟨fun B hB => ?_, fun B hB x hx y => ?_⟩
    · rcases List.mem_map.1 hB with ⟨h, -, rfl⟩; exact hblk_nd _ _ _ _ h (nodup_tupleList _ _)
    · rcases List.mem_map.1 hB with ⟨h, hh, rfl⟩
      constructor
      · intro hy
        exact orbit_of_factor ℓ tupleAct (tupleExpr c) (tupleExpr_equivariant ℓ t c)
          hinj (hF1 h hh).1 (hF1 h hh).2 ((hmemB h hh x).1 hx) ((hmemB h hh y).1 hy)
      · rintro ⟨π, hπ, he⟩
        exact (hmemB h hh y).2 (factor_of_orbit ℓ tupleAct (tupleExpr c) (tupleExpr_equivariant ℓ t c)
          hinj ⟨π, hπ, he⟩ ((hmemB h hh x).1 hx))

/-! ### Section 2: Completeness of `c2ProjClasses` (`saQ` and `saBig`) -/

/-- Generic foldl partition lemma for `groupBy` inside `c2ProjClasses`. -/
private lemma c2GroupBy_spec {n : ℕ} (r0 : List (Fin n)) (rel : Fin n → Fin n → Bool)
    (R : Fin n → Fin n → Prop)
    (hrefl : ∀ x ∈ r0, R x x) (hsymm : ∀ x ∈ r0, ∀ y ∈ r0, R x y → R y x)
    (htrans : ∀ x ∈ r0, ∀ y ∈ r0, ∀ z ∈ r0, R x y → R y z → R x z)
    (hrel : ∀ x ∈ r0, ∀ y ∈ r0, rel x y = true ↔ R x y) :
    let out := r0.foldl (fun (cls : List (List (Fin n))) pt =>
      let idx := cls.findIdx fun c => match c.head? with | none => false | some h => rel h pt
      if idx < cls.length then cls.modify idx (pt :: ·) else cls ++ [[pt]]) []
    (∀ C ∈ out, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0) ∧
    (∀ v ∈ r0, ∃! idx : Fin out.length, v ∈ out[idx.1]'idx.2) ∧
    (∀ (idx : Fin out.length) (v : Fin n), v ∈ out[idx.1]'idx.2 →
      ∀ h ∈ (out[idx.1]'idx.2).head?, R h v) ∧
    (∀ (idx₁ idx₂ : Fin out.length), idx₁ ≠ idx₂ →
      ∀ h₁ ∈ (out[idx₁.1]'idx₁.2).head?, ∀ h₂ ∈ (out[idx₂.1]'idx₂.2).head?, ¬ R h₁ h₂) := by
  classical
  let step : List (List (Fin n)) → Fin n → List (List (Fin n)) := fun cls pt =>
    let idx := cls.findIdx fun c => match c.head? with | none => false | some h => rel h pt
    if idx < cls.length then cls.modify idx (pt :: ·) else cls ++ [[pt]]
  have hfold : ∀ (l : List (Fin n)) (init : List (List (Fin n))),
      (∀ v ∈ l, v ∈ r0) →
      (∀ C ∈ init, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0) →
      (∀ (i : Fin init.length) (v : Fin n), v ∈ init[i.1]'i.2 → ∀ h ∈ (init[i.1]'i.2).head?, R h v) →
      (∀ (i₁ i₂ : Fin init.length), i₁ ≠ i₂ →
        ∀ h₁ ∈ (init[i₁.1]'i₁.2).head?, ∀ h₂ ∈ (init[i₂.1]'i₂.2).head?, ¬ R h₁ h₂) →
      let out := l.foldl step init
      (∀ C ∈ out, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0) ∧
      (∀ v, (∃ i : Fin out.length, v ∈ out[i.1]'i.2) ↔ v ∈ l ∨ ∃ i : Fin init.length, v ∈ init[i.1]'i.2) ∧
      (∀ (i : Fin out.length) (v : Fin n), v ∈ out[i.1]'i.2 → ∀ h ∈ (out[i.1]'i.2).head?, R h v) ∧
      (∀ (i₁ i₂ : Fin out.length), i₁ ≠ i₂ →
        ∀ h₁ ∈ (out[i₁.1]'i₁.2).head?, ∀ h₂ ∈ (out[i₂.1]'i₂.2).head?, ¬ R h₁ h₂) := by
    intro l; induction l with
    | nil => intro init _ h1 h2 h3; exact ⟨h1, fun _ => by simp, h2, h3⟩
    | cons pt rest ih =>
      intro init hl h1 h2 h3
      rw [List.foldl_cons]
      have hpt : pt ∈ r0 := hl pt List.mem_cons_self
      let idx := init.findIdx fun c => match c.head? with | none => false | some h => rel h pt
      have hstep :
          (∀ C ∈ step init pt, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0) ∧
          (∀ v, (∃ i : Fin (step init pt).length, v ∈ (step init pt)[i.1]'i.2) ↔
            v = pt ∨ ∃ i : Fin init.length, v ∈ init[i.1]'i.2) ∧
          (∀ (i : Fin (step init pt).length) (v : Fin n), v ∈ (step init pt)[i.1]'i.2 →
            ∀ h ∈ ((step init pt)[i.1]'i.2).head?, R h v) ∧
          (∀ (i₁ i₂ : Fin (step init pt).length), i₁ ≠ i₂ →
            ∀ h₁ ∈ ((step init pt)[i₁.1]'i₁.2).head?, ∀ h₂ ∈ ((step init pt)[i₂.1]'i₂.2).head?, ¬ R h₁ h₂) := by
        by_cases hlt : idx < init.length
        · have hst_eq : step init pt = init.modify idx (pt :: ·) := by
            dsimp only [step]; exact ite_eq_left hlt
          revert hst_eq; generalize step init pt = res; rintro rfl
          have hlen_m : (init.modify idx (pt :: ·)).length = init.length := by simp
          have hpred := List.findIdx_getElem (w := hlt)
          obtain ⟨hd0, tl0, hinit_idx⟩ := List.exists_cons_of_ne_nil (h1 _ (List.getElem_mem hlt)).1
          have hhd0 : hd0 ∈ r0 := (h1 _ (List.getElem_mem hlt)).2 hd0 (by simp [hinit_idx])
          rw [hinit_idx] at hpred; simp only [List.head?_cons] at hpred
          have hR_hd_pt : R hd0 pt := (hrel hd0 hhd0 pt hpt).1 hpred
          have hget_m : ∀ (i : ℕ) (hi : i < init.length),
              (init.modify idx (pt :: ·))[i]'(hlen_m.symm ▸ hi) = if i = idx then pt :: init[i]'hi else init[i]'hi := fun i hi => by
            by_cases h : i = idx
            · subst h; simp
            · simp [List.getElem_modify, h, Ne.symm h]
          refine ⟨fun C hC => ?_, fun v => ?_, fun i v hv h hh => ?_, fun i₁ i₂ hne h₁ hh₁ h₂ hh₂ => ?_⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hC
            have hj' : j < init.length := hlen_m ▸ hj; rw [hget_m j hj']; split_ifs
            · exact ⟨List.cons_ne_nil _ _, fun u hu => (List.mem_cons.1 hu).elim (· ▸ hpt) ((h1 _ (List.getElem_mem hj')).2 u)⟩
            · exact h1 _ (List.getElem_mem hj')
          · constructor
            · rintro ⟨i, hi⟩; have hi' : i.1 < init.length := hlen_m ▸ i.2; rw [hget_m i.1 hi'] at hi
              split_ifs at hi
              · exact (List.mem_cons.1 hi).elim Or.inl fun h => Or.inr ⟨⟨i.1, hi'⟩, h⟩
              · exact Or.inr ⟨⟨i.1, hi'⟩, hi⟩
            · rintro (rfl | ⟨i, hi⟩)
              · refine ⟨⟨idx, hlen_m.symm ▸ hlt⟩, ?_⟩; rw [hget_m idx hlt, ite_eq_left rfl]; exact List.mem_cons_self
              · refine ⟨⟨i.1, hlen_m.symm ▸ i.2⟩, ?_⟩; rw [hget_m i.1 i.2]; split_ifs
                · exact List.mem_cons_of_mem _ hi
                · exact hi
          · have hi' : i.1 < init.length := hlen_m ▸ i.2; rw [hget_m i.1 hi'] at hv hh; split_ifs at hv hh with hieq
            · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh; subst hh
              rcases List.mem_cons.1 hv with rfl | hv'
              · exact hrefl _ hpt
              · have hv_r0 : v ∈ r0 := (h1 _ (List.getElem_mem hi')).2 v hv'
                exact htrans pt hpt hd0 hhd0 v hv_r0 (hsymm hd0 hhd0 pt hpt hR_hd_pt)
                  (h2 ⟨i.1, hi'⟩ v hv' hd0 (by simp [hieq, hinit_idx]))
            · exact h2 ⟨i.1, hi'⟩ v hv h hh
          · have hi₁ : i₁.1 < init.length := hlen_m ▸ i₁.2; have hi₂ : i₂.1 < init.length := hlen_m ▸ i₂.2
            have hne' : (⟨i₁.1, hi₁⟩ : Fin init.length) ≠ ⟨i₂.1, hi₂⟩ := fun h => hne (Fin.ext (congrArg (Fin.val (n := init.length)) h))
            rw [hget_m i₁.1 hi₁] at hh₁; rw [hget_m i₂.1 hi₂] at hh₂
            by_cases he1 : i₁.1 = idx <;> by_cases he2 : i₂.1 = idx
            · exact absurd (Fin.ext (he1.trans he2.symm)) hne
            · simp only [he1, he2, ↓reduceIte, List.head?_cons, Option.mem_def, Option.some.injEq] at hh₁ hh₂
              subst hh₁
              have hh₂_r0 : h₂ ∈ r0 := (h1 _ (List.getElem_mem hi₂)).2 h₂ (List.mem_of_head? hh₂)
              exact fun hR => h3 ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ hne' hd0 (by simp [he1, hinit_idx]) h₂ hh₂
                (htrans hd0 hhd0 pt hpt h₂ hh₂_r0 hR_hd_pt hR)
            · simp only [he1, he2, ↓reduceIte, List.head?_cons, Option.mem_def, Option.some.injEq] at hh₁ hh₂
              subst hh₂
              have hh₁_r0 : h₁ ∈ r0 := (h1 _ (List.getElem_mem hi₁)).2 h₁ (List.mem_of_head? hh₁)
              exact fun hR => h3 ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ hne' h₁ hh₁ hd0 (by simp [he2, hinit_idx])
                (htrans h₁ hh₁_r0 pt hpt hd0 hhd0 hR (hsymm hd0 hhd0 pt hpt hR_hd_pt))
            · simp only [he1, he2, ↓reduceIte] at hh₁ hh₂
              exact h3 ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ hne' h₁ hh₁ h₂ hh₂
        · have hst_eq : step init pt = init ++ [[pt]] := by
            dsimp only [step]; exact ite_eq_right hlt
          revert hst_eq; generalize step init pt = res; rintro rfl
          have hnone : ∀ (i : Fin init.length) (h : Fin n), h ∈ (init[i.1]'i.2).head? → ¬ R h pt := fun i h hh hR => by
            have hf := List.findIdx_eq_length.1 (le_antisymm List.findIdx_le_length (not_lt.1 hlt))
              (init[i.1]'i.2) (List.getElem_mem i.2)
            rw [Option.mem_def] at hh; rw [hh] at hf
            have hh_r0 : h ∈ r0 := (h1 _ (List.getElem_mem i.2)).2 h (List.mem_of_head? hh)
            simp [(hrel h hh_r0 pt hpt).2 hR] at hf
          refine ⟨fun C hC => ?_, fun v => ?_, fun i v hv h hh => ?_, fun i₁ i₂ hne h₁ hh₁ h₂ hh₂ => ?_⟩
          · rcases List.mem_append.1 hC with hC1 | hC2
            · exact h1 C hC1
            · rw [List.mem_singleton.1 hC2]; exact ⟨List.cons_ne_nil _ _, fun u hu => (List.mem_singleton.1 hu) ▸ hpt⟩
          · constructor
            · rintro ⟨i, hi⟩
              by_cases hilt : i.1 < init.length
              · rw [List.getElem_append_left hilt] at hi; exact Or.inr ⟨⟨i.1, hilt⟩, hi⟩
              · have hieq : i.1 = init.length := by have := i.2; simp at this; omega
                rw [List.getElem_append_right (by omega)] at hi
                simp only [hieq, Nat.sub_self, List.getElem_singleton, List.mem_singleton] at hi; exact Or.inl hi
            · rintro (rfl | ⟨i, hi⟩)
              · refine ⟨⟨init.length, by simp⟩, ?_⟩; rw [List.getElem_append_right le_rfl]; simp
              · refine ⟨⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩, ?_⟩; rw [List.getElem_append_left i.2]; exact hi
          · by_cases hilt : i.1 < init.length
            · rw [List.getElem_append_left hilt] at hv hh; exact h2 ⟨i.1, hilt⟩ v hv h hh
            · have hieq : i.1 = init.length := by have := i.2; simp at this; omega
              rw [List.getElem_append_right (by omega)] at hv hh
              simp only [hieq, Nat.sub_self, List.getElem_singleton, List.mem_singleton, List.head?_cons,
                Option.mem_def, Option.some.injEq] at hv hh
              subst hv; subst hh; exact hrefl _ hpt
          · by_cases h1lt : i₁.1 < init.length <;> by_cases h2lt : i₂.1 < init.length
            · rw [List.getElem_append_left h1lt] at hh₁; rw [List.getElem_append_left h2lt] at hh₂
              exact h3 ⟨i₁.1, h1lt⟩ ⟨i₂.1, h2lt⟩ (fun h => hne (Fin.ext (congrArg (Fin.val (n := init.length)) h))) h₁ hh₁ h₂ hh₂
            · have h2eq : i₂.1 = init.length := by have := i₂.2; simp at this; omega
              rw [List.getElem_append_left h1lt] at hh₁; rw [List.getElem_append_right (by omega)] at hh₂
              simp only [h2eq, Nat.sub_self, List.getElem_singleton, List.head?_cons, Option.mem_def, Option.some.injEq] at hh₂
              subst hh₂; exact hnone ⟨i₁.1, h1lt⟩ h₁ hh₁
            · have h1eq : i₁.1 = init.length := by have := i₁.2; simp at this; omega
              rw [List.getElem_append_right (by omega)] at hh₁; rw [List.getElem_append_left h2lt] at hh₂
              simp only [h1eq, Nat.sub_self, List.getElem_singleton, List.head?_cons, Option.mem_def, Option.some.injEq] at hh₁
              subst hh₁
              have hh₂_r0 : h₂ ∈ r0 := (h1 _ (List.getElem_mem h2lt)).2 h₂ (List.mem_of_head? hh₂)
              exact fun hR => hnone ⟨i₂.1, h2lt⟩ h₂ hh₂ (hsymm pt hpt h₂ hh₂_r0 hR)
            · have h1eq : i₁.1 = init.length := by have := i₁.2; simp at this; omega
              have h2eq : i₂.1 = init.length := by have := i₂.2; simp at this; omega
              exact absurd (Fin.ext (h1eq.trans h2eq.symm)) hne
      have hrec := ih (step init pt) (fun v hv => hl v (List.mem_cons_of_mem _ hv))
        hstep.1 hstep.2.2.1 hstep.2.2.2
      exact ⟨hrec.1, fun v => by rw [hrec.2.1 v, hstep.2.1 v, List.mem_cons]; tauto, hrec.2.2.1, hrec.2.2.2⟩
  have hres := hfold r0 [] (fun _ h => h) (fun _ h => by cases h) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  refine ⟨hres.1, fun v hv => ?_, hres.2.2.1, hres.2.2.2⟩
  obtain ⟨idx, hidx⟩ := (hres.2.1 v).2 (Or.inl hv)
  refine ⟨idx, hidx, fun idx' hidx' => ?_⟩
  change Fin (r0.foldl step []).length at idx'
  change v ∈ (r0.foldl step [])[idx'.1]'idx'.2 at hidx'
  by_contra hne
  obtain ⟨h1, _, hh1'⟩ := List.exists_cons_of_ne_nil (hres.1 _ (List.getElem_mem idx'.2)).1
  obtain ⟨h2, _, hh2'⟩ := List.exists_cons_of_ne_nil (hres.1 _ (List.getElem_mem idx.2)).1
  have hh1 : h1 ∈ ((r0.foldl step [])[idx'.1]'idx'.2).head? := by rw [hh1']; simp
  have hh2 : h2 ∈ ((r0.foldl step [])[idx.1]'idx.2).head? := by rw [hh2']; simp
  have hh1_r0 : h1 ∈ r0 := (hres.1 _ (List.getElem_mem idx'.2)).2 h1 (List.mem_of_head? hh1)
  have hh2_r0 : h2 ∈ r0 := (hres.1 _ (List.getElem_mem idx.2)).2 h2 (List.mem_of_head? hh2)
  exact hres.2.2.2 idx' idx hne h1 hh1 h2 hh2
    (htrans h1 hh1_r0 v hv h2 hh2_r0 (hres.2.2.1 idx' v hidx' h1 hh1)
      (hsymm h2 hh2_r0 v hv (hres.2.2.1 idx v hidx h2 hh2)))

/-- Completeness of `c2ProjClasses`: succeeds whenever `(c2FQSubBasis p dQ f₀ F).length = f₀` and
partitions `r0` into exact `𝔽_q`-lines (`saQ`) and exact `𝔽_Q`-lines (`saBig`). -/
lemma c2ProjClasses_complete {n p f₀ dQ a₀ : ℕ} [hp : Fact p.Prime]
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (hSubLen : (c2FQSubBasis p dQ f₀ F).length = f₀)
    (hSub : letI := alg; ∀ v : Fin dQ → ZMod p,
      (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) v).isSome = true ↔
        eF v ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ)))
    {r0 : List (Fin n)} {coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p}
    (hr0_nz : ∀ v ∈ r0, ∃ i : Fin a₀, eF (coordsA v i) ≠ 0) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    ∃ saQ saBig : List (List (Fin n)),
      c2ProjClasses F f₀ r0 coordsA = some (saQ, saBig) ∧
      -- `saQ`: exact `K_q`-lines
      (∀ C ∈ saQ, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0) ∧
      (∀ v ∈ r0, ∃! idx : Fin saQ.length, v ∈ saQ[idx.1]'idx.2) ∧
      (∀ (idx : Fin saQ.length) (v : Fin n), v ∈ saQ[idx.1]'idx.2 →
        ∀ h ∈ (saQ[idx.1]'idx.2).head?,
          ∃ c : K_q, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA v i) = algebraMap K_q K_Q c * eF (coordsA h i)) ∧
      (∀ (idx₁ idx₂ : Fin saQ.length), idx₁ ≠ idx₂ →
        ∀ h₁ ∈ (saQ[idx₁.1]'idx₁.2).head?, ∀ h₂ ∈ (saQ[idx₂.1]'idx₂.2).head?,
          ¬ ∃ c : K_q, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA h₂ i) = algebraMap K_q K_Q c * eF (coordsA h₁ i)) ∧
      -- `saBig`: exact `K_Q`-lines
      (∀ C ∈ saBig, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0) ∧
      (∀ v ∈ r0, ∃! idx : Fin saBig.length, v ∈ saBig[idx.1]'idx.2) ∧
      (∀ (idx : Fin saBig.length) (v : Fin n), v ∈ saBig[idx.1]'idx.2 →
        ∀ h ∈ (saBig[idx.1]'idx.2).head?,
          ∃ c : K_Q, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA v i) = c * eF (coordsA h i)) ∧
      (∀ (idx₁ idx₂ : Fin saBig.length), idx₁ ≠ idx₂ →
        ∀ h₁ ∈ (saBig[idx₁.1]'idx₁.2).head?, ∀ h₂ ∈ (saBig[idx₂.1]'idx₂.2).head?,
          ¬ ∃ c : K_Q, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA h₂ i) = c * eF (coordsA h₁ i)) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let fqBasis := c2FQSubBasis p dQ f₀ F
  let sameBigLine (u v : Fin a₀ → Fin dQ → ZMod p) : Bool :=
    (c2FQRref F 2 ((List.finRange a₀).map fun i j => if j.1 == 0 then u i else v i)).1 == 1
  let sameSmallLine (u v : Fin a₀ → Fin dQ → ZMod p) : Bool :=
    match (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i)) with
    | none => false
    | some i0 =>
      let ratio := c2FQMul F (v i0) (c2FQInv F (u i0))
      (c2CoordsInBasisZMod p dQ fqBasis ratio).isSome && (List.finRange a₀).all fun i =>
        let prod := c2FQMul F ratio (u i); (List.finRange dQ).all fun k => prod k == v i k
  let groupBy (rel : (Fin a₀ → Fin dQ → ZMod p) → (Fin a₀ → Fin dQ → ZMod p) → Bool) :=
    r0.foldl (fun (cls : List (List (Fin n))) pt =>
      let idx := cls.findIdx fun c => match c.head? with | none => false | some h => rel (coordsA h) (coordsA pt)
      if idx < cls.length then cls.modify idx (pt :: ·) else cls ++ [[pt]]) []
  have hret : c2ProjClasses F f₀ r0 coordsA = some (groupBy sameSmallLine, groupBy sameBigLine) := by
    unfold c2ProjClasses; dsimp only
    rw [show ((c2FQSubBasis p dQ f₀ F).length != f₀) = false by simp [hSubLen]]; rfl
  have hQ := c2GroupBy_spec r0 (fun x y => sameSmallLine (coordsA x) (coordsA y))
    (fun x y => ∃ c : K_q, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA y i) = algebraMap K_q K_Q c * eF (coordsA x i))
    (fun x _ => ⟨1, one_ne_zero, fun i => by simp⟩)
    (fun x _ y _ ⟨c, hc, hxy⟩ => ⟨c⁻¹, inv_ne_zero hc, fun i => by rw [hxy i, map_inv₀]; field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hc]⟩)
    (fun x _ y _ z _ ⟨c₁, hc₁, hxy⟩ ⟨c₂, hc₂, hyz⟩ =>
      ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, fun i => by rw [hyz i, hxy i, map_mul, mul_assoc]⟩)
    (fun x hx y hy => by
      dsimp only [sameSmallLine]
      obtain ⟨i1, hi1⟩ := hr0_nz x hx
      cases hf : (List.finRange a₀).find? fun i => !(c2IsZeroQ (coordsA x i)) with
      | none =>
        exfalso; have hn := List.find?_eq_none.1 hf i1 (List.mem_finRange i1)
        have hzf : c2IsZeroQ (coordsA x i1) = false := Bool.eq_false_iff.2 fun h => hi1 ((c2IsZeroQ_iff he0 _).1 h)
        simp [hzf] at hn
      | some i0 =>
        have hi0 : eF (coordsA x i0) ≠ 0 := fun h0 => by
          have := List.find?_some hf; rw [(c2IsZeroQ_iff he0 _).2 h0] at this; simp at this
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq,
          fqBasis, hSub, heMul, heInv _ hi0]
        constructor
        · rintro ⟨⟨c, hc⟩, hall⟩
          have hyeq : ∀ i, eF (coordsA y i) = algebraMap K_q K_Q c * eF (coordsA x i) := fun i => by
            have h1 := congrArg eF (funext (hall i)); rw [heMul, heMul, heInv _ hi0, ← hc] at h1; exact h1.symm
          have hc_nz : c ≠ 0 := fun h0 => by
            obtain ⟨j, hj⟩ := hr0_nz y hy; rw [hyeq j, h0, map_zero, zero_mul] at hj; exact hj rfl
          exact ⟨c, hc_nz, hyeq⟩
        · rintro ⟨c, _, hyeq⟩
          refine ⟨⟨c, ?_⟩, fun i k => congrFun (eF.injective ?_) k⟩
          · rw [hyeq i0, mul_assoc, mul_inv_cancel₀ hi0, mul_one]
          · rw [heMul, heMul, heInv _ hi0, hyeq i0, hyeq i]; field_simp [hi0])
  have hBig := c2GroupBy_spec r0 (fun x y => sameBigLine (coordsA x) (coordsA y))
    (fun x y => ∃ c : K_Q, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA y i) = c * eF (coordsA x i))
    (fun x _ => ⟨1, one_ne_zero, fun i => by simp⟩)
    (fun x _ y _ ⟨c, hc, hxy⟩ => ⟨c⁻¹, inv_ne_zero hc, fun i => by rw [hxy i]; field_simp [hc]⟩)
    (fun x _ y _ z _ ⟨c₁, hc₁, hxy⟩ ⟨c₂, hc₂, hyz⟩ => ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, fun i => by rw [hyz i, hxy i, mul_assoc]⟩)
    (fun x hx y hy => by
      have hiff : sameBigLine (coordsA x) (coordsA y) = true ↔
          (c2FQRref F 2 ((List.finRange a₀).map fun i (j : Fin 2) => if j.1 == 0 then coordsA x i else coordsA y i)).1 = 1 :=
        beq_iff_eq
      rw [hiff]
      exact c2FQRref_two_rank_one_iff he0 heAdd heMul heInv (coordsA x) (coordsA y) (hr0_nz x hx) (hr0_nz y hy))
  exact ⟨groupBy sameSmallLine, groupBy sameBigLine, hret,
    hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2, hBig.1, hBig.2.1, hBig.2.2.1, hBig.2.2.2⟩


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

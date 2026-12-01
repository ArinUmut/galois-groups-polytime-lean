import GaloisGroups.E2E.OuterSubs.ResidueTransport
import GaloisGroups.E2E.Core.TupleOrb
import GaloisGroups.E2E.Core.TransTest

/-!
# Residue orbit reduction (corrected evaluation)

This file assembles the corrected residue orbit reduction: with the unreversed evaluation `evalModC`
(see `ResidueEval`), the blocks `residueBlocksTC` of the residue tuple values are carried to the
complex orbit blocks of `tupleOrbP` by `relab ℓ' ℓ`.

* `relab_apply`, `exprVal_tupleAct_relab`: `ℓ ((relab ℓ' ℓ) i) = ℓ' i`, hence the tuple values agree;
* `resolvent_spec`, `resolvent_natDegree`: the computed resolvent is monic, splits as `∏_x (X - θ_x)`
  and has `#tuples` roots;
* `card_aroots_of_factors`: the roots of the resolvent in `ℤ[roots]` are counted with multiplicity
  `natDegree` (needed for `aeval_mk_eq_zero_iff_of_dvd`);
* `tupleRoot_relab`: the root-ring tuple value is the same for `ℓ'` and for `ℓ` at the permuted tuple;
* `structureOKT_residueBlocksTC`: the block-wise inclusion, for the corrected blocks.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory GaloisGroups.E2E.NumberTheoryProg

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
  {p : ℕ} [hp : Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}

/-! ### The change of labels -/

theorem relab_apply (ℓ ℓ' : Labelling f) (i : Fin f.natDegree) : ℓ (relab ℓ' ℓ i) = ℓ' i := by
  simp [relab]

/-- **The tuple values agree after the change of labels.** -/
theorem exprVal_tupleAct_relab (ℓ ℓ' : Labelling f) {t : ℕ} (c : ℕ)
    (x : Fin t ↪ Fin f.natDegree) :
    exprVal ℓ (tupleExpr c (x.trans (relab ℓ' ℓ).toEmbedding)) = exprVal ℓ' (tupleExpr c x) := by
  rw [exprVal_tupleExpr, exprVal_tupleExpr]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (x.trans (relab ℓ' ℓ).toEmbedding) i = relab ℓ' ℓ (x i) := rfl
  rw [h, relab_apply]

/-- **The root-ring tuple value agrees after the change of labels.** -/
theorem tupleRoot_relab (ℓ ℓ' : Labelling f) {t : ℕ} (c : ℕ)
    (x : Fin t ↪ Fin f.natDegree) :
    tupleRoot ℓ' c x = tupleRoot ℓ c (x.trans (relab ℓ' ℓ).toEmbedding) := by
  unfold tupleRoot
  have h : tupleExpr c (x.trans (relab ℓ' ℓ).toEmbedding) =
      MvPolynomial.rename (relab ℓ' ℓ) (tupleExpr c x) := by
    simp only [tupleExpr, map_sum, MvPolynomial.rename_monomial, Finsupp.mapDomain_single]
    rfl
  rw [h, MvPolynomial.aeval_rename]
  have hfun : (fun i => rootElt (ℓ' i)) =
      ((fun i => rootElt (ℓ i)) ∘ (relab ℓ' ℓ) : Fin f.natDegree → rootRing f) := by
    funext i
    rw [Function.comp_apply, relab_apply]
  rw [hfun]

/-! ### The computed resolvent -/

/-- The tuple values of `c`, as complex numbers. -/
noncomputable def tupleValC (t : ℕ) (ℓ : Labelling f) (c : ℕ) :
    (Fin t ↪ Fin f.natDegree) → ℂ :=
  fun x => exprVal ℓ (tupleExpr c x)

/-- **The computed resolvent is monic and splits over the tuple values.** -/
theorem resolvent_spec (hO : Level0Spec O) (hg : GoodInput f a ℓ) {t : ℕ} (c : ℕ) {Rc : ℤ[X]}
    (hRc : (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O = Rc) :
    Rc.Monic ∧ Rc.map (Int.castRingHom ℂ) =
      ∏ x : Fin t ↪ Fin f.natDegree, ((X : ℂ[X]) - C (tupleValC t ℓ c x)) := by
  have hR := symPolySLP_spec hO hg _ (tuple_stable_slp ℓ t c)
  rw [prod_tupleList_slp] at hR
  rw [hRc] at hR
  refine ⟨?_, hR⟩
  refine monic_of_injective (Int.castRingHom ℂ).injective_int ?_
  rw [hR]
  exact monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _

/-- **`natDegree` of the resolvent.** -/
theorem resolvent_natDegree {t : ℕ} (c : ℕ) {Rc : ℤ[X]}
    (hR : Rc.map (Int.castRingHom ℂ) =
      ∏ x : Fin t ↪ Fin f.natDegree, ((X : ℂ[X]) - C (tupleValC t ℓ c x))) :
    Rc.natDegree = Fintype.card (Fin t ↪ Fin f.natDegree) := by
  rw [← natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int, hR,
    natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
  simp

/-! ### The roots of the resolvent in `ℤ[roots]` -/

variable {ι : Type*} [Fintype ι]

/-- **All roots of the resolvent, counted.** If `Rc` splits over the values `v x` of `Fintype.card ι`
distinct complex numbers and each `v x` is the image of an element `w x ∈ ℤ[roots]`, then
`Rc.aroots (rootRing f)` has `natDegree Rc` elements. -/
theorem card_aroots_of_factors {Rc : ℤ[X]} {v : ι → ℂ} {w : ι → rootRing f}
    (hRm : Rc.Monic) (hR : Rc.map (Int.castRingHom ℂ) = ∏ x, (X - C (v x)))
    (hw : ∀ x, (w x : ℂ) = v x) (hinj : Function.Injective v) :
    (Rc.aroots (rootRing f)).card = Rc.natDegree := by
  have hdeg : Rc.natDegree = Fintype.card ι := by
    rw [← natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int, hR,
      natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
    simp
  have hle : (Rc.aroots (rootRing f)).card ≤ Rc.natDegree :=
    (card_roots' _).trans natDegree_map_le
  have hmem : ∀ x : ι, w x ∈ Rc.aroots (rootRing f) := by
    intro x
    rw [mem_aroots']
    refine ⟨(hRm.map _).ne_zero, ?_⟩
    apply Subtype.val_injective
    rw [aeval_subalgebra_coe, hw, aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, hR, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp)
  have hinjw : Function.Injective w := fun x y hxy => hinj (by rw [← hw x, ← hw y, hxy])
  have hcard : Fintype.card ι ≤ (Rc.aroots (rootRing f)).card := by
    have hsub : (Finset.univ.image w) ⊆ (Rc.aroots (rootRing f)).toFinset := by
      intro z hz
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
      exact Multiset.mem_toFinset.2 (hmem x)
    calc Fintype.card ι = (Finset.univ.image w).card :=
          (Finset.card_image_of_injective _ hinjw).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Multiset.toFinset_card_le _
  omega

/-! ### The block test -/

/-- The Boolean residue test of `x` at the factor index `j`. -/
def orbTest (p : ℕ) (mB : List ℤ) (c t : ℕ) {n : ℕ} (R F : List ℤ[X])
    (x : Fin t ↪ Fin n) (j : ℕ) : Bool :=
  eqMod p mB (evalModC p mB (tupleValModT t n p mB c R x)
    ((F.map NumberTheoryProg.coeffs).getD j [])) []

theorem orbIndexTC_eq_getD {t n : ℕ} (p : ℕ) (mB : List ℤ) (c : ℕ) (R F : List ℤ[X])
    (x : Fin t ↪ Fin n) :
    orbIndexTC t n p mB c R F x = ((List.range F.length).find? (orbTest p mB c t R F x)).getD 0 :=
  rfl

/-- `structureOKT` is the block-by-block inclusion of the residue blocks in the complex blocks. -/
theorem structureOKT_eq_true_iff {t n : ℕ} {out res : List (List (Fin t ↪ Fin n))}
    {ι : Equiv.Perm (Fin n)} :
    structureOKT t n out res ι = true ↔
      ∀ B ∈ res, ∃ B' ∈ out, ∀ x ∈ B, x.trans ι.toEmbedding ∈ B' := by
  simp only [structureOKT, List.all_eq_true, List.any_eq_true, mapBlockT, List.mem_map,
    decide_eq_true_eq]
  constructor
  · intro h B hB
    obtain ⟨B', hB', hx⟩ := h B hB
    exact ⟨B', hB', fun x hx' => hx _ ⟨x, hx', rfl⟩⟩
  · intro h B hB
    obtain ⟨B', hB', hx⟩ := h B hB
    exact ⟨B', hB', fun y hy => by obtain ⟨x, hx', rfl⟩ := hy; exact hx x hx'⟩

/-! ### Residue orbit reduction -/

set_option maxHeartbeats 2000000 in
/-- **Residue orbit reduction, corrected evaluation.** With `evalModC` in place of `evalMod`, the
residue blocks of the tuple values are carried to the complex orbit blocks of `tupleOrbP` by
`relab ℓ' ℓ`. -/
theorem structureOKT_residueBlocksTC
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (hR : ResRootsOK f p m R)
    (hd : ¬ (p : ℤ) ∣ f.discr)
    {ℓ' : Labelling f} {φ : rootRing f →+* AdjoinRoot (mP p m)}
    (hcomp : ResidueCompatible ℓ' φ (resRho p m R))
    (t c : ℕ) (hc : ((candsP f a t).run O).find? (fun q => q.2) = some (c, true))
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x))
    {Rc : ℤ[X]} (hRc : (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O = Rc)
    {F : List ℤ[X]} (hF : (factorQP Rc).run O = F)
    (hdR : ¬ (p : ℤ) ∣ Rc.discr) :
    structureOKT t f.natDegree ((tupleOrbP f a t).run O)
      (residueBlocksTC t f.natDegree p (modBE p m) c R F) (relab ℓ' ℓ) = true := by
  classical
  -- (a) the resolvent is monic and splits over the tuple values
  obtain ⟨hRm, hRsplit⟩ := resolvent_spec (t := t) hO hg c hRc
  have hcard : (Rc.aroots (rootRing f)).card = Rc.natDegree :=
    card_aroots_of_factors (ι := Fin t ↪ Fin f.natDegree) hRm hRsplit
      (fun x => coe_tupleRoot ℓ c x) hinj
  -- (b) the factorization of the resolvent
  obtain ⟨hF1, hF2⟩ := hO.lll Rc hRm
  have hFq : ansFactorQ O Rc = F := by rw [← hF]; rfl
  rw [hFq] at hF1 hF2
  -- (c) the complex blocks of `tupleOrbP`
  set K := tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c
  set Ωl := tupleList t f.natDegree
  set blk : ℤ[X] → List (Fin t ↪ Fin f.natDegree) := fun h =>
    (blockP ((1 / 4) ^ K) (K + 2) Ωl (Ωl.map (tupVal O f a t c)) h).run O
  have hrunOrb : (orbitsWithP f a t c).run O = F.map blk := by
    simp only [orbitsWithP, Prog.run_bind, run_powQP hO, run_valsS, List.map_map, Prog.run_mapM,
      length_tupleList]
    rw [hRc, hF]
    rfl
  have hrunTuple : (tupleOrbP f a t).run O = F.map blk := by
    simp only [tupleOrbP, Prog.run_bind]
    rw [hc]
    exact hrunOrb
  -- (d) the roots of the resolvent and the covering by the factors
  have haevalR : ∀ z : ℂ, aeval z Rc = ∏ x, (z - tupleValC t ℓ c x) := by
    intro z
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, hRsplit, eval_prod]
    simp
  have hroots : ∀ h ∈ F, ∀ z : ℂ, aeval z h = 0 → ∃ x, z = tupleValC t ℓ c x := by
    intro h hh z hz
    obtain ⟨q, hq⟩ : h ∣ Rc := hF2 ▸ List.dvd_prod hh
    have h0 : aeval z Rc = 0 := by rw [hq, map_mul, hz, zero_mul]
    rw [haevalR] at h0
    obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
    exact ⟨x, sub_eq_zero.1 hx⟩
  have hcover : ∀ x : Fin t ↪ Fin f.natDegree,
      ∃ h ∈ F, aeval (tupleValC t ℓ c x) h = 0 := by
    intro x
    have h0 : aeval (tupleValC t ℓ c x) Rc = 0 := by
      rw [haevalR]; exact Finset.prod_eq_zero (Finset.mem_univ x) (sub_self _)
    rw [← hF2, map_list_prod, List.prod_eq_zero_iff, List.mem_map] at h0
    obtain ⟨h, hh, h0⟩ := h0
    exact ⟨h, hh, h0⟩
  -- (e) `Rc.aroots` membership for the root-ring tuple values
  have hmemA : ∀ x : Fin t ↪ Fin f.natDegree, tupleRoot ℓ' c x ∈ Rc.aroots (rootRing f) := by
    intro x
    rw [tupleRoot_relab ℓ ℓ' c x]
    rw [mem_aroots']
    refine ⟨(hRm.map _).ne_zero, ?_⟩
    apply Subtype.val_injective
    rw [aeval_subalgebra_coe, coe_tupleRoot, aeval_def, eval₂_eq_eval_map, algebraMap_int_eq,
      hRsplit, eval_prod]
    exact Finset.prod_eq_zero
      (Finset.mem_univ (x.trans (relab ℓ' ℓ).toEmbedding)) (by simp [tupleValC])
  -- (f) `1 ≤ c` and the length of `R`
  have hcands : (candsP f a t).run O =
      (List.range (t * Fintype.card (Fin t ↪ Fin f.natDegree) ^ 2 + 1)).map
        fun k => (k + 1, (injCheckP f a t (k + 1)).run O) := by
    simp only [candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure', length_tupleList]
  have hcmem : (c, true) ∈ (candsP f a t).run O := List.mem_of_find?_eq_some hc
  rw [hcands, List.mem_map] at hcmem
  obtain ⟨k, -, hk⟩ := hcmem
  have hc1 : 1 ≤ c := by
    have h1 := congrArg Prod.fst hk
    simp only at h1
    omega
  have hlen : ∀ (x : Fin t ↪ Fin f.natDegree) i, (x i : ℕ) < R.length := by
    intro x i
    rw [hR.2.2.1]
    exact (x i).2
  -- (g) the transport, for every factor index
  have htransport : ∀ (x : Fin t ↪ Fin f.natDegree) {j : ℕ}, j < F.length →
      (aeval (exprVal ℓ' (tupleExpr c x)) (F.getD j 0) = 0 ↔
        orbTest p (modBE p m) c t R F x j = true) := by
    intro x j hj
    have hmemF : F.getD j 0 ∈ F := by
      rw [List.getD_eq_getElem F 0 hj]
      exact List.getElem_mem _
    have hdvd : F.getD j 0 ∣ Rc := hF2 ▸ List.dvd_prod hmemF
    rw [orbTest, getD_map_coeffs hj, eqMod_evalModC_coeffs_iff hR.1]
    exact (eqMod_factor_iff_complex hR hcomp hRm hcard hdR hdvd c x (hlen x) (hmemA x)).symm
  -- (h) the covering for the residue labels
  have hcover' : ∀ x : Fin t ↪ Fin f.natDegree,
      ∃ j < F.length, orbTest p (modBE p m) c t R F x j = true := by
    intro x
    obtain ⟨h, hh, hzero⟩ := hcover (x.trans (relab ℓ' ℓ).toEmbedding)
    simp only [tupleValC] at hzero
    rw [exprVal_tupleAct_relab] at hzero
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hh
    refine ⟨j, hj, ?_⟩
    rw [← htransport x hj, List.getD_eq_getElem F 0 hj]
    exact hzero
  -- (i) the search over the factors always succeeds
  have hfind_some : ∀ x : Fin t ↪ Fin f.natDegree,
      ((List.range F.length).find? (orbTest p (modBE p m) c t R F x)).isSome := by
    intro x
    obtain ⟨j, hj, htrue⟩ := hcover' x
    rw [List.find?_isSome]
    exact ⟨j, List.mem_range.2 hj, htrue⟩
  -- (j) block by block
  rw [structureOKT_eq_true_iff]
  intro B hB
  obtain ⟨j, hj, rfl, hne⟩ := mem_residueBlocksTC.1 hB
  have hmemF : F.getD j 0 ∈ F := by
    rw [List.getD_eq_getElem F 0 hj]
    exact List.getElem_mem _
  refine ⟨blk (F.getD j 0), ?_, fun x hx => ?_⟩
  · rw [hrunTuple]
    exact List.mem_map_of_mem (f := blk) hmemF
  · rw [List.mem_filter] at hx
    obtain ⟨-, hxj⟩ := hx
    have horb : orbIndexTC t f.natDegree p (modBE p m) c R F x = j := by simpa using hxj
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (hfind_some x)
    have hget : orbIndexTC t f.natDegree p (modBE p m) c R F x = j' := by
      rw [orbIndexTC_eq_getD, hj']
      rfl
    have htrue : orbTest p (modBE p m) c t R F x j = true := by
      have h1 := List.find?_some hj'
      rwa [← hget, horb] at h1
    have hzero : aeval (exprVal ℓ' (tupleExpr c x)) (F.getD j 0) = 0 :=
      (htransport x hj).2 htrue
    have hzeroℓ : aeval (exprVal ℓ (tupleExpr c (x.trans (relab ℓ' ℓ).toEmbedding)))
        (F.getD j 0) = 0 := by
      rwa [exprVal_tupleAct_relab]
    rw [mem_run_blockP hO]
    exact ⟨mem_tupleList _, (mem_block_iff hO hg hc1 hinj (hF1 _ hmemF).1 (hF1 _ hmemF).2
      (hroots _ hmemF) _).2 hzeroℓ⟩

end GaloisGroups.E2E.OuterSubs

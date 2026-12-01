import GaloisGroups.E2E.OuterSubs.CoordBridge

/-!
# Good-prime facts for the residue blocks

The proof of `preservesTupleOrbits_residue` establishes, along the way, the nonemptiness,
disjointness and length of the two block partitions and the covering of the residue blocks. This
module exposes them for the coordinatization route, where `lineIso_residue` needs them.

The statement is proved from the same inputs as the bridge theorem, by the same construction.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory GaloisGroups.E2E.NumberTheoryProg

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
  {p : ℕ} [hp : Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}

/-- **The good-prime facts for the residue blocks of the tuple resolvent.** At a prime avoiding
`disc f` and the resolvent discriminant, the residue blocks are nonempty, cover every tuple, have as
many blocks as the complex orbit partition, and the residue labelling `relab ℓ' ℓ` carries them into
the complex blocks. These are the inputs of the line isomorphism `lineIso_residue`. -/
theorem residueBlocks_good_facts
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (hR : ResRootsOK f p m R)
    (hd : ¬ (p : ℤ) ∣ f.discr)
    {ℓ' : Labelling f} {φ : rootRing f →+* AdjoinRoot (mP p m)}
    (hcomp : ResidueCompatible ℓ' φ (resRho p m R))
    (t c : ℕ) (hc : ((candsP f a t).run O).find? (fun q => q.2) = some (c, true))
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x))
    {Rc : ℤ[X]} (hRc : (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O = Rc)
    {F : List ℤ[X]} (hF : (factorQP Rc).run O = F)
    (hdR : ¬ (p : ℤ) ∣ Rc.discr)
    :
    TupOK t (GalLab f ℓ) ((tupleOrbP f a t).run O) ∧
      (∀ B ∈ (tupleOrbP f a t).run O, B ≠ []) ∧
      BlocksDisjoint ((tupleOrbP f a t).run O) ∧
      ((tupleOrbP f a t).run O).Nodup ∧
      (∀ x : Fin t ↪ Fin f.natDegree,
        ∃ B ∈ residueBlocksT t f.natDegree p (modBE p m) c R F, x ∈ B) ∧
      (residueBlocksT t f.natDegree p (modBE p m) c R F).length =
        ((tupleOrbP f a t).run O).length ∧
      structureOKT t f.natDegree ((tupleOrbP f a t).run O)
        (residueBlocksT t f.natDegree p (modBE p m) c R F) (relab ℓ' ℓ) = true := by
  classical
  -- (a) the resolvent and its factorization
  obtain ⟨hRm, hRsplit⟩ := resolvent_spec (t := t) hO hg c hRc
  have hcard : (Rc.aroots (rootRing f)).card = Rc.natDegree :=
    card_aroots_of_factors (ι := Fin t ↪ Fin f.natDegree) hRm hRsplit
      (fun x => coe_tupleRoot ℓ c x) hinj
  obtain ⟨hF1, hF2⟩ := hO.lll Rc hRm
  have hFq : ansFactorQ O Rc = F := by rw [← hF]; rfl
  rw [hFq] at hF1 hF2
  -- (b) the complex blocks of `tupleOrbP`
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
  -- (c) the roots of the resolvent and the covering by the factors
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
  -- (d) `1 ≤ c` and the length of `R`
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
  have hlenR : ∀ (x : Fin t ↪ Fin f.natDegree) i, (x i : ℕ) < R.length := by
    intro x i
    rw [hR.2.2.1]
    exact (x i).2
  -- (e) the transport
  have htransport : ∀ (x : Fin t ↪ Fin f.natDegree) {j : ℕ}, j < F.length →
      (aeval (exprVal ℓ' (tupleExpr c x)) (F.getD j 0) = 0 ↔
        orbTest p (modBE p m) c t R F x j = true) := by
    intro x j hj
    have hmemF : F.getD j 0 ∈ F := by
      rw [List.getD_eq_getElem F 0 hj]
      exact List.getElem_mem _
    have hdvd : F.getD j 0 ∣ Rc := hF2 ▸ List.dvd_prod hmemF
    rw [orbTest, getD_map_coeffs hj, eqMod_evalModC_coeffs_iff hR.1]
    exact (eqMod_factor_iff_complex hR hcomp hRm hcard hdR hdvd c x (hlenR x) (hmemA x)).symm
  -- (f) the search always succeeds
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
  have hfind_some : ∀ x : Fin t ↪ Fin f.natDegree,
      ((List.range F.length).find? (orbTest p (modBE p m) c t R F x)).isSome := by
    intro x
    obtain ⟨j, hj, htrue⟩ := hcover' x
    rw [List.find?_isSome]
    exact ⟨j, List.mem_range.2 hj, htrue⟩
  -- (g) the factorization is squarefree, hence `F` has no repetitions
  have hsq : Squarefree (Rc.map (Int.castRingHom ℂ)) := by
    have hsep : (Rc.map (Int.castRingHom ℂ)).Separable := by
      rw [hRsplit]
      exact separable_prod (pairwise_coprime_X_sub_C hinj) (fun x => separable_X_sub_C)
    exact hsep.squarefree
  have hFnodup : F.Nodup := by
    refine nodup_of_prod_squarefree F ?_ (fun h hh => (hF1 h hh).1)
      (fun h hh => (hF1 h hh).2)
    rw [hF2]
    exact hsq
  -- (h) the membership in a complex block
  have hmemB : ∀ h ∈ F, ∀ y : Fin t ↪ Fin f.natDegree,
      y ∈ blk h ↔ aeval (tupleValC t ℓ c y) h = 0 := by
    intro h hh y
    simp only [blk]
    rw [mem_run_blockP hO]
    exact ⟨fun hp => (mem_block_iff hO hg hc1 hinj (hF1 h hh).1 (hF1 h hh).2
        (hroots h hh) y).1 hp.2,
      fun h0 => ⟨mem_tupleList y, (mem_block_iff hO hg hc1 hinj (hF1 h hh).1 (hF1 h hh).2
        (hroots h hh) y).2 h0⟩⟩
  -- (i) the complex blocks are nonempty, disjoint and distinct
  have hout_ne : ∀ B ∈ F.map blk, B ≠ [] := by
    intro B hB
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hB
    obtain ⟨z, hz⟩ := exists_complex_root (hF1 h hh).1 (hF1 h hh).2
    obtain ⟨x, rfl⟩ := hroots h hh z hz
    exact List.ne_nil_of_mem ((hmemB h hh x).2 hz)
  have hout_disj : BlocksDisjoint (F.map blk) := by
    intro B₁ hB₁ B₂ hB₂ x hx₁ hx₂
    obtain ⟨h₁, hh₁, rfl⟩ := List.mem_map.1 hB₁
    obtain ⟨h₂, hh₂, rfl⟩ := List.mem_map.1 hB₂
    rw [eq_of_monic_irreducible_common_root (hF1 h₁ hh₁).1 (hF1 h₂ hh₂).1
      (hF1 h₁ hh₁).2 (hF1 h₂ hh₂).2 ((hmemB h₁ hh₁ x).1 hx₁) ((hmemB h₂ hh₂ x).1 hx₂)]
  have hout_nodup : (F.map blk).Nodup := by
    refine hFnodup.map_on ?_
    intro h₁ hh₁ h₂ hh₂ heq
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _
      (hout_ne _ (List.mem_map_of_mem (f := blk) hh₁))
    have hy₂ : y ∈ blk h₂ := by rw [← heq]; exact hy
    exact eq_of_monic_irreducible_common_root (hF1 h₁ hh₁).1 (hF1 h₂ hh₂).1
      (hF1 h₁ hh₁).2 (hF1 h₂ hh₂).2 ((hmemB h₁ hh₁ y).1 hy) ((hmemB h₂ hh₂ y).1 hy₂)
  -- (j) the orbit partition
  have hout : TupOK t (GalLab f ℓ) (F.map blk) := by
    have h' := tupleOrb_spec (O := O) (f := f) (a := a) (ℓ := ℓ) hO hg t
    rw [hrunTuple] at h'
    exact h'
  -- (k) the residue blocks cover
  have hres_cover : ∀ x : Fin t ↪ Fin f.natDegree,
      ∃ B ∈ residueBlocksTC t f.natDegree p (modBE p m) c R F, x ∈ B := by
    intro x
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hfind_some x)
    have hjlt : j < F.length := by
      have hmem := List.mem_of_find?_eq_some hj
      rwa [List.mem_range] at hmem
    have horb : orbIndexTC t f.natDegree p (modBE p m) c R F x = j := by
      rw [orbIndexTC_eq_getD, hj]
      rfl
    have hxB : x ∈ (tupleList t f.natDegree).filter
        (fun y => orbIndexTC t f.natDegree p (modBE p m) c R F y == j) := by
      rw [List.mem_filter]
      exact ⟨mem_tupleList x, by rw [horb]; simp⟩
    exact ⟨_, mem_residueBlocksTC.2 ⟨j, hjlt, rfl, List.ne_nil_of_mem hxB⟩, hxB⟩
  -- (l) every residue block is nonempty, so the two partitions have the same number of blocks
  have hBne : ∀ j, j < F.length → ((tupleList t f.natDegree).filter
      (fun x => orbIndexTC t f.natDegree p (modBE p m) c R F x == j)) ≠ [] := by
    intro j hj
    have hmemF : F.getD j 0 ∈ F := by
      rw [List.getD_eq_getElem F 0 hj]
      exact List.getElem_mem _
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _
      (hout_ne _ (List.mem_map_of_mem (f := blk) hmemF))
    have hyv : aeval (tupleValC t ℓ c y) (F.getD j 0) = 0 := (hmemB _ hmemF y).1 hy
    have hxρ : (y.trans (relab ℓ' ℓ).symm.toEmbedding).trans (relab ℓ' ℓ) = y := by ext i; simp
    have htrue : orbTest p (modBE p m) c t R F (y.trans (relab ℓ' ℓ).symm.toEmbedding) j = true := by
      rw [← htransport _ hj, ← exprVal_tupleAct_relab ℓ ℓ' c (y.trans (relab ℓ' ℓ).symm.toEmbedding),
        hxρ]
      exact hyv
    have hprev : ∀ k < j,
        orbTest p (modBE p m) c t R F (y.trans (relab ℓ' ℓ).symm.toEmbedding) k = false := by
      intro k hk
      rcases hb : orbTest p (modBE p m) c t R F (y.trans (relab ℓ' ℓ).symm.toEmbedding) k with _ | _
      · rfl
      · exfalso
        have hk0 : aeval (exprVal ℓ' (tupleExpr c (y.trans (relab ℓ' ℓ).symm.toEmbedding)))
            (F.getD k 0) = 0 :=
          (htransport (y.trans (relab ℓ' ℓ).symm.toEmbedding) (j := k) (by omega)).2 hb
        rw [← exprVal_tupleAct_relab ℓ ℓ' c (y.trans (relab ℓ' ℓ).symm.toEmbedding), hxρ] at hk0
        have hkmem : F.getD k 0 ∈ F := by
          rw [List.getD_eq_getElem F 0 (by omega)]
          exact List.getElem_mem _
        have heq : F.getD k 0 = F.getD j 0 :=
          eq_of_monic_irreducible_common_root (hF1 _ hkmem).1 (hF1 _ hmemF).1
            (hF1 _ hkmem).2 (hF1 _ hmemF).2 hk0 hyv
        rw [List.getD_eq_getElem F 0 (by omega), List.getD_eq_getElem F 0 hj] at heq
        have hkj : k = j :=
          (hFnodup.getElem_inj_iff (i := k) (hi := by omega) (j := j) (hj := hj)).1 heq
        omega
    have horb : orbIndexTC t f.natDegree p (modBE p m) c R F
        (y.trans (relab ℓ' ℓ).symm.toEmbedding) = j :=
      orbIndexTC_eq_of_first (p := p) (mB := modBE p m) (c := c) (R := R) (Hs := F) hj htrue hprev
    refine List.ne_nil_of_mem (a := y.trans (relab ℓ' ℓ).symm.toEmbedding) ?_
    rw [List.mem_filter]
    exact ⟨mem_tupleList _, by rw [horb]; simp⟩
  have hres_len : (residueBlocksTC t f.natDegree p (modBE p m) c R F).length = F.length := by
    have h := length_filterMap_some (l := List.range F.length)
      (f := fun j => if ((tupleList t f.natDegree).filter
          (fun x => orbIndexTC t f.natDegree p (modBE p m) c R F x == j)).isEmpty = true
        then (none : Option (List (Fin t ↪ Fin f.natDegree)))
        else some ((tupleList t f.natDegree).filter
          (fun x => orbIndexTC t f.natDegree p (modBE p m) c R F x == j)))
      (g := fun j => (tupleList t f.natDegree).filter
        (fun x => orbIndexTC t f.natDegree p (modBE p m) c R F x == j))
      (by
        intro j hj
        rw [List.mem_range] at hj
        rw [if_neg]
        intro hnil
        exact hBne j hj (by simpa using hnil))
    simpa [residueBlocksTC, List.length_range] using h
  -- (m) the bridge
  have hρ : structureOKT t f.natDegree (F.map blk) (residueBlocksTC t f.natDegree p (modBE p m) c R F)
      (relab ℓ' ℓ) = true := by
    rw [← hrunTuple]
    exact structureOKT_residueBlocksTC hO hg hR hd hcomp t c hc hinj hRc hF hdR
  have hout_len : (F.map blk).length = F.length := by simp
  rw [hrunTuple]
  exact ⟨hout, hout_ne, hout_disj, hout_nodup, hres_cover,
    (by
      show (residueBlocksTC t f.natDegree p (modBE p m) c R F).length = (F.map blk).length
      rw [hres_len, hout_len]),
    hρ⟩


end GaloisGroups.E2E.OuterSubs

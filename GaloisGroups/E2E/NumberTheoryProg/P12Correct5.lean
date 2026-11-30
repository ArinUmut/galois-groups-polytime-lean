import GaloisGroups.E2E.NumberTheoryProg.P12Correct4

/-!
# Proposition 1.2: correctness of the steps after the norm polynomial

**`red12Core_correct`**: for `GoodInput h a ℓ`, `k ≥ 2`, quintic data `QuinticData h` with
`A = toPoly Al`, `y`, and `N` with `N = ∏ g_i` over `ℂ`: for every oracle meeting `Level0Spec` and
every algorithm `primAlg` for primitive Galois groups,
`genGroup ((red12Core primAlg h a Al y N).run O) = GalLab h ℓ`. **`red12Tail_correct`** instantiates
`N = intPoly (normPoly …)`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory

variable {O : GOracle}

set_option maxHeartbeats 3200000 in
/-- **Correctness of the steps after the norm polynomial.** -/
theorem red12Core_correct (hO : Level0Spec O) {primAlg : PrimProg}
    (hprim : PrimitiveAlgorithmSized primAlg) {h : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling h}
    (hg : GoodInput h a ℓ) (hk : 2 ≤ h.natDegree) (Q : QuinticData h) {Al : List ℤ}
    (hAl : Q.A = toPoly Al) (hAlen : Al.length = 6) {y : ℤ} (hy : Q.y = y) {N : ℤ[X]}
    (hN : N.map (Int.castRingHom ℂ) = ∏ i, gC ℓ Q i) :
    genGroup ((red12Core primAlg h a Al y N).run O) = GalLab h ℓ := by
  classical
  obtain ⟨hh, hirr, hlab⟩ := hg
  have hsep : (fQ h).Separable := (GoodInput.sepInput ⟨hh, hirr, hlab⟩).2.1
  have hk1 : 1 ≤ h.natDegree := by omega
  have hy0 : y ≠ 0 := by rw [← hy]; exact y_ne_zero Q
  obtain ⟨hNm, hNdeg, hNsep, hNirr, hsepg, hrootN, hdisj⟩ := N_facts ℓ Q hh hirr hk1 hN
  have hNpos : 0 < N.natDegree := by rw [hNdeg]; omega
  have hN0 := N_coeff_zero_ne ℓ Q hrootN
  -- Pan
  obtain ⟨ℓN, hblen, hlabN, happ⟩ := pan_labels hO hNm hNsep (coordPrec N h Al)
    (by unfold coordPrec; omega)
  have hgN : GoodInput N (ansRoots O N (coordPrec N h Al)) ℓN := ⟨hNm, hNirr, hlabN⟩
  -- coordinates
  have hmapC : N.map (Int.castRingHom ℂ) = (fQ N).map (algebraMap ℚ ℂ) := by
    rw [fQ, Polynomial.map_map]; rfl
  have hroot : ∀ t, ∃ i, (gC ℓ Q i).IsRoot (ℓN t) := fun t => by
    apply (hrootN _).1
    have := (ℓN t).2
    rw [mem_rootSet, aeval_def, eval₂_eq_eval_map] at this
    rw [IsRoot.def, hmapC]
    exact this.2
  choose co hco using hroot
  have hrel : ∀ t, evalC Al (ℓN t) + y * ℓ (co t) * ℓN t = 0 := fun t => by
    have := (gC_root_iff ℓ Q Al hAl (co t) _).1 (hco t); rwa [hy] at this
  have hmatch : ∀ t : Fin N.natDegree,
      (matchLabelP h a (coordPt h Al y ((ansRoots O N (coordPrec N h Al)).getD t (0, 0)))).run O =
        some (co t) := fun t =>
    matchLabel_spec hO ⟨hh, hirr, hlab⟩ _ _
      (coordPt_match hNm hNsep ℓN hN0 hh hsep ℓ Al hAlen hy0 t (co t) (hrel t) _ (happ t))
  -- the run
  unfold red12Core
  simp only [Prog.run_bind]
  have hb : (ask (Query.approxRoots N (coordPrec N h Al))).run O = ansRoots O N (coordPrec N h Al) :=
    rfl
  rw [hb, Prog.run_mapM]
  generalize hbg : ansRoots O N (coordPrec N h Al) = b at hblen hlabN happ hgN hmatch
  set coords := b.map fun z => (matchLabelP h a (coordPt h Al y z)).run O with hcdef
  have hclen : coords.length = N.natDegree := by rw [hcdef, List.length_map, hblen]
  have hcget : ∀ t : Fin N.natDegree, coords.getD t none = some (co t) := by
    intro t
    rw [hcdef, List.getD_eq_getElem _ _ (by rw [List.length_map, hblen]; exact t.2),
      List.getElem_map, ← hmatch t, List.getD_eq_getElem _ _ (by rw [hblen]; exact t.2)]
  have h5 := card_coord_eq_five ℓ Q hNm ℓN hrootN hdisj hsepg co hco
  have hgrp := coordGroups_eq coords hclen co hcget
  have hok : 0 < N.natDegree ∧ b.length = N.natDegree ∧
      ∀ i, (coordGroups h.natDegree coords i).length = 5 := by
    refine ⟨hNpos, hblen, fun i => ?_⟩
    rw [length_coordGroups coords hclen co hcget i, h5 i]
  rw [dif_pos hok]
  set grp := coordGroups h.natDegree coords with hgrpdef
  -- the enumeration `ξ`
  have hvar : ∀ i j, co (varOf hok.1 grp i j) = i := by
    intro i j
    obtain ⟨-, t, ht, hti⟩ := groups_facts co i (h5 i) j
    have : varOf hok.1 grp i j = t := by
      apply Fin.ext
      simp only [varOf]
      rw [hgrp i, ht, Nat.mod_eq_of_lt t.2]
    rw [this, hti]
  set ξ : Fin h.natDegree → Fin 5 → ℂ := fun i j => (ℓN (varOf hok.1 grp i j) : ℂ) with hξdef
  have hξ : ∀ i j, (gC ℓ Q i).IsRoot (ξ i j) := fun i j => by
    have := hco (varOf hok.1 grp i j); rw [hvar] at this; exact this
  have hξi : ∀ i, Function.Injective (ξ i) := by
    intro i j j' hjj
    have h1 : varOf hok.1 grp i j = varOf hok.1 grp i j' :=
      ℓN.injective (Subtype.ext hjj)
    obtain ⟨-, t, ht, -⟩ := groups_facts co i (h5 i) j
    obtain ⟨-, t', ht', -⟩ := groups_facts co i (h5 i) j'
    apply groups_inj co i (h5 i)
    have h2 := congrArg Fin.val h1
    simp only [varOf] at h2
    rw [hgrp i, ht, ht', Nat.mod_eq_of_lt t.2, Nat.mod_eq_of_lt t'.2] at h2
    rw [ht, ht', h2]
  obtain ⟨B, i₀, hBξ, hτr, htop, hcoord, hinert⟩ := exists_blocks ℓ Q hh hirr hk1 hN ξ hξ hξi
  obtain ⟨c₀, hc₀1, hc₀2, hc₀inj⟩ := B.exists_Phi_injective
  -- values of the expressions
  have hval : ∀ c' m, slpVal ℓN (phiSLP hok.1 grp (2 * h.natDegree) c' m) =
      PhiC ξ (2 * h.natDegree) c' (decode (rfl : 5 ^ h.natDegree = 5 ^ h.natDegree) m) :=
    fun c' m => slpVal_phiSLP ℓN hok.1 grp _ c' m
  have hP : ∀ c' w, PhiC ξ (2 * h.natDegree) c' w =
      ((B.Phi (2 * h.natDegree) c' w : Lf N) : ℂ) := fun c' w => by
    simp only [Blocks.Phi, PhiC]; push_cast; simp only [hBξ]
  have hmemN : ∀ t, (ℓN t : ℂ) ∈ Lf N := fun t => Core.mem_rootField _ _ (ℓN t).2
  have hstab : ∀ c', ∀ π ∈ GalLab N ℓN,
      (Finset.univ.val.map fun m => slpVal ℓN ((phiSLP hok.1 grp (2 * h.natDegree) c' m).relabel π)) =
        Finset.univ.val.map fun m => slpVal ℓN (phiSLP hok.1 grp (2 * h.natDegree) c' m) := by
    intro c' π hπ
    obtain ⟨ρ, hρ⟩ := (galLab_iff_L ℓN (Lf N) hmemN π).1 hπ
    have hrel' : ∀ m, slpVal ℓN ((phiSLP hok.1 grp (2 * h.natDegree) c' m).relabel π) =
        PhiC ξ (2 * h.natDegree) c' (B.actFun ρ (decode rfl m)) := by
      intro m
      rw [slpVal_relabel_phiSLP, ← phiC_act B ξ hBξ ρ]
      congr 1
      funext i j
      rw [← hρ]
      congr 2
      exact Subtype.ext (hBξ i j).symm
    simp only [hrel', hval]
    have hpi := isPiOf_piOf (B := B) (hn := (rfl : 5 ^ h.natDegree = 5 ^ h.natDegree)) ρ
    have : (fun m => PhiC ξ (2 * h.natDegree) c' (B.actFun ρ (decode rfl m))) =
        (fun m => PhiC ξ (2 * h.natDegree) c' (decode rfl m)) ∘
          piOf (B := B) (hn := (rfl : 5 ^ h.natDegree = 5 ^ h.natDegree)) ρ := by
      funext m; simp only [Function.comp_apply, hpi m]
    rw [this, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  have hinjv : ∀ c', Function.Injective (B.Phi (2 * h.natDegree) c') →
      Function.Injective fun m => slpVal ℓN (phiSLP hok.1 grp (2 * h.natDegree) c' m) := by
    intro c' hc m m' hmm
    simp only [hval, hP] at hmm
    have := hc (Subtype.val_injective hmm)
    exact (decodeEquiv (rfl : 5 ^ h.natDegree = 5 ^ h.natDegree)).injective this
  have hspec := fun c' => labRes_spec hO hgN (5 ^ h.natDegree)
    (phiSLP hok.1 grp (2 * h.natDegree) c') (hstab c')
  have hex : ∃ c < cMax h.natDegree,
      (labResP N b (5 ^ h.natDegree) (phiSLP hok.1 grp (2 * h.natDegree) (c + 1))).run O ≠ none := by
    refine ⟨c₀ - 1, by unfold cMax; omega, ?_⟩
    rw [show c₀ - 1 + 1 = c₀ by omega]
    intro h0
    exact ((hspec c₀).1.1 h0) (hinjv c₀ hc₀inj)
  obtain ⟨hfind1, hfind2⟩ := findRes_spec (O := O) N b h.natDegree
    (fun c' => phiSLP hok.1 grp (2 * h.natDegree) c')
  obtain ⟨⟨F, bf⟩, hres⟩ := Option.ne_none_iff_exists'.1 (hfind2 hex)
  obtain ⟨c', -, hc'⟩ := hfind1 _ hres
  unfold red12Fin
  simp only [Prog.run_bind]
  rw [hres]
  simp only [Prog.run_bind, Prog.run_pure]
  obtain ⟨hFmap, happroxF⟩ := (hspec (c' + 1)).2 F bf hc'
  have hinjF : Function.Injective fun m => slpVal ℓN (phiSLP hok.1 grp (2 * h.natDegree) (c' + 1) m) := by
    by_contra hni
    rw [← (hspec (c' + 1)).1] at hni
    rw [hni] at hc'
    simp at hc'
  obtain ⟨hn, ℓF, hFm, hFsep, hℓF⟩ := f_labelling F _ hFmap hinjF
  have hf : F.map (Int.castRingHom ℂ) = ∏ m : Fin F.natDegree,
      (X - C (PhiC ξ (2 * h.natDegree) (c' + 1) (decode hn m))) := by
    rw [hFmap]
    refine (Fintype.prod_equiv (finCongr hn) _ _ fun m => ?_).symm
    rw [hval]; rfl
  have hinjf : Function.Injective fun m : Fin F.natDegree =>
      PhiC ξ (2 * h.natDegree) (c' + 1) (decode hn m) := by
    intro m m' hmm
    have := hinjF (a₁ := Fin.cast hn m) (a₂ := Fin.cast hn m') (by
      simp only [hval]; exact hmm)
    exact Fin.cast_injective hn this
  have hℓf : ∀ m, (ℓF m : ℂ) = PhiC ξ (2 * h.natDegree) (c' + 1) (decode hn m) := by
    intro m; rw [hℓF, hval]; rfl
  obtain ⟨hprimF, hread⟩ := prop12_main ℓ Q hh hirr hk1 hN ξ hξ hξi (c' + 1) F hn hf hinjf ℓF hℓf
  have hirrF : Irreducible F := by
    have hmemF : ∀ z ∈ (fQ F).rootSet ℂ, z ∈ Lf N := by
      intro z hz
      obtain ⟨m, hm⟩ := ℓF.surjective ⟨z, hz⟩
      have : z = (ℓF m : ℂ) := by rw [hm]
      rw [this, hℓf, hP]; exact (B.Phi _ _ _).2
    refine irreducible_of_transitive hFm hFsep (Lf N) hmemF ?_ (by rw [hn]; positivity)
    intro x yy hx hyy
    let _ := B.mulAction
    haveI := B.isPreprimitive i₀ htop (fun a _ => hcoord a) hinert
    obtain ⟨m, hm⟩ := ℓF.surjective ⟨x, hx⟩
    obtain ⟨m', hm'⟩ := ℓF.surjective ⟨yy, hyy⟩
    obtain ⟨ρ, hρ⟩ := MulAction.exists_smul_eq (Lf N ≃ₐ[ℚ] Lf N) (decode hn m) (decode hn m')
    have hx' : x = B.Phi (2 * h.natDegree) (c' + 1) (decode hn m) := by
      apply Subtype.ext
      rw [← hP, ← hℓf, hm]
    have hy' : yy = B.Phi (2 * h.natDegree) (c' + 1) (decode hn m') := by
      apply Subtype.ext
      rw [← hP, ← hℓf, hm']
    refine ⟨ρ, ?_⟩
    rw [hx', hy', ← hρ]
    exact B.Phi_smul _ _ ρ _
  have hlabF : LabelledBy (fQ F) bf ℓF := by
    obtain ⟨hlen, hcl⟩ := happroxF
    refine ⟨by rw [hlen, hn], fun i j hij => ?_⟩
    have := hcl (Fin.cast hn i) (Fin.cast hn j) (fun h0 => hij (Fin.cast_injective hn h0))
    rw [hℓf, hℓf]
    simp only [hval] at this
    exact this
  have hgens := (hprim O hO).1 F bf ℓF ⟨hFm, hirrF, hlabF⟩ hprimF
  exact hread _ hgens

/-- **Correctness of the steps after the quintic.** -/
theorem red12Tail_correct (hO : Level0Spec O) {primAlg : PrimProg}
    (hprim : PrimitiveAlgorithmSized primAlg) {h : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling h}
    (hg : GoodInput h a ℓ) (hk : 2 ≤ h.natDegree) (Q : QuinticData h) {Al : List ℤ}
    (hAl : Q.A = toPoly Al) (hAlen : Al.length = 6) {y : ℤ} (hy : Q.y = y) :
    genGroup ((red12Tail primAlg h a Al y).run O) = GalLab h ℓ :=
  red12Core_correct hO hprim hg hk Q hAl hAlen hy
    (N_map_eq ℓ Q hg.1 (GoodInput.sepInput hg).2.1 hAl hy)

end GaloisGroups.E2E.NumberTheoryProg

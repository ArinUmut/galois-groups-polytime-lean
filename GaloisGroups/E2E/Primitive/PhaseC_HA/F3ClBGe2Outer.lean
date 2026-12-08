import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.Sep

/-!
# `F3.cl b ≥ 2` Affine Outer Solver (`PhaseC_HA/F3ClBGe2Outer.lean`)

Top-level soundness, completeness (on `.sl`, `.sp`, `.su`, and odd-`p` `.orth` recognized models),
and polynomial cost for `f3ClBGe2OuterCoreP`, `f3ClBGe2QRHFreeP`, and `f3ClBGe2P`, assembling
`PhaseC_HA/F3ClBGe2Outer/Sep.lean` with `solveAffineOuterK0P`.

Open scope items:
- Even-characteristic orthogonal (`M.p = 2 ∧ M.polar.xType = .orth`) returns `none` when
  `dicksonP? = none`; closing `IsHABranchQRHFreeAlg IsF3ClBGe2NoEvenOrthGal f3ClBGe2QRHFreeP`
  or `IsHABranchQRHFreeAlg IsF3ClBGe2Gal` requires either ruling out `M.p = 2 ∧ M.polar.xType = .orth`
  on recovered models under `IsF3ClBGe2NoEvenOrthGal`, or wiring the char-2 `.orth` cosets,
  `S₀` generators, multilinear pairs, and `OuterShared.Orth2fKSN` Dickson bridge.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd | apply polyB_max)

noncomputable section

section TopLevel

variable {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
  {M : F3ClBGe2Model f.natDegree}

/-- Build `AffineOuterSpec` from `C2Ctx` plus verified `s0Gens`, `cosetsA0`, and `E0`. -/
lemma c2_affineOuterSpec (hLit : PrimitiveLiterature) [Fact (Nat.Prime M.p)]
    (C : C2Ctx f a ℓ M) (hg : GoodInput f a ℓ)
    (hp2 : M.polar.xType = .orth → M.p ≠ 2)
    {ζ : Fin (M.p ^ M.dQ)} (_hζ0 : C.ρ ζ ≠ 0)
    (_hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x)
    (dOrth : Fin (M.p ^ M.dQ))
    (hdOrth : M.polar.xType = .orth → ∀ Qmat Q, M.polar.omegaQ = some Qmat →
      (QuadraticMap.polarBilin Q).Nondegenerate →
      (∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) →
      (letI := C.hpF
       ((scalarHom (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) (-1) :
         GammaL (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)) :
         Perm (Fin M.a₀ → GaloisField M.p M.dQ)) ∈
         OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q ↔
       M.a₀ % 2 = 0 ∧ dOrth = C.ops.one))
    {s0Gens cosetsA0 : List (Perm (Fin f.natDegree))}
    (hs0_some : c2S0Gens? C.eT M C.ops ζ dOrth = some s0Gens)
    (hcos_one : (1 : Perm (Fin f.natDegree)) ∈ cosetsA0)
    (hcos_mem : ∀ c ∈ cosetsA0, c ∈ C.A₀)
    (hcos_cov : ∀ g ∈ C.A₀, ∃ c ∈ cosetsA0, ∃ s ∈ C.S₀, g = c * s)
    (hcos_uniq : ∀ (i j : Fin cosetsA0.length) (s : Perm (Fin f.natDegree)),
      s ∈ C.S₀ → cosetsA0[i.1]'i.2 = cosetsA0[j.1]'j.2 * s → i = j)
    {E0 : List (SLP f.natDegree)}
    (hE0_inv : ∀ Q ∈ E0, ∀ s ∈ C.S₀, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x) :
    AffineOuterSpec f a ℓ C.src0 M.transGens s0Gens cosetsA0 E0 C.A₀ := by
  obtain ⟨hv_le, hv_tr⟩ := c2_vTrans_spec C
  obtain ⟨_, hs0_eq_fn⟩ := (c2S0Gens?_spec C hp2 ζ dOrth hdOrth).2 s0Gens hs0_some
  have hs0_eq : genGroup s0Gens = C.S₀ := hs0_eq_fn hLit
  refine ⟨hg, hv_le, fun v => let ⟨t, ht, htv, _⟩ := hv_tr v; ⟨t, ht, htv⟩,
    fun s hs => (C.s0_le_g0 (hs0_eq ▸ hs)).1,
    fun s hs => (C.s0_le_g0 (hs0_eq ▸ hs)).2,
    fun g hg => hg.1,
    fun g hgG hgs => C.g0_le_a0 ⟨hgG, hgs⟩,
    fun g hg s hs => by
      rw [hs0_eq] at hs ⊢
      exact Subgroup.mem_subgroupOf.1 ((C.s0_normal_a0).conj_mem ⟨s, C.s0_le_a0 hs⟩ hs ⟨g, hg⟩),
    hcos_mem, hcos_one,
    fun g hg => let ⟨c, hc, s, hs, hcs⟩ := hcos_cov g hg; ⟨c, hc, s, hs0_eq ▸ hs, hcs⟩,
    fun i j s hs heq => hcos_uniq i j s (hs0_eq ▸ hs) (by simpa using heq),
    fun Q hQ s hs x => hE0_inv Q hQ s (hs0_eq ▸ hs) x⟩

private lemma c2_extraOpt_sound {O : GOracle} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hp2 : M.polar.xType = .orth → M.p ≠ 2)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x)
    (cosetsA0 : List (Perm (Fin f.natDegree)))
    (gSO? : Option (Perm (Fin f.natDegree)))
    {E_spin : List (SLP f.natDegree)}
    (hrun : (match M.polar.xType, gSO? with
      | .orth, some gSO =>
        let eZ := zvecEquivFin M.p M.dQ M.hp
        match M.polar.omegaQ with
        | none => pure none
        | some qMatRaw =>
          let qMat : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => eZ (qMatRaw i j)
          if M.a₀ % 2 == 0 then
            let w0 := stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩
            let s1Pts := ((allVecsListQ (List.finRange (M.p ^ M.dQ)) M.a₀).filter
              (fun (u : Fin M.a₀ → Fin (M.p ^ M.dQ)) =>
                evalQuadMat C.ops M.a₀ qMat u == C.ops.one)).map
              (fun (u : Fin M.a₀ → Fin (M.p ^ M.dQ)) =>
                c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i))
            if _hs1 : s1Pts.length ≤ f.natDegree then
              pure (some [vdmSubsetSLP (s1Pts.map varSLP) ((List.finRange f.natDegree).take s1Pts.length)])
            else pure none
          else
            let sLines := c2SingLinesPV C.eT M C.ops qMat ζ
            if _hsl : sLines.length ≤ f.natDegree then
              firstSomeM (fun u0 => do
                let dS := c2DeltaProjVdmSLP u0 sLines
                let ok ← cosetsA0.foldlM (fun acc c =>
                  if !acc then pure false else
                    sepTestSLPsP f a (f.natDegree * cosetsA0.length) [c, c * gSO] [dS]) true
                pure (if ok then some [dS] else none))
                (List.range (cosetsA0.length * sLines.length * sLines.length * (M.p ^ M.dQ) + 1))
            else pure none
      | _, _ => pure (some [])).run O = some E_spin)
    (hSpin : M.polar.xType = .orth → ∃ gSO, gSO? = some gSO ∧ gSO ∈ C.A₀ ∧ gSO ∉ C.S₀ ∧
      ∃ Qmat Qform e₀ w₀ he0 hw0, M.polar.omegaQ = some Qmat ∧
        (QuadraticMap.polarBilin Qform).Nondegenerate ∧
        (∀ u, Qform u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) ∧
        Qform e₀ = 1 ∧ ¬ IsSquare (Qform w₀) ∧
        (letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
         letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
         ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
           C.ι (M.vecIdx (gSO x)) =
             C.eA.symm (reflV Qform e₀ he0 (reflV Qform w₀ hw0 u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w)) :
    ∀ P ∈ E_spin, ∀ s ∈ C.S₀, ∀ x : Fin f.natDegree → ℂ, P.eval (x ∘ ⇑s) = P.eval x := by
  intro P hP s hs x
  cases hxt : M.polar.xType with
  | sl => rw [hxt] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun; subst hrun; cases hP
  | sp => rw [hxt] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun; subst hrun; cases hP
  | su => rw [hxt] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun; subst hrun; cases hP
  | orth =>
    obtain ⟨gSO, hgSO_eq, _, _, Qmat, Qform, e₀, w₀, he0, hw0, hQ_some, hQnd, hQeq, he0_Q, hw0_nsq, hgSO_tm⟩ :=
      hSpin hxt
    rw [hxt, hgSO_eq] at hrun
    dsimp only at hrun
    rw [hQ_some] at hrun
    dsimp only at hrun
    by_cases hpar : (M.a₀ % 2 == 0) = true
    · simp only [hpar, ↓reduceIte] at hrun
      have ha_even : M.a₀ % 2 = 0 := by simpa using hpar
      split_ifs at hrun with hs1
      · simp only [Prog.run_pure', Option.some.injEq] at hrun
        rw [← hrun, List.mem_singleton] at hP
        subst hP
        have hpr := c2_Espin_even_props C (hp2 hxt) hxt ha_even hQ_some hQnd hQeq he0_Q hw0_nsq hgSO_tm
        exact hpr.2.2.1 s hs x
      · simp only [Prog.run_pure'] at hrun; cases hrun
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hrun
      have ha_odd : M.a₀ % 2 = 1 := by simp only [beq_iff_eq] at hpar; omega
      split_ifs at hrun with hsl
      · obtain ⟨u0, _, hstep⟩ := firstSomeM_eq_some hrun
        simp only [Prog.run_bind, Prog.run_pure'] at hstep
        split_ifs at hstep with hok
        simp only [Option.some.injEq] at hstep
        rw [← hstep, List.mem_singleton] at hP
        subst hP
        have hpr := c2_Espin_odd_props C (hp2 hxt) hxt ha_odd hζ0 hζ hQ_some hQnd hQeq he0_Q hw0_nsq hgSO_tm
        exact hpr.2.1 u0 s hs x
      · simp only [Prog.run_pure'] at hrun; cases hrun

/-- Unconditional soundness of `f3ClBGe2OuterCoreP` (for any `dicksonP?`). -/
theorem f3ClBGe2OuterCoreP_sound (dicksonP? : Option C2Orth2fDicksonProg)
    (_hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f3ClBGe2OuterCoreP dicksonP? f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  unfold f3ClBGe2OuterCoreP at hrun
  rw [Prog.run_bind] at hrun
  cases hrec : (f3ClBGe2RecogP f a).run O with
  | none => rw [hrec] at hrun; simp at hrun
  | some M =>
    rw [hrec] at hrun; dsimp only at hrun
    have hV := f3ClBGe2RecogP_sound hO hPrimLit hg hprim hrec
    obtain ⟨C⟩ := exists_c2Ctx hV
    have := C.hpF
    by_cases hlen : M.transGens.length ≤ M.e ∧ M.e ≤ f.natDegree
    · rw [dite_eq_left hlen] at hrun
      cases heTc : c2TensorPermTable? M with
      | none => rw [heTc] at hrun; simp at hrun
      | some eT =>
        cases hζc : ffPrimGen? (M.p ^ M.dQ) (c2FFOpsOfFieldData M.hp M.fqData) with
        | none => rw [heTc, hζc] at hrun; simp at hrun
        | some ζ =>
          rw [heTc, hζc] at hrun; dsimp only at hrun
          have heT_eq : eT = C.eT := Option.some.inj (heTc.symm.trans C.eT_spec.1)
          subst heT_eq
          obtain ⟨ζ0, hζ0_some, hζ0_gen⟩ := ffPrimGen?_exists C.hdQ1 rfl C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.2.2.1
          have hζ_eq : ζ = ζ0 := Option.some.inj (hζc.symm.trans hζ0_some)
          subst hζ_eq
          have hζ0_nz : C.ρ ζ ≠ 0 := ffPrimGen?_ne_zero C.ρ C.hT.1 hζ0_some
          have hCops : c2FFOpsOfFieldData M.hp M.fqData = C.ops := rfl
          simp only [hCops] at hrun
          by_cases heven : (M.p == 2 && M.polar.xType == .orth) = true
          · simp only [heven, ↓reduceIte] at hrun
            cases dicksonP? with
            | none => simp only [Prog.run_pure'] at hrun; cases hrun
            | some _ => simp only [Prog.run_pure'] at hrun; cases hrun
          · simp only [heven, Bool.false_eq_true, ↓reduceIte] at hrun
            have hp2 : M.polar.xType = .orth → M.p ≠ 2 := fun hxt hp => by
              apply heven
              simp [hp, hxt]
            cases hcosc : c2CosetsA0? C.eT M C.ops
                (c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)) ζ with
            | none => rw [hcosc] at hrun; simp at hrun
            | some cosTriple =>
              rcases cosTriple with ⟨cosetsA0, dOrth, gSO?⟩
              rw [hcosc] at hrun; dsimp only at hrun
              by_cases hcos : cosetsA0.length ≤ f.natDegree ∧ 0 < cosetsA0.length
              · rw [dite_eq_left hcos] at hrun
                cases hs0c : c2S0Gens? C.eT M C.ops ζ dOrth with
                | none => rw [hs0c] at hrun; simp at hrun
                | some s0Gens =>
                  rw [hs0c] at hrun; dsimp only at hrun
                  by_cases hs0 : s0Gens.length ≤ f.natDegree * f.natDegree
                  · rw [dite_eq_left hs0] at hrun
                    by_cases hprs : (c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ).length ≤
                        f.natDegree * f.natDegree ∧
                        maxPairLen (c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ) ≤ f.natDegree
                    · rw [dite_eq_left hprs, Prog.run_bind] at hrun
                      cases hmsc : (multilinearSepFamilyP f a 3 (f.natDegree ^ 3 + f.natDegree ^ 2)
                          (c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ)).run O with
                      | none => rw [hmsc] at hrun; simp at hrun
                      | some ws =>
                        rw [hmsc] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
                        split at hrun
                        · simp only [Prog.run_pure'] at hrun; cases hrun
                        · next E_spin hexp =>
                          by_cases hl : (c2ProjLinesPV C.eT M C.ops ζ).length ≤ f.natDegree
                          · rw [dite_eq_left hl, Prog.run_bind] at hrun
                            cases hfc : (findFThetaU_P f a (M.p ^ M.dQ) (c2ProjLinesPV C.eT M C.ops ζ) cosetsA0
                                ((c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ).map
                                  (fun p => comboMultilinearSLP f.natDegree 3 ws p.1) ++ E_spin)
                                (cosetsA0.length * (c2ProjLinesPV C.eT M C.ops ζ).length * f.natDegree + 1)).run O with
                            | none => rw [hfc] at hrun; simp at hrun
                            | some E0 =>
                              rw [hfc] at hrun; dsimp only at hrun
                              obtain ⟨_, hcos_spec⟩ := c2CosetsA0?_spec C hPrimLit hp2 hζ0_nz hζ0_gen
                              obtain ⟨_, _, hcos_one, hcos_mem, hcos_cov, hcos_uniq, hdOrth, hSpin⟩ :=
                                hcos_spec cosetsA0 dOrth gSO? hcosc
                              have hEm_inv := c2_Emult_S0_inv C (ζ := ζ) ws
                              have hEs_inv := c2_extraOpt_sound C hp2 hζ0_nz hζ0_gen cosetsA0 gSO? hexp hSpin
                              have hE0_inv : ∀ P ∈ E0, ∀ s ∈ C.S₀, ∀ x : Fin f.natDegree → ℂ, P.eval (x ∘ ⇑s) = P.eval x := by
                                intro P hP s hs x
                                obtain ⟨u', _, rfl, _⟩ := findFThetaU_P_sound O (M.p ^ M.dQ) (c2ProjLinesPV C.eT M C.ops ζ)
                                  cosetsA0 _ _ hfc
                                rcases List.mem_append.1 hP with hPb | hPf
                                · rcases List.mem_append.1 hPb with hPm | hPs
                                  · exact hEm_inv P hPm s hs x
                                  · exact hEs_inv P hPs s hs x
                                · exact c2_fTheta_S0_inv C hζ0_nz hζ0_gen O u' P hPf s hs x
                              have hspec := c2_affineOuterSpec hPrimLit C hg hp2 hζ0_nz hζ0_gen dOrth hdOrth
                                hs0c hcos_one hcos_mem hcos_cov hcos_uniq hE0_inv
                              exact solveAffineOuterK0P_sound hO hspec hrun
                          · rw [dite_eq_right hl] at hrun; simp only [Prog.run_pure'] at hrun; cases hrun
                    · rw [dite_eq_right hprs] at hrun; simp only [Prog.run_pure'] at hrun; cases hrun
                  · rw [dite_eq_right hs0] at hrun; simp only [Prog.run_pure'] at hrun; cases hrun
              · rw [dite_eq_right hcos] at hrun; simp only [Prog.run_pure'] at hrun; cases hrun
    · rw [dite_eq_right hlen] at hrun; simp only [Prog.run_pure'] at hrun; cases hrun

/-- Completeness of `f3ClBGe2OuterCoreP` on any recognized model `M` satisfying `M.Valid f a ℓ`
and `M.polar.xType = .orth → M.p ≠ 2`. -/
theorem f3ClBGe2OuterCoreP_complete_of_valid (dicksonP? : Option C2Orth2fDicksonProg)
    (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : F3ClBGe2Model f.natDegree} (hrec : (f3ClBGe2RecogP f a).run O = some M)
    (hV : M.Valid f a ℓ) (hp2 : M.polar.xType = .orth → M.p ≠ 2) :
    ∃ gens, (f3ClBGe2OuterCoreP dicksonP? f a).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  obtain ⟨C⟩ := exists_c2Ctx hV
  have := C.hpF
  have hlen_trans : M.transGens.length ≤ M.e := (c2_recog_transGens_len hrec).le
  have he_le_n : M.e ≤ f.natDegree := by
    have hpow : M.e < M.p ^ M.e := Nat.lt_pow_self (by have := M.hp; omega)
    have hmn : M.p ^ M.e = f.natDegree := M.hn.symm
    omega
  have hlen : M.transGens.length ≤ M.e ∧ M.e ≤ f.natDegree := ⟨hlen_trans, he_le_n⟩
  have heTc : c2TensorPermTable? M = some C.eT := C.eT_spec.1
  obtain ⟨ζ, hζc, hζ_gen⟩ := ffPrimGen?_exists C.hdQ1 rfl C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.2.2.1
  have hζ0 : C.ρ ζ ≠ 0 := ffPrimGen?_ne_zero C.ρ C.hT.1 hζc
  have heven_false : (M.p == 2 && M.polar.xType == .orth) = false := by
    by_cases hxt : M.polar.xType = .orth
    · simp [hp2 hxt, hxt]
    · simp [hxt]
  let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
  obtain ⟨⟨cosetsA0, dOrth, gSO?, hcosc⟩, hcos_spec⟩ := c2CosetsA0?_spec C hPrimLit hp2 hζ0 hζ_gen
  obtain ⟨hcos_pos, hcos_le, hcos_one, hcos_mem, hcos_cov, hcos_uniq, hdOrth, hSpin⟩ :=
    hcos_spec cosetsA0 dOrth gSO? hcosc
  have hcos : cosetsA0.length ≤ f.natDegree ∧ 0 < cosetsA0.length := ⟨hcos_le, hcos_pos⟩
  obtain ⟨⟨s0Gens, hs0c⟩, hs0_spec⟩ := c2S0Gens?_spec C hp2 ζ dOrth hdOrth
  have hs0 : s0Gens.length ≤ f.natDegree * f.natDegree := (hs0_spec s0Gens hs0c).1
  obtain ⟨hp1, hp2m⟩ := c2_pairs_len_le C (ζ := ζ)
  have hprs : (c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ).length ≤
      f.natDegree * f.natDegree ∧
      maxPairLen (c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ) ≤ f.natDegree :=
    ⟨hp1, hp2m⟩
  obtain ⟨ws, hws_run, _, _, hws_sep⟩ := c2_multilinearSep_complete hO C hg hp2 hζ0 hζ_gen
  obtain ⟨E_spin, hEs_run, E0, hE0_run, hE0_inv⟩ :=
    c2_extraOpt_and_findFThetaU_complete hO hPrimLit C hg hp2 hζ0 hζ_gen cosetsA0 hcos_pos
      hcos_one hcos_mem hcos_cov hcos_uniq gSO? hSpin ws hws_sep
  have hl : (c2ProjLinesPV C.eT M C.ops ζ).length ≤ f.natDegree :=
    (c2_lines_len_le C (ζ := ζ)).1
  have hspec := c2_affineOuterSpec hPrimLit C hg hp2 hζ0 hζ_gen dOrth hdOrth
    hs0c hcos_one hcos_mem hcos_cov hcos_uniq hE0_inv
  obtain ⟨_, _, _, hE0_ok⟩ := findFThetaU_P_sound O (M.p ^ M.dQ) (c2ProjLinesPV C.eT M C.ops ζ)
    cosetsA0 _ _ hE0_run
  have hsep_E0 := sepTestSLPsP_sound hO hg (f.natDegree * cosetsA0.length) cosetsA0 E0 hE0_ok
  obtain ⟨gens, hsolve_run, hgen_eq⟩ := solveAffineOuterK0P_complete hO hspec (fun i j hij => hsep_E0 i j hij)
  refine ⟨gens, ?_, hgen_eq⟩
  unfold f3ClBGe2OuterCoreP
  rw [Prog.run_bind, hrec]
  dsimp only
  have hCops : c2FFOpsOfFieldData M.hp M.fqData = C.ops := rfl
  simp only [hCops]
  rw [dite_eq_left hlen, heTc, hζc]
  dsimp only
  rw [ite_eq_right (by simp [heven_false])]
  rw [hcosc]
  dsimp only
  rw [dite_eq_left hcos, hs0c]
  dsimp only
  rw [dite_eq_left hs0, dite_eq_left hprs, Prog.run_bind, hws_run]
  dsimp only
  dsimp only at hEs_run
  rw [Prog.run_bind]
  erw [hEs_run]
  dsimp only
  rw [dite_eq_left hl, Prog.run_bind, hE0_run]
  exact hsolve_run

/-- Completeness of `f3ClBGe2OuterCoreP` assuming `IsF3ClBGe2Gal f ℓ` and that the recognized
model does not hit `M.p = 2 ∧ M.polar.xType = .orth`. -/
theorem f3ClBGe2OuterCoreP_complete (dicksonP? : Option C2Orth2fDicksonProg)
    (_hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hf : IsF3ClBGe2Gal f ℓ)
    (hno2 : ∀ M : F3ClBGe2Model f.natDegree,
      (f3ClBGe2RecogP f a).run O = some M → M.polar.xType = .orth → M.p ≠ 2) :
    ∃ gens, (f3ClBGe2OuterCoreP dicksonP? f a).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  obtain ⟨M, hrec⟩ := f3ClBGe2RecogP_complete hO hPrimLit hg hf
  have hV := f3ClBGe2RecogP_sound hO hPrimLit hg hprim hrec
  exact f3ClBGe2OuterCoreP_complete_of_valid dicksonP? hPrimLit hO hg hrec hV (hno2 M hrec)

private lemma slpMeasure_vdmSubsetSLP_le {n : ℕ} (pts : List (SLP n)) (idxs : List (Fin n))
    (B_pts : ℕ) (hB : 1 ≤ B_pts) (hpts : ∀ P ∈ pts, slpMeasure P ≤ B_pts) :
    slpMeasure (vdmSubsetSLP pts idxs) ≤
      2 * (n * B_pts) + (4 * (idxs.length * idxs.length) + 1) +
        (2 * (idxs.length * idxs.length) + 1) +
        (4 * (idxs.length * idxs.length) + 2) * (B_pts + 1) + 10 := by
  let pairs := (List.finRange idxs.length).flatMap fun i =>
    ((List.finRange idxs.length).filter fun j => decide (i.1 < j.1)).map fun j =>
      SExpr.sub (.var idxs[j]) (.var idxs[i])
  have hplen : pairs.length ≤ idxs.length * idxs.length := by
    have hsub : ∀ i : Fin idxs.length,
        (((List.finRange idxs.length).filter fun j => decide (i.1 < j.1)).map fun j =>
          SExpr.sub (.var idxs[j]) (.var idxs[i])).length ≤ idxs.length := fun i => by
      rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
    have hfl : ∀ (l : List (Fin idxs.length)),
        (l.flatMap fun i => ((List.finRange idxs.length).filter fun j => decide (i.1 < j.1)).map fun j =>
          SExpr.sub (.var idxs[j]) (.var idxs[i])).length ≤ l.length * idxs.length := fun l => by
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        calc _ ≤ idxs.length + l.length * idxs.length := Nat.add_le_add (hsub i) ih
          _ = (l.length + 1) * idxs.length := by ring
    simpa [pairs] using hfl (List.finRange idxs.length)
  have hp_mem : ∀ e ∈ pairs, e.nodes ≤ 3 ∧ e.cbits = 0 ∧ e.tdeg ≤ 2 := by
    intro e he
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at he
    obtain ⟨i, j, -, rfl⟩ := he
    simp [SExpr.nodes, SExpr.cbits, SExpr.tdeg]
  let eV : SExpr n := vdmSubsetExpr idxs
  have heV_n : eV.nodes ≤ 4 * (idxs.length * idxs.length) + 1 := by
    have hn := SExpr.nodes_prodE pairs
    have hsum : (pairs.map fun e => e.nodes + 1).sum ≤ 4 * (idxs.length * idxs.length) := by
      refine (List.sum_le_length_nsmul _ 4 fun x hx => ?_).trans ?_
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; have := (hp_mem e he).1; omega
      · rw [List.length_map, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left 4 hplen
    change (SExpr.prodE pairs).nodes ≤ _
    omega
  have heV_c : eV.cbits ≤ 2 := by
    have hc := SExpr.cbits_prodE pairs
    have h0 : (pairs.map SExpr.cbits).sum = 0 := by
      rw [List.sum_eq_zero_iff]; intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact (hp_mem e he).2.1
    change (SExpr.prodE pairs).cbits ≤ 2
    omega
  have heV_d : eV.tdeg ≤ 2 * (idxs.length * idxs.length) + 1 := by
    have hd := SExpr.tdeg_prodE pairs
    have hsum : (pairs.map SExpr.tdeg).sum ≤ 2 * (idxs.length * idxs.length) := by
      refine (List.sum_le_length_nsmul _ 2 fun x hx => ?_).trans ?_
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact (hp_mem e he).2.2
      · rw [List.length_map, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left 2 hplen
    change (SExpr.prodE pairs).tdeg ≤ _
    omega
  have hcomp := OuterShared.composeSLPs_measure_le pts eV.toSLP
  have hgetD : ∀ s : ℕ, slpMeasure (pts.getD s ⟨[]⟩) ≤ B_pts := fun s => by
    by_cases hs : s < pts.length
    · rw [List.getD_eq_getElem _ _ hs]
      exact hpts _ (List.getElem_mem hs)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hs)]
      have h0 : slpMeasure (⟨[]⟩ : SLP n) = 0 := by
        unfold slpMeasure SLP.size SLP.deg SLP.degs slpScan
        simp
      change slpMeasure (⟨[]⟩ : SLP n) ≤ B_pts
      rw [h0]
      exact Nat.zero_le _
  have hzsG : ((List.range n).map fun s => (pts.getD s ⟨[]⟩).gates.length).sum ≤ n * B_pts := by
    refine (List.sum_le_length_nsmul _ B_pts fun m hm => ?_).trans (by simp [smul_eq_mul])
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hm
    have hm1 := hgetD s
    unfold slpMeasure SLP.size at hm1
    omega
  have hzsCB : ((List.range n).map fun s => ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum ≤ n * B_pts := by
    refine (List.sum_le_length_nsmul _ B_pts fun m hm => ?_).trans (by simp [smul_eq_mul])
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hm
    have hm1 := hgetD s
    unfold slpMeasure SLP.size at hm1
    omega
  have hzsD : ((List.range n).map fun s => (pts.getD s ⟨[]⟩).deg).foldr max 1 ≤ B_pts := by
    have hfold : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ B_pts) → l.foldr max 1 ≤ B_pts := fun l hl => by
      induction l with
      | nil => simp [hB]
      | cons a l ih =>
        simp only [List.foldr_cons]
        exact max_le (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    refine hfold _ fun x hx => ?_
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx
    have hm1 := hgetD s
    unfold slpMeasure at hm1
    omega
  have heV_sz : eV.toSLP.size = eV.nodes + eV.cbits := SExpr.size_toSLP eV
  have heV_dg : eV.toSLP.deg ≤ eV.tdeg := SExpr.deg_toSLP_le eV
  have heV_gl : eV.toSLP.gates.length ≤ eV.toSLP.size := by unfold SLP.size; omega
  have hmul : eV.toSLP.deg * (((List.range n).map fun s => (pts.getD s ⟨[]⟩).deg).foldr max 1 + 1) ≤
      (4 * (idxs.length * idxs.length) + 2) * (B_pts + 1) := by
    apply Nat.mul_le_mul
    · omega
    · omega
  have hmax : (OuterShared.composeSLPs pts eV.toSLP).deg ≤ (4 * (idxs.length * idxs.length) + 2) * (B_pts + 1) := by
    refine hcomp.2.2.2.trans (max_le ?_ hmul)
    have : B_pts ≤ (4 * (idxs.length * idxs.length) + 2) * (B_pts + 1) := by nlinarith
    omega
  unfold vdmSubsetSLP slpMeasure
  have hs1 := hcomp.2.2.1
  change (OuterShared.composeSLPs pts eV.toSLP).size + (OuterShared.composeSLPs pts eV.toSLP).deg ≤ _
  omega

private lemma slpMeasure_c2DeltaProjVdmSLP_le {n B_len : ℕ} (u0 : ℕ) (sLines : List (List (Fin n)))
    (hlen : ∀ P ∈ sLines, P.length ≤ B_len) :
    slpMeasure (c2DeltaProjVdmSLP u0 sLines) ≤
      let B_pts := 6 * B_len + B_len * bitLen (u0 : ℤ) + 6
      2 * (n * B_pts) + (4 * (sLines.length * sLines.length) + 1) +
        (2 * (sLines.length * sLines.length) + 1) +
        (4 * (sLines.length * sLines.length) + 2) * (B_pts + 1) + 10 := by
  let B_pts := 6 * B_len + B_len * bitLen (u0 : ℤ) + 6
  have hlp : ∀ P ∈ sLines, slpMeasure (lineProdExpr u0 P).toSLP ≤ B_pts := fun P hP => by
    have hfold : ∀ (l : List (Fin n)) (acc : SExpr n),
        let res := l.foldl (fun e v => SExpr.mul e (SExpr.add (.const (u0 : ℤ)) (.var v))) acc
        res.nodes = acc.nodes + 4 * l.length ∧
        res.cbits = acc.cbits + l.length * bitLen (u0 : ℤ) ∧
        res.tdeg = acc.tdeg + 2 * l.length := fun l => by
      induction l with
      | nil => intro acc; simp
      | cons v l ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        have := ih (SExpr.mul acc (SExpr.add (.const (u0 : ℤ)) (.var v)))
        simp only [SExpr.nodes, SExpr.cbits, SExpr.tdeg] at this
        have hlt : 1 ≤ bitLen (u0 : ℤ) := by unfold bitLen; exact Nat.succ_pos _
        have hmul_s : (l.length + 1) * bitLen (u0 : ℤ) = l.length * bitLen (u0 : ℤ) + bitLen (u0 : ℤ) :=
          Nat.succ_mul _ _
        omega
    obtain ⟨hn, hc, ht⟩ := hfold P (.const 1)
    have hm := SExpr.slpMeasure_toSLP_le (lineProdExpr u0 P)
    have hplen := hlen P hP
    have hmul : P.length * bitLen (u0 : ℤ) ≤ B_len * bitLen (u0 : ℤ) := Nat.mul_le_mul_right _ hplen
    have hcb1 : (SExpr.const (n := n) 1).cbits = 2 := by simp [SExpr.cbits, bitLen]
    have hmeas_le : (lineProdExpr u0 P).meas ≤ B_pts := by
      dsimp only [SExpr.meas, lineProdExpr, B_pts]
      simp only [SExpr.nodes, SExpr.tdeg] at hn hc ht
      rw [hcb1] at hc
      omega
    exact hm.trans hmeas_le
  have hm := slpMeasure_vdmSubsetSLP_le (sLines.map fun L => (lineProdExpr u0 L).toSLP)
    ((List.finRange n).take sLines.length) B_pts (by dsimp only [B_pts]; omega) fun Q hQ => by
      obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hQ
      exact hlp L hL
  have htake : ((List.finRange n).take sLines.length).length ≤ sLines.length := by
    rw [List.length_take, List.length_finRange]; exact Nat.min_le_left _ _
  have hsq : ((List.finRange n).take sLines.length).length * ((List.finRange n).take sLines.length).length ≤
      sLines.length * sLines.length := Nat.mul_le_mul htake htake
  unfold c2DeltaProjVdmSLP
  dsimp only
  refine hm.trans ?_
  gcongr

private lemma foldlM_sepTestSLPsP_cost {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (M_fam : ℕ) (gSO : Perm (Fin f.natDegree)) (dS : SLP f.natDegree) (B_one : ℕ)
    (hstep : ∀ c, (sepTestSLPsP f a M_fam [c, c * gSO] [dS]).cost O ≤ B_one)
    (cs : List (Perm (Fin f.natDegree))) (init : Bool) :
    (cs.foldlM (fun acc c => if !acc then pure false else
      sepTestSLPsP f a M_fam [c, c * gSO] [dS]) init).cost O ≤ cs.length * B_one := by
  induction cs generalizing init with
  | nil => simp [Prog.cost_pure']
  | cons c cs ih =>
    simp only [List.foldlM_cons]
    rw [Prog.cost_bind]
    by_cases hinit : init = true
    · subst hinit
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h1 : (sepTestSLPsP f a M_fam [c, c * gSO] [dS]).cost O ≤ B_one := hstep c
      have h2 := ih ((sepTestSLPsP f a M_fam [c, c * gSO] [dS]).run O)
      calc (sepTestSLPsP f a M_fam [c, c * gSO] [dS]).cost O +
            (cs.foldlM (fun acc c => if !acc then pure false else
              sepTestSLPsP f a M_fam [c, c * gSO] [dS])
              ((sepTestSLPsP f a M_fam [c, c * gSO] [dS]).run O)).cost O
          ≤ B_one + cs.length * B_one := Nat.add_le_add h1 h2
        _ = (cs.length + 1) * B_one := by ring
    · have hbf : (!init) = true := by cases init <;> simp at hinit ⊢
      simp only [hbf, ↓reduceIte, Prog.run_pure', Prog.cost_pure', zero_add, List.length_cons]
      exact (ih false).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

set_option maxHeartbeats 600000 in
/-- Polynomial cost bound for `f3ClBGe2OuterCoreP none` (= `f3ClBGe2QRHFreeP` and `f3ClBGe2P`). -/
theorem f3ClBGe2OuterCoreP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (f3ClBGe2OuterCoreP none f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kr, hKr⟩ := f3ClBGe2RecogP_cost hO hA
  obtain ⟨Km, hKm⟩ := cost_multilinearSepFamilyP hO hA
  obtain ⟨Cs, hCs⟩ := sepTestSLPsP_cost hO hA
  let B_pt : ℕ → ℕ := fun X => 6 * X + X * (X ^ 4 + 2) + 6
  let B_odd : ℕ → ℕ := fun X =>
    2 * (X * B_pt X) + (4 * (X * X) + 1) + (2 * (X * X) + 1) + (4 * (X * X) + 2) * (B_pt X + 1) + 10
  let B_even : ℕ → ℕ := fun X =>
    2 * (X * 2) + (4 * (X * X) + 1) + (2 * (X * X) + 1) + (4 * (X * X) + 2) * 3 + 10
  let B_d : ℕ → ℕ := fun X =>
    (X ^ 4 + 1) * (X * (Cs * (X + X + X ^ 2 + 2 + 1 + B_odd X + 2) ^ Cs)) + 1
  have hB_pt : PolyB B_pt := by dsimp only [B_pt]; polyB_auto
  have hB_odd : PolyB B_odd := by dsimp only [B_odd]; polyB_auto
  have hB_even : PolyB B_even := by dsimp only [B_even]; polyB_auto
  have hB_d : PolyB B_d := by dsimp only [B_d]; polyB_auto
  obtain ⟨Kd, hKd⟩ := hB_d
  let B_cos : ℕ → ℕ := fun X => X
  let B_s0 : ℕ → ℕ := fun X => X * X
  let B_em : ℕ → ℕ := fun X =>
    X ^ 2 + X ^ 2 * (X ^ 2 * (X * (3 * (2 * X + 4) + 5) + X ^ 2 + 7) + 3 * (X + 1) + X + X ^ 2 + 6)
  let B_es : ℕ → ℕ := fun X => 1 + max (B_even X) (B_odd X)
  let B_eb : ℕ → ℕ := fun X => B_em X + B_es X
  let B_ub : ℕ → ℕ := fun X => X * X * X + 1
  have hB_cos : PolyB B_cos := polyB_id
  have hB_s0 : PolyB B_s0 := polyB_mul polyB_id polyB_id
  have hB_em : PolyB B_em := by dsimp only [B_em]; polyB_auto
  have hB_es : PolyB B_es := polyB_add (polyB_const 1) (polyB_max hB_even hB_odd)
  have hB_eb : PolyB B_eb := polyB_add hB_em hB_es
  have hB_ub : PolyB B_ub := by dsimp only [B_ub]; polyB_auto
  obtain ⟨Kfs, hKfs⟩ := find_and_solve_cost_le hO hA hB_cos hB_s0 hB_eb hB_ub
  let B_tot : ℕ → ℕ := fun X =>
    Kr * (X + 2) ^ Kr + Km * (X + X ^ 3 + X ^ 2 + X + 3 + (X ^ 3 + X ^ 2) + 2) ^ Km +
      Kd * (X + 2) ^ Kd + Kfs * (X + 2) ^ Kfs
  have hB_tot : PolyB B_tot := by
    dsimp only [B_tot]
    have harg : PolyB (fun X => X + X ^ 3 + X ^ 2 + X + 3 + (X ^ 3 + X ^ 2) + 2) := by polyB_auto
    polyB_auto
  obtain ⟨K, hK⟩ := hB_tot
  refine ⟨K, fun f a => ?_⟩
  let X := inSize f a
  have hdeg : f.natDegree ≤ X := le_trans (Core.natDegree_le_polySize f) (Nat.le_add_right _ _)
  unfold f3ClBGe2OuterCoreP
  rw [Prog.cost_bind]
  have hc_rec : (f3ClBGe2RecogP f a).cost O ≤ Kr * (X + 2) ^ Kr := hKr f a
  have h_b : Kr * (X + 2) ^ Kr +
      (Km * (X + X ^ 3 + X ^ 2 + X + 3 + (X ^ 3 + X ^ 2) + 2) ^ Km + Kd * (X + 2) ^ Kd + Kfs * (X + 2) ^ Kfs) =
      B_tot X := by dsimp only [B_tot]; omega
  refine le_trans (Nat.add_le_add hc_rec ?_) (h_b ▸ hK X)
  · cases hrec : (f3ClBGe2RecogP f a).run O with
    | none => simp only [Prog.cost_pure', Nat.zero_le]
    | some M =>
      dsimp only
      by_cases hlen : M.transGens.length ≤ M.e ∧ M.e ≤ f.natDegree
      · rw [dite_eq_left hlen]
        cases heTc : c2TensorPermTable? M with
        | none => simp only [Prog.cost_pure', Nat.zero_le]
        | some eT =>
          cases hζc : ffPrimGen? (M.p ^ M.dQ) (c2FFOpsOfFieldData M.hp M.fqData) with
          | none => simp only [Prog.cost_pure', Nat.zero_le]
          | some ζ =>
            dsimp only
            by_cases heven : (M.p == 2 && M.polar.xType == .orth) = true
            · rw [ite_eq_left heven]; simp only [Prog.cost_pure', Nat.zero_le]
            · rw [ite_eq_right heven]
              cases hcosc : c2CosetsA0? eT M (c2FFOpsOfFieldData M.hp M.fqData)
                  (c2BuildPGLB M.p M.dQ M.b M.hp M.fqData (c2FFOpsOfFieldData M.hp M.fqData)
                    (c2SubElemsQ M.p M.dQ M.f₀ (c2FFOpsOfFieldData M.hp M.fqData))) ζ with
              | none => simp only [Prog.cost_pure', Nat.zero_le]
              | some cosTriple =>
                rcases cosTriple with ⟨cosetsA0, dOrth, gSO?⟩
                dsimp only
                by_cases hcos : cosetsA0.length ≤ f.natDegree ∧ 0 < cosetsA0.length
                · rw [dite_eq_left hcos]
                  cases hs0c : c2S0Gens? eT M (c2FFOpsOfFieldData M.hp M.fqData) ζ dOrth with
                  | none => simp only [Prog.cost_pure', Nat.zero_le]
                  | some s0Gens =>
                    dsimp only
                    by_cases hs0 : s0Gens.length ≤ f.natDegree * f.natDegree
                    · rw [dite_eq_left hs0]
                      by_cases hprs : (c2OuterSepPairs eT M (c2FFOpsOfFieldData M.hp M.fqData)
                            (c2SubElemsQ M.p M.dQ M.f₀ (c2FFOpsOfFieldData M.hp M.fqData)) ζ).length ≤
                            f.natDegree * f.natDegree ∧
                          maxPairLen (c2OuterSepPairs eT M (c2FFOpsOfFieldData M.hp M.fqData)
                            (c2SubElemsQ M.p M.dQ M.f₀ (c2FFOpsOfFieldData M.hp M.fqData)) ζ) ≤ f.natDegree
                      · rw [dite_eq_left hprs, Prog.cost_bind]
                        let ops := c2FFOpsOfFieldData M.hp M.fqData
                        let subElems := c2SubElemsQ M.p M.dQ M.f₀ ops
                        let allPairs := c2OuterSepPairs eT M ops subElems ζ
                        have hms := hKm f a 3 (f.natDegree ^ 3 + f.natDegree ^ 2) allPairs
                        have hm_arg : inSize f a + f.natDegree ^ 3 + allPairs.length + maxPairLen allPairs + 3 +
                            (f.natDegree ^ 3 + f.natDegree ^ 2) + 2 ≤
                            X + X ^ 3 + X ^ 2 + X + 3 + (X ^ 3 + X ^ 2) + 2 := by
                          have hpl : allPairs.length ≤ f.natDegree * f.natDegree := hprs.1
                          have hpm : maxPairLen allPairs ≤ f.natDegree := hprs.2
                          have hsq : f.natDegree * f.natDegree ≤ X * X := Nat.mul_le_mul hdeg hdeg
                          have hpow2 : f.natDegree ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hdeg 2
                          have hpow3 : f.natDegree ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hdeg 3
                          change X + f.natDegree ^ 3 + allPairs.length + maxPairLen allPairs + 3 +
                              (f.natDegree ^ 3 + f.natDegree ^ 2) + 2 ≤
                              X + X ^ 3 + X ^ 2 + X + 3 + (X ^ 3 + X ^ 2) + 2
                          rw [sq] at hpow2 ⊢
                          omega
                        have hc_ms : (multilinearSepFamilyP f a 3 (f.natDegree ^ 3 + f.natDegree ^ 2) allPairs).cost O ≤
                            Km * (X + X ^ 3 + X ^ 2 + X + 3 + (X ^ 3 + X ^ 2) + 2) ^ Km :=
                          hms.trans (Nat.mul_le_mul_left Km (Nat.pow_le_pow_left hm_arg Km))
                        rw [add_assoc]
                        refine Nat.add_le_add ?_ ?_
                        · exact hc_ms
                        cases hmsc : (multilinearSepFamilyP f a 3 (f.natDegree ^ 3 + f.natDegree ^ 2) allPairs).run O with
                        | none => simp only [Prog.cost_pure', Nat.zero_le]
                        | some ws =>
                          dsimp only
                          rw [Prog.cost_bind]
                          have hQ_le : M.p ^ M.dQ ≤ f.natDegree := by
                            have hpow_le : M.p ^ M.dQ ≤ M.p ^ M.e := by
                              rw [M.he]
                              refine Nat.pow_le_pow_right (by have := M.hp; omega) ?_
                              have hb1 : 1 ≤ M.b := by have := M.hb; omega
                              have hka : 1 ≤ M.dQ := by rw [M.hdQ]; exact Nat.mul_pos M.hk1 M.hf0
                              have ha1 : 1 ≤ M.a₀ := by
                                have h_bka := M.hbka; have h_k1 := M.hk1; by_contra h0; push Not at h0
                                have ha0 : M.a₀ = 0 := by omega
                                rw [ha0, mul_zero] at h_bka; omega
                              calc M.dQ = M.dQ * 1 * 1 := by ring
                                _ ≤ M.dQ * M.a₀ * M.b := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha1) hb1
                            exact hpow_le.trans M.hn.symm.le
                          have hQ2 : 2 ≤ M.p ^ M.dQ := le_trans M.hp (Nat.le_self_pow (by have := M.hdQpos; omega) M.p)
                          have hEm_meas : (allPairs.map fun p => comboMultilinearSLP f.natDegree 3 ws p.1).length +
                              ((allPairs.map fun p => comboMultilinearSLP f.natDegree 3 ws p.1).map slpMeasure).sum ≤ B_em X := by
                            have hmsc' := hmsc
                            unfold multilinearSepFamilyP multilinearSepWithPrecP at hmsc'
                            rw [Prog.run_bind] at hmsc'
                            obtain ⟨hwlen, hwW, _⟩ := multilinearSepFromApproxP_spec f.natDegree 3 _ _ _ allPairs ws hmsc'
                            have hlen_ap : allPairs.length ≤ X ^ 2 :=
                              hprs.1.trans (by rw [sq]; exact Nat.mul_le_mul hdeg hdeg)
                            have hws_len : ws.length ≤ X ^ 2 := hwlen.le.trans hlen_ap
                            have hws_w : ∀ p ∈ ws, p.1.natAbs ≤ X ^ 2 := fun p hp => (hwW p hp).trans hlen_ap
                            have hsum_ap : ((allPairs.map fun p => comboMultilinearSLP f.natDegree 3 ws p.1).map slpMeasure).sum ≤
                                X ^ 2 * (X ^ 2 * (X * (3 * (2 * X + 4) + 5) + X ^ 2 + 7) + 3 * (X + 1) + X + X ^ 2 + 6) := by
                              refine (List.sum_le_length_nsmul _
                                (X ^ 2 * (X * (3 * (2 * X + 4) + 5) + X ^ 2 + 7) + 3 * (X + 1) + X + X ^ 2 + 6)
                                fun m hm => ?_).trans ?_
                              · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
                                obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
                                have hp0_len : p0.1.length ≤ X := (maxPairLen_spec allPairs p0 hp0).1.trans (hprs.2.trans hdeg)
                                have hm1 := slpMeasure_comboMultilinearSLP_le ws p0.1 (X ^ 2) hws_w
                                have hm2 : p0.1.length * (3 * (2 * f.natDegree + 4) + 5) + X ^ 2 + 7 ≤
                                    X * (3 * (2 * X + 4) + 5) + X ^ 2 + 7 := by
                                  apply Nat.add_le_add_right
                                  apply Nat.add_le_add_right
                                  exact Nat.mul_le_mul hp0_len (by omega)
                                have hm3 := Nat.mul_le_mul_left ws.length hm2
                                have hm4 := (Nat.mul_le_mul_right _ hws_len).trans' hm3
                                omega
                              · rw [List.length_map, List.length_map, smul_eq_mul]
                                exact Nat.mul_le_mul_right _ hlen_ap
                            rw [List.length_map]
                            dsimp only [B_em]
                            exact Nat.add_le_add hlen_ap hsum_ap
                          refine Nat.add_le_add ?_ ?_
                          · by_cases hgso_none : gSO? = none
                            · cases M.polar.xType <;> simp only [hgso_none, Prog.cost_pure', Nat.zero_le]
                            · obtain ⟨gSO, hgso⟩ := Option.ne_none_iff_exists'.1 hgso_none
                              cases M.polar.xType with
                              | sl => simp only [Prog.cost_pure', Nat.zero_le]
                              | sp => simp only [Prog.cost_pure', Nat.zero_le]
                              | su => simp only [Prog.cost_pure', Nat.zero_le]
                              | orth => {
                            rw [hgso]
                            cases hqm : M.polar.omegaQ
                            · simp only [Prog.cost_pure', Nat.zero_le]
                            · next qMatRaw =>
                              by_cases hpar : (M.a₀ % 2 == 0) = true
                              · simp only [hpar, ↓reduceIte]
                                split_ifs <;> simp only [Prog.cost_pure', Nat.zero_le]
                              · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
                                by_cases hsl : (c2SingLinesPV eT M ops (fun i j => zvecEquivFin M.p M.dQ M.hp (qMatRaw i j)) ζ).length ≤ f.natDegree
                                · rw [dite_eq_left hsl]
                                  let sLines := c2SingLinesPV eT M ops (fun i j => zvecEquivFin M.p M.dQ M.hp (qMatRaw i j)) ζ
                                  let uB := cosetsA0.length * sLines.length * sLines.length * (M.p ^ M.dQ) + 1
                                  have huB_le : uB ≤ X ^ 4 + 1 := by
                                    have h1 : cosetsA0.length ≤ X := hcos.1.trans hdeg
                                    have h2 : sLines.length ≤ X := hsl.trans hdeg
                                    have h3 : M.p ^ M.dQ ≤ X := hQ_le.trans hdeg
                                    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2) h3
                                    calc uB = cosetsA0.length * sLines.length * sLines.length * M.p ^ M.dQ + 1 := rfl
                                      _ ≤ X * X * X * X + 1 := Nat.add_le_add_right h4 1
                                      _ = X ^ 4 + 1 := by ring
                                  have hsl_mem : ∀ P ∈ sLines, P.length ≤ X := fun P hP => by
                                    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hP
                                    rw [List.length_map, List.length_range]
                                    exact Nat.le_trans (Nat.sub_le _ _) (hQ_le.trans hdeg)
                                  have hstep : ∀ u0 ∈ List.range uB, Prog.cost O (do
                                      let dS := c2DeltaProjVdmSLP u0 sLines
                                      let ok ← cosetsA0.foldlM (fun acc c =>
                                        if !acc then pure false else
                                          sepTestSLPsP f a (f.natDegree * cosetsA0.length) [c, c * gSO] [dS]) true
                                      pure (if ok then some [dS] else none)) ≤
                                      cosetsA0.length * (Cs * (X + X + X ^ 2 + 2 + 1 + B_odd X + 2) ^ Cs) := by
                                    intro u0 hu0
                                    rw [Prog.cost_bind]
                                    have hu0_le : u0 ≤ X ^ 4 := by rw [List.mem_range] at hu0; omega
                                    have hbit : bitLen (u0 : ℤ) ≤ X ^ 4 + 2 :=
                                      (bitLen_le_natAbs_add_one (u0 : ℤ)).trans (by simp; omega)
                                    have hm := slpMeasure_c2DeltaProjVdmSLP_le (B_len := X) u0 sLines hsl_mem
                                    have hsL_le : sLines.length ≤ X := hsl.trans hdeg
                                    have hm_odd : slpMeasure (c2DeltaProjVdmSLP u0 sLines) ≤ B_odd X := by
                                      have hpt_le : 6 * X + X * bitLen (u0 : ℤ) + 6 ≤ B_pt X := by
                                        dsimp only [B_pt]
                                        have := Nat.mul_le_mul_left X hbit
                                        omega
                                      have hsq : sLines.length * sLines.length ≤ X * X := Nat.mul_le_mul hsL_le hsL_le
                                      have h1 : f.natDegree * (6 * X + X * bitLen (u0 : ℤ) + 6) ≤ X * B_pt X :=
                                        Nat.mul_le_mul hdeg hpt_le
                                      have h2 : (4 * (sLines.length * sLines.length) + 2) *
                                          (6 * X + X * bitLen (u0 : ℤ) + 6 + 1) ≤
                                          (4 * (X * X) + 2) * (B_pt X + 1) :=
                                        Nat.mul_le_mul (by omega) (Nat.add_le_add_right hpt_le 1)
                                      dsimp only at hm
                                      dsimp only [B_odd]
                                      omega
                                    have hstep_c : ∀ c : Perm (Fin f.natDegree),
                                        (sepTestSLPsP f a (f.natDegree * cosetsA0.length) [c, c * gSO]
                                          [c2DeltaProjVdmSLP u0 sLines]).cost O ≤
                                        Cs * (X + X + X ^ 2 + 2 + 1 + B_odd X + 2) ^ Cs := fun c => by
                                      have hc1 := hCs f a (f.natDegree * cosetsA0.length) [c, c * gSO]
                                        [c2DeltaProjVdmSLP u0 sLines]
                                      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
                                        List.sum_cons, List.sum_nil, add_zero] at hc1
                                      have hnc : f.natDegree * cosetsA0.length ≤ X ^ 2 := by
                                        rw [sq]; exact Nat.mul_le_mul hdeg (hcos.1.trans hdeg)
                                      have harg : f.natDegree + inSize f a + f.natDegree * cosetsA0.length + (0 + 1 + 1) + (0 + 1) +
                                          slpMeasure (c2DeltaProjVdmSLP u0 sLines) + 2 ≤
                                          X + X + X ^ 2 + 2 + 1 + B_odd X + 2 := by
                                        change f.natDegree + X + f.natDegree * cosetsA0.length + 2 + 1 +
                                          slpMeasure (c2DeltaProjVdmSLP u0 sLines) + 2 ≤ _
                                        omega
                                      exact hc1.trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left harg Cs))
                                    have htail0 : (match (cosetsA0.foldlM (fun acc c => if !acc then pure false else
                                        sepTestSLPsP f a (f.natDegree * cosetsA0.length) [c, c * gSO]
                                          [c2DeltaProjVdmSLP u0 sLines]) true).run O with
                                        | b => (pure (if b then some [c2DeltaProjVdmSLP u0 sLines] else none) :
                                          GProg (Option (List (SLP f.natDegree))))).cost O = 0 := by
                                      dsimp only; rw [Prog.cost_pure']
                                    rw [htail0, add_zero]
                                    exact foldlM_sepTestSLPsP_cost (f.natDegree * cosetsA0.length) gSO
                                      (c2DeltaProjVdmSLP u0 sLines) _ hstep_c cosetsA0 true
                                  refine (cost_firstSomeM_le O _ _ hstep).trans ?_
                                  rw [List.length_range]
                                  have hlen_c : cosetsA0.length ≤ X := hcos.1.trans hdeg
                                  have h_bd : uB * (cosetsA0.length * (Cs * (X + X + X ^ 2 + 2 + 1 + B_odd X + 2) ^ Cs)) ≤ B_d X := by
                                    dsimp only [B_d]
                                    exact (Nat.mul_le_mul huB_le (Nat.mul_le_mul_right _ hlen_c)).trans (Nat.le_succ _)
                                  exact h_bd.trans (hKd X)
                                · rw [dite_eq_right hsl]; simp only [Prog.cost_pure', Nat.zero_le]
                              }
                          · split
                            · simp only [Prog.cost_pure', Nat.zero_le]
                            · next E_spin hexp =>
                              have hEs_meas : E_spin.length + (E_spin.map slpMeasure).sum ≤ B_es X := by
                                by_cases hgso_none : gSO? = none
                                · cases hxt : M.polar.xType <;> (
                                    rw [hxt, hgso_none] at hexp; simp only [Prog.run_pure', Option.some.injEq] at hexp
                                    subst hexp; simp only [List.length_nil, List.map_nil, List.sum_nil, add_zero, B_es]; omega)
                                · obtain ⟨gSO, hgso⟩ := Option.ne_none_iff_exists'.1 hgso_none
                                  cases hxt : M.polar.xType with
                                  | sl =>
                                    rw [hxt, hgso] at hexp; simp only [Prog.run_pure', Option.some.injEq] at hexp
                                    subst hexp; simp only [List.length_nil, List.map_nil, List.sum_nil, add_zero, B_es]; omega
                                  | sp =>
                                    rw [hxt, hgso] at hexp; simp only [Prog.run_pure', Option.some.injEq] at hexp
                                    subst hexp; simp only [List.length_nil, List.map_nil, List.sum_nil, add_zero, B_es]; omega
                                  | su =>
                                    rw [hxt, hgso] at hexp; simp only [Prog.run_pure', Option.some.injEq] at hexp
                                    subst hexp; simp only [List.length_nil, List.map_nil, List.sum_nil, add_zero, B_es]; omega
                                  | orth => {
                                rw [hxt, hgso] at hexp; dsimp only at hexp
                                cases hqm : M.polar.omegaQ
                                · rw [hqm] at hexp; simp at hexp
                                · next qMatRaw =>
                                  rw [hqm] at hexp; dsimp only at hexp
                                  by_cases hpar : (M.a₀ % 2 == 0) = true
                                  · rw [ite_eq_left hpar] at hexp
                                    split_ifs at hexp with hs1
                                    · simp only [Prog.run_pure', Option.some.injEq] at hexp
                                      subst hexp
                                      simp only [List.length_singleton, List.map_singleton, List.sum_singleton]
                                      let s1Pts := ((allVecsListQ (List.finRange (M.p ^ M.dQ)) M.a₀).filter fun u =>
                                        evalQuadMat ops M.a₀ (fun i j => zvecEquivFin M.p M.dQ M.hp (qMatRaw i j)) u == ops.one).map
                                          fun u => c2FromTensorQ M eT fun i m => ops.mul (stdBasisVecQ ops M.b ⟨0, by have := M.hb; omega⟩ m) (u i)
                                      have hm := slpMeasure_vdmSubsetSLP_le (s1Pts.map varSLP)
                                        ((List.finRange f.natDegree).take s1Pts.length) 2 (by omega) fun P hP => by
                                          obtain ⟨v, _, rfl⟩ := List.mem_map.1 hP
                                          rw [slpMeasure_varSLP]
                                      have hidx_len : ((List.finRange f.natDegree).take s1Pts.length).length ≤ X := by
                                        rw [List.length_take, List.length_finRange]; exact (Nat.min_le_right _ _).trans hdeg
                                      have hsq_idx : ((List.finRange f.natDegree).take s1Pts.length).length *
                                          ((List.finRange f.natDegree).take s1Pts.length).length ≤ X * X :=
                                        Nat.mul_le_mul hidx_len hidx_len
                                      have hm_ev : slpMeasure (vdmSubsetSLP (s1Pts.map varSLP)
                                          ((List.finRange f.natDegree).take s1Pts.length)) ≤ B_even X := by
                                        have h1 : ((List.finRange f.natDegree).take s1Pts.length).length * 2 ≤ X * 2 :=
                                          Nat.mul_le_mul_right 2 hidx_len
                                        dsimp only [B_even]
                                        omega
                                      exact Nat.add_le_add_left (hm_ev.trans (le_max_left _ _)) 1
                                    · simp at hexp
                                  · rw [ite_eq_right hpar] at hexp
                                    split_ifs at hexp with hsl
                                    · obtain ⟨u0, hu0, hstep⟩ := firstSomeM_eq_some hexp
                                      simp only [Prog.run_bind, Prog.run_pure'] at hstep
                                      split_ifs at hstep
                                      simp only [Option.some.injEq] at hstep
                                      subst hstep
                                      simp only [List.length_singleton, List.map_singleton, List.sum_singleton]
                                      let sLines := c2SingLinesPV eT M ops (fun i j => zvecEquivFin M.p M.dQ M.hp (qMatRaw i j)) ζ
                                      have hu0_le : u0 ≤ X ^ 4 := by
                                        have hu0_raw : u0 < cosetsA0.length * sLines.length * sLines.length * M.p ^ M.dQ + 1 :=
                                          List.mem_range.1 hu0
                                        have h1 : cosetsA0.length ≤ X := hcos.1.trans hdeg
                                        have h2 : sLines.length ≤ X := hsl.trans hdeg
                                        have h3 : M.p ^ M.dQ ≤ X := hQ_le.trans hdeg
                                        have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2) h3
                                        calc u0 ≤ cosetsA0.length * sLines.length * sLines.length * M.p ^ M.dQ :=
                                              Nat.lt_succ_iff.1 hu0_raw
                                          _ ≤ X * X * X * X := h4
                                          _ = X ^ 4 := by ring
                                      have hbit : bitLen (u0 : ℤ) ≤ X ^ 4 + 2 :=
                                        (bitLen_le_natAbs_add_one (u0 : ℤ)).trans (by simp; omega)
                                      have hm := slpMeasure_c2DeltaProjVdmSLP_le (B_len := X) u0 sLines fun P hP => by
                                        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hP
                                        rw [List.length_map, List.length_range]
                                        exact Nat.le_trans (Nat.sub_le _ _) (hQ_le.trans hdeg)
                                      have hsL_le : sLines.length ≤ X := hsl.trans hdeg
                                      have hm_odd : slpMeasure (c2DeltaProjVdmSLP u0 sLines) ≤ B_odd X := by
                                        have hpt_le : 6 * X + X * bitLen (u0 : ℤ) + 6 ≤ B_pt X := by
                                          dsimp only [B_pt]
                                          have := Nat.mul_le_mul_left X hbit
                                          omega
                                        have hsq : sLines.length * sLines.length ≤ X * X := Nat.mul_le_mul hsL_le hsL_le
                                        have h1 : f.natDegree * (6 * X + X * bitLen (u0 : ℤ) + 6) ≤ X * B_pt X :=
                                          Nat.mul_le_mul hdeg hpt_le
                                        have h2 : (4 * (sLines.length * sLines.length) + 2) *
                                            (6 * X + X * bitLen (u0 : ℤ) + 6 + 1) ≤
                                            (4 * (X * X) + 2) * (B_pt X + 1) :=
                                          Nat.mul_le_mul (by omega) (Nat.add_le_add_right hpt_le 1)
                                        dsimp only at hm
                                        dsimp only [B_odd]
                                        omega
                                      exact Nat.add_le_add_left (hm_odd.trans (le_max_right _ _)) 1
                                    · simp at hexp
                                  }
                              by_cases hl : (c2ProjLinesPV eT M ops ζ).length ≤ f.natDegree
                              · rw [dite_eq_left hl]
                                let src0 : Fin f.natDegree := ⟨0, M.hn ▸ Nat.pow_pos (by have := M.hp; omega)⟩
                                let linesPV := c2ProjLinesPV eT M ops ζ
                                have hlines_len : ∀ P ∈ linesPV, P.length = M.p ^ M.dQ - 1 := fun P hP => by
                                  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hP
                                  rw [List.length_map, List.length_range]
                                have hv_le : M.transGens.length ≤ X ^ 2 := by
                                  rw [sq]
                                  exact hlen.1.trans (hlen.2.trans (hdeg.trans (Nat.le_mul_self X)))
                                have hub_le : cosetsA0.length * linesPV.length * f.natDegree + 1 ≤ B_ub X := by
                                  have h1 : cosetsA0.length ≤ X := hcos.1.trans hdeg
                                  have h2 : linesPV.length ≤ X := hl.trans hdeg
                                  have h3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hdeg
                                  dsimp only [B_ub]
                                  omega
                                have heb_le : ((allPairs.map fun p => comboMultilinearSLP f.natDegree 3 ws p.1) ++ E_spin).length +
                                    (((allPairs.map fun p => comboMultilinearSLP f.natDegree 3 ws p.1) ++ E_spin).map slpMeasure).sum ≤
                                    B_eb X := by
                                  simp only [List.length_append, List.map_append, List.sum_append]
                                  dsimp only [B_eb]
                                  omega
                                exact hKfs f a src0 (M.p ^ M.dQ) hQ2 linesPV hlines_len M.transGens s0Gens cosetsA0
                                  ((allPairs.map fun p => comboMultilinearSLP f.natDegree 3 ws p.1) ++ E_spin)
                                  (cosetsA0.length * linesPV.length * f.natDegree + 1)
                                  hdeg (hQ_le.trans hdeg) (hl.trans hdeg) hv_le (hcos.1.trans hdeg)
                                  (hs0.trans (Nat.mul_le_mul hdeg hdeg)) heb_le hub_le
                              · rw [dite_eq_right hl]; simp only [Prog.cost_pure', Nat.zero_le]
                      · rw [dite_eq_right hprs]; simp only [Prog.cost_pure', Nat.zero_le]
                    · rw [dite_eq_right hs0]; simp only [Prog.cost_pure', Nat.zero_le]
                · rw [dite_eq_right hcos]; simp only [Prog.cost_pure', Nat.zero_le]
      · rw [dite_eq_right hlen]; simp only [Prog.cost_pure', Nat.zero_le]

theorem f3ClBGe2QRHFreeP_sound (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f3ClBGe2QRHFreeP f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  f3ClBGe2OuterCoreP_sound none hLit hPrimLit hO hg hprim hrun

theorem f3ClBGe2QRHFreeP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (f3ClBGe2QRHFreeP f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  f3ClBGe2OuterCoreP_cost hO hA

theorem f3ClBGe2P_sound (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O) (c : ℕ)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f3ClBGe2P c f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  f3ClBGe2QRHFreeP_sound hLit hPrimLit hO hg hprim hrun

theorem f3ClBGe2P_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (c : ℕ) :
    ∃ K : ℕ, ∀ f a, (f3ClBGe2P c f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  f3ClBGe2QRHFreeP_cost hO hA

end TopLevel

#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2OuterCoreP
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2QRHFreeP
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2P

#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_affineOuterSpec
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2OuterCoreP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2OuterCoreP_complete_of_valid
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2OuterCoreP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2OuterCoreP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2QRHFreeP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2QRHFreeP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2P_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2P_cost

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

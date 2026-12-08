import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.Cosets
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Outer.Helpers

/-!
# `F3.cl b ≥ 2` Affine Outer Separators & Spinor Helpers (`PhaseC_HA/F3ClBGe2Outer/SepBase.lean`)

Provides:
* Section 1: Translation subgroup (`M.transGens`) properties, tensor evaluation `c2_ofA_tmul`,
  `C.A₀` and `GalLab` action formulas (`c2_A0_apply_ofA`, `c2_gal_trO_eq`).
* Section 2: Cardinality bounds (`allNormVecsListQ`, `c2OuterSepPairs`, `c2ProjLinesPV`,
  `c2SingLinesPV`, `s1Pts`) and `Nodup`/membership invariants for `c2FormBucketPairs`.
* Section 3: Nonempty hyperbolic pairs for `.sp`, `.su`, `.orth` (`M.p ≠ 2`), proving pairwise
  distinctness of `c2OuterSepPairs`.
* Section 4: `GalLab`-stable ghost family `c2OuterFam` (`≤ n^3 + n^2`), completeness of
  `multilinearSepFamilyP`, and `C.S₀`-invariance of `E_mult`.
* Section 5: Spinor `E_spin` completeness/soundness for `.orth` (`M.p ≠ 2`), even & odd `M.a₀`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section

section SepBase

variable {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}

/-! ### Section 1: Translations, `c2FromTensorQ` Slices, and `GalLab` / `A₀` Actions -/

lemma ffMatBilin_eq {p fDeg a0 q : ℕ} [Fact p.Prime] {ops : FFOps q} {ρ : Fin q ≃ GaloisField p fDeg}
    (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y)
    (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    (mat : Fin a0 → Fin a0 → Fin q) (u v : Fin a0 → Fin q) :
    ρ (ffMatBilin ops mat u v) = ∑ i : Fin a0, ∑ j : Fin a0, ρ (u i) * ρ (mat i j) * ρ (v j) := by
  have hfm := foldl_mat_sum ρ h0 hadd (fun _ _ => true)
    fun i j => ops.mul (u i) (ops.mul (mat i j) (v j))
  dsimp only [ffMatBilin]
  simp only [hmul, ite_true] at hfm
  rw [hfm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma c2_run_dite_pos_of_pure_none {α : Type} {O : GOracle} {c : Prop} [Decidable c]
    {P : c → GProg (Option α)} {a : α}
    (h : Prog.run O (if h : c then P h else pure none) = some a) : c := by
  by_contra hc; rw [dif_neg hc] at h; simp at h

private lemma c2_not_of_run_ite_pure_none_left {α : Type} {O : GOracle} {c : Prop} [Decidable c]
    {P : GProg (Option α)} {a : α} (h : Prog.run O (if c then pure none else P) = some a) : ¬c := by
  intro hc; rw [if_pos hc] at h; simp at h

private lemma c2_run_ite_pos_of_pure_none_right {α : Type} {O : GOracle} {c : Prop} [Decidable c]
    {P : GProg (Option α)} {a : α} (h : Prog.run O (if c then P else pure none) = some a) : c := by
  by_contra hc; rw [if_neg hc] at h; simp at h

lemma c2_vTrans_spec (C : C2Ctx f a ℓ M) :
    genGroup M.transGens ≤ GalLab f ℓ ∧
    (∀ v : Fin f.natDegree, ∃ t ∈ genGroup M.transGens,
      t C.src0 = v ∧ ∀ x, M.vecIdx (t x) = M.vecIdx x + M.vecIdx v) := by
  have hv := C.hV
  rcases hv with ⟨_, _, _, _, _, _, hvi, hiv, hsrc0, hV_le, _, hV_card, htg, _⟩
  let V_sub : Subgroup (Perm (Fin f.natDegree)) :=
    Subgroup.closure (M.transGens.toFinset : Set (Perm (Fin f.natDegree)))
  have hgen_eq : genGroup M.transGens = V_sub := by
    ext g; simp [genGroup, V_sub]
  rw [hgen_eq]
  have hV_shift : ∀ t ∈ V_sub, ∀ x, M.vecIdx (t x) = M.vecIdx x + M.vecIdx (t C.src0) := by
    intro t ht
    induction ht using Subgroup.closure_induction with
    | mem x hx => exact htg x (List.mem_toFinset.1 hx)
    | one =>
      intro x; change M.vecIdx x = M.vecIdx x + M.vecIdx C.src0
      rw [show C.src0 = ⟨0, _⟩ from rfl, hsrc0, add_zero]
    | mul a b _ _ iha ihb =>
      intro x; change M.vecIdx (a (b x)) = M.vecIdx x + M.vecIdx (a (b C.src0))
      rw [iha (b x), ihb x, iha (b C.src0), add_assoc]
    | inv a _ iha =>
      intro x
      have ha_inv : ∀ y, a (a⁻¹ y) = y := fun y => a.apply_symm_apply y
      have h1 := iha (a⁻¹ x); rw [ha_inv] at h1
      have h0 := iha (a⁻¹ C.src0); rw [ha_inv, show C.src0 = ⟨0, _⟩ from rfl, hsrc0] at h0
      have h2 : M.vecIdx (a⁻¹ x) = M.vecIdx x - M.vecIdx (a C.src0) := eq_sub_of_add_eq h1.symm
      have h3 : M.vecIdx (a⁻¹ C.src0) = - M.vecIdx (a C.src0) := eq_neg_of_add_eq_zero_left h0.symm
      change M.vecIdx (a⁻¹ x) = M.vecIdx x + M.vecIdx (a⁻¹ C.src0)
      rw [h2, h3, sub_eq_add_neg]
  have hinj : Function.Injective (fun t : V_sub => M.vecIdx (t.1 C.src0)) := by
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ h
    apply Subtype.ext; apply Equiv.ext; intro x
    have hx := (hV_shift t₁ ht₁ x).trans ((congrArg (M.vecIdx x + ·) h).trans (hV_shift t₂ ht₂ x).symm)
    exact (hvi (t₁ x)).symm.trans ((congrArg M.idxVec hx).trans (hvi (t₂ x)))
  classical
  haveI : NeZero M.p := ⟨by have := M.hp; omega⟩
  letI : Fintype V_sub := Fintype.ofFinite _
  letI : Fintype (Fin M.e → ZMod M.p) := Pi.instFintype
  have hcard : Fintype.card V_sub = Fintype.card (Fin M.e → ZMod M.p) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hV_card,
      Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
    exact M.hn
  have hbij : Function.Bijective (fun t : V_sub => M.vecIdx (t.1 C.src0)) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  refine ⟨hV_le, fun v => ?_⟩
  obtain ⟨⟨t, ht⟩, htv⟩ := hbij.2 (M.vecIdx v)
  dsimp only at htv
  have htv' : t C.src0 = v := by
    calc t C.src0 = M.idxVec (M.vecIdx (t C.src0)) := (hvi _).symm
      _ = M.idxVec (M.vecIdx v) := by rw [htv]
      _ = v := hvi v
  exact ⟨t, ht, htv', fun x => by rw [hV_shift t ht x, htv']⟩

lemma c2_recog_transGens_len {O : GOracle} (hrun : (f3ClBGe2RecogP f a).run O = some M) :
    M.transGens.length = M.e := by
  unfold f3ClBGe2RecogP at hrun; dsimp only at hrun
  cases hfac : c2FactorPrimePower f.natDegree with
  | none => rw [hfac] at hrun; simp at hrun
  | some pe =>
    obtain ⟨p, e⟩ := pe
    rw [hfac] at hrun; dsimp only at hrun
    by_cases hpe : 2 ≤ p ∧ f.natDegree = p ^ e ∧ 0 < e
    swap; · rw [dif_neg hpe] at hrun; simp at hrun
    rw [dif_pos hpe] at hrun; simp only [Prog.run_bind] at hrun
    cases hlBig : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
    | some _ => rw [hlBig] at hrun; simp at hrun
    | none =>
      rw [hlBig] at hrun; dsimp only at hrun
      by_cases hp2b : (p == 2) = true
      all_goals
        simp only [hp2b, Bool.false_eq_true, ↓reduceIte, Prog.run_bind, Prog.run_pure', run_stepsLinP] at hrun
        obtain ⟨Γ, _, hΓ_run⟩ := firstSomeM_eq_some hrun
        unfold c2TryGraph at hΓ_run
        by_cases hΓN : Γ.N = f.natDegree
        · rw [dif_pos hΓN] at hΓ_run
          have hrlen := c2_not_of_run_ite_pure_none_left hΓ_run
          rw [if_neg hrlen] at hΓ_run; try dsimp only at hΓ_run
          cases hlogM : c2LogExact p _ with
          | none => rw [hlogM] at hΓ_run; simp at hΓ_run
          | some dA =>
            rw [hlogM] at hΓ_run; dsimp only at hΓ_run
            have hbCond := c2_run_dite_pos_of_pure_none hΓ_run
            rw [dif_pos hbCond] at hΓ_run
            unfold c2StageAfterB at hΓ_run; try dsimp only at hΓ_run
            cases hcc : c2BuildCartesianCoords Γ _ _ _ _ _ with
            | none => rw [hcc] at hΓ_run; simp at hΓ_run
            | some ccRes =>
              obtain ⟨basisSpacesG, coordArr⟩ := ccRes
              rw [hcc] at hΓ_run; dsimp only at hΓ_run
              cases hbas : c2BuildBasisFromPerms f.natDegree p e hpe.1 hpe.2.1 _ _ with
              | none => rw [hbas] at hΓ_run; simp at hΓ_run
              | some basRes =>
                obtain ⟨transGens, vecIdx, idxVec⟩ := basRes
                rw [hbas] at hΓ_run; dsimp only at hΓ_run
                have hbas_len := (c2BuildBasisFromPerms_sound hpe.1 hpe.2.1 _ hbas).1
                have hbad := c2_not_of_run_ite_pure_none_left hΓ_run
                rw [if_neg hbad] at hΓ_run; try dsimp only at hΓ_run
                cases hhd : (List.map _ _).head? with
                | none => rw [hhd] at hΓ_run; simp at hΓ_run
                | some s1 =>
                  rw [hhd] at hΓ_run; dsimp only at hΓ_run
                  cases hlogQ : c2LogExact p _ with
                  | none => rw [hlogQ] at hΓ_run; simp at hΓ_run
                  | some dQ =>
                    rw [hlogQ] at hΓ_run; dsimp only at hΓ_run
                    have hdQCond := c2_run_dite_pos_of_pure_none hΓ_run
                    rw [dif_pos hdQCond] at hΓ_run
                    unfold c2StageAfterA0 at hΓ_run
                    have haCond := c2_run_ite_pos_of_pure_none_right hΓ_run
                    rw [if_pos haCond] at hΓ_run
                    split at hΓ_run
                    · simp at hΓ_run
                    · rename_i fqData bPts0 hfq
                      split at hΓ_run
                      · simp at hΓ_run
                      · rename_i basisGroups0 coordsA halign
                        split at hΓ_run
                        · simp at hΓ_run
                        · rename_i flatBasis rawTensor hslices
                          obtain ⟨f₀, _, hf₀_run⟩ := firstSomeM_eq_some hΓ_run
                          unfold c2StageTryF at hf₀_run; dsimp only at hf₀_run
                          have hfk := c2_run_dite_pos_of_pure_none hf₀_run
                          rw [dif_pos hfk] at hf₀_run
                          have hfsub := c2_not_of_run_ite_pure_none_left hf₀_run
                          rw [if_neg hfsub] at hf₀_run
                          obtain ⟨gam, _, hgam_run⟩ := firstSomeM_eq_some hf₀_run
                          unfold c2StageTryGam at hgam_run; dsimp only at hgam_run
                          have hw1 := c2_not_of_run_ite_pure_none_left hgam_run
                          rw [if_neg hw1] at hgam_run
                          split at hgam_run
                          · simp at hgam_run
                          · rename_i p4 hpr
                            split at hgam_run
                            · simp at hgam_run
                            · rename_i polar hrec
                              have hp_chk := c2_not_of_run_ite_pure_none_left hgam_run
                              rw [if_neg hp_chk] at hgam_run
                              split at hgam_run
                              · have hg0 := c2_not_of_run_ite_pure_none_left hgam_run
                                rw [if_neg hg0] at hgam_run
                                simp only [Prog.run_bind] at hgam_run
                                split at hgam_run
                                · rw [Prog.run_bind] at hgam_run
                                  rw [Prog.run_bind] at hgam_run
                                  have hok := c2_run_ite_pos_of_pure_none_right hgam_run
                                  rw [if_pos hok, Prog.run_pure'] at hgam_run
                                  obtain ⟨rfl⟩ := Option.some.inj hgam_run
                                  exact hbas_len
                                · simp at hgam_run
                              · simp at hgam_run
        · rw [dif_neg hΓN] at hΓ_run; simp at hΓ_run

lemma c2_ofA_tmul [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {w : Fin M.b → Fin (M.p ^ M.dQ)} (wB : Fin M.b → GaloisField M.p M.f₀)
    (hw : ∀ m, C.ρ (w m) = @algebraMap _ _ _ _ C.alg (wB m))
    (u : Fin M.a₀ → Fin (M.p ^ M.dQ)) :
    letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    C.ι (M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i))) =
      C.eA.symm (vecOf C.ρ u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm wB := by
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  rw [C.hι_mat]
  have hmt : (fun i m => C.eF (M.toTensor (c2FromTensorQ M C.eT fun i' m' => C.ops.mul (w m') (u i')) i m)) =
      fun i m => algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) (wB m) * vecOf C.ρ u i := by
    ext i m
    have ht := congrFun (congrFun (C.eT_spec.2.2 (fun i' m' => C.ops.mul (w m') (u i'))) i) m
    have ht' : C.eF (M.toTensor (c2FromTensorQ M C.eT fun i' m' => C.ops.mul (w m') (u i')) i m) =
        C.ρ (C.ops.mul (w m) (u i)) := by
      have h1 : (zvecEquivFin M.p M.dQ M.hp).symm (c2ToTensorQ M
          (c2FromTensorQ M C.eT fun i' m' => C.ops.mul (w m') (u i')) i m) =
          (zvecEquivFin M.p M.dQ M.hp).symm (C.ops.mul (w m) (u i)) := congrArg _ ht
      unfold c2ToTensorQ at h1
      rw [Equiv.symm_apply_apply] at h1
      dsimp only [C2Ctx.ρ]
      exact congrArg C.eF h1
    rw [ht', C.hT.2.2.2.2.1, hw m]; rfl
  rw [hmt]; exact c2MatTensorAdd_tmul C.eA C.eB (vecOf C.ρ u) wB

lemma c2_ofA_w0_tmul [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (u : Fin M.a₀ → Fin (M.p ^ M.dQ)) :
    letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    let w0 := stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩
    let w0B : Fin M.b → GaloisField M.p M.f₀ := Pi.single ⟨0, by have := M.hb; omega⟩ 1
    C.ι (M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i))) =
      C.eA.symm (vecOf C.ρ u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w0B := by
  refine c2_ofA_tmul C (Pi.single ⟨0, by have := M.hb; omega⟩ 1) (fun m => ?_) u
  dsimp only [stdBasisVecQ]
  by_cases hm : m = ⟨0, by have := M.hb; omega⟩
  · subst hm
    rw [Pi.single_eq_same, map_one, if_pos (by simp), C.hT.2.1]
  · rw [Pi.single_eq_of_ne hm, map_zero, if_neg (by simpa [beq_iff_eq] using hm), C.hT.1]

lemma c2_ofA_inj [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {w : Fin M.b → Fin (M.p ^ M.dQ)} (hw : ∃ m, C.ρ (w m) ≠ 0) :
    Function.Injective fun u : Fin M.a₀ → Fin (M.p ^ M.dQ) =>
      c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i) := by
  intro u₁ u₂ heq
  rcases hw with ⟨m₀, hm₀⟩
  have ht := congrArg (c2ToTensorQ M) heq
  rw [C.eT_spec.2.2, C.eT_spec.2.2] at ht
  funext i
  have him := congrArg C.ρ (congrFun (congrFun ht i) m₀)
  rw [C.hT.2.2.2.2.1, C.hT.2.2.2.2.1] at him
  exact C.ρ.injective (mul_left_cancel₀ hm₀ him)

lemma c2_normVecs_mem_iff [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {elems : List (Fin (M.p ^ M.dQ))} (h1 : C.ops.one ∈ elems) (h0 : C.ops.zero ∈ elems)
    (w : Fin M.b → Fin (M.p ^ M.dQ)) :
    w ∈ allNormVecsListQ C.ops elems M.b ↔
      ∃ j₀ : Fin M.b, (∀ j < j₀, w j = C.ops.zero) ∧ w j₀ = C.ops.one ∧ ∀ j, w j ∈ elems :=
  mem_allNormVecsListQ h1 h0 C.h01 w

lemma c2_normVecsB_repr [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (wB : Fin M.b → GaloisField M.p M.f₀) (hwB : wB ≠ 0) :
    ∃ (w : Fin M.b → Fin (M.p ^ M.dQ)) (w'B : Fin M.b → GaloisField M.p M.f₀)
      (k : (GaloisField M.p M.f₀)ˣ),
      w ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b ∧
      (∀ m, C.ρ (w m) = @algebraMap _ _ _ _ C.alg (w'B m)) ∧
      wB = (k⁻¹ : (GaloisField M.p M.f₀)ˣ) • w'B ∧
      w'B ≠ 0 := by
  classical
  letI := C.alg
  let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
  have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
  have h1_sub : C.ops.one ∈ subElems := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
  have h0_sub : C.ops.zero ∈ subElems := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
  have hexN : ∃ j : ℕ, ∃ h : j < M.b, wB ⟨j, h⟩ ≠ 0 :=
    let ⟨j, hj⟩ := Function.ne_iff.1 hwB; ⟨j.1, j.2, hj⟩
  let j₀ : Fin M.b := ⟨Nat.find hexN, (Nat.find_spec hexN).1⟩
  have hj₀_ne : wB j₀ ≠ 0 := (Nat.find_spec hexN).2
  have hj₀_min : ∀ j < j₀, wB j = 0 := fun j hj =>
    by_contra fun h => Nat.find_min hexN hj ⟨j.2, h⟩
  let c₀ : (GaloisField M.p M.f₀)ˣ := Units.mk0 (wB j₀) hj₀_ne
  let k : (GaloisField M.p M.f₀)ˣ := c₀⁻¹
  let w'B : Fin M.b → GaloisField M.p M.f₀ := (k : GaloisField M.p M.f₀) • wB
  let w : Fin M.b → Fin (M.p ^ M.dQ) := fun m => C.ρ.symm (@algebraMap _ _ _ _ C.alg (w'B m))
  have hw_eq : ∀ m, C.ρ (w m) = @algebraMap _ _ _ _ C.alg (w'B m) := fun m => Equiv.apply_symm_apply _ _
  have hw_mem : w ∈ allNormVecsListQ C.ops subElems M.b := by
    rw [c2_normVecs_mem_iff C h1_sub h0_sub]
    refine ⟨j₀, fun j hj => C.ρ.injective ?_, C.ρ.injective ?_, fun j => (hsub _).2 ⟨w'B j, (hw_eq j).symm⟩⟩
    · rw [hw_eq, C.hT.1]; simp [w'B, hj₀_min j hj]
    · rw [hw_eq, C.hT.2.1]; simp [w'B, k, c₀, inv_mul_cancel₀ hj₀_ne]
  have hw'B_ne : w'B ≠ 0 := fun h => hj₀_ne (by
    have h0 := congrFun h j₀; simp only [w'B, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    exact (mul_eq_zero.1 h0).resolve_left k.ne_zero)
  refine ⟨w, w'B, k, hw_mem, hw_eq, ?_, hw'B_ne⟩
  rw [inv_inv]; ext m; simp [w'B, k, Units.smul_def, ← mul_assoc]

lemma c2_normVecsB_uniq [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {w₁ w₂ : Fin M.b → Fin (M.p ^ M.dQ)}
    (hw₁ : w₁ ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b)
    (hw₂ : w₂ ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b)
    {wB₁ wB₂ : Fin M.b → GaloisField M.p M.f₀}
    (h1 : ∀ m, C.ρ (w₁ m) = @algebraMap _ _ _ _ C.alg (wB₁ m))
    (h2 : ∀ m, C.ρ (w₂ m) = @algebraMap _ _ _ _ C.alg (wB₂ m))
    {k : (GaloisField M.p M.f₀)ˣ} (hk : wB₁ = (k : GaloisField M.p M.f₀) • wB₂) :
    w₁ = w₂ := by
  letI := C.alg
  let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
  have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
  have h1_sub : C.ops.one ∈ subElems := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
  have h0_sub : C.ops.zero ∈ subElems := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
  obtain ⟨j₁, hj₁_lt, hj₁_one, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w₁).1 hw₁
  obtain ⟨j₂, hj₂_lt, hj₂_one, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w₂).1 hw₂
  have hinj := RingHom.injective (@algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) _ _ C.alg)
  have hwB1_0 : ∀ j < j₁, wB₁ j = 0 := fun j hj => hinj (by rw [← h1, hj₁_lt j hj, C.hT.1, map_zero])
  have hwB1_1 : wB₁ j₁ = 1 := hinj (by rw [← h1, hj₁_one, C.hT.2.1, map_one])
  have hwB2_0 : ∀ j < j₂, wB₂ j = 0 := fun j hj => hinj (by rw [← h2, hj₂_lt j hj, C.hT.1, map_zero])
  have hwB2_1 : wB₂ j₂ = 1 := hinj (by rw [← h2, hj₂_one, C.hT.2.1, map_one])
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := congrFun hk j₁; simp only [Pi.smul_apply, smul_eq_mul] at h0
      rw [hwB1_1, hwB2_0 j₁ hlt, mul_zero] at h0; exact one_ne_zero h0
    · have h0 := congrFun hk j₂; simp only [Pi.smul_apply, smul_eq_mul] at h0
      rw [hwB1_0 j₂ hgt, hwB2_1, mul_one] at h0; exact k.ne_zero h0.symm
  subst hj_eq
  have hk1 : (k : GaloisField M.p M.f₀) = 1 := by
    have h0 := congrFun hk j₁; simp only [Pi.smul_apply, smul_eq_mul, hwB1_1, hwB2_1, mul_one] at h0
    exact h0.symm
  funext m; apply C.ρ.injective; rw [h1, h2, hk, hk1, one_smul]

lemma c2_A0_apply_ofA [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) {g : Perm (Fin f.natDegree)}
    (hg : g ∈ C.A₀) {w : Fin M.b → Fin (M.p ^ M.dQ)}
    (wB : Fin M.b → GaloisField M.p M.f₀)
    (hw : ∀ m, C.ρ (w m) = @algebraMap _ _ _ _ C.alg (wB m))
    (hwB : wB ≠ 0) :
    letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    ∃ (w' : Fin M.b → Fin (M.p ^ M.dQ)) (w'B : Fin M.b → GaloisField M.p M.f₀)
      (k : (GaloisField M.p M.f₀)ˣ) (σ : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ)
      (fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ)),
      w' ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b ∧
      (∀ m, C.ρ (w' m) = @algebraMap _ _ _ _ C.alg (w'B m)) ∧
      (∀ u₁ u₂, fA (u₁ + u₂) = fA u₁ + fA u₂) ∧
      (∀ c u, fA (c • u) = σ c • fA u) ∧
      C.inGammaX fA ∧
      (∀ u : Fin M.a₀ → Fin (M.p ^ M.dQ),
        g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) =
          c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (C.ρ.symm (@algebraMap _ _ _ _ C.alg k⁻¹ * fA (vecOf C.ρ u) i))) := by
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  rcases hg with ⟨_, _, σ, σB, gA, gB, _, ha, hsm, hb, _, ht, hxG⟩
  let fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ) := C.eA.toEquiv.permCongr gA
  let fB : Perm (Fin M.b → GaloisField M.p M.f₀) := C.eB.toEquiv.permCongr gB
  have hfA_add : ∀ u₁ u₂, fA (u₁ + u₂) = fA u₁ + fA u₂ := fun u₁ u₂ => by
    change C.eA (gA (C.eA.symm (u₁ + u₂))) = C.eA (gA (C.eA.symm u₁)) + C.eA (gA (C.eA.symm u₂))
    rw [C.eA.symm.map_add, ha, C.eA.map_add]
  have hfA_smul : ∀ c u, fA (c • u) = σ c • fA u := fun c u => by
    change C.eA (gA (C.eA.symm (c • u))) = σ c • C.eA (gA (C.eA.symm u))
    rw [C.eA.symm.map_smul, hsm, C.eA.map_smul]
  have hfB_add : ∀ w₁ w₂, fB (w₁ + w₂) = fB w₁ + fB w₂ := fun w₁ w₂ => by
    change C.eB (gB (C.eB.symm (w₁ + w₂))) = C.eB (gB (C.eB.symm w₁)) + C.eB (gB (C.eB.symm w₂))
    rw [C.eB.symm.map_add, hb, C.eB.map_add]
  have hfB0 : fB wB ≠ 0 := fun h => hwB (fB.injective (h.trans (c2_map_zero_of_add hfB_add).symm))
  obtain ⟨w', w'B, k, hw'_mem, hw'_eq, hfwB, _⟩ := c2_normVecsB_repr C (fB wB) hfB0
  refine ⟨w', w'B, k, σ, fA, hw'_mem, hw'_eq, hfA_add, hfA_smul, hxG, fun u => ?_⟩
  apply C.φ.injective; apply C.ι.injective
  rw [C.hφ, C.hφ]
  have h1 : C.ι (M.vecIdx (g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)))) =
      (C.ι.toEquiv.permCongr (C.φ.permCongr g))
        (C.ι (M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)))) := by
    simp only [Equiv.permCongr_apply, C.hφs, C.hφ]
    rw [show (C.ι.toEquiv.symm (C.ι (M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i))))) =
        M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) from
      C.ι.symm_apply_apply _, C.hV.2.2.2.2.2.2.1]
    rfl
  rw [h1, c2_ofA_tmul C wB hw u, ht]
  have hfeA : gA (C.eA.symm (vecOf C.ρ u)) = C.eA.symm (fA (vecOf C.ρ u)) := by
    simp [fA, Equiv.permCongr_apply]
  have hfeB : gB (C.eB.symm wB) = C.eB.symm (fB wB) := by
    simp [fB, Equiv.permCongr_apply]
  rw [hfeA, hfeB, hfwB, Units.smul_def, map_smul,
    ← TensorProduct.smul_tmul, ← algebraMap_smul (GaloisField M.p M.dQ), ← map_smul]
  rw [c2_ofA_tmul C w'B hw'_eq]
  congr 2; ext i; simp [vecOf]

def c2TrO {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}
    (C : C2Ctx f a ℓ M) (o x : Fin f.natDegree) : Fin f.natDegree :=
  C.φ.symm (C.φ x + C.φ o)

lemma c2TrO_inj {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}
    (C : C2Ctx f a ℓ M) (o : Fin f.natDegree) : Function.Injective (c2TrO C o) := fun _ _ h =>
  C.φ.injective (add_right_cancel (C.φ.symm.injective h))

lemma c2TrO_src0 {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}
    (C : C2Ctx f a ℓ M) (x : Fin f.natDegree) : c2TrO C C.src0 x = x := by
  simp only [c2TrO, C.hφ]
  rw [show M.vecIdx C.src0 = 0 from C.hV.2.2.2.2.2.2.2.2.1, add_zero, ← C.hφ, Equiv.symm_apply_apply]

lemma c2_gal_trO_eq {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}
    (C : C2Ctx f a ℓ M) {π : Perm (Fin f.natDegree)} (hπ : π ∈ GalLab f ℓ) :
    ∃ g ∈ C.A₀, ∀ o x, π (c2TrO C o x) = c2TrO C (π o) (g x) := by
  let o₀ := π C.src0
  obtain ⟨hv_le, hv_tr⟩ := c2_vTrans_spec C
  obtain ⟨t, ht_gen, ht_src, ht_shift⟩ := hv_tr o₀
  let g : Perm (Fin f.natDegree) := t⁻¹ * π
  have hg_gal : g ∈ GalLab f ℓ := (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hv_le ht_gen)) hπ
  have hg_fix : g C.src0 = C.src0 := by
    change t⁻¹ (π C.src0) = C.src0; exact t.symm_apply_eq.2 ht_src.symm
  have hg_A0 : g ∈ C.A₀ := C.g0_le_a0 ⟨hg_gal, hg_fix⟩
  have hπ_shift : ∀ z, C.φ (t z) = C.φ z + C.φ o₀ := fun z => by
    rw [C.hφ, C.hφ, C.hφ]; exact ht_shift z
  have hg_add : ∀ u v, C.φ (g (C.φ.symm (u + v))) = C.φ (g (C.φ.symm u)) + C.φ (g (C.φ.symm v)) := by
    intro u v
    have haff := C.hV.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg_gal u v
    have hg0 : M.vecIdx (g (M.idxVec 0)) = 0 := by
      have h0' : M.idxVec 0 = C.src0 := by
        rw [← show M.vecIdx C.src0 = 0 from C.hV.2.2.2.2.2.2.2.2.1, C.hV.2.2.2.2.2.2.1]
      rw [h0', hg_fix, show C.src0 = ⟨0, _⟩ from rfl, C.hV.2.2.2.2.2.2.2.2.1]
    rw [C.hφ, C.hφ, C.hφ, C.hφs, C.hφs, C.hφs, haff, hg0, sub_zero]
  refine ⟨g, hg_A0, fun o x => ?_⟩
  apply C.φ.injective
  have h1 : π (c2TrO C o x) = t (g (c2TrO C o x)) := by simp [g]
  have h2 : C.φ (g (c2TrO C o x)) = C.φ (g x) + C.φ (g o) := by
    have h1' := hg_add (C.φ x) (C.φ o)
    simpa [c2TrO, Equiv.symm_apply_apply] using h1'
  have h3 : π o = t (g o) := by simp [g]
  rw [h1, hπ_shift, h2, c2TrO, Equiv.apply_symm_apply, h3, hπ_shift]
  abel

/-! ### Section 2: Cardinality Bounds, `Nodup`, and `c2FormBucketPairs` Invariant -/

lemma c2_normVecsB_len_le [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) :
    (allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b).length ≤ (M.p ^ M.f₀) ^ M.b := by
  classical
  letI := C.alg
  let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
  have hnd_sub : subElems.Nodup := (List.nodup_finRange _).filter _
  have hsub_len : subElems.length ≤ M.p ^ M.f₀ := by
    haveI : Fintype K_q := Fintype.ofFinite K_q
    let f_sub : subElems.toFinset → K_q := fun x => Classical.choose ((hsub x.1).1 (List.mem_toFinset.1 x.2))
    have hf_inj : Function.Injective f_sub := fun x₁ x₂ h => Subtype.ext (C.ρ.injective (by
      have e1 := (Classical.choose_spec ((hsub x₁.1).1 (List.mem_toFinset.1 x₁.2))).symm
      have e2 := (Classical.choose_spec ((hsub x₂.1).1 (List.mem_toFinset.1 x₂.2))).symm
      exact e1.trans ((congrArg (@algebraMap K_q K_Q _ _ C.alg) h).trans e2.symm)))
    calc subElems.length = subElems.toFinset.card := (List.toFinset_card_of_nodup hnd_sub).symm
      _ = Fintype.card subElems.toFinset := (Fintype.card_coe _).symm
      _ ≤ Fintype.card K_q := Fintype.card_le_of_injective f_sub hf_inj
      _ = M.p ^ M.f₀ := by rw [← Nat.card_eq_fintype_card, GaloisField.card M.p M.f₀ (by have := C.hV.1; omega)]
  have h1_sub : C.ops.one ∈ subElems := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
  have h0_sub : C.ops.zero ∈ subElems := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
  have h2sub : 2 ≤ subElems.length := by
    rw [← List.toFinset_card_of_nodup hnd_sub]
    exact Finset.one_lt_card.2 ⟨C.ops.zero, List.mem_toFinset.2 h0_sub, C.ops.one,
      List.mem_toFinset.2 h1_sub, C.h01⟩
  have hall_len : ∀ a : ℕ, (allVecsListQ subElems a).length = subElems.length ^ a := by
    intro a; induction a with | zero => simp [allVecsListQ] | succ a ih =>
      simp [allVecsListQ, List.length_flatMap, ih, pow_succ']
  have hnorm_len : ∀ a : ℕ, (allNormVecsListQ C.ops subElems a).length ≤ subElems.length ^ a := by
    intro a; induction a with | zero => simp [allNormVecsListQ] | succ a ih =>
      simp only [allNormVecsListQ, List.length_append, List.length_map, hall_len]
      calc subElems.length ^ a + (allNormVecsListQ C.ops subElems a).length
          ≤ 2 * subElems.length ^ a := by omega
        _ ≤ subElems.length * subElems.length ^ a := Nat.mul_le_mul_right _ h2sub
        _ = subElems.length ^ (a + 1) := by rw [pow_succ']
  exact (hnorm_len M.b).trans (Nat.pow_le_pow_left hsub_len _)

lemma c2_allVecsA_len_eq (Q a₀ : ℕ) : (allVecsListQ (List.finRange Q) a₀).length = Q ^ a₀ := by
  induction a₀ with
  | zero => simp [allVecsListQ]
  | succ a₀ ih => simp [allVecsListQ, List.length_flatMap, ih, pow_succ']

lemma c2_allNormVecsA_len_le {Q : ℕ} (ops : FFOps Q) (hQ : 2 ≤ Q) (a₀ : ℕ) :
    (allNormVecsListQ ops (List.finRange Q) a₀).length ≤ Q ^ a₀ := by
  induction a₀ with
  | zero => simp [allNormVecsListQ]
  | succ a₀ ih =>
    simp only [allNormVecsListQ, List.length_append, List.length_map, c2_allVecsA_len_eq]
    calc Q ^ a₀ + (allNormVecsListQ ops (List.finRange Q) a₀).length
        ≤ 2 * Q ^ a₀ := by omega
      _ ≤ Q * Q ^ a₀ := Nat.mul_le_mul_right _ hQ
      _ = Q ^ (a₀ + 1) := by rw [pow_succ']

lemma c2_formBucketPairs_inv {n a₀ Q : ℕ} (ops : FFOps Q) (src0 : Fin n)
    (ofA0 : (Fin a₀ → Fin Q) → Fin n) (hInj : Function.Injective ofA0)
    (sing : List (Fin a₀ → Fin Q)) (hsing_nd : sing.Nodup)
    (bil : (Fin a₀ → Fin Q) → (Fin a₀ → Fin Q) → Fin Q) (hQ : 0 < Q) :
    let buckets := sing.foldl (fun (arr : Array (List (Fin 3 → Fin n))) u =>
      sing.foldl (fun arr2 v =>
        let val := bil u v
        if val == ops.zero then arr2
        else arr2.set! val.1 ((arr2.getD val.1 []) ++ [ ![src0, ofA0 u, ofA0 v] ])) arr)
      (Array.replicate Q [])
    buckets.size = Q ∧
    (∀ c : Fin Q, (buckets.getD c.1 []).Nodup) ∧
    (∀ c : Fin Q, (buckets.getD c.1 []).length ≤ sing.length * sing.length) ∧
    (∀ c : Fin Q, ∀ t : Fin 3 → Fin n,
      t ∈ buckets.getD c.1 [] ↔
        c ≠ ops.zero ∧ ∃ u ∈ sing, ∃ v ∈ sing, bil u v = c ∧ t = ![src0, ofA0 u, ofA0 v]) := by
  intro buckets
  have hgetD_set! : ∀ (arr : Array (List (Fin 3 → Fin n))) (_hs : arr.size = Q) (i j : Fin Q)
      (val : List (Fin 3 → Fin n)),
      (arr.set! i.1 val).getD j.1 [] = if j.1 = i.1 then val else arr.getD j.1 [] := by
    intro arr hs i j val
    have hi : i.1 < arr.size := hs ▸ i.2; have hj : j.1 < arr.size := hs ▸ j.2
    simp only [Array.getD_eq_getD_getElem?, Array.set!]
    split_ifs with hji
    · rw [Fin.ext hji]; simp [hi]
    · simp [hj, Ne.symm hji]
  have hset_size : ∀ (arr : Array (List (Fin 3 → Fin n))) (i : ℕ) (val : List (Fin 3 → Fin n)),
      (arr.set! i val).size = arr.size := fun arr i val => by simp [Array.set!]
  let innerStep (u : Fin a₀ → Fin Q) (arr2 : Array (List (Fin 3 → Fin n))) (v : Fin a₀ → Fin Q) :
      Array (List (Fin 3 → Fin n)) :=
    let val := bil u v
    if val == ops.zero then arr2
    else arr2.set! val.1 ((arr2.getD val.1 []) ++ [ ![src0, ofA0 u, ofA0 v] ])
  have hOuter : ∀ (uL : List (Fin a₀ → Fin Q)) (huL : uL.Sublist sing),
      let res : Array (List (Fin 3 → Fin n)) :=
        uL.foldl (fun arr u => sing.foldl (innerStep u) arr) (Array.replicate Q ([] : List (Fin 3 → Fin n)))
      res.size = Q ∧
      (∀ c : Fin Q, (res.getD c.1 []).Nodup) ∧
      (∀ c : Fin Q, ∀ t : Fin 3 → Fin n,
        t ∈ res.getD c.1 [] ↔
          c ≠ ops.zero ∧ ∃ u ∈ uL, ∃ v ∈ sing, bil u v = c ∧ t = ![src0, ofA0 u, ofA0 v]) := by
    intro uL huL
    induction uL using List.reverseRecOn with
    | nil =>
      simp only [List.foldl_nil]
      refine ⟨Array.size_replicate, fun c => by simp [Array.getD_eq_getD_getElem?], fun c t => ?_⟩
      · simp [Array.getD_eq_getD_getElem?]
    | append_singleton uL u ih =>
      have huL_sub : uL.Sublist sing := (List.sublist_append_left uL [u]).trans huL
      have hu_nmem : u ∉ uL := fun h => by
        have hnd := hsing_nd.sublist huL
        rw [List.nodup_append] at hnd
        exact hnd.2.2 u h u List.mem_cons_self rfl
      have hInner : ∀ (vL : List (Fin a₀ → Fin Q)) (hvL : vL.Sublist sing),
          let arr1 : Array (List (Fin 3 → Fin n)) :=
            uL.foldl (fun arr u' => sing.foldl (innerStep u') arr) (Array.replicate Q ([] : List (Fin 3 → Fin n)))
          let arr2 : Array (List (Fin 3 → Fin n)) := vL.foldl (innerStep u) arr1
          arr2.size = Q ∧
          (∀ c : Fin Q, (arr2.getD c.1 []).Nodup) ∧
          (∀ c : Fin Q, ∀ t : Fin 3 → Fin n,
            t ∈ arr2.getD c.1 [] ↔
              c ≠ ops.zero ∧
              ((∃ u' ∈ uL, ∃ v ∈ sing, bil u' v = c ∧ t = ![src0, ofA0 u', ofA0 v]) ∨
               (∃ v ∈ vL, bil u v = c ∧ t = ![src0, ofA0 u, ofA0 v]))) := by
        intro vL hvL
        induction vL using List.reverseRecOn with
        | nil =>
          obtain ⟨hs, hnd, hmem⟩ := ih huL_sub
          refine ⟨hs, hnd, fun c t => ?_⟩; rw [List.foldl_nil, hmem]; simp
        | append_singleton vL v ihv =>
          have hvL_sub : vL.Sublist sing := (List.sublist_append_left vL [v]).trans hvL
          have hv_nmem : v ∉ vL := fun h => by
            have hnd := hsing_nd.sublist hvL
            rw [List.nodup_append] at hnd
            exact hnd.2.2 v h v List.mem_cons_self rfl
          obtain ⟨hs, hnd, hmem⟩ := ihv hvL_sub
          dsimp only; rw [List.foldl_concat]; dsimp only [innerStep]
          by_cases h0 : bil u v = ops.zero
          · simp only [h0, beq_self_eq_true, ↓reduceIte]
            refine ⟨hs, hnd, fun c t => ?_⟩; rw [hmem]; constructor
            · rintro ⟨hc0, h1 | ⟨v', hv', hb, ht⟩⟩
              · exact ⟨hc0, Or.inl h1⟩
              · exact ⟨hc0, Or.inr ⟨v', List.mem_append_left _ hv', hb, ht⟩⟩
            · rintro ⟨hc0, h1 | ⟨v', hv', hb, ht⟩⟩
              · exact ⟨hc0, Or.inl h1⟩
              · rcases List.mem_append.1 hv' with hv' | hv'
                · exact ⟨hc0, Or.inr ⟨v', hv', hb, ht⟩⟩
                · rw [List.mem_singleton.1 hv'] at hb; exact absurd (hb.symm.trans h0) hc0
          · have hbne : (bil u v == ops.zero) = false := beq_false_of_ne h0
            simp only [hbne, Bool.false_eq_true, ↓reduceIte]
            set arrPrev := vL.foldl (innerStep u) (uL.foldl (fun arr u' => sing.foldl (innerStep u') arr) (Array.replicate Q []))
            have hnew_nmem : ![src0, ofA0 u, ofA0 v] ∉ arrPrev.getD (bil u v).1 [] := by
              intro hm
              obtain ⟨_, ⟨u', hu', _, _, _, heq⟩ | ⟨v', hv', _, heq⟩⟩ := (hmem (bil u v) _).1 hm
              · exact hu_nmem ((hInj (congrFun heq 1)) ▸ hu')
              · exact hv_nmem ((hInj (congrFun heq 2)) ▸ hv')
            refine ⟨by rw [hset_size]; exact hs, fun c => ?_, fun c t => ?_⟩
            · rw [hgetD_set! arrPrev hs (bil u v) c _]
              split_ifs with hce
              · obtain rfl : c = bil u v := Fin.ext hce
                exact List.nodup_append.2 ⟨hnd _, List.nodup_singleton _, fun x hx y hy hxy =>
                  by subst hxy; rw [List.mem_singleton.1 hy] at hx; exact hnew_nmem hx⟩
              · exact hnd c
            · rw [hgetD_set! arrPrev hs (bil u v) c _]
              split_ifs with hce
              · obtain rfl : c = bil u v := Fin.ext hce
                simp only [List.mem_append, List.mem_singleton, hmem]
                constructor
                · rintro (⟨hc0, h1 | ⟨v', hv', hb, ht⟩⟩ | rfl)
                  · exact ⟨hc0, Or.inl h1⟩
                  · exact ⟨hc0, Or.inr ⟨v', Or.inl hv', hb, ht⟩⟩
                  · exact ⟨h0, Or.inr ⟨v, Or.inr rfl, rfl, rfl⟩⟩
                · rintro ⟨hc0, h1 | ⟨v', hv', hb, ht⟩⟩
                  · exact Or.inl ⟨hc0, Or.inl h1⟩
                  · rcases hv' with hv' | rfl
                    · exact Or.inl ⟨hc0, Or.inr ⟨v', hv', hb, ht⟩⟩
                    · exact Or.inr ht
              · rw [hmem]; constructor
                · rintro ⟨hc0, h1 | ⟨v', hv', hb, ht⟩⟩
                  · exact ⟨hc0, Or.inl h1⟩
                  · exact ⟨hc0, Or.inr ⟨v', List.mem_append_left _ hv', hb, ht⟩⟩
                · rintro ⟨hc0, h1 | ⟨v', hv', hb, ht⟩⟩
                  · exact ⟨hc0, Or.inl h1⟩
                  · rcases List.mem_append.1 hv' with hv' | hv'
                    · exact ⟨hc0, Or.inr ⟨v', hv', hb, ht⟩⟩
                    · rw [List.mem_singleton.1 hv'] at hb; exact absurd (congrArg Fin.val hb) (Ne.symm hce)
      obtain ⟨hs, hnd, hmem⟩ := hInner sing (List.Sublist.refl sing)
      rw [List.foldl_concat]
      refine ⟨hs, hnd, fun c t => ?_⟩; rw [hmem]; constructor
      · rintro ⟨hc0, ⟨u', hu', v, hv, hb, ht⟩ | ⟨v, hv, hb, ht⟩⟩
        · exact ⟨hc0, u', List.mem_append_left _ hu', v, hv, hb, ht⟩
        · exact ⟨hc0, u, List.mem_append_right _ List.mem_cons_self, v, hv, hb, ht⟩
      · rintro ⟨hc0, u', hu', v, hv, hb, ht⟩
        rcases List.mem_append.1 hu' with hu' | hu'
        · exact ⟨hc0, Or.inl ⟨u', hu', v, hv, hb, ht⟩⟩
        · rw [List.mem_singleton.1 hu'] at hb ht; exact ⟨hc0, Or.inr ⟨v, hv, hb, ht⟩⟩
  obtain ⟨hs, hnd, hmem⟩ := hOuter sing (List.Sublist.refl sing)
  refine ⟨hs, hnd, fun c => ?_, hmem⟩
  classical
  let img := sing.flatMap fun u => sing.map fun v => ![src0, ofA0 u, ofA0 v]
  have himg_len : img.length = sing.length * sing.length := by
    simp [img, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hsub_fin : (buckets.getD c.1 []).toFinset ⊆ img.toFinset := by
    intro t ht
    obtain ⟨_, u, hu, v, hv, _, rfl⟩ := (hmem c t).1 (List.mem_toFinset.1 ht)
    exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨v, hv, rfl⟩⟩)
  calc (buckets.getD c.1 []).length = (buckets.getD c.1 []).toFinset.card := (List.toFinset_card_of_nodup (hnd c)).symm
    _ ≤ img.toFinset.card := Finset.card_le_card hsub_fin
    _ ≤ img.length := List.toFinset_card_le _
    _ = sing.length * sing.length := himg_len

lemma c2_pairs_len_le [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) {ζ : Fin (M.p ^ M.dQ)} :
    let pairs := c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ
    pairs.length ≤ f.natDegree * f.natDegree ∧ maxPairLen pairs ≤ f.natDegree := by
  intro pairs
  let Q := M.p ^ M.dQ; let q := M.p ^ M.f₀
  have hp2 : 2 ≤ M.p := Fact.out (p := M.p.Prime) |>.two_le
  have hdQ1 : 1 ≤ M.dQ := C.hdQ1
  have hf0 : 1 ≤ M.f₀ := C.hV.1
  have hk1 : 1 ≤ M.k := C.hV.2.1
  have hb2 : 2 ≤ M.b := M.hb
  have h6b : 6 * M.b ≤ M.a₀ := C.hV.2.2.2.1
  have ha14 : 14 ≤ M.a₀ := C.hV.2.2.2.2.1
  have hQ2 : 2 ≤ Q := le_trans hp2 (Nat.le_self_pow (by omega) M.p)
  have hq_le_Q : q ≤ Q := by
    dsimp only [q, Q]; rw [M.hdQ]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left M.f₀ hk1)
  have hn_eq : f.natDegree = Q ^ (M.a₀ * M.b) := by
    calc f.natDegree = M.p ^ M.e := M.hn
      _ = M.p ^ (M.dQ * (M.a₀ * M.b)) := by rw [M.he, mul_assoc]
      _ = Q ^ (M.a₀ * M.b) := by dsimp only [Q]; rw [pow_mul]
  have hQ_a_le_n : Q ^ M.a₀ ≤ f.natDegree :=
    (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right M.a₀ (by omega))).trans_eq hn_eq.symm
  have hQ_2a_le_n : Q ^ (2 * M.a₀) ≤ f.natDegree :=
    (Nat.pow_le_pow_right (by omega) ((Nat.mul_le_mul_right M.a₀ hb2).trans_eq (mul_comm M.b M.a₀))).trans_eq hn_eq.symm
  have hdQ_lt_Q : M.dQ < Q := Nat.lt_pow_self (by omega : 1 < M.p)
  have hnorm_len := c2_normVecsB_len_le C
  set normVecsB := allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b
  set nzA := (allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
    (List.finRange M.a₀).any fun i => u i != C.ops.zero
  have hnzA_len : nzA.length ≤ Q ^ M.a₀ :=
    (List.length_filter_le _ _).trans (by rw [c2_allVecsA_len_eq])
  have hQb_le_Qa0 : q ^ M.b * Q ^ 2 ≤ Q ^ M.a₀ := by
    calc q ^ M.b * Q ^ 2 ≤ Q ^ M.b * Q ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq_le_Q _)
      _ = Q ^ (M.b + 2) := (pow_add _ _ _).symm
      _ ≤ Q ^ M.a₀ := Nat.pow_le_pow_right (by omega) (by omega)
  have hQb2_le_Qa0 : normVecsB.length * normVecsB.length ≤ Q ^ M.a₀ := by
    calc normVecsB.length * normVecsB.length ≤ q ^ M.b * q ^ M.b := Nat.mul_le_mul hnorm_len hnorm_len
      _ = q ^ (M.b + M.b) := (pow_add _ _ _).symm
      _ ≤ Q ^ (2 * M.b) := Nat.pow_le_pow_left hq_le_Q _ |>.trans_eq (by ring_nf)
      _ ≤ Q ^ M.a₀ := Nat.pow_le_pow_right (by omega) (by omega)
  have hbucket_pairs_len : ∀ (ofA0 : (Fin M.a₀ → Fin Q) → Fin f.natDegree)
      (sing : List (Fin M.a₀ → Fin Q)) (bil : (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q) → Fin Q),
      (c2FormBucketPairs C.ops C.src0 ofA0 sing bil).length ≤ Q * Q := fun ofA0 sing bil => by
    unfold c2FormBucketPairs
    have hn_le : ((List.finRange Q).filter fun c => c != C.ops.zero).length ≤ Q :=
      (List.length_filter_le _ _).trans (by simp)
    refine (list_flatMap_length_le _ _ Q fun _ _ => ?_).trans (Nat.mul_le_mul hn_le le_rfl)
    rw [List.length_map]; exact (List.length_filter_le _ _).trans hn_le
  have hpairs_le_n : pairs.length ≤ f.natDegree := by
    dsimp only [pairs, c2OuterSepPairs]
    simp only [List.length_append]
    have h2 : normVecsB.length * (M.dQ * M.dQ) ≤ q ^ M.b * Q ^ 2 :=
      Nat.mul_le_mul hnorm_len (by nlinarith [hdQ_lt_Q])
    have h3 : normVecsB.length * (Q * Q) ≤ q ^ M.b * Q ^ 2 :=
      Nat.mul_le_mul hnorm_len (by rw [sq])
    have h3Q : 3 ≤ Q * Q := by nlinarith
    refine (add_le_add (add_le_add (?_ : _ ≤ Q ^ M.a₀) (?_ : _ ≤ normVecsB.length * (M.dQ * M.dQ)))
      (?_ : _ ≤ normVecsB.length * (Q * Q))).trans ?_
    · exact (list_flatMap_length_le _ _ normVecsB.length fun _ _ => List.length_filterMap_le _ _).trans hQb2_le_Qa0
    · refine list_flatMap_length_le _ _ (M.dQ * M.dQ) fun _ _ => ?_
      calc ((List.range M.dQ).flatMap _).length ≤ (List.range M.dQ).length * (List.range M.dQ).length :=
            list_flatMap_length_le _ _ _ fun _ _ => List.length_filterMap_le _ _
        _ = M.dQ * M.dQ := by simp
    · change _ ≤ normVecsB.length * (Q * Q)
      cases M.polar.xType <;> dsimp only
      · simp
      · cases M.polar.spB <;> [simp; exact list_flatMap_length_le _ _ _ fun _ _ => hbucket_pairs_len _ _ _]
      · cases M.polar.suH <;> [simp; exact list_flatMap_length_le _ _ _ fun _ _ => hbucket_pairs_len _ _ _]
      · cases M.polar.omegaQ <;> [simp; exact list_flatMap_length_le _ _ _ fun _ _ => hbucket_pairs_len _ _ _]
    · calc Q ^ M.a₀ + normVecsB.length * (M.dQ * M.dQ) + normVecsB.length * (Q * Q)
        ≤ Q ^ M.a₀ + q ^ M.b * Q ^ 2 + q ^ M.b * Q ^ 2 := by omega
      _ ≤ Q ^ M.a₀ + Q ^ M.a₀ + Q ^ M.a₀ := by omega
      _ = 3 * Q ^ M.a₀ := by ring
      _ ≤ Q ^ 2 * Q ^ M.a₀ := Nat.mul_le_mul_right _ (by rw [sq]; exact h3Q)
      _ = Q ^ (2 + M.a₀) := (pow_add _ _ _).symm
      _ ≤ Q ^ (2 * M.a₀) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ f.natDegree := hQ_2a_le_n
  have hn_pos : 1 ≤ f.natDegree := by rw [M.hn]; exact Nat.pow_pos (by omega)
  refine ⟨hpairs_le_n.trans (Nat.le_mul_of_pos_right _ hn_pos), ?_⟩
  have hmax_le : ∀ (l : List (List (Fin 3 → Fin f.natDegree) × List (Fin 3 → Fin f.natDegree))) (B : ℕ),
      (∀ p ∈ l, p.1.length ≤ B ∧ p.2.length ≤ B) → maxPairLen l ≤ B := by
    intro l B hB
    suffices ∀ m₀, m₀ ≤ B → l.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ ≤ B from
      this 0 (Nat.zero_le B)
    induction l with
    | nil => intro m₀ hm₀; exact hm₀
    | cons a t ih =>
      intro m₀ hm₀
      exact ih (fun p hp => hB p (List.mem_cons_of_mem _ hp)) _
        (max_le hm₀ (max_le (hB a List.mem_cons_self).1 (hB a List.mem_cons_self).2))
  apply hmax_le
  intro p hp
  dsimp only [pairs, c2OuterSepPairs] at hp
  simp only [List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨w₁, _, hw₁⟩ := List.mem_flatMap.1 hp
    obtain ⟨w₂, _, hif⟩ := List.mem_filterMap.1 hw₁
    split_ifs at hif; cases hif
    simp only [List.length_map]; exact ⟨hnzA_len.trans hQ_a_le_n, hnzA_len.trans hQ_a_le_n⟩
  · obtain ⟨w, _, hw⟩ := List.mem_flatMap.1 hp
    obtain ⟨r₁, _, hr₁⟩ := List.mem_flatMap.1 hw
    obtain ⟨r₂, _, hif⟩ := List.mem_filterMap.1 hr₁
    split_ifs at hif; cases hif
    simp only [List.length_map]; exact ⟨hnzA_len.trans hQ_a_le_n, hnzA_len.trans hQ_a_le_n⟩
  · have hbuck_len : ∀ (ofA0 : (Fin M.a₀ → Fin Q) → Fin f.natDegree)
        (hInj : Function.Injective ofA0) (sing : List (Fin M.a₀ → Fin Q)) (hsnd : sing.Nodup)
        (hs_len : sing.length ≤ Q ^ M.a₀)
        (bil : (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q) → Fin Q)
        (q : List (Fin 3 → Fin f.natDegree) × List (Fin 3 → Fin f.natDegree)),
        q ∈ c2FormBucketPairs C.ops C.src0 ofA0 sing bil →
        q.1.length ≤ f.natDegree ∧ q.2.length ≤ f.natDegree := by
      intro ofA0 hInj sing hsnd hs_len bil q hq
      unfold c2FormBucketPairs at hq
      obtain ⟨c₁, _, hc2⟩ := List.mem_flatMap.1 hq
      obtain ⟨c₂, _, rfl⟩ := List.mem_map.1 hc2
      have hinv := (c2_formBucketPairs_inv C.ops C.src0 ofA0 hInj sing hsnd bil (by omega)).2.2.1
      have hle : sing.length * sing.length ≤ f.natDegree := by
        calc sing.length * sing.length ≤ Q ^ M.a₀ * Q ^ M.a₀ := Nat.mul_le_mul hs_len hs_len
          _ = Q ^ (2 * M.a₀) := by rw [← pow_add, two_mul]
          _ ≤ f.natDegree := hQ_2a_le_n
      exact ⟨(hinv c₁).trans hle, (hinv c₂).trans hle⟩
    have hofA_inj : ∀ w ∈ normVecsB, Function.Injective fun u : Fin M.a₀ → Fin Q =>
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i) := by
      intro w hw
      have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
      have h1_sub : C.ops.one ∈ c2SubElemsQ M.p M.dQ M.f₀ C.ops := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
      have h0_sub : C.ops.zero ∈ c2SubElemsQ M.p M.dQ M.f₀ C.ops := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
      obtain ⟨j₀, _, hj₀, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w).1 hw
      exact c2_ofA_inj C ⟨j₀, by rw [hj₀, C.hT.2.1]; exact one_ne_zero⟩
    have hnd_all : (allVecsListQ (List.finRange Q) M.a₀).Nodup :=
      allVecsListQ_nodup (List.nodup_finRange Q) M.a₀
    have hnd_nzA : nzA.Nodup := hnd_all.filter _
    cases hxt : M.polar.xType <;> rw [hxt] at hp <;> dsimp only at hp
    · simp at hp
    · cases hsp : M.polar.spB <;> rw [hsp] at hp <;> dsimp only at hp
      · simp at hp
      · obtain ⟨w, hw, hp'⟩ := List.mem_flatMap.1 hp
        exact hbuck_len _ (hofA_inj w hw) nzA hnd_nzA hnzA_len _ p hp'
    · cases hsu : M.polar.suH <;> rw [hsu] at hp <;> dsimp only at hp
      · simp at hp
      · obtain ⟨w, hw, hp'⟩ := List.mem_flatMap.1 hp
        exact hbuck_len _ (hofA_inj w hw) _ (hnd_nzA.filter _) ((List.length_filter_le _ _).trans hnzA_len) _ p hp'
    · cases hor : M.polar.omegaQ <;> rw [hor] at hp <;> dsimp only at hp
      · simp at hp
      · obtain ⟨w, hw, hp'⟩ := List.mem_flatMap.1 hp
        exact hbuck_len _ (hofA_inj w hw) _ (hnd_nzA.filter _) ((List.length_filter_le _ _).trans hnzA_len) _ p hp'

lemma c2_lines_len_le [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) {ζ : Fin (M.p ^ M.dQ)} :
    (c2ProjLinesPV C.eT M C.ops ζ).length ≤ f.natDegree ∧
    (∀ qMat : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ),
      (c2SingLinesPV C.eT M C.ops qMat ζ).length ≤ f.natDegree) ∧
    (∀ qMat : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ),
      (((allVecsListQ (List.finRange (M.p ^ M.dQ)) M.a₀).filter fun u =>
        evalQuadMat C.ops M.a₀ qMat u == C.ops.one).map fun u =>
          c2FromTensorQ M C.eT fun i m => C.ops.mul (stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩ m) (u i)).length ≤
        f.natDegree) := by
  let Q := M.p ^ M.dQ
  have hp2 : 2 ≤ M.p := Fact.out (p := M.p.Prime) |>.two_le
  have hQ2 : 2 ≤ Q := le_trans hp2 (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  have hQa_le_n : Q ^ M.a₀ ≤ f.natDegree := by
    calc Q ^ M.a₀ ≤ Q ^ (M.a₀ * M.b) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right M.a₀ (by have := M.hb; omega))
      _ = M.p ^ (M.dQ * (M.a₀ * M.b)) := by dsimp only [Q]; rw [← pow_mul]
      _ = M.p ^ M.e := by rw [← mul_assoc, ← M.he]
      _ = f.natDegree := M.hn.symm
  have h1 : (c2ProjLinesPV C.eT M C.ops ζ).length ≤ f.natDegree := by
    unfold c2ProjLinesPV; rw [List.length_map]
    exact (c2_allNormVecsA_len_le C.ops hQ2 M.a₀).trans hQa_le_n
  refine ⟨h1, fun qMat => ?_, fun qMat => ?_⟩
  · unfold c2SingLinesPV; rw [List.length_map]
    exact ((List.length_filter_le _ _).trans (c2_allNormVecsA_len_le C.ops hQ2 M.a₀)).trans hQa_le_n
  · rw [List.length_map]
    exact ((List.length_filter_le _ _).trans (by rw [c2_allVecsA_len_eq])).trans hQa_le_n


end SepBase
end
end GaloisGroups.E2E.Primitive.PhaseC_HA

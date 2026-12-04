import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.OuterSep
import GaloisGroups.E2E.Primitive.FrontEnd

/-!
# Family `F2.L`: QRH-Free Outer Solver and `IsASBranchQRHFreeAlg` Contract

Provides the full QRH-free almost-simple branch program for Family `F2.L`
(`PSL_d(q) ≤ G ≤ PΓL_d(q)` acting on `k`-subspaces with `d = 2k`, `d ≤ 8`, or
`m*(gcd(d, q - 1)) ≤ k`):
1. Computable `f2LOuterPtsP`, `f2LOuterQRHFreeP`, and `f2LBranchQRHFreeP : BranchProg`
   (all outside `noncomputable section`, verified `#assert_computable`), wiring
   `FrontEnd.frontEndP`, `symOrbitalGraphsP`, `tryF2LGraphP`, `cosetsP`, `buildFrobSepP`,
   `buildDivSepsP`, `p1VandermondeSepP`, `p1OuterP`, and `f2LLiftPerm?`.
2. Soundness, completeness on `IsF2LKSpaceQRHFree`, and unconditional polynomial oracle cost
   bounds.
3. Top-level contract theorem `f2LBranchQRHFreeP_isASBranchQRHFreeAlg :
   IsASBranchQRHFreeAlg IsF2LKSpaceQRHFree f2LBranchQRHFreeP` matching `Spec.lean` with ZERO
   `SymplecticTransvectionsGenerate` parameter.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable QRH-free outer solver and branch program -/

/-- QRH-free outer quotient solver on the point resolvent `(h, b)` of degree `M = h.natDegree`,
returning a generating set of `GalLab h ℓ_M` inside `PΓL_d(q)`. -/
def f2LOuterPtsP (h : ℤ[X]) (b : List (ℚ × ℚ)) (S : ProjSpaceData h.natDegree)
    (sGensM aGensM : List (Perm (Fin h.natDegree))) (n : ℕ) :
    GProg (Option (List (Perm (Fin h.natDegree)))) := do
  let g := Nat.gcd S.d (S.q - 1)
  let mStar := ComplexA4Bridge.MaxPrimePowDiv g
  if hguard : 0 < h.natDegree ∧ 0 < S.q ∧ 0 < g ∧ S.q ≤ h.natDegree ∧ S.d ≤ h.natDegree ∧
      h.natDegree ≤ n ∧ h.natDegree ^ mStar ≤ n ^ 2 ∧
      sGensM.length ≤ h.natDegree * h.natDegree ∧ aGensM.length ≤ h.natDegree * h.natDegree then
    let hM : 0 < h.natDegree := hguard.1
    let prim := findPrimElemFin S
    match (← ComplexA4Bridge.cosetsP h.natDegree sGensM aGensM (h.natDegree * h.natDegree)) with
    | none => pure none
    | some cosets =>
      match (← buildFrobSepP h b S hM prim) with
      | none => pure none
      | some J_frob =>
        match (← buildDivSepsP h b S hM prim (primePowDivs g)) with
        | none => pure none
        | some Q_list =>
          let yBase := J_frob :: Q_list
          let B := cosets.length ^ 2 * yBase.length
          match (← ComplexA4Bridge.p1VandermondeSepP h b yBase cosets B) with
          | none => pure none
          | some theta =>
            if theta.size + theta.deg ≤ vdmThetaCap yBase B then
              match (← ComplexA4Bridge.p1OuterP h b sGensM cosets theta) with
              | none => pure none
              | some gensM =>
                if gensM.length ≤ 2 * h.natDegree * h.natDegree then pure (some gensM)
                else pure none
            else pure none
  else pure none

/-- QRH-free outer solver for a verified `F2LModel`, solving `GalLab h_pts ℓ_M` via
`f2LOuterPtsP` and lifting every generator back to `Fin f.natDegree` along `mdl.inc`. -/
def f2LOuterQRHFreeP (f : ℤ[X]) (_a : List (ℚ × ℚ)) (mdl : F2LModel f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  if hdeg : mdl.h_pts.natDegree = mdl.M then
    let S : ProjSpaceData mdl.h_pts.natDegree := hdeg.symm ▸ mdl.projData
    let sM : List (Perm (Fin mdl.h_pts.natDegree)) := hdeg.symm ▸ mdl.sGensM
    let aM : List (Perm (Fin mdl.h_pts.natDegree)) := hdeg.symm ▸ mdl.aGensM
    match (← f2LOuterPtsP mdl.h_pts mdl.b_pts S sM aM f.natDegree) with
    | none => pure none
    | some gensM' =>
      let gensM : List (Perm (Fin mdl.M)) := hdeg ▸ gensM'
      stepsP (gensM.length * (f.natDegree ^ 2 * mdl.M + 1) + 1)
      let lifted := gensM.map (f2LLiftPerm? mdl.inc)
      if lifted.any Option.isNone then pure none
      else pure (some (lifted.filterMap id))
  else pure none

/-- **QRH-free branch program for Family `F2.L`**: dispatches small-order instances (`|G| ≤ n^8`,
including all `d = 2k` and `d ≤ 8`) to `FrontEnd.frontEndP`, and otherwise scans the symmetrized
orbital graphs of `(f, a)` with `tryF2LGraphP` followed by `f2LOuterQRHFreeP`. -/
def f2LBranchQRHFreeP : BranchProg := fun f a => do
  match (← frontEndP f a) with
  | some gens => pure (some gens)
  | none =>
    let Gs ← symOrbitalGraphsP f a
    firstSomeM (fun Γ => do
      match (← tryF2LGraphP f a Γ) with
      | none => pure none
      | some mdl => f2LOuterQRHFreeP f a mdl) Gs

#assert_computable f2LOuterPtsP f2LOuterQRHFreeP f2LBranchQRHFreeP

/-! ## 2. Normality of `PSL` in `PΓL`, coset index bound, and CRT separation -/
noncomputable section OuterQRHFreeProofs

/-! ## 3. Soundness, completeness, and cost of `f2LOuterPtsP` and `f2LOuterQRHFreeP` -/

theorem f2LOuterPtsP_sound {O : GOracle} (hO : Level0Spec O)
    {h : ℤ[X]} {b : List (ℚ × ℚ)} {ℓ_M : Labelling h} (hg : GoodInput h b ℓ_M)
    {n : ℕ} {Lb : Fin h.natDegree → Fin h.natDegree → Fin h.natDegree → Bool}
    {S : ProjSpaceData h.natDegree} (G : VerifiedProjGeom n Lb S)
    {sGensM aGensM : List (Perm (Fin h.natDegree))}
    (hsEq : letI := G.hp; genGroup sGensM =
      (PSL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map (permCongrHom G.ι.symm).toMonoidHom)
    (haEq : letI := G.hp; genGroup aGensM =
      (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map (permCongrHom G.ι.symm).toMonoidHom)
    (hSG : genGroup sGensM ≤ GalLab h ℓ_M) (hGA : GalLab h ℓ_M ≤ genGroup aGensM)
    {gensM : List (Perm (Fin h.natDegree))}
    (hrun : (f2LOuterPtsP h b S sGensM aGensM n).run O = some gensM) :
    genGroup gensM = GalLab h ℓ_M := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  unfold f2LOuterPtsP at hrun
  dsimp only at hrun
  split_ifs at hrun with hguard
  · rw [Prog.run_bind] at hrun
    cases hcos : (ComplexA4Bridge.cosetsP h.natDegree sGensM aGensM (h.natDegree * h.natDegree)).run O with
    | none => rw [hcos] at hrun; simp [Prog.run_pure'] at hrun
    | some cosets =>
      rw [hcos] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
      cases hJ : (buildFrobSepP h b S hguard.1 (findPrimElemFin S)).run O with
      | none => rw [hJ] at hrun; simp [Prog.run_pure'] at hrun
      | some J_frob =>
        rw [hJ] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
        cases hQ : (buildDivSepsP h b S hguard.1 (findPrimElemFin S) (primePowDivs (Nat.gcd S.d (S.q - 1)))).run O with
        | none => rw [hQ] at hrun; simp [Prog.run_pure'] at hrun
        | some Q_list =>
          rw [hQ] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
          cases hθ : (ComplexA4Bridge.p1VandermondeSepP h b (J_frob :: Q_list) cosets
              (cosets.length ^ 2 * (J_frob :: Q_list).length)).run O with
          | none => rw [hθ] at hrun; simp [Prog.run_pure'] at hrun
          | some theta =>
            rw [hθ] at hrun; dsimp only at hrun
            split_ifs at hrun with hcap
            · rw [Prog.run_bind] at hrun
              cases hout : (ComplexA4Bridge.p1OuterP h b sGensM cosets theta).run O with
              | none => rw [hout] at hrun; simp [Prog.run_pure'] at hrun
              | some gens' =>
                rw [hout] at hrun; dsimp only at hrun
                split_ifs at hrun with hlen
                · simp only [Prog.run_pure', Option.some.injEq] at hrun
                  subst hrun
                  obtain ⟨_, hc1, hcosA, hcos_act, hcos_uniq⟩ := ComplexA4Bridge.cosetsP_sound O hcos
                  have hJ_inv := (buildFrobSepP_sound hO hg G hguard.1 hJ).1
                  have hms : ∀ m ∈ primePowDivs (Nat.gcd S.d (S.q - 1)), 2 ≤ m ∧ m ∣ S.d ∧ m ∣ S.q - 1 := by
                    intro m hm
                    have hp := (primePowDivs_props hguard.2.2.1).2 m hm
                    exact ⟨hp.1, dvd_trans hp.2.1 (Nat.gcd_dvd_left _ _), dvd_trans hp.2.1 (Nat.gcd_dvd_right _ _)⟩
                  obtain ⟨_, hQ_inv, _⟩ := buildDivSepsP_sound hO hg G hguard.1 (by dsimp only; rw [← haEq]; exact hGA) hms hQ
                  have hyInv : ∀ P ∈ J_frob :: Q_list, ∀ s ∈ genGroup sGensM,
                      ∀ x : Fin h.natDegree → ℂ, (P.relabel s).eval x = P.eval x := by
                    intro P hP s hs x
                    rw [hsEq] at hs
                    rcases List.mem_cons.1 hP with rfl | hP'
                    · refine hJ_inv s ?_ x
                      obtain ⟨π, hπ, rfl⟩ := hs
                      exact ⟨π, PSL_le_PGL hπ, rfl⟩
                    · exact hQ_inv P hP' s hs x
                  obtain ⟨_, _, _, hθ_inj, hθ_inv⟩ := ComplexA4Bridge.p1VandermondeSepP_sound hO hg
                    (genGroup sGensM) (genGroup aGensM) hGA cosets hcos_act hcos_uniq (J_frob :: Q_list) hyInv _ theta hθ
                  have hSNorm : ∀ a ∈ genGroup aGensM, ∀ s ∈ genGroup sGensM, a * s * a⁻¹ ∈ genGroup sGensM := by
                    rw [haEq, hsEq]; exact psl_normal_in_pgammaL G
                  obtain ⟨gens0, hrun0, hgen0, _⟩ := ComplexA4Bridge.p1OuterP_spec hO hg
                    (genGroup sGensM) (genGroup aGensM) rfl hSG hGA hSNorm cosets
                    (fun j => hcosA _ (List.get_mem _ j)) hc1 hcos_act hcos_uniq theta hθ_inv hθ_inj
                  rw [hout] at hrun0
                  exact Option.some.inj hrun0 ▸ hgen0
                · simp [Prog.run_pure'] at hrun
            · simp [Prog.run_pure'] at hrun
  · simp [Prog.run_pure'] at hrun

theorem f2LOuterPtsP_complete {O : GOracle} (hO : Level0Spec O)
    {h : ℤ[X]} {b : List (ℚ × ℚ)} {ℓ_M : Labelling h} (hg : GoodInput h b ℓ_M)
    {n : ℕ} {Lb : Fin h.natDegree → Fin h.natDegree → Fin h.natDegree → Bool}
    {S : ProjSpaceData h.natDegree} (G : VerifiedProjGeom n Lb S)
    {sGensM aGensM : List (Perm (Fin h.natDegree))}
    (hsEq : letI := G.hp; genGroup sGensM =
      (PSL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map (permCongrHom G.ι.symm).toMonoidHom)
    (haEq : letI := G.hp; genGroup aGensM =
      (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map (permCongrHom G.ι.symm).toMonoidHom)
    (hSG : genGroup sGensM ≤ GalLab h ℓ_M) (hGA : GalLab h ℓ_M ≤ genGroup aGensM)
    (hM_pos : 0 < h.natDegree) (hqM : S.q ≤ h.natDegree) (hdM : S.d ≤ h.natDegree)
    (hMn : h.natDegree ≤ n)
    (hpow : h.natDegree ^ ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd S.d (S.q - 1)) ≤ n ^ 2)
    (hsLen : sGensM.length ≤ h.natDegree * h.natDegree)
    (haLen : aGensM.length ≤ h.natDegree * h.natDegree) :
    ∃ gensM, (f2LOuterPtsP h b S sGensM aGensM n).run O = some gensM := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  have hq_pos : 0 < S.q := by rw [← G.hq]; exact Nat.pow_pos G.hp.out.pos
  have hg_pos : 0 < Nat.gcd S.d (S.q - 1) := Nat.gcd_pos_of_pos_left _ (by have := G.hd9; omega)
  have hguard : 0 < h.natDegree ∧ 0 < S.q ∧ 0 < Nat.gcd S.d (S.q - 1) ∧ S.q ≤ h.natDegree ∧
      S.d ≤ h.natDegree ∧ h.natDegree ≤ n ∧
      h.natDegree ^ ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd S.d (S.q - 1)) ≤ n ^ 2 ∧
      sGensM.length ≤ h.natDegree * h.natDegree ∧ aGensM.length ≤ h.natDegree * h.natDegree :=
    ⟨hM_pos, hq_pos, hg_pos, hqM, hdM, hMn, hpow, hsLen, haLen⟩
  unfold f2LOuterPtsP
  dsimp only
  rw [dite_eq_left hguard, Prog.run_bind]
  have hidx : ((genGroup sGensM).subgroupOf (genGroup aGensM)).index ≤ h.natDegree * h.natDegree := by
    rw [hsEq, haEq]; exact pgammaL_psl_index_le G hM_pos hqM
  obtain ⟨cosets, hcos⟩ := ComplexA4Bridge.cosetsP_complete O (Nat.mul_pos hM_pos hM_pos) hidx
  rw [hcos]; dsimp only; rw [Prog.run_bind]
  obtain ⟨hcos_len, hc1, hcosA, hcos_act, hcos_uniq⟩ := ComplexA4Bridge.cosetsP_sound O hcos
  obtain ⟨J_frob, hJ⟩ := buildFrobSepP_complete hO hg G hM_pos (by dsimp only; rw [← haEq]; exact hGA)
  rw [hJ]; dsimp only; rw [Prog.run_bind]
  have hms_comp : ∀ m ∈ primePowDivs (Nat.gcd S.d (S.q - 1)),
      ∃ pL r : ℕ, pL.Prime ∧ m = pL ^ r ∧ 2 ≤ m ∧ m ∣ S.d ∧ m ∣ S.q - 1 := by
    intro m hm
    obtain ⟨pL, hpL, hdvd, rfl⟩ := (mem_primePowDivs_iff hg_pos.ne' m).1 hm
    have hp := (primePowDivs_props hg_pos).2 _ hm
    exact ⟨pL, _, hpL, rfl, hp.1, dvd_trans hp.2.1 (Nat.gcd_dvd_left _ _), dvd_trans hp.2.1 (Nat.gcd_dvd_right _ _)⟩
  obtain ⟨Q_list, hQ⟩ := buildDivSepsP_complete hO hg G hM_pos (by dsimp only; rw [← haEq]; exact hGA) hms_comp
  rw [hQ]; dsimp only; rw [Prog.run_bind]
  obtain ⟨hJ_inv, hJ_sep⟩ := buildFrobSepP_sound hO hg G hM_pos hJ
  have hms_snd : ∀ m ∈ primePowDivs (Nat.gcd S.d (S.q - 1)), 2 ≤ m ∧ m ∣ S.d ∧ m ∣ S.q - 1 := by
    intro m hm; obtain ⟨_, _, _, _, h1, h2, h3⟩ := hms_comp m hm; exact ⟨h1, h2, h3⟩
  obtain ⟨hQ_len, hQ_inv, hQ_spec⟩ := buildDivSepsP_sound hO hg G hM_pos (by dsimp only; rw [← haEq]; exact hGA) hms_snd hQ
  have hyInv : ∀ P ∈ J_frob :: Q_list, ∀ s ∈ genGroup sGensM,
      ∀ x : Fin h.natDegree → ℂ, (P.relabel s).eval x = P.eval x := by
    intro P hP s hs x
    rw [hsEq] at hs
    rcases List.mem_cons.1 hP with rfl | hP'
    · refine hJ_inv s ?_ x
      obtain ⟨π, hπ, rfl⟩ := hs
      exact ⟨π, PSL_le_PGL hπ, rfl⟩
    · exact hQ_inv P hP' s hs x
  have hsep : ∀ i j : Fin cosets.length, i ≠ j →
      ∃ k : Fin (J_frob :: Q_list).length,
        slpVal ℓ_M (((J_frob :: Q_list).get k).relabel (cosets.get i)) ≠
          slpVal ℓ_M (((J_frob :: Q_list).get k).relabel (cosets.get j)) := by
    intro i j hij
    have hci : cosets.get i ∈ (PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom :=
      haEq ▸ hcosA _ (List.get_mem _ i)
    have hcj : cosets.get j ∈ (PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom :=
      haEq ▸ hcosA _ (List.get_mem _ j)
    have hdiff : (cosets.get i)⁻¹ * cosets.get j ∉ (PSL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom := by
      intro hmem
      apply hij
      have h1 : cosets.get j = cosets.get i * ((cosets.get i)⁻¹ * cosets.get j) := by group
      exact (hcos_uniq j i _ (hsEq.symm ▸ hmem) h1).symm
    exact f2L_yBase_separates_cosets G hM_pos (ℓ := ℓ_M) J_frob Q_list
      hJ_sep hQ_len hQ_spec hci hcj hdiff
  obtain ⟨theta, hθ⟩ := ComplexA4Bridge.p1VandermondeSepP_complete hO hg (genGroup sGensM)
    (genGroup aGensM) hGA cosets hcos_act hcos_uniq (J_frob :: Q_list) hyInv hsep le_rfl
  rw [hθ]; dsimp only
  obtain ⟨u, hu, hθ_eq, hθ_inj, hθ_inv⟩ := ComplexA4Bridge.p1VandermondeSepP_sound hO hg
    (genGroup sGensM) (genGroup aGensM) hGA cosets hcos_act hcos_uniq (J_frob :: Q_list) hyInv _ theta hθ
  have hcap : theta.size + theta.deg ≤ vdmThetaCap (J_frob :: Q_list) (cosets.length ^ 2 * (J_frob :: Q_list).length) := by
    rw [hθ_eq]; exact vdmThetaCap_ge (J_frob :: Q_list) hu
  rw [ite_eq_left hcap, Prog.run_bind]
  have hSNorm : ∀ a ∈ genGroup aGensM, ∀ s ∈ genGroup sGensM, a * s * a⁻¹ ∈ genGroup sGensM := by
    rw [haEq, hsEq]; exact psl_normal_in_pgammaL G
  obtain ⟨gensM, hout, _, hlen⟩ := ComplexA4Bridge.p1OuterP_spec hO hg (genGroup sGensM) (genGroup aGensM)
    rfl hSG hGA hSNorm cosets (fun j => hcosA _ (List.get_mem _ j)) hc1 hcos_act hcos_uniq theta hθ_inv hθ_inj
  rw [hout]; dsimp only
  have hlen2 : gensM.length ≤ 2 * h.natDegree * h.natDegree := by
    have : sGensM.length + cosets.length ≤ 2 * h.natDegree * h.natDegree := by nlinarith
    omega
  rw [ite_eq_left hlen2]
  exact ⟨gensM, by simp⟩

theorem f2LOuterPtsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (h : ℤ[X]) (b : List (ℚ × ℚ)) (S : ProjSpaceData h.natDegree)
      (sGensM aGensM : List (Perm (Fin h.natDegree))) (n : ℕ),
      (f2LOuterPtsP h b S sGensM aGensM n).cost O ≤ K * (inSize h b + n + 2) ^ K ∧
      ∀ gensM, (f2LOuterPtsP h b S sGensM aGensM n).run O = some gensM →
        gensM.length ≤ 2 * h.natDegree * h.natDegree := by
  obtain ⟨Kc, hKc⟩ := ComplexA4Bridge.cosetsP_cost hO
  obtain ⟨Kf, hKf⟩ := buildFrobSepP_cost hO hA
  obtain ⟨Kd, hKd⟩ := buildDivSepsP_cost hO hA
  obtain ⟨Kv, hKv⟩ := ComplexA4Bridge.p1VandermondeSepP_cost hO hA
  obtain ⟨Ko, hKo⟩ := ComplexA4Bridge.p1OuterP_cost hO hA
  -- Polynomial envelopes in `Y := inSize h b + n`!
  let pJ : ℕ → ℕ := fun Y =>
    (Y * Y) * ((Y * Y * Y) * (4 * (2 * Y + 4) + 5) + Y * Y + 7) + 2 +
    (4 * (Y + 1) + Y * Y * Y + Y * Y + 4)
  let pCap : ℕ → ℕ := fun Y =>
    let Bu := Y ^ 3 * Y ^ 2 * Y
    let Bt := Y ^ 3 * Y ^ 2
    let B := 2 * Bu + Bt + Y ^ 3 + 10
    let Sx := Y * (Y + 3) + Y * (8 + Y * B + B) + 6
    let Sf := Y ^ 2 * Sx + Y ^ 2 * (9 + 3 * Y ^ 2) + 6
    let Df := 2 * Y + Y ^ 2 + 8
    let Sc := Y ^ 2 * (Y * (Sf + 4) + Y * (2 * Y + 3)) + 12
    let Dc := Y ^ 2 * (Df + Y + 3) + 3
    (Y ^ 3 + 1) + Y * Sc + 2 * Y + Y ^ 2 * (2 + Y * (5 + Y * (Y + (Y + 1) * (Y + 2)))) +
      8 * (Y + 1) ^ 4 + 2 * Y + 16 + (2 * Y ^ 2 + 4) * (Dc + Y + Y + 5)
  let pM : ℕ → ℕ := fun Y => pJ Y + (30 * Y ^ 2 + 20) + pCap Y
  let pSum : ℕ → ℕ := fun Y => (Y + 1) * pM Y
  let pB : ℕ → ℕ := fun Y => (Y * Y) ^ 2 * (Y + 1)
  let pVdm : ℕ → ℕ := fun Y =>
    pSum Y + (Y + 1) * (8 + (Y + 1) * (pB Y + 3) + 1) + 6 + (pM Y + (Y + 1) + 4)
  let Gfn : ℕ → ℕ := fun Y =>
    Kc * (Y + Y * Y + Y * Y + Y * Y + 2) ^ Kc +
    Kf * (Y + Y + Y + 2) ^ Kf +
    Kd * (Y + Y + Y + Y + Y + Y ^ 2 + Y ^ 2 + 2) ^ Kd +
    Kv * (pB Y + Y + Y + Y * Y + pSum Y + pM Y + (Y + 1) + 2) ^ Kv +
    Ko * (Y + Y + Y * Y + Y * Y + pVdm Y + 2) ^ Ko
  have hpJ : PolyB pJ := by
    refine polyB_add (polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) (polyB_add (polyB_add
      (polyB_mul (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id) (polyB_add (polyB_mul (polyB_const 4)
        (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 4))) (polyB_const 5)))
      (polyB_mul polyB_id polyB_id)) (polyB_const 7))) (polyB_const 2))
      (polyB_add (polyB_add (polyB_add (polyB_mul (polyB_const 4) (polyB_add polyB_id (polyB_const 1)))
        (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id)) (polyB_mul polyB_id polyB_id)) (polyB_const 4))
  have hpCap : PolyB pCap := by
    let pBu : ℕ → ℕ := fun Y => Y ^ 3 * Y ^ 2 * Y
    let pBt : ℕ → ℕ := fun Y => Y ^ 3 * Y ^ 2
    let pB0 : ℕ → ℕ := fun Y => 2 * pBu Y + pBt Y + Y ^ 3 + 10
    let pSx : ℕ → ℕ := fun Y => Y * (Y + 3) + Y * (8 + Y * pB0 Y + pB0 Y) + 6
    let pSf : ℕ → ℕ := fun Y => Y ^ 2 * pSx Y + Y ^ 2 * (9 + 3 * Y ^ 2) + 6
    let pDf : ℕ → ℕ := fun Y => 2 * Y + Y ^ 2 + 8
    let pSc : ℕ → ℕ := fun Y => Y ^ 2 * (Y * (pSf Y + 4) + Y * (2 * Y + 3)) + 12
    let pDc : ℕ → ℕ := fun Y => Y ^ 2 * (pDf Y + Y + 3) + 3
    have h1 : PolyB pBu := polyB_mul (polyB_mul (polyB_pow polyB_id 3) (polyB_pow polyB_id 2)) polyB_id
    have h2 : PolyB pBt := polyB_mul (polyB_pow polyB_id 3) (polyB_pow polyB_id 2)
    have h3 : PolyB pB0 := polyB_add (polyB_add (polyB_add (polyB_mul (polyB_const 2) h1) h2) (polyB_pow polyB_id 3)) (polyB_const 10)
    have h4 : PolyB pSx := polyB_add (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 3)))
      (polyB_mul polyB_id (polyB_add (polyB_add (polyB_const 8) (polyB_mul polyB_id h3)) h3))) (polyB_const 6)
    have h5 : PolyB pSf := polyB_add (polyB_add (polyB_mul (polyB_pow polyB_id 2) h4)
      (polyB_mul (polyB_pow polyB_id 2) (polyB_add (polyB_const 9) (polyB_mul (polyB_const 3) (polyB_pow polyB_id 2))))) (polyB_const 6)
    have h6 : PolyB pDf := polyB_add (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_pow polyB_id 2)) (polyB_const 8)
    have h7 : PolyB pSc := polyB_add (polyB_mul (polyB_pow polyB_id 2) (polyB_add (polyB_mul polyB_id (polyB_add h5 (polyB_const 4)))
      (polyB_mul polyB_id (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 3))))) (polyB_const 12)
    have h8 : PolyB pDc := polyB_add (polyB_mul (polyB_pow polyB_id 2) (polyB_add (polyB_add h6 polyB_id) (polyB_const 3))) (polyB_const 3)
    exact polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_add (polyB_pow polyB_id 3) (polyB_const 1)) (polyB_mul polyB_id h7))
      (polyB_mul (polyB_const 2) polyB_id))
      (polyB_mul (polyB_pow polyB_id 2) (polyB_add (polyB_const 2) (polyB_mul polyB_id
        (polyB_add (polyB_const 5) (polyB_mul polyB_id (polyB_add polyB_id
          (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_add polyB_id (polyB_const 2))))))))))
      (polyB_mul (polyB_const 8) (polyB_pow (polyB_add polyB_id (polyB_const 1)) 4)))
      (polyB_mul (polyB_const 2) polyB_id)) (polyB_const 16))
      (polyB_mul (polyB_add (polyB_mul (polyB_const 2) (polyB_pow polyB_id 2)) (polyB_const 4))
        (polyB_add (polyB_add (polyB_add h8 polyB_id) polyB_id) (polyB_const 5)))
  have hpM : PolyB pM := polyB_add (polyB_add hpJ (polyB_add (polyB_mul (polyB_const 30) (polyB_pow polyB_id 2)) (polyB_const 20))) hpCap
  have hpSum : PolyB pSum := polyB_mul (polyB_add polyB_id (polyB_const 1)) hpM
  have hpB : PolyB pB := polyB_mul (polyB_pow (polyB_mul polyB_id polyB_id) 2) (polyB_add polyB_id (polyB_const 1))
  have hpVdm : PolyB pVdm := polyB_add (polyB_add (polyB_add hpSum
    (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_add (polyB_add (polyB_const 8)
      (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_add hpB (polyB_const 3)))) (polyB_const 1))))
    (polyB_const 6)) (polyB_add (polyB_add hpM (polyB_add polyB_id (polyB_const 1))) (polyB_const 4))
  have hG : PolyB Gfn := polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_mul (polyB_const Kc) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id (polyB_mul polyB_id polyB_id))
      (polyB_mul polyB_id polyB_id)) (polyB_mul polyB_id polyB_id)) (polyB_const 2)) Kc))
    (polyB_mul (polyB_const Kf) (polyB_pow (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) (polyB_const 2)) Kf)))
    (polyB_mul (polyB_const Kd) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      polyB_id polyB_id) polyB_id) polyB_id) polyB_id) (polyB_pow polyB_id 2)) (polyB_pow polyB_id 2)) (polyB_const 2)) Kd)))
    (polyB_mul (polyB_const Kv) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      hpB polyB_id) polyB_id) (polyB_mul polyB_id polyB_id)) hpSum) hpM) (polyB_add polyB_id (polyB_const 1))) (polyB_const 2)) Kv)))
    (polyB_mul (polyB_const Ko) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      polyB_id polyB_id) (polyB_mul polyB_id polyB_id)) (polyB_mul polyB_id polyB_id)) hpVdm) (polyB_const 2)) Ko))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun h b S sGensM aGensM n => ?_⟩
  set Y := inSize h b + n
  unfold f2LOuterPtsP
  dsimp only
  split_ifs with hguard
  · obtain ⟨hM_pos, hq_pos, hg_pos, hqM, hdM, hMn, hpow, hsLen, haLen⟩ := hguard
    have hM_Y : h.natDegree ≤ Y := by omega
    have hq_Y : S.q ≤ Y := by omega
    have hg_Y : Nat.gcd S.d (S.q - 1) ≤ Y := by
      by_cases hd0 : S.d = 0
      · rw [hd0, Nat.gcd_zero_left]; omega
      · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hd0)).trans (by omega)
    have hms_props := primePowDivs_props hg_pos
    have hms_len : (primePowDivs (Nat.gcd S.d (S.q - 1))).length ≤ Y := hms_props.1.trans hg_Y
    have hms_each : ∀ m ∈ primePowDivs (Nat.gcd S.d (S.q - 1)),
        1 ≤ m ∧ m ≤ Y ∧ (enumSimplices S m).length ≤ Y ^ 2 ∧ (S.q - 1) ^ (m - 1) ≤ Y ^ 2 := by
      intro m hm
      obtain ⟨hm2, _, hm_star, hmg⟩ := hms_props.2 m hm
      have hnc : (enumSimplices S m).length ≤ h.natDegree ^ m :=
        (List.length_filter_le _ _).trans (enumIncTuples_spec h.natDegree m 0).2.1
      have hpow_m : h.natDegree ^ m ≤ n ^ 2 :=
        (Nat.pow_le_pow_right hM_pos hm_star).trans hpow
      have hqm : (S.q - 1) ^ (m - 1) ≤ n ^ 2 :=
        ((Nat.pow_le_pow_left (by omega : S.q - 1 ≤ h.natDegree) _).trans
          (Nat.pow_le_pow_right hM_pos (by omega : m - 1 ≤ ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd S.d (S.q - 1))))).trans hpow
      exact ⟨by omega, hmg.trans hg_Y, (hnc.trans hpow_m).trans (Nat.pow_le_pow_left (by omega) 2),
        hqm.trans (Nat.pow_le_pow_left (by omega) 2)⟩
    have hc1 : (ComplexA4Bridge.cosetsP h.natDegree sGensM aGensM (h.natDegree * h.natDegree)).cost O ≤
        Kc * (Y + Y * Y + Y * Y + Y * Y + 2) ^ Kc := by
      refine (hKc h.natDegree sGensM aGensM (h.natDegree * h.natDegree)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Kc))
      have hMM : h.natDegree * h.natDegree ≤ Y * Y := Nat.mul_le_mul hM_Y hM_Y
      omega
    rw [Prog.cost_bind, Prog.run_bind]
    cases hcos : (ComplexA4Bridge.cosetsP h.natDegree sGensM aGensM (h.natDegree * h.natDegree)).run O with
    | none =>
      refine ⟨by
          simp only [Prog.cost_pure', add_zero]
          exact hc1.trans ((show _ ≤ Gfn Y by simp only [Gfn]; omega).trans (hK Y)),
        fun _ hr => by simp [Prog.run_pure'] at hr⟩
    | some cosets =>
      dsimp only
      have hcos_len : cosets.length ≤ Y * Y :=
        (ComplexA4Bridge.cosetsP_sound O hcos).1.trans (Nat.mul_le_mul hM_Y hM_Y)
      have hc2 : (buildFrobSepP h b S hM_pos (findPrimElemFin S)).cost O ≤ Kf * (Y + Y + Y + 2) ^ Kf :=
        (hKf h b S hM_pos _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Kf))
      rw [Prog.cost_bind, Prog.run_bind]
      cases hJ : (buildFrobSepP h b S hM_pos (findPrimElemFin S)).run O with
      | none =>
        refine ⟨by
            simp only [Prog.cost_pure', add_zero]
            exact (Nat.add_le_add hc1 hc2).trans ((show _ ≤ Gfn Y by simp only [Gfn]; omega).trans (hK Y)),
          fun _ hr => by simp [Prog.run_pure'] at hr⟩
      | some J_frob =>
        dsimp only
        have hJ_m : slpMeasure J_frob ≤ pM Y := by
          have h1 := buildFrobSepP_measure_le hM_pos (findPrimElemFin S) hJ
          have h2 : slpMeasure J_frob ≤ pJ Y := h1.trans (by dsimp only [pJ]; gcongr)
          dsimp only [pM]; omega
        have hc3 : (buildDivSepsP h b S hM_pos (findPrimElemFin S) (primePowDivs (Nat.gcd S.d (S.q - 1)))).cost O ≤
            Kd * (Y + Y + Y + Y + Y + Y ^ 2 + Y ^ 2 + 2) ^ Kd :=
          (hKd h b S hM_pos _ _ Y (Y ^ 2) (Y ^ 2) hms_each).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Kd))
        rw [Prog.cost_bind, Prog.run_bind]
        cases hQ : (buildDivSepsP h b S hM_pos (findPrimElemFin S) (primePowDivs (Nat.gcd S.d (S.q - 1)))).run O with
        | none =>
          refine ⟨by
              simp only [Prog.cost_pure', add_zero]
              exact (Nat.add_le_add hc1 (Nat.add_le_add hc2 hc3)).trans
                ((show _ ≤ Gfn Y by simp only [Gfn]; omega).trans (hK Y)),
            fun _ hr => by simp [Prog.run_pure'] at hr⟩
        | some Q_list =>
          dsimp only
          obtain ⟨hQ_len, hQ_m⟩ := buildDivSepsP_measure_le hM_pos (findPrimElemFin S) hQ
          set yBase := J_frob :: Q_list
          have hy_len : yBase.length ≤ Y + 1 := by simp [yBase, hQ_len]; omega
          have hy_each : ∀ P ∈ yBase, slpMeasure P ≤ pM Y := by
            intro P hP
            rcases List.mem_cons.1 hP with rfl | hP'
            · exact hJ_m
            · obtain ⟨i, hi_eq⟩ := List.mem_iff_get.1 hP'
              have hi' := hQ_m ⟨i.1, by omega⟩
              have hget : Q_list.get ⟨i.1, by omega⟩ = P := by simpa [List.get_eq_getElem] using hi_eq
              rw [hget] at hi'
              split_ifs at hi' with hm2
              · have h1 : 30 * h.natDegree ^ 2 + 20 ≤ 30 * Y ^ 2 + 20 := by gcongr
                dsimp only [pM]; omega
              · have hmi := hms_each _ (List.get_mem _ ⟨i.1, by omega⟩)
                have hcap_le : simplexMeasureCap h.natDegree S.q ((primePowDivs (Nat.gcd S.d (S.q - 1))).get ⟨i.1, by omega⟩)
                    (enumSimplices S ((primePowDivs (Nat.gcd S.d (S.q - 1))).get ⟨i.1, by omega⟩)).length ≤ pCap Y := by
                  unfold simplexMeasureCap
                  dsimp only [pCap]
                  have h1 := hmi.2.1
                  have h2 := hmi.2.2.1
                  have h3 := hmi.2.2.2
                  gcongr
                exact (hi'.trans hcap_le).trans (by dsimp only [pM]; omega)
          have hsum_sz : (yBase.map SLP.size).sum ≤ pSum Y := by
            have h1 := List.sum_le_length_nsmul (yBase.map SLP.size) (pM Y) fun s hs => by
              obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hs
              exact (Nat.le_add_right P.size P.deg).trans (hy_each P hP)
            simp only [List.length_map, smul_eq_mul] at h1
            exact h1.trans (Nat.mul_le_mul_right _ hy_len)
          have hmax_dg : (yBase.map SLP.deg).foldr max 0 ≤ pM Y := by
            have hfold : ∀ l : List ℕ, (∀ x ∈ l, x ≤ pM Y) → l.foldr max 0 ≤ pM Y := by
              intro l; induction l with
              | nil => intro _; simp
              | cons a t ih => intro h; exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
            exact hfold _ fun d hd => by
              obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hd
              exact (Nat.le_add_left P.deg P.size).trans (hy_each P hP)
          have hB_le : cosets.length ^ 2 * yBase.length ≤ pB Y :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hcos_len 2) hy_len
          have hc4 : (ComplexA4Bridge.p1VandermondeSepP h b yBase cosets (cosets.length ^ 2 * yBase.length)).cost O ≤
              Kv * (pB Y + Y + Y + Y * Y + pSum Y + pM Y + (Y + 1) + 2) ^ Kv :=
            (hKv h b yBase cosets _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Kv))
          rw [Prog.cost_bind, Prog.run_bind]
          cases hθ : (ComplexA4Bridge.p1VandermondeSepP h b yBase cosets (cosets.length ^ 2 * yBase.length)).run O with
          | none =>
            refine ⟨by
                simp only [Prog.cost_pure', add_zero]
                exact (Nat.add_le_add hc1 (Nat.add_le_add hc2 (Nat.add_le_add hc3 hc4))).trans
                  ((show _ ≤ Gfn Y by simp only [Gfn]; omega).trans (hK Y)),
              fun _ hr => by simp [Prog.run_pure'] at hr⟩
          | some theta =>
            dsimp only
            split_ifs with hcap
            · have hθ_m : slpMeasure theta ≤ pVdm Y := by
                refine hcap.trans ?_
                unfold vdmThetaCap
                dsimp only [pVdm]
                gcongr
              have hc5 : (ComplexA4Bridge.p1OuterP h b sGensM cosets theta).cost O ≤
                  Ko * (Y + Y + Y * Y + Y * Y + pVdm Y + 2) ^ Ko := by
                refine (hKo h b sGensM cosets theta).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Ko))
                have hMM : h.natDegree * h.natDegree ≤ Y * Y := Nat.mul_le_mul hM_Y hM_Y
                omega
              rw [Prog.cost_bind, Prog.run_bind]
              cases hout : (ComplexA4Bridge.p1OuterP h b sGensM cosets theta).run O with
              | none =>
                refine ⟨by
                    simp only [Prog.cost_pure', add_zero]
                    exact (Nat.add_le_add hc1 (Nat.add_le_add hc2 (Nat.add_le_add hc3 (Nat.add_le_add hc4 hc5)))).trans
                      ((show _ ≤ Gfn Y by simp only [Gfn]; omega).trans (hK Y)),
                  fun _ hr => by simp [Prog.run_pure'] at hr⟩
              | some gensM =>
                dsimp only
                split_ifs with hlen
                · refine ⟨by
                      simp only [Prog.cost_pure', add_zero]
                      exact (Nat.add_le_add hc1 (Nat.add_le_add hc2 (Nat.add_le_add hc3 (Nat.add_le_add hc4 hc5)))).trans
                        ((show _ ≤ Gfn Y by simp only [Gfn]; omega).trans (hK Y)),
                    fun g hg => by simp only [Prog.run_pure', Option.some.injEq] at hg; subst hg; exact hlen⟩
                · refine ⟨by
                      simp only [Prog.cost_pure', add_zero]
                      exact (Nat.add_le_add hc1 (Nat.add_le_add hc2 (Nat.add_le_add hc3 (Nat.add_le_add hc4 hc5)))).trans
                        ((show _ ≤ Gfn Y by simp only [Gfn]; omega).trans (hK Y)),
                    fun _ hr => by simp [Prog.run_pure'] at hr⟩
            · refine ⟨by
                  simp only [Prog.cost_pure', add_zero]
                  exact (Nat.add_le_add hc1 (Nat.add_le_add hc2 (Nat.add_le_add hc3 hc4))).trans
                    ((show _ ≤ Gfn Y by simp only [Gfn]; omega).trans (hK Y)),
                fun _ hr => by simp [Prog.run_pure'] at hr⟩
  · refine ⟨by simp, fun _ hr => by simp [Prog.run_pure'] at hr⟩

theorem f2LOuterQRHFreeP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {mdl : F2LModel f.natDegree}
    (hval : F2LModelValid f a ℓ mdl) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f2LOuterQRHFreeP f a mdl).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  obtain ⟨G, ℓ_M, hgood_M, hsEq, haEq, hSG, hGA, hiff0, hiff1, heq_gal, hlift_a⟩ := hval.hcore
  rcases mdl with ⟨q, p, e, d, k, M, res, S, lb, h_pts, b_pts, inc, B_pts, sGensM, aGensM, sGens, aGens⟩
  dsimp only at *
  have hdeg : h_pts.natDegree = M := hval.hdeg
  subst hdeg
  unfold f2LOuterQRHFreeP at hrun
  simp only [↓reduceDIte, Prog.run_bind] at hrun
  cases hout : (f2LOuterPtsP h_pts b_pts S sGensM aGensM f.natDegree).run O with
  | none => rw [hout] at hrun; simp [Prog.run_pure'] at hrun
  | some gensM =>
    rw [hout] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
    have hHM_eq : (GalLab h_pts ℓ_M).map (permCongrHom (finCongr rfl)).toMonoidHom = GalLab h_pts ℓ_M := by
      ext g; simp [permCongrHom, permCongr]
    rw [hHM_eq] at hSG hGA hiff0 hiff1 heq_gal
    have hgensM_eq : genGroup gensM = GalLab h_pts ℓ_M :=
      f2LOuterPtsP_sound hO hgood_M G hsEq haEq hSG hGA hout
    split_ifs at hrun with hbad
    · simp [Prog.run_pure'] at hrun
    · simp only [Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      have hno : (gensM.map (f2LLiftPerm? inc)).any Option.isNone = false := Bool.eq_false_iff.2 hbad
      apply le_antisymm
      · rw [genGroup, Subgroup.closure_le]
        intro σ hσ
        obtain ⟨o, ho, hid⟩ := List.mem_filterMap.1 hσ
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ho
        have hgM : g ∈ GalLab h_pts ℓ_M := hgensM_eq ▸ Subgroup.subset_closure hg
        exact (heq_gal g σ (f2LLiftPerm?_sound hid)).1 hgM
      · intro π hπ
        obtain ⟨g, hgM, hact⟩ := hiff1 π hπ
        have hg_gen : g ∈ genGroup gensM := hgensM_eq.symm ▸ hgM
        have hinc_canon : ∀ v, inc v = canonFinList (inc v) := fun v => by
          have h1 := hact (π⁻¹ v)
          simp only [Perm.inv_def, Equiv.apply_symm_apply] at h1
          rw [h1, f2L_canonFinList_eq_iff]
          intro x; exact (f2L_canonFinList_mem _ x).symm
        have hlift_gen : ∀ g' ∈ genGroup gensM,
            ∃ σ ∈ genGroup ((gensM.map (f2LLiftPerm? inc)).filterMap id),
              ∀ v, inc (σ v) = canonFinList ((inc v).map g') := by
          intro g' hg'
          unfold genGroup at hg'
          induction hg' using Subgroup.closure_induction with
          | mem x hx =>
            have hnot : (f2LLiftPerm? inc x).isNone = false := by
              cases hfx : f2LLiftPerm? inc x with
              | none =>
                exfalso
                have : (gensM.map (f2LLiftPerm? inc)).any Option.isNone = true :=
                  List.any_eq_true.2 ⟨none, List.mem_map.2 ⟨x, hx, hfx⟩, rfl⟩
                rw [this] at hno; exact Bool.noConfusion hno
              | some _ => rfl
            cases hfx : f2LLiftPerm? inc x with
            | none => simp [hfx] at hnot
            | some σ =>
              exact ⟨σ, Subgroup.subset_closure (List.mem_filterMap.2 ⟨some σ, List.mem_map.2 ⟨x, hx, hfx⟩, rfl⟩),
                f2LLiftPerm?_sound hfx⟩
          | one => exact ⟨1, Subgroup.one_mem _, fun v => by rw [Perm.one_apply, Perm.coe_one, List.map_id]; exact hinc_canon v⟩
          | mul x y _ _ ihx ihy =>
            obtain ⟨σ₁, hσ₁, h1⟩ := ihx
            obtain ⟨σ₂, hσ₂, h2⟩ := ihy
            refine ⟨σ₁ * σ₂, Subgroup.mul_mem _ hσ₁ hσ₂, fun v => ?_⟩
            rw [Perm.mul_apply, h1 (σ₂ v), h2 v, f2L_canonFinList_eq_iff]
            intro z; simp only [List.mem_map, f2L_canonFinList_mem]
            constructor
            · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
            · rintro ⟨u, hu, rfl⟩; exact ⟨y u, ⟨u, hu, rfl⟩, rfl⟩
          | inv x _ ihx =>
            obtain ⟨σ, hσ, h1⟩ := ihx
            refine ⟨σ⁻¹, Subgroup.inv_mem _ hσ, fun v => ?_⟩
            rw [hinc_canon (σ⁻¹ v), f2L_canonFinList_eq_iff]
            intro z; simp only [List.mem_map]
            have hv := h1 (σ⁻¹ v); simp only [Perm.inv_def, Equiv.apply_symm_apply] at hv
            constructor
            · intro hz; refine ⟨x z, ?_, by simp⟩
              rw [hv, f2L_canonFinList_mem, List.mem_map]; exact ⟨z, hz, rfl⟩
            · rintro ⟨w, hw, rfl⟩
              rw [hv, f2L_canonFinList_mem, List.mem_map] at hw
              obtain ⟨u, hu, hux⟩ := hw
              have huz : u = x⁻¹ w := by rw [← hux]; simp
              rwa [← huz]
        obtain ⟨σ, hσ, hact'⟩ := hlift_gen g hg_gen
        have hπ_eq : π = σ := Equiv.ext fun v => hval.hinc_inj ((hact v).trans (hact' v).symm)
        rwa [hπ_eq]

theorem f2LOuterQRHFreeP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {mdl : F2LModel f.natDegree}
    (hval : F2LModelValid f a ℓ mdl)
    (hmStar : ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd mdl.d (mdl.q - 1)) ≤ mdl.k) :
    ∃ gens, (f2LOuterQRHFreeP f a mdl).run O = some gens := by
  obtain ⟨G, ℓ_M, hgood_M, hsEq, haEq, hSG, hGA, _, _, _, hlift_a⟩ := hval.hcore
  have hM_pos : 0 < mdl.M := by have := hval.hM4; omega
  have hq2 : 2 ≤ mdl.q := by
    have hp2 : 2 ≤ mdl.p := hval.hp.two_le
    rw [← hval.hq]; exact hp2.trans (Nat.le_self_pow (by have := hval.he; omega) mdl.p)
  have hqM : mdl.projData.q ≤ mdl.M := by
    rw [hval.hSq, hval.hM_eq, qBinom_one_eq]
    have hd2 : 2 ≤ mdl.d := by have := hval.hd9; omega
    have hmem : 1 ∈ Finset.range mdl.d := Finset.mem_range.2 (by omega)
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (mdl.q ^ i)) hmem
    simpa using this
  have hdM : mdl.projData.d ≤ mdl.M := by rw [hval.hSd]; exact hval.hdM
  have hpow : mdl.M ^ ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd mdl.projData.d (mdl.projData.q - 1)) ≤
      f.natDegree ^ 2 := by
    calc mdl.M ^ ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd mdl.projData.d (mdl.projData.q - 1))
        = qBinom mdl.q mdl.d 1 ^ ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd mdl.d (mdl.q - 1)) := by
          rw [hval.hSd, hval.hSq, hval.hM_eq]
      _ ≤ (qBinom mdl.q mdl.d mdl.k) ^ 2 :=
          qBinom_one_pow_le_sq hq2 hval.hk2 (by have := hval.hdk; omega) hmStar
      _ = f.natDegree ^ 2 := by rw [← hval.hn_eq]
  have hsLen := hval.hsLen
  have haLen := hval.haLen
  have hMn := hval.hMn
  rcases mdl with ⟨q, p, e, d, k, M, res, S, lb, h_pts, b_pts, inc, B_pts, sGensM, aGensM, sGens, aGens⟩
  dsimp only at *
  have hdeg : h_pts.natDegree = M := hval.hdeg
  subst hdeg
  have hHM_eq : (GalLab h_pts ℓ_M).map (permCongrHom (finCongr rfl)).toMonoidHom = GalLab h_pts ℓ_M := by
    ext g; simp [permCongrHom, permCongr]
  rw [hHM_eq] at hSG hGA
  obtain ⟨gensM, hout⟩ := f2LOuterPtsP_complete hO hgood_M G hsEq haEq hSG hGA
    hM_pos hqM hdM hMn hpow hsLen haLen
  have hgensM_eq : genGroup gensM = GalLab h_pts ℓ_M :=
    f2LOuterPtsP_sound hO hgood_M G hsEq haEq hSG hGA hout
  unfold f2LOuterQRHFreeP
  simp only [↓reduceDIte, Prog.run_bind]
  rw [hout]; dsimp only
  rw [Prog.run_bind]
  have hno : (gensM.map (f2LLiftPerm? inc)).any Option.isNone = false := by
    rw [Bool.eq_false_iff]; intro htrue
    obtain ⟨o, ho, his⟩ := List.any_eq_true.1 htrue
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ho
    have hgA : g ∈ genGroup aGensM := hGA (hgensM_eq ▸ Subgroup.subset_closure hg)
    obtain ⟨σ, hσ⟩ := hlift_a g hgA
    rw [hσ] at his; exact Bool.false_ne_true his
  rw [hno]; simp

theorem f2LOuterQRHFreeP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (mdl : F2LModel f.natDegree),
      (f2LOuterQRHFreeP f a mdl).cost O ≤ K * (inSize mdl.h_pts mdl.b_pts + inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kp, hKp⟩ := f2LOuterPtsP_cost hO hA
  let Gfn : ℕ → ℕ := fun Y => Kp * (Y + 2) ^ Kp + (2 * Y ^ 2 * (Y ^ 3 + 1) + 1) * (K₀ * 3 ^ K₀)
  have hG : PolyB Gfn := polyB_add
    (polyB_mul (polyB_const Kp) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kp))
    (polyB_mul (polyB_add (polyB_mul (polyB_mul (polyB_const 2) (polyB_pow polyB_id 2))
      (polyB_add (polyB_pow polyB_id 3) (polyB_const 1))) (polyB_const 1)) (polyB_const _))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a mdl => le_trans ?_ (hK _)⟩
  set Y := inSize mdl.h_pts mdl.b_pts + inSize f a
  have hdegf : f.natDegree ≤ inSize f a := natDegree_le_inSize f a
  have hdegh : mdl.h_pts.natDegree ≤ inSize mdl.h_pts mdl.b_pts := natDegree_le_inSize mdl.h_pts mdl.b_pts
  unfold f2LOuterQRHFreeP
  split_ifs with hdeg
  · rw [Prog.cost_bind]
    obtain ⟨hc1, hlen1⟩ := hKp mdl.h_pts mdl.b_pts (hdeg.symm ▸ mdl.projData)
      (hdeg.symm ▸ mdl.sGensM) (hdeg.symm ▸ mdl.aGensM) f.natDegree
    have hc1' : (f2LOuterPtsP mdl.h_pts mdl.b_pts (hdeg.symm ▸ mdl.projData)
        (hdeg.symm ▸ mdl.sGensM) (hdeg.symm ▸ mdl.aGensM) f.natDegree).cost O ≤
        Kp * (Y + 2) ^ Kp :=
      hc1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Kp))
    cases hout : (f2LOuterPtsP mdl.h_pts mdl.b_pts (hdeg.symm ▸ mdl.projData)
        (hdeg.symm ▸ mdl.sGensM) (hdeg.symm ▸ mdl.aGensM) f.natDegree).run O with
    | none =>
      dsimp only
      rw [Prog.cost_pure', add_zero]
      exact hc1'.trans (show _ ≤ Gfn Y by simp only [Gfn]; omega)
    | some gensM' =>
      dsimp only
      rw [Prog.cost_bind]
      have htail : (if (((hdeg ▸ gensM' : List (Perm (Fin mdl.M))).map (f2LLiftPerm? mdl.inc)).any Option.isNone)
          then (pure none : GProg (Option (List (Perm (Fin f.natDegree)))))
          else pure (some (((hdeg ▸ gensM' : List (Perm (Fin mdl.M))).map (f2LLiftPerm? mdl.inc)).filterMap id))).cost O = 0 := by
        split_ifs <;> simp
      rw [htail, add_zero]
      have hglen : (hdeg ▸ gensM' : List (Perm (Fin mdl.M))).length ≤ 2 * Y ^ 2 := by
        have hlen_eq : ∀ {a b : ℕ} (heq : a = b) (l : List (Perm (Fin a))),
            (heq ▸ l : List (Perm (Fin b))).length = l.length := by
          rintro a _ rfl l; rfl
        rw [hlen_eq hdeg gensM']
        have h1 := hlen1 gensM' hout
        have hsq : mdl.h_pts.natDegree * mdl.h_pts.natDegree ≤ Y ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have h2 : 2 * mdl.h_pts.natDegree * mdl.h_pts.natDegree =
            2 * (mdl.h_pts.natDegree * mdl.h_pts.natDegree) := by ring
        omega
      have hc2 : (stepsP ((hdeg ▸ gensM' : List (Perm (Fin mdl.M))).length *
          (f.natDegree ^ 2 * mdl.M + 1) + 1)).cost O ≤ (2 * Y ^ 2 * (Y ^ 3 + 1) + 1) * (K₀ * 3 ^ K₀) := by
        refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
        have hM_Y : mdl.M ≤ Y := by omega
        have h3 : f.natDegree ^ 2 * mdl.M ≤ Y ^ 3 := by
          calc f.natDegree ^ 2 * mdl.M ≤ Y ^ 2 * Y := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hM_Y
            _ = Y ^ 3 := by ring
        have h4 := Nat.mul_le_mul hglen (Nat.add_le_add_right h3 1)
        omega
      exact (Nat.add_le_add hc1' hc2).trans (show _ ≤ Gfn Y by simp only [Gfn]; omega)
  · simp

/-! ## 4. Soundness, completeness, cost, and `IsASBranchQRHFreeAlg` for `f2LBranchQRHFreeP` -/

theorem f2LBranchQRHFreeP_sound {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f2LBranchQRHFreeP f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  unfold f2LBranchQRHFreeP at hrun
  rw [Prog.run_bind] at hrun
  cases hfe : (frontEndP f a).run O with
  | some gens0 =>
    rw [hfe] at hrun
    simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    exact frontEndP_sound hO hLit hg hfe
  | none =>
    rw [hfe] at hrun
    dsimp only at hrun
    rw [Prog.run_bind] at hrun
    -- Since `frontEndP` returned `none`, necessarily `f.natDegree ^ 8 < Nat.card (GalLab f ℓ)`!
    have hbig : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by
      by_contra hle
      push Not at hle
      obtain ⟨g0, hg0⟩ := frontEndP_complete_of_covered hO hLit hPrimLit hg hprim
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hle)))))
      rw [hfe] at hg0; cases hg0
    obtain ⟨Γ, hΓ_mem, hΓ_run⟩ := firstSomeM_eq_some hrun
    rw [Prog.run_bind] at hΓ_run
    cases htry : (tryF2LGraphP f a Γ).run O with
    | none => rw [htry] at hΓ_run; simp [Prog.run_pure'] at hΓ_run
    | some mdl =>
      rw [htry] at hΓ_run
      dsimp only at hΓ_run
      obtain ⟨_, _, _, hinv, _, _⟩ := (symOrbitalGraphsP_spec hO hg).1 Γ hΓ_mem
      have hval : F2LModelValid f a ℓ mdl :=
        tryF2LGraphP_sound hO hLit hPrimLit hg hbig (fun g hgG _ i j => hinv g hgG i j) htry
      exact f2LOuterQRHFreeP_sound hO hval hΓ_run

theorem f2LBranchQRHFreeP_complete {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hQRH : IsF2LKSpaceQRHFree f ℓ) :
    ∃ gens, (f2LBranchQRHFreeP f a).run O = some gens := by
  unfold f2LBranchQRHFreeP
  rw [Prog.run_bind]
  cases hfe : (frontEndP f a).run O with
  | some gens0 => exact ⟨gens0, by simp⟩
  | none =>
    dsimp only
    rw [Prog.run_bind]
    have hbig : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by
      by_contra hle
      push Not at hle
      obtain ⟨g0, hg0⟩ := frontEndP_complete_of_covered hO hLit hPrimLit hg hprim
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hle)))))
      rw [hfe] at hg0; cases hg0
    rcases hQRH with ⟨p, e, d, k, hp, he, hk2, hdk_le, hcase, φ, hPSL_le, hle_Aut⟩
    have : Fact p.Prime := ⟨hp⟩
    have hdeg : f.natDegree = Nat.card (KSubspace (GaloisField p e) d k) := by
      simpa [Nat.card_eq_fintype_card] using Nat.card_congr φ
    have hcardG : Nat.card (GalLab f ℓ) ≤ Nat.card (AutKSubspace (GaloisField p e) d k) := by
      have hmap : Nat.card (GalLab f ℓ) =
          Nat.card ((GalLab f ℓ).map (permCongrHom φ).toMonoidHom) :=
        Nat.card_congr (Subgroup.equivMapOfInjective (GalLab f ℓ)
          (permCongrHom φ).toMonoidHom (permCongrHom φ).injective).toEquiv
      rw [hmap]; exact Subgroup.card_le_of_le hle_Aut
    have hnot_small : ¬ (2 * k = d ∨ d ≤ 8) := fun hs => by
      have hle := hcardG.trans (card_AutKSubspace_le_pow_eight_of_eq_or_le8 (p := p) he hk2 hdk_le hs)
      rw [← hdeg] at hle; omega
    have hd9 : 9 ≤ d := by omega
    have hdk : 2 * k < d := by omega
    have hmStar : ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd d (p ^ e - 1)) ≤ k := by
      rcases hcase with h2k | hd8 | hm
      · exact absurd (Or.inl h2k) hnot_small
      · exact absurd (Or.inr hd8) hnot_small
      · exact hm
    have hle_PGL : (GalLab f ℓ).map (permCongrHom φ).toMonoidHom ≤
        (kSubActHom (GaloisField p e) d k).range := by
      have hne : ¬ (2 * k = d) := by omega
      simpa [AutKSubspace, hne] using hle_Aut
    obtain ⟨Γ, hΓ_mem, mdl, htry, hmq, hmd, hmk⟩ :=
      f2LRecogP_complete_witness hO hg hp he hd9 hk2 hdk φ hPSL_le hle_PGL
    obtain ⟨_, _, _, hinv, _, _⟩ := (symOrbitalGraphsP_spec hO hg).1 Γ hΓ_mem
    have hval : F2LModelValid f a ℓ mdl :=
      tryF2LGraphP_sound hO hLit hPrimLit hg hbig (fun g hgG _ i j => hinv g hgG i j) htry
    have hmStar_mdl : ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd mdl.d (mdl.q - 1)) ≤ mdl.k := by
      rw [hmd, hmq, hmk]; exact hmStar
    obtain ⟨gens, hgens⟩ := f2LOuterQRHFreeP_complete hO hval hmStar_mdl
    have hstep : ((do match (← tryF2LGraphP f a Γ) with
        | none => pure none
        | some mdl => f2LOuterQRHFreeP f a mdl) : GProg (Option (List (Perm (Fin f.natDegree))))).run O = some gens := by
      rw [Prog.run_bind, htry]; dsimp only; exact hgens
    exact firstSomeM_isSome hΓ_mem hstep

theorem f2LBranchQRHFreeP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (f2LBranchQRHFreeP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kfe, hKfe⟩ := frontEndP_cost hO hA
  obtain ⟨Korb, hKorb⟩ := symOrbitalGraphsP_cost hO hA
  obtain ⟨KorbSz, hKorbSz⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨Krec, hKrec⟩ := f2LRecogP_cost_full hO hA
  obtain ⟨Kout, hKout⟩ := f2LOuterQRHFreeP_cost hO hA
  let Ntop : ℕ → ℕ := fun X => KorbSz * (X ^ 2 + X + 2) ^ KorbSz
  let Trec : ℕ → ℕ := fun X => Krec * (X + 2) ^ Krec
  let Tout : ℕ → ℕ := fun X => Kout * (Trec X + X + 2) ^ Kout
  let Gfn : ℕ → ℕ := fun X =>
    Kfe * (X + 2) ^ Kfe + Korb * (X ^ 2 + X + 2) ^ Korb + Ntop X * (Trec X + Tout X)
  have hNtop : PolyB Ntop := polyB_mul (polyB_const KorbSz)
    (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) KorbSz)
  have hTrec : PolyB Trec := polyB_mul (polyB_const Krec) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Krec)
  have hTout : PolyB Tout := polyB_mul (polyB_const Kout)
    (polyB_pow (polyB_add (polyB_add hTrec polyB_id) (polyB_const 2)) Kout)
  have hG : PolyB Gfn := polyB_add (polyB_add
    (polyB_mul (polyB_const Kfe) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kfe))
    (polyB_mul (polyB_const Korb) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Korb)))
    (polyB_mul hNtop (polyB_add hTrec hTout))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a => le_trans ?_ (hK _)⟩
  set X := inSize f a
  have hdegX : f.natDegree ≤ X := natDegree_le_inSize f a
  unfold f2LBranchQRHFreeP
  rw [Prog.cost_bind]
  have hc_fe : (frontEndP f a).cost O ≤ Kfe * (X + 2) ^ Kfe := hKfe f a
  cases hfe : (frontEndP f a).run O with
  | some gens0 =>
    simp only [Prog.cost_pure', add_zero]
    exact hc_fe.trans (show _ ≤ Gfn X by simp only [Gfn]; omega)
  | none =>
    dsimp only
    rw [Prog.cost_bind]
    have hc_orb : (symOrbitalGraphsP f a).cost O ≤ Korb * (X ^ 2 + X + 2) ^ Korb :=
      (hKorb f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hdegX 2) _) _) _))
    set Gs := (symOrbitalGraphsP f a).run O
    have hGs_len : Gs.length ≤ Ntop X := by
      have hdef : Gs = (((tupleOrbFastP f a 2).run O).filterMap List.head?).map
          (symOrbitalGraph ((tupleOrbFastP f a 2).run O)) := by
        simp only [Gs, symOrbitalGraphsP, Prog.run_bind, Prog.run_pure']
      rw [hdef, List.length_map]
      refine (length_filterMap_head_le_sum _).trans ((hKorbSz f a).trans ?_)
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
      have := Nat.pow_le_pow_left hdegX 2; omega
    let stepP := fun Γ => (do
      match (← tryF2LGraphP f a Γ) with
      | none => pure none
      | some mdl => f2LOuterQRHFreeP f a mdl : GProg (Option (List (Perm (Fin f.natDegree)))))
    have hstep_le : ∀ Γ ∈ Gs, (stepP Γ).cost O ≤ Trec X + Tout X := fun Γ _ => by
      dsimp only [stepP]
      rw [Prog.cost_bind]
      obtain ⟨hcr, hszr⟩ := (hKrec f a).2.2 Γ
      cases htry : (tryF2LGraphP f a Γ).run O with
      | none => simp only [Prog.cost_pure', add_zero]; exact hcr.trans (Nat.le_add_right _ _)
      | some mdl =>
        dsimp only
        have hsz : inSize mdl.h_pts mdl.b_pts ≤ Trec X := hszr mdl htry
        have hco : (f2LOuterQRHFreeP f a mdl).cost O ≤ Tout X :=
          (hKout f a mdl).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Kout))
        exact Nat.add_le_add hcr hco
    have hc_first : (firstSomeM stepP Gs).cost O ≤ Ntop X * (Trec X + Tout X) :=
      (cost_firstSomeM_le O stepP Gs (c := Trec X + Tout X) hstep_le).trans (Nat.mul_le_mul_right _ hGs_len)
    exact (Nat.add_le_add hc_fe (Nat.add_le_add hc_orb hc_first)).trans (show _ ≤ Gfn X by simp only [Gfn]; omega)

/-- **Top-level QRH-free contract (`Spec.lean`) for Family `F2.L`**:
`f2LBranchQRHFreeP` satisfies `IsASBranchQRHFreeAlg IsF2LKSpaceQRHFree f2LBranchQRHFreeP`
without QRH and without any `SymplecticTransvectionsGenerate` parameter. -/
theorem f2LBranchQRHFreeP_isASBranchQRHFreeAlg :
    IsASBranchQRHFreeAlg IsF2LKSpaceQRHFree f2LBranchQRHFreeP := fun _ hO =>
  ⟨fun _ hLit hPrimLit _ _ _ hg hprim =>
    ⟨fun _ hrun => f2LBranchQRHFreeP_sound hO hLit hPrimLit hg hprim hrun,
     fun _ hQRH => f2LBranchQRHFreeP_complete hO hLit hPrimLit hg hprim hQRH⟩,
   fun hA => f2LBranchQRHFreeP_cost hO hA⟩

end OuterQRHFreeProofs

end GaloisGroups.E2E.Primitive

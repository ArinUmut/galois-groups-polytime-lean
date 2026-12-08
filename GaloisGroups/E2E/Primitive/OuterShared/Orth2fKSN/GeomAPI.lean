import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Bridge

/-!
# Caller-Friendly Geometric Dickson-SLP API (`OuterShared.Orth2fKSN.GeomAPI`)

Packages the `(L, Q, R)`-free geometric completeness, `Ω`-invariance, coset anti-invariance,
and dyadic complex coset-separation theorems for `orth2fKSNGeomCosetSepP` directly from
`EquivBridge` and `Bridge`, ready for downstream `PhaseB` / `PhaseC_HA` callers.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

private theorem orth2fKSNGeomBuildP_eq_pure {O : GOracle} {inp : Orth2fGeomInput}
    {data : Orth2fKSNData} (hbuild : (orth2fKSNGeomBuildP inp).run O = some data) :
    ∃ (Wθ : List (List (List ℤ))) (z₀ : List ℤ),
      data = {
        m₀ := inp.m₀
        q := inp.q
        ε := inp.ε
        d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
        dS := (orthDS inp.m₀ inp.q inp.ε).toNat
        S := inp.sReps.length
        N₁ := (enumN1Vecs inp.ops inp.qMat).length
        n1Vecs := enumN1Vecs inp.ops inp.qMat
        transvAct := buildTransvActFromTable inp.sReps.length
          (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat
            (enumN1Vecs inp.ops inp.qMat)
            (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))
        ψ := buildPsi inp.q
        B₁ := buildB1Block inp
        Wθ := Wθ
        VS := buildVSBlock inp
        z₀ := z₀
      } ∧ buildWThetaBlock inp = some Wθ := by
  unfold orth2fKSNGeomBuildP at hbuild
  rw [Prog.run_bind, Prog.run_pure'] at hbuild
  unfold orth2fKSNGeomBuildPure at hbuild
  dsimp only at hbuild
  split at hbuild
  · simp at hbuild
  · cases hW : buildWThetaBlock inp with
    | none => rw [hW] at hbuild; simp at hbuild
    | some Wθ =>
      rw [hW] at hbuild
      dsimp only at hbuild
      split at hbuild
      · simp at hbuild
      · cases hZ : buildZ0Witness inp (buildPsi inp.q) _ _ with
        | none => rw [hZ] at hbuild; simp at hbuild
        | some z₀ =>
          rw [hZ] at hbuild
          dsimp only at hbuild
          split at hbuild
          · rw [Option.some.injEq] at hbuild
            exact ⟨Wθ, z₀, hbuild.symm, rfl⟩
          · simp at hbuild

private theorem unpack_geomCosetSepP {n : ℕ} {O : GOracle} {inp : Orth2fGeomInput}
    {pts : List (SLP n)} {yApprox : List (ℚ × ℚ)} {M_bits : ℕ} {F_list : List (SLP n)}
    (hrun : (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).run O = some F_list) :
    ∃ data : Orth2fKSNData,
      (orth2fKSNGeomBuildP inp).run O = some data ∧
      pts.length = data.S := by
  unfold orth2fKSNGeomCosetSepP at hrun
  rw [Prog.run_bind] at hrun
  cases hfrom : (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O with
  | none => rw [hfrom] at hrun; simp at hrun
  | some p =>
    unfold orth2fKSNDicksonFromGeomP at hfrom
    rw [Prog.run_bind] at hfrom
    cases hbuild : (orth2fKSNGeomBuildP inp).run O with
    | none => rw [hbuild] at hfrom; simp at hfrom
    | some data =>
      rw [hbuild] at hfrom
      dsimp only at hfrom
      by_cases hlen : (pts.length == data.S) = true
      · exact ⟨data, rfl, beq_iff_eq.1 hlen⟩
      · rw [Bool.eq_false_iff.2 hlen] at hfrom
        simp at hfrom

/-- **Completeness of `orth2fKSNGeomCosetSepP`**: succeeds on every `ValidOrth2fGeomInput inp`
whenever `pts.length = inp.sReps.length`. -/
theorem orth2fKSNGeomCosetSepP_complete {n : ℕ} (O : GOracle) (inp : Orth2fGeomInput)
    (hv : ValidOrth2fGeomInput inp) (pts : List (SLP n)) (hpts : pts.length = inp.sReps.length)
    (yApprox : List (ℚ × ℚ)) (M_bits : ℕ) :
    ∃ F_list : List (SLP n),
      (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).run O = some F_list ∧
      ∃ data : Orth2fKSNData,
        (orth2fKSNGeomBuildP inp).run O = some data ∧ data.S = inp.sReps.length := by
  have hsome := orth2fKSNGeomBuildP_complete O inp hv
  obtain ⟨data, hbuild⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨_, _, hdata, _⟩ := orth2fKSNGeomBuildP_eq_pure hbuild
  have hS : data.S = inp.sReps.length := by rw [hdata]
  let res := (orth2fKSNDicksonSLPP data pts yApprox M_bits).run O
  have hrun_from : (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O = some res := by
    unfold orth2fKSNDicksonFromGeomP
    rw [Prog.run_bind, hbuild]
    dsimp only
    rw [show (pts.length == data.S) = true from beq_iff_eq.2 (hpts.trans hS.symm)]
    simp [res]
  refine ⟨res.2, ?_, data, hbuild, hS⟩
  unfold orth2fKSNGeomCosetSepP
  rw [Prog.run_bind, hrun_from]
  simp [Prog.run_pure']

/-- **Caller-friendly `Ω`-invariance of `orth2fKSNGeomCosetSepP`** (with `(L, Q, R)` discharged
internally via `EquivBridge`): every `g ∈ ksnOmega` fixes `F_0, ..., F_{r-1}`. -/
theorem orth2fKSNGeomCosetSepP_invariant_omega {n : ℕ} (O : GOracle) (inp : Orth2fGeomInput)
    (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (F_list : List (SLP n))
    (hrun : (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).run O = some F_list)
    (g : ksnGOV inp hv.toValidOrth2fQuad hF)
    (hg : g ∈ ksnOmega inp hv.toValidOrth2fQuad hF)
    (π_n : Perm (Fin n))
    (hpts_eqv : ∀ (s : Fin inp.sReps.length) (x : Fin n → ℤ),
      (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) =
        (pts.getD (ksnPermS hv.toValidOrth2fQuad hF g s).1 ⟨[]⟩).eval x) :
    ∀ F ∈ F_list, ∀ (K : Type*) [CommRing K] (x : Fin n → K),
      F.eval (fun i => x (π_n i)) = F.eval x := by
  obtain ⟨data, hbuild, _⟩ := unpack_geomCosetSepP hrun
  obtain ⟨Wθ, z₀, hdata, hW⟩ := orth2fKSNGeomBuildP_eq_pure hbuild
  subst hdata
  obtain ⟨α, hp₀, hα, _⟩ := mProjKSNMatrix_nonvanishing inp hv
  have hWθ : Wθ = (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad) := by
    simp [hW]
  have hα' : Polynomial.aeval α (monicPolyOfList (buildPsi inp.q)) = 0 := hα
  have hact : ∀ w s,
      ksnPermS hv.toValidOrth2fQuad hF g
        (buildTransvActFromTable inp.sReps.length
          (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat
            (enumN1Vecs inp.ops inp.qMat)
            (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))) w s) =
      buildTransvActFromTable inp.sReps.length
        (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat
          (enumN1Vecs inp.ops inp.qMat)
          (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))
        (ksnPermN1 hv.toValidOrth2fQuad hF g w) (ksnPermS hv.toValidOrth2fQuad hF g s) := by
    intro w s
    have hw := ksnPermS_comm_transvAct hv.toValidOrth2fQuad hF g w s
    dsimp only at hw
    rw [buildTransvActFromTable_eq, buildTransvActFromTable_eq]
    exact hw
  obtain ⟨hLR, hQ⟩ := ksnOmega_det_eq_one inp hv hF α hp₀ hα g hg
  have hB₁_ev := ksnL_eqv inp hv hF g
  have hWθ_ev := ksnQ_eqv inp hv.toValidOrth2fQuad hF α hp₀ hα g
  have hVS_ev := ksnR_eqv inp hv hF g
  dsimp only at hB₁_ev hWθ_ev hVS_ev
  exact orth2fKSNGeomCosetSepP_invariant O inp pts yApprox M_bits F_list hrun _ hbuild
    α hα' π_n (ksnPermS hv.toValidOrth2fQuad hF g) (ksnPermN1 hv.toValidOrth2fQuad hF g)
    hact hpts_eqv (ksnL inp hv hF g)
    (ksnQ inp hv.toValidOrth2fQuad hF α hp₀ hα g) (ksnR inp hv hF g)
    hB₁_ev (fun a u => by rw [hWθ]; exact hWθ_ev a u) hVS_ev hLR hQ

/-- **Caller-friendly coset anti-invariance of `orth2fKSNGeomCosetSepP`** (with `(L, Q, R)`
discharged internally via `EquivBridge`): every `g₀ * t_{w₀}` with `g₀ ∈ ksnOmega` negates
`F_0, ..., F_{r-1}`. -/
theorem orth2fKSNGeomCosetSepP_antiinvariant_coset {n : ℕ} (O : GOracle) (inp : Orth2fGeomInput)
    (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (hm : 3 ≤ inp.m₀ ∨ (inp.m₀ = 2 ∧ 4 ∣ inp.q))
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (F_list : List (SLP n))
    (hrun : (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).run O = some F_list)
    (g₀ : ksnGOV inp hv.toValidOrth2fQuad hF)
    (hg₀ : g₀ ∈ ksnOmega inp hv.toValidOrth2fQuad hF)
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length)
    (π_n : Perm (Fin n))
    (hpts_eqv : let g := g₀ * ksnTransv hv.toValidOrth2fQuad hF w₀
      ∀ (s : Fin inp.sReps.length) (x : Fin n → ℤ),
        (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) =
          (pts.getD (ksnPermS hv.toValidOrth2fQuad hF g s).1 ⟨[]⟩).eval x) :
    ∀ F ∈ F_list, ∀ (K : Type*) [CommRing K] (x : Fin n → K),
      F.eval (fun i => x (π_n i)) = -F.eval x := by
  let g := g₀ * ksnTransv hv.toValidOrth2fQuad hF w₀
  obtain ⟨data, hbuild, _⟩ := unpack_geomCosetSepP hrun
  obtain ⟨Wθ, z₀, hdata, hW⟩ := orth2fKSNGeomBuildP_eq_pure hbuild
  subst hdata
  obtain ⟨α, hp₀, hα, _⟩ := mProjKSNMatrix_nonvanishing inp hv
  have hWθ : Wθ = (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad) := by
    simp [hW]
  have hα' : Polynomial.aeval α (monicPolyOfList (buildPsi inp.q)) = 0 := hα
  have hact : ∀ w s,
      ksnPermS hv.toValidOrth2fQuad hF g
        (buildTransvActFromTable inp.sReps.length
          (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat
            (enumN1Vecs inp.ops inp.qMat)
            (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))) w s) =
      buildTransvActFromTable inp.sReps.length
        (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat
          (enumN1Vecs inp.ops inp.qMat)
          (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))
        (ksnPermN1 hv.toValidOrth2fQuad hF g w) (ksnPermS hv.toValidOrth2fQuad hF g s) := by
    intro w s
    have hw := ksnPermS_comm_transvAct hv.toValidOrth2fQuad hF g w s
    dsimp only at hw
    rw [buildTransvActFromTable_eq, buildTransvActFromTable_eq]
    exact hw
  obtain ⟨hLR, hQ⟩ := ksnCosetAnti_det_eq inp hv hF hm α hp₀ hα g₀ hg₀ w₀
  have hB₁_ev := ksnL_eqv inp hv hF g
  have hWθ_ev := ksnQ_eqv inp hv.toValidOrth2fQuad hF α hp₀ hα g
  have hVS_ev := ksnR_eqv inp hv hF g
  dsimp only at hB₁_ev hWθ_ev hVS_ev
  exact orth2fKSNGeomCosetSepP_antiinvariant O inp pts yApprox M_bits F_list hrun _ hbuild
    α hα' π_n (ksnPermS hv.toValidOrth2fQuad hF g) (ksnPermN1 hv.toValidOrth2fQuad hF g)
    hact hpts_eqv (ksnL inp hv hF g)
    (ksnQ inp hv.toValidOrth2fQuad hF α hp₀ hα g) (ksnR inp hv hF g)
    hB₁_ev (fun a u => by rw [hWθ]; exact hWθ_ev a u) hVS_ev hLR hQ

/-- **Coset Separation on Dyadic Complex Labels (`orth2fKSNGeomCosetSepP`)**:
for any outer coset representative `g₀ * t_{w₀}` (`g₀ ∈ ksnOmega`), some `F ∈ F_list`
separates `ℓ ∘ π_n` from `ℓ`. -/
theorem orth2fKSNGeomCosetSepP_coset_sep_dyadic {O : GOracle} (hO : Level0Spec O)
    {n : ℕ} (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (hm : 3 ≤ inp.m₀ ∨ (inp.m₀ = 2 ∧ 4 ∣ inp.q))
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (F_list : List (SLP n))
    (hrun : (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).run O = some F_list)
    (data : Orth2fKSNData) (hbuild : (orth2fKSNGeomBuildP inp).run O = some data)
    (ℓ : Fin n → ℂ)
    (hdist : ∀ u v : Fin data.S, u ≠ v →
      toC (yApprox.getD u.1 (0, 0)) ≠ toC (yApprox.getD v.1 (0, 0)))
    (hc_norm : ∀ k : Fin data.S, ‖toC ((lagrangeCoeffsQ
      ((List.range data.S).map fun s => yApprox.getD s (0, 0))
      ((List.range data.S).map fun s => data.z₀.getD s 0)).getD k.1 (0, 0))‖ ≤
        (2 : ℝ) ^ M_bits)
    (hy_norm : ∀ s : Fin data.S, ‖toC (yApprox.getD s.1 (0, 0))‖ ≤ (2 : ℝ) ^ M_bits)
    (hy_ex_norm : ∀ s : Fin data.S, ‖(pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤ (2 : ℝ) ^ M_bits)
    (hy_approx : ∀ s : Fin data.S,
      ‖toC (yApprox.getD s.1 (0, 0)) - (pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤
        (2 : ℝ) ^ (-(orth2fKSNPrecBound data M_bits : ℤ)))
    (g₀ : ksnGOV inp hv.toValidOrth2fQuad hF)
    (hg₀ : g₀ ∈ ksnOmega inp hv.toValidOrth2fQuad hF)
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length)
    (π_n : Perm (Fin n))
    (hpts_eqv : let g := g₀ * ksnTransv hv.toValidOrth2fQuad hF w₀
      ∀ (s : Fin inp.sReps.length) (x : Fin n → ℤ),
        (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) =
          (pts.getD (ksnPermS hv.toValidOrth2fQuad hF g s).1 ⟨[]⟩).eval x) :
    ∃ F ∈ F_list, F.eval (fun i => ℓ (π_n i)) ≠ F.eval ℓ := by
  obtain ⟨F, hF_mem, hF_ne⟩ := orth2fKSNGeomCosetSepP_nonvanishing_dyadic hO inp pts yApprox
    M_bits F_list hrun data hbuild ℓ hdist hc_norm hy_norm hy_ex_norm hy_approx
  have hanti := orth2fKSNGeomCosetSepP_antiinvariant_coset O inp hv hF hm pts yApprox M_bits
    F_list hrun g₀ hg₀ w₀ π_n hpts_eqv F hF_mem ℂ ℓ
  refine ⟨F, hF_mem, fun heq => hF_ne ?_⟩
  rw [heq] at hanti
  have h2 : (2 : ℂ) * F.eval ℓ = 0 :=
    calc (2 : ℂ) * F.eval ℓ = F.eval ℓ + F.eval ℓ := by ring
      _ = F.eval ℓ + -F.eval ℓ := congrArg (F.eval ℓ + ·) hanti
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

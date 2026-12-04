import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.RecogHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.ChowThm

/-!
# Family `F2.L`: Grassmann Recognition Model and Verified `f2LRecogP`

Provides:
1. `F2LModel`: verified Grassmann + projective-space + point-resolvent + generator-lift model for
   `PSL_d(q) ≤ G ≤ PΓL_d(q)` acting on `k`-subspaces (`9 ≤ d`, `2 ≤ k < d / 2`).
2. Computable `tryF2LGraphP` and `f2LRecogP` (outside `noncomputable section`, verified
   `#assert_computable`), using `symOrbitalGraphsP`, `algorithmGP`, `buildProjSpaceData?`,
   `verifyProjSpaceB`, `subsetFamilyResolventP`, `Core.factorQP`, `graphComponentsP`,
   `simsReduceP`, and `f2LLiftPerm?`.
3. `F2LModelValid`: full soundness specification (including `VerifiedProjGeom`, `GoodInput` on
   `(h_pts, b_pts)`, `PSL ≤ tr G.ι H_M ≤ PΓL`, and the exact lifting isomorphism between `H_M`
   and `GalLab f ℓ`).
4. `f2LRecogP_sound`, `f2LRecogP_complete`, and `f2LRecogP_cost` (polynomial oracle cost +
   output size bound).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization Pointwise

/-! ## 1. `F2LModel` and computable `f2LRecogP` -/

/-- Verified recognition model for an `F2.L` (`k`-subspace) instance with `d ≥ 9` and `2 ≤ k < d / 2`. -/
structure F2LModel (n : ℕ) : Type where
  q : ℕ
  p : ℕ
  e : ℕ
  d : ℕ
  k : ℕ
  M : ℕ
  res : GrassResult n
  projData : ProjSpaceData M
  lb : Fin M → Fin M → Fin M → Bool
  h_pts : ℤ[X]
  b_pts : List (ℚ × ℚ)
  inc : Fin n → List (Fin M)
  B_pts : Fin M → List (Fin n)
  sGensM : List (Perm (Fin M))
  aGensM : List (Perm (Fin M))
  sGens : List (Perm (Fin n))
  aGens : List (Perm (Fin n))

/-- Non-dependent wrapper around `graphComponentsP` returning the number of connected components. -/
def numComponentsP (Γ : GraphData) : GProg ℕ := do
  let cs ← graphComponentsP Γ
  pure cs.length

/-- Attempt to certify a single symmetrized orbital graph `Γ` as the Grassmann graph of
`k`-subspaces in `PG(d - 1, q)` (`d ≥ 9`, `2 ≤ k < d / 2`) and construct `F2LModel`. -/
def tryF2LGraphP (f : ℤ[X]) (a : List (ℚ × ℚ)) (Γ : GraphData) :
    GProg (Option (F2LModel f.natDegree)) := do
  if hN : Γ.N = f.natDegree then
    let resOpt ← algorithmGP Γ
    match resOpt with
    | none => pure none
    | some res0 =>
      let res : GrassResult f.natDegree := hN ▸ res0
      let q := res.q
      let d := res.d
      let k := res.k
      let M := res.numPts
      if hpar : 9 ≤ d ∧ 2 ≤ k ∧ 2 * k < d ∧ 4 ≤ M ∧ d ≤ M ∧ M ≤ f.natDegree then
        let lb : Fin M → Fin M → Fin M → Bool := grassLineB res.lines
        match buildProjSpaceData? q d lb with
        | none => pure none
        | some S =>
          if hS : verifyProjSpaceB f.natDegree M lb S = true ∧ S.q = q ∧ S.d = d then
            let B_pts := f2LBpts res.psiTop
            let inc := f2LInc res.psiTop
            if !isInjectiveSubsetsB B_pts then pure none
            else
              let resPts ← subsetFamilyResolventP f a M B_pts
              match resPts with
              | none => pure none
              | some (h_pts, b_pts) =>
                let facs ← Core.factorQP h_pts
                if !(facs.length == 1 && h_pts.natDegree == M) then pure none
                else
                  let orbsPts ← symOrbitalGraphsP h_pts b_pts
                  let compLens ← orbsPts.mapM numComponentsP
                  if !(compLens.all fun len => len == 1) then pure none
                  else
                    have : NeZero M := ⟨by omega⟩
                    let F := Geometry.gFrame lb (d - 3)
                    let sGensM ← simsReduceP (Geometry.transvList lb F)
                    let aGensM ← simsReduceP (Geometry.gensA lb F)
                    stepsP ((sGensM.length + aGensM.length) * (f.natDegree ^ 2 * M + 1) + M ^ 4 + 1)
                    let liftedS := sGensM.map (f2LLiftPerm? inc)
                    let liftedA := aGensM.map (f2LLiftPerm? inc)
                    if liftedS.any Option.isNone || liftedA.any Option.isNone then pure none
                    else
                      pure (some
                        { q := q
                          p := S.p
                          e := S.e
                          d := d
                          k := k
                          M := M
                          res := res
                          projData := S
                          lb := lb
                          h_pts := h_pts
                          b_pts := b_pts
                          inc := inc
                          B_pts := B_pts
                          sGensM := sGensM
                          aGensM := aGensM
                          sGens := liftedS.filterMap id
                          aGens := liftedA.filterMap id })
          else pure none
      else pure none
  else pure none

/-- **Grassmann recognition routine `f2LRecogP`**: scans the symmetrized orbital graphs of `(f, a)`
with `tryF2LGraphP` and returns the first verified `F2LModel`. -/
def f2LRecogP (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Option (F2LModel f.natDegree)) := do
  let Gs ← symOrbitalGraphsP f a
  firstSomeM (tryF2LGraphP f a) Gs

#assert_computable numComponentsP tryF2LGraphP f2LRecogP

/-! ## 2. `F2LModelValid` and soundness of `f2LRecogP` -/

noncomputable section F2LRecogProofs

/-- Full verified soundness predicate for a recognized `F2LModel`. -/
structure F2LModelValid (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f)
    (mdl : F2LModel f.natDegree) : Prop where
  hp : mdl.p.Prime
  he : 1 ≤ mdl.e
  hq : mdl.p ^ mdl.e = mdl.q
  hd9 : 9 ≤ mdl.d
  hk2 : 2 ≤ mdl.k
  hdk : 2 * mdl.k < mdl.d
  hM4 : 4 ≤ mdl.M
  hdM : mdl.d ≤ mdl.M
  hMn : mdl.M ≤ f.natDegree
  hM_eq : mdl.M = qBinom mdl.q mdl.d 1
  hn_eq : f.natDegree = qBinom mdl.q mdl.d mdl.k
  hSq : mdl.projData.q = mdl.q
  hSp : mdl.projData.p = mdl.p
  hSe : mdl.projData.e = mdl.e
  hSd : mdl.projData.d = mdl.d
  hvp : verifyProjSpaceB f.natDegree mdl.M mdl.lb mdl.projData = true
  hdeg : mdl.h_pts.natDegree = mdl.M
  hsLen : mdl.sGensM.length ≤ mdl.M * mdl.M
  haLen : mdl.aGensM.length ≤ mdl.M * mdl.M
  hinc_inj : Function.Injective mdl.inc
  hf2l : IsF2LKSpace f ℓ
  hs_le : genGroup mdl.sGens ≤ GalLab f ℓ
  hle_a : GalLab f ℓ ≤ genGroup mdl.aGens
  hcore : ∃ (G : VerifiedProjGeom f.natDegree mdl.lb mdl.projData)
      (ℓ_M : Labelling mdl.h_pts),
      GoodInput mdl.h_pts mdl.b_pts ℓ_M ∧
      letI : Fact mdl.projData.p.Prime := G.hp
      let H_M := (GalLab mdl.h_pts ℓ_M).map (permCongrHom (finCongr hdeg)).toMonoidHom
      genGroup mdl.sGensM = tr G.ι.symm (PSL (GaloisField mdl.projData.p mdl.projData.e)
        (Fin mdl.projData.d → GaloisField mdl.projData.p mdl.projData.e)) ∧
      genGroup mdl.aGensM = tr G.ι.symm (PGammaL (GaloisField mdl.projData.p mdl.projData.e)
        (Fin mdl.projData.d → GaloisField mdl.projData.p mdl.projData.e)) ∧
      genGroup mdl.sGensM ≤ H_M ∧ H_M ≤ genGroup mdl.aGensM ∧
      (∀ g : Perm (Fin mdl.M), g ∈ H_M ↔
        ∃ π ∈ GalLab f ℓ, ∀ v, mdl.inc (π v) = canonFinList ((mdl.inc v).map g)) ∧
      (∀ π ∈ GalLab f ℓ, ∃ g ∈ H_M, ∀ v, mdl.inc (π v) = canonFinList ((mdl.inc v).map g)) ∧
      (∀ (g : Perm (Fin mdl.M)) (σ : Perm (Fin f.natDegree)),
        (∀ v, mdl.inc (σ v) = canonFinList ((mdl.inc v).map g)) →
        (g ∈ H_M ↔ σ ∈ GalLab f ℓ)) ∧
      (∀ g ∈ genGroup mdl.aGensM, ∃ σ : Perm (Fin f.natDegree), f2LLiftPerm? mdl.inc g = some σ)

private theorem run_numComponentsP (O : GOracle) (Γ : GraphData) :
    (numComponentsP Γ).run O = (graphComponents Γ).length := by
  simp [numComponentsP, run_graphComponentsP]

private theorem cost_numComponentsP (O : GOracle) (Γ : GraphData) :
    (numComponentsP Γ).cost O = (graphComponentsP Γ).cost O := by
  simp [numComponentsP]

private lemma filterMap_id_of_no_none {α β : Type*} (l : List α) (f : α → Option β)
    (hno : (l.map f).any Option.isNone = false) :
    (∀ x ∈ l, ∃ y, f x = some y ∧ y ∈ (l.map f).filterMap id) ∧
    (∀ y ∈ (l.map f).filterMap id, ∃ x ∈ l, f x = some y) := by
  constructor
  · intro x hx
    have hnot : (f x).isNone = false := by
      cases hfx : f x with
      | none =>
        exfalso
        have : (l.map f).any Option.isNone = true :=
          List.any_eq_true.2 ⟨none, List.mem_map.2 ⟨x, hx, hfx⟩, rfl⟩
        simp [this] at hno
      | some y => rfl
    cases hfx : f x with
    | none => simp [hfx] at hnot
    | some y =>
      refine ⟨y, rfl, List.mem_filterMap.2 ⟨some y, List.mem_map.2 ⟨x, hx, hfx⟩, rfl⟩⟩
  · intro y hy
    obtain ⟨o, ho, hid⟩ := List.mem_filterMap.1 hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
    exact ⟨x, hx, hid⟩

private lemma inc_canon_mul {N M : ℕ} (inc : Fin N → List (Fin M))
    (_hinc_canon : ∀ v, inc v = canonFinList (inc v))
    {g₁ g₂ : Perm (Fin M)} {σ₁ σ₂ : Perm (Fin N)}
    (h1 : ∀ v, inc (σ₁ v) = canonFinList ((inc v).map g₁))
    (h2 : ∀ v, inc (σ₂ v) = canonFinList ((inc v).map g₂)) :
    ∀ v, inc ((σ₁ * σ₂) v) = canonFinList ((inc v).map (g₁ * g₂)) := by
  intro v
  rw [Perm.mul_apply, h1 (σ₂ v), h2 v, f2L_canonFinList_eq_iff]
  intro x
  simp only [List.mem_map, f2L_canonFinList_mem]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨g₂ z, ⟨z, hz, rfl⟩, rfl⟩

private lemma inc_canon_inv {N M : ℕ} (inc : Fin N → List (Fin M))
    (hinc_canon : ∀ v, inc v = canonFinList (inc v))
    {g : Perm (Fin M)} {σ : Perm (Fin N)}
    (h : ∀ v, inc (σ v) = canonFinList ((inc v).map g)) :
    ∀ v, inc (σ⁻¹ v) = canonFinList ((inc v).map (g⁻¹ : Perm (Fin M))) := by
  intro v
  rw [hinc_canon (σ⁻¹ v), f2L_canonFinList_eq_iff]
  intro x
  simp only [List.mem_map]
  have hv := h (σ⁻¹ v)
  rw [perm_apply_inv_self] at hv
  constructor
  · intro hx
    refine ⟨g x, ?_, by simp⟩
    rw [hv, f2L_canonFinList_mem, List.mem_map]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [hv, f2L_canonFinList_mem, List.mem_map] at hy
    obtain ⟨z, hz, hzg⟩ := hy
    have hzx : z = g⁻¹ y := by rw [← hzg]; simp
    rwa [← hzx]

/-- **Soundness of `tryF2LGraphP`**: any returned `F2LModel` on a `GalLab`-invariant symmetric
irreflexive graph satisfies `F2LModelValid` (assuming `f.natDegree ^ 8 < |GalLab f ℓ|`). -/
theorem tryF2LGraphP_sound {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    {Γ : GraphData}
    (hinv : ∀ g ∈ GalLab f ℓ, ∀ (hN : Γ.N = f.natDegree) (i j : Fin f.natDegree),
      Γ.toGraph.Adj (finCongr hN.symm (g i)) (finCongr hN.symm (g j)) ↔
        Γ.toGraph.Adj (finCongr hN.symm i) (finCongr hN.symm j))
    {mdl : F2LModel f.natDegree} (hrun : (tryF2LGraphP f a Γ).run O = some mdl) :
    F2LModelValid f a ℓ mdl := by
  classical
  unfold tryF2LGraphP at hrun
  rcases Γ with ⟨N, adj⟩
  dsimp only at hrun hinv
  by_cases hN : N = f.natDegree
  · subst hN
    let N := f.natDegree
    simp only [↓reduceDIte, Prog.run_bind] at hrun
    cases halg : (algorithmGP ⟨N, adj⟩).run O with
    | none => rw [halg] at hrun; simp [Prog.run_pure'] at hrun
    | some res =>
      rw [halg] at hrun
      dsimp only at hrun
      let G_comp : CompGraph N := ⟨fun u w => u != w && (adj u w || adj w u)⟩
      have hv_grass : verifyGrassB G_comp res.q res.numPts res.lines res.psiTop = some (res.d, res.k) := by
        simp only [algorithmGP, Prog.run_bind] at halg
        cases hgd : grassDescent G_comp with
        | none =>
          have hgd' := hgd; dsimp only [G_comp] at hgd'
          rw [hgd'] at halg; simp [Prog.run_pure'] at halg
        | some gd =>
          rcases gd with ⟨q0, M0, lines0, psi0⟩
          have hgd' := hgd; dsimp only [G_comp] at hgd'
          rw [hgd'] at halg; dsimp only at halg
          cases hvb : verifyGrassB G_comp q0 M0 lines0 psi0 with
          | none =>
            have hvb' := hvb; dsimp only [G_comp] at hvb'
            rw [hvb'] at halg; simp [Prog.run_pure'] at halg
          | some dk =>
            rcases dk with ⟨d0, k0⟩
            have hvb' := hvb; dsimp only [G_comp] at hvb'
            rw [hvb'] at halg
            simp only [Prog.run_pure', Option.some.injEq] at halg
            subst halg; exact hvb
      by_cases hpar : 9 ≤ res.d ∧ 2 ≤ res.k ∧ 2 * res.k < res.d ∧ 4 ≤ res.numPts ∧
          res.d ≤ res.numPts ∧ res.numPts ≤ f.natDegree
      · rw [dite_eq_left hpar] at hrun
        obtain ⟨hd9, hk2, hdk, hM4, hdM, hMn⟩ := hpar
        cases hbp : buildProjSpaceData? res.q res.d (grassLineB res.lines) with
        | none => rw [hbp] at hrun; simp [Prog.run_pure'] at hrun
        | some S =>
          rw [hbp] at hrun
          dsimp only at hrun
          by_cases hS : verifyProjSpaceB f.natDegree res.numPts (grassLineB res.lines) S = true ∧
              S.q = res.q ∧ S.d = res.d
          · rw [dite_eq_left hS] at hrun
            obtain ⟨hvp, hSq, hSd⟩ := hS
            by_cases hinjB : isInjectiveSubsetsB (f2LBpts res.psiTop) = true
            · simp only [hinjB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
              cases hresPts : (subsetFamilyResolventP f a res.numPts (f2LBpts res.psiTop)).run O with
              | none => rw [hresPts] at hrun; simp [Prog.run_pure'] at hrun
              | some hb =>
                rcases hb with ⟨h_pts, b_pts⟩
                rw [hresPts] at hrun
                dsimp only at hrun
                simp only [Prog.run_bind, run_factorQP] at hrun
                by_cases hfac_deg : ((ansFactorQ O h_pts).length == 1 && h_pts.natDegree == res.numPts) = true
                · simp only [hfac_deg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
                  simp only [Bool.and_eq_true, beq_iff_eq] at hfac_deg
                  obtain ⟨hfac1, hdeg⟩ := hfac_deg
                  by_cases hcomps : ((((symOrbitalGraphsP h_pts b_pts).run O).map fun Γ' =>
                      (graphComponents Γ').length).all fun len => len == 1) = true
                  · simp only [Prog.run_mapM, run_numComponentsP, hcomps, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
                    have : NeZero res.numPts := ⟨by omega⟩
                    let lb := grassLineB res.lines
                    let F := Geometry.gFrame lb (res.d - 3)
                    set sGensM := (simsReduceP (Geometry.transvList lb F)).run O
                    set aGensM := (simsReduceP (Geometry.gensA lb F)).run O
                    set inc := f2LInc res.psiTop
                    by_cases hlift_bad : ((sGensM.map (f2LLiftPerm? inc)).any Option.isNone ||
                        (aGensM.map (f2LLiftPerm? inc)).any Option.isNone) = true
                    · simp only [hlift_bad, ↓reduceIte, Prog.run_pure'] at hrun; cases hrun
                    · simp only [hlift_bad, Bool.false_eq_true, ↓reduceIte, Prog.run_pure',
                        Option.some.injEq] at hrun
                      subst hrun
                      have hlift_noS : (sGensM.map (f2LLiftPerm? inc)).any Option.isNone = false := by
                        cases hs : (sGensM.map (f2LLiftPerm? inc)).any Option.isNone <;> simp_all
                      have hlift_noA : (aGensM.map (f2LLiftPerm? inc)).any Option.isNone = false := by
                        cases ha : (aGensM.map (f2LLiftPerm? inc)).any Option.isNone <;> simp_all
                      obtain ⟨G⟩ := verifyProjSpaceB_geom hvp
                      have : Fact S.p.Prime := G.hp
                      let K := GaloisField S.p S.e
                      let V := Fin S.d → K
                      let _ : Fintype K := Fintype.ofFinite K
                      have hvs := verifyGrassB_sound G_comp hv_grass
                      have hv_grass' : verifyGrassB G_comp S.q res.numPts res.lines res.psiTop = some (S.d, res.k) := by
                        rw [hSq, hSd]; exact hv_grass
                      obtain ⟨φ_K, hmem_K, hadj_K, hequiv_K⟩ := kSubEquiv_of_verifyGrass G hv_grass'
                      have hinc_inj : Function.Injective inc := hvs.2.2.2.2.2.2.2.2.1
                      have hinc_canon : ∀ v, inc v = canonFinList (inc v) := fun v => by
                        dsimp only [inc, f2LInc]; rw [f2L_canonFinList_eq_iff]; intro x; exact (f2L_canonFinList_mem _ x).symm
                      have hGcomp_inv : ∀ π ∈ GalLab f ℓ, ∀ u w : Fin N,
                          G_comp.adj (π u) (π w) = G_comp.adj u w := fun π hπ u w => by
                        rw [Bool.eq_iff_iff]
                        have hi := hinv π hπ rfl u w
                        simpa [G_comp, GraphData.toGraph, Bool.and_eq_true, bne_iff_ne, ne_eq,
                          Bool.or_eq_true, π.injective.ne_iff] using hi
                      have hchow_each : ∀ π ∈ GalLab f ℓ,
                          ∃ σ_P : PGammaL K V,
                            permCongr φ_K π = kSubActHom K S.d res.k σ_P := fun π hπ => by
                        let π_K : Perm (KSubspace K S.d res.k) := permCongr φ_K π
                        have hπ_K : ∀ U W : KSubspace K S.d res.k, grassAdj (π_K U) (π_K W) ↔ grassAdj U W := by
                          intro U W
                          have h1 := hadj_K (π (φ_K.symm U)) (π (φ_K.symm W))
                          have h2 := hadj_K (φ_K.symm U) (φ_K.symm W)
                          rw [hGcomp_inv π hπ] at h1
                          simpa [π_K, permCongr] using h1.symm.trans h2
                        obtain ⟨π₁, hπ₁_iso, hπ₁_pt⟩ := chow_aut_grass (by omega) (by rw [hSd]; omega) π_K hπ_K
                        have hπ₁_PG : π₁ ∈ PGammaL K V :=
                          hLit.ftpgProjective K S.d (by rw [hSd]; omega) π₁ (onLine_all_of_isLineIso hπ₁_iso)
                        refine ⟨⟨π₁, hπ₁_PG⟩, ?_⟩
                        apply Equiv.ext; intro W; apply Subtype.ext; ext v
                        by_cases hv0 : v = 0
                        · rw [hv0]; exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
                        · let p : ℙ K V := Projectivization.mk K v hv0
                          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K p.rep v p.rep_ne_zero hv0).1 (Projectivization.mk_rep p)
                          have hiff : ∀ Z : Submodule K V, v ∈ Z ↔ p.rep ∈ Z := fun Z =>
                            ⟨fun hvZ => hc ▸ Z.smul_mem (c : K) hvZ,
                             fun hpZ => by rw [← inv_smul_smul c v, hc]; exact Z.smul_mem (c⁻¹ : Kˣ) hpZ⟩
                          rw [hiff, hiff, mem_kSubActHom_pt_iff (by rw [hSd]; omega)]
                          have h2 := hπ₁_pt W (π₁⁻¹ p)
                          simpa [π_K, permCongr] using h2
                      have hB_mem : ∀ (x : Fin res.numPts) (v : Fin N),
                          v ∈ (f2LBpts res.psiTop x).toFinset ↔ (G.ι x).rep ∈ (φ_K v).1 := fun x v => by
                        simp only [List.mem_toFinset, f2LBpts, List.mem_filter, List.mem_finRange,
                          true_and, decide_eq_true_eq]
                        rw [← f2L_canonFinList_mem (res.psiTop v) x, hmem_K]
                      have hB_fam : IsSubsetFamily (GalLab f ℓ) (f2LBpts res.psiTop) := by
                        refine ⟨(isInjectiveSubsetsB_iff _).1 hinjB, fun π hπ x => ?_⟩
                        obtain ⟨σ_P, hσ_P⟩ := hchow_each π hπ
                        let g_M : Perm (Fin res.numPts) := permCongr G.ι.symm σ_P.1
                        refine ⟨g_M x, ?_⟩
                        ext v
                        simp only [Finset.mem_map, Equiv.coe_toEmbedding, hB_mem]
                        constructor
                        · rintro ⟨u, hu, rfl⟩
                          have hφ : φ_K (π u) = kSubActHom K S.d res.k σ_P (φ_K u) := by
                            have := Equiv.congr_fun hσ_P (φ_K u); simpa [permCongr] using this
                          rw [hφ, mem_kSubActHom_pt_iff (by rw [hSd]; omega)]
                          have hg' : G.ι (g_M x) = σ_P.1 (G.ι x) := by simp [g_M, permCongr]
                          rw [hg']; simpa using hu
                        · intro hv
                          refine ⟨π⁻¹ v, ?_, by simp⟩
                          have hφ : φ_K v = kSubActHom K S.d res.k σ_P (φ_K (π⁻¹ v)) := by
                            have := Equiv.congr_fun hσ_P (φ_K (π⁻¹ v)); simpa [permCongr] using this
                          rw [hφ, mem_kSubActHom_pt_iff (by rw [hSd]; omega)] at hv
                          have hg' : G.ι (g_M x) = σ_P.1 (G.ι x) := by simp [g_M, permCongr]
                          rw [hg'] at hv; simpa using hv
                      have hperm_eq : ∀ (π : Perm (Fin N)) (hπ : π ∈ GalLab f ℓ) (σ_P : PGammaL K V),
                          permCongr φ_K π = kSubActHom K S.d res.k σ_P →
                          permOnSubsetFamily (f2LBpts res.psiTop) π = permCongr G.ι.symm σ_P.1 := by
                        intro π hπ σ_P hσ_P
                        apply Equiv.ext; intro x
                        apply hB_fam.1
                        dsimp only
                        rw [← permOnSubsetFamily_apply hB_fam hπ x]
                        ext v
                        simp only [Finset.mem_map, Equiv.coe_toEmbedding, hB_mem]
                        have hg' : G.ι (permCongr G.ι.symm σ_P.1 x) = σ_P.1 (G.ι x) := by simp [permCongr]
                        constructor
                        · rintro ⟨u, hu, rfl⟩
                          have hφ : φ_K (π u) = kSubActHom K S.d res.k σ_P (φ_K u) := by
                            have := Equiv.congr_fun hσ_P (φ_K u); simpa [permCongr] using this
                          rw [hφ, mem_kSubActHom_pt_iff (by rw [hSd]; omega), hg']; simpa using hu
                        · intro hv
                          refine ⟨π⁻¹ v, ?_, by simp⟩
                          have hφ : φ_K v = kSubActHom K S.d res.k σ_P (φ_K (π⁻¹ v)) := by
                            have := Equiv.congr_fun hσ_P (φ_K (π⁻¹ v)); simpa [permCongr] using this
                          rw [hφ, mem_kSubActHom_pt_iff (by rw [hSd]; omega), hg'] at hv; simpa using hv
                      have hhom_inj : Function.Injective (subsetFamilyHom ℓ hB_fam) := by
                        intro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ heq
                        obtain ⟨σ₁, hσ₁⟩ := hchow_each π₁ hπ₁
                        obtain ⟨σ₂, hσ₂⟩ := hchow_each π₂ hπ₂
                        have hg' : permCongr G.ι.symm σ₁.1 = permCongr G.ι.symm σ₂.1 :=
                          (hperm_eq π₁ hπ₁ σ₁ hσ₁).symm.trans (heq.trans (hperm_eq π₂ hπ₂ σ₂ hσ₂))
                        have hσ_eq : σ₁ = σ₂ := Subtype.ext ((permCongr G.ι.symm).injective hg')
                        have hπK_eq : permCongr φ_K π₁ = permCongr φ_K π₂ := by rw [hσ₁, hσ₂, hσ_eq]
                        exact Subtype.ext ((permCongr φ_K).injective hπK_eq)
                      obtain ⟨c, hv_slp, hH_prod, hHm, _, hdeg', hLab, hGal_H⟩ :=
                        subsetFamilyResolventP_galois_hom hO hg res.numPts (f2LBpts res.psiTop) hB_fam hresPts
                      let ℓ_M : Labelling h_pts := labelOfProd hv_slp hH_prod
                      have hirr_M : Irreducible h_pts := irreducible_of_factorQ hO.lll hHm hfac1
                      have hgood_M : GoodInput h_pts b_pts ℓ_M := ⟨hHm, hirr_M, hLab⟩
                      let H_M : Subgroup (Perm (Fin res.numPts)) :=
                        (GalLab h_pts ℓ_M).map (permCongrHom (finCongr hdeg)).toMonoidHom
                      have hHM_eq : H_M = (subsetFamilyHom ℓ hB_fam).range := by
                        ext g
                        simp only [H_M, Subgroup.mem_map, MonoidHom.mem_range, Subtype.exists]
                        constructor
                        · rintro ⟨σ, hσ, rfl⟩
                          obtain ⟨π, hπ, rfl⟩ := (hGal_H σ).1 hσ
                          refine ⟨π, hπ, ?_⟩
                          ext x; simp [subsetFamilyHom, permCongrHom, permCongr]
                        · rintro ⟨π, hπ, rfl⟩
                          refine ⟨permCongr (finCongr (natDegree_of_prod hH_prod)).symm (permOnSubsetFamily (f2LBpts res.psiTop) π),
                            (hGal_H _).2 ⟨π, hπ, rfl⟩, ?_⟩
                          ext x; simp [subsetFamilyHom, permCongrHom, permCongr]
                      let H_P : Subgroup (Perm (ℙ K V)) := tr G.ι H_M
                      have hHP_le : H_P ≤ PGammaL K V := by
                        rintro _ ⟨g, hgM, rfl⟩
                        rw [hHM_eq] at hgM
                        obtain ⟨⟨π, hπ⟩, rfl⟩ := hgM
                        obtain ⟨σ_P, hσ_P⟩ := hchow_each π hπ
                        have hp := hperm_eq π hπ σ_P hσ_P
                        change permCongr G.ι (permOnSubsetFamily (f2LBpts res.psiTop) π) ∈ PGammaL K V
                        rw [hp]
                        have hcc : permCongr G.ι (permCongr G.ι.symm σ_P.1) = σ_P.1 := by ext p; simp [permCongr]
                        rw [hcc]; exact σ_P.2
                      have hprim_pts : IsPreprimitive (GalLab h_pts ℓ_M) (Fin h_pts.natDegree) := by
                        refine (higman_preprimitive_iff hO hgood_M (by omega)).2 fun Γ' hΓ' => ?_
                        simp only [List.all_eq_true, List.mem_map, beq_iff_eq] at hcomps
                        exact hcomps (graphComponents Γ').length ⟨Γ', hΓ', rfl⟩
                      have hprim_HP : IsPreprimitive H_P (ℙ K V) := by
                        let eTot : Fin h_pts.natDegree ≃ ℙ K V := (finCongr hdeg).trans G.ι
                        have hHP_eq : H_P = (GalLab h_pts ℓ_M).map (permCongrHom eTot).toMonoidHom := by
                          ext x; simp only [H_P, tr, H_M, Subgroup.mem_map, eTot]
                          constructor
                          · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩; exact ⟨σ, hσ, Equiv.ext fun p => rfl⟩
                          · rintro ⟨σ, hσ, rfl⟩; exact ⟨_, ⟨σ, hσ, rfl⟩, Equiv.ext fun p => rfl⟩
                        rw [hHP_eq]
                        have htr : IsPretransitive ((GalLab h_pts ℓ_M).map (permCongrHom eTot).toMonoidHom) (ℙ K V) := by
                          refine ⟨fun p q => ?_⟩
                          obtain ⟨⟨σ, hσ⟩, hσeq⟩ := MulAction.exists_smul_eq (GalLab h_pts ℓ_M) (eTot.symm p) (eTot.symm q)
                          refine ⟨⟨permCongr eTot σ, ⟨σ, hσ, rfl⟩⟩, ?_⟩
                          change eTot (σ (eTot.symm p)) = q
                          rw [show σ (eTot.symm p) = eTot.symm q from hσeq, eTot.apply_symm_apply]
                        refine ⟨fun {B} hB => ?_⟩
                        let B0 : Set (Fin h_pts.natDegree) := eTot ⁻¹' B
                        have hB0_block : MulAction.IsBlock (GalLab h_pts ℓ_M) B0 := by
                          rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
                          rintro ⟨σ, hσ⟩ ⟨y, ⟨z, hz, rfl⟩, hy⟩
                          let gE : (GalLab h_pts ℓ_M).map (permCongrHom eTot).toMonoidHom :=
                            ⟨permCongr eTot σ, ⟨σ, hσ, rfl⟩⟩
                          have hmeet : (gE • B ∩ B).Nonempty :=
                            ⟨eTot (σ z), ⟨eTot z, hz, by
                              change permCongr eTot σ (eTot z) = eTot (σ z); simp [permCongr]⟩, hy⟩
                          have heq := (MulAction.isBlock_iff_smul_eq_of_nonempty.1 hB) hmeet
                          ext w; constructor
                          · rintro ⟨u, hu, rfl⟩
                            have : eTot (σ u) ∈ (gE • B : Set (ℙ K V)) :=
                              ⟨eTot u, hu, by
                                change permCongr eTot σ (eTot u) = eTot (σ u); simp [permCongr]⟩
                            rwa [heq] at this
                          · intro hw
                            have hw' : eTot w ∈ (gE • B : Set (ℙ K V)) := heq.symm ▸ hw
                            obtain ⟨p, hp, hpeq⟩ := hw'
                            have hpeq' : permCongr eTot σ p = eTot w := hpeq
                            refine ⟨eTot.symm p, by simpa [B0] using hp, ?_⟩
                            exact eTot.injective (by simpa [permCongr] using hpeq')
                        rcases hprim_pts.isTrivialBlock_of_isBlock hB0_block with hsub | huniv
                        · left; intro p hp q hq
                          exact eTot.symm.injective (hsub (by simpa [B0] using hp) (by simpa [B0] using hq))
                        · right; rw [Set.eq_univ_iff_forall]; intro p
                          have : eTot.symm p ∈ B0 := huniv ▸ Set.mem_univ _
                          simpa [B0] using this
                      have hcard_HP : Nat.card (ℙ K V) ^ 8 < Nat.card H_P := by
                        have hc1 : Nat.card H_P = Nat.card H_M :=
                          (Nat.card_congr (Subgroup.equivMapOfInjective H_M (permCongrHom G.ι).toMonoidHom
                            (permCongrHom G.ι).injective).toEquiv).symm
                        have hc2 : Nat.card H_M = Nat.card (GalLab f ℓ) := by
                          rw [hHM_eq]
                          exact (Nat.card_congr (Equiv.ofBijective (subsetFamilyHom ℓ hB_fam).rangeRestrict
                            ⟨fun a b h => hhom_inj (congrArg Subtype.val h),
                             (subsetFamilyHom ℓ hB_fam).rangeRestrict_surjective⟩)).symm
                        have hcPG : Nat.card (ℙ K V) = res.numPts := by
                          rw [← Nat.card_congr G.ι, Nat.card_eq_fintype_card, Fintype.card_fin]
                        rw [hc1, hc2, hcPG]
                        exact lt_of_le_of_lt (Nat.pow_le_pow_left hMn 8) hbig
                      have htrans_K : ∀ W₁ W₂ : KSubspace K S.d res.k,
                          ∃ π : PGammaL K V, π.1 ∈ H_P ∧ kSubActHom K S.d res.k π W₁ = W₂ := by
                        intro W₁ W₂
                        have htrF := galPermGroup_isPretransitive_int hg.1.isPrimitive hg.2.1 ℓ
                        obtain ⟨⟨π, hπ⟩, hπeq⟩ := htrF.exists_smul_eq (φ_K.symm W₁) (φ_K.symm W₂)
                        obtain ⟨σ_P, hσ_P⟩ := hchow_each π hπ
                        have hσ_in : σ_P.1 ∈ H_P := by
                          refine ⟨permOnSubsetFamily (f2LBpts res.psiTop) π, ?_, ?_⟩
                          · rw [hHM_eq]; exact ⟨⟨π, hπ⟩, rfl⟩
                          · rw [hperm_eq π hπ σ_P hσ_P]; ext p; simp [permCongr]
                        refine ⟨σ_P, hσ_in, ?_⟩
                        have h1 := Equiv.congr_fun hσ_P W₁
                        rw [← h1]
                        change φ_K (π (φ_K.symm W₁)) = W₂
                        rw [show π (φ_K.symm W₁) = φ_K.symm W₂ from hπeq, φ_K.apply_symm_apply]
                      have hPSL_le : PSL K V ≤ H_P :=
                        psl_le_of_primitive_kSubTrans hPrimLit S.p S.e S.d res.k G.he G.hd9 hk2
                          (by rw [hSd]; omega) H_P hHP_le hprim_HP hcard_HP htrans_K
                      have hgens_eq := projGeom_gens_eq G
                      have hF_t : Geometry.transvList lb F = Geometry.transvList lb (Geometry.gFrame lb (S.d - 3)) := by
                        have h : ∀ d1 d2, d1 = d2 →
                            Geometry.transvList lb (Geometry.gFrame lb (d1 - 3)) =
                              Geometry.transvList lb (Geometry.gFrame lb (d2 - 3)) := fun _ _ h => by subst h; rfl
                        exact h res.d S.d hSd.symm
                      have hF_a : Geometry.gensA lb F = Geometry.gensA lb (Geometry.gFrame lb (S.d - 3)) := by
                        have h : ∀ d1 d2, d1 = d2 →
                            Geometry.gensA lb (Geometry.gFrame lb (d1 - 3)) =
                              Geometry.gensA lb (Geometry.gFrame lb (d2 - 3)) := fun _ _ h => by subst h; rfl
                        exact h res.d S.d hSd.symm
                      have hsGensM_eq : genGroup sGensM = tr G.ι.symm (PSL K V) := by
                        rw [(simsReduceP_spec O _).1, hF_t]; exact hgens_eq.1
                      have haGensM_eq : genGroup aGensM = tr G.ι.symm (PGammaL K V) := by
                        rw [(simsReduceP_spec O _).1, hF_a]; exact hgens_eq.2
                      have hs_le_HM : genGroup sGensM ≤ H_M := by
                        rw [hsGensM_eq, tr_le_iff, Equiv.symm_symm]; exact hPSL_le
                      have hHM_le_a : H_M ≤ genGroup aGensM := by
                        rw [haGensM_eq, le_tr_iff, Equiv.symm_symm]; exact hHP_le
                      have hlift_of_a : ∀ g ∈ genGroup aGensM,
                          ∃ σ : Perm (Fin N), f2LLiftPerm? inc g = some σ := by
                        intro g hgA
                        rw [haGensM_eq] at hgA
                        obtain ⟨π₁, hπ₁, rfl⟩ := hgA
                        let π_P : PGammaL K V := ⟨π₁, hπ₁⟩
                        let σ : Perm (Fin N) := permCongr φ_K.symm (kSubActHom K S.d res.k π_P)
                        have hact : ∀ v : Fin N, inc (σ v) = canonFinList ((inc v).map (permCongr G.ι.symm π₁)) := by
                          intro v
                          rw [hinc_canon (σ v), f2L_canonFinList_eq_iff]
                          intro x
                          simp only [inc, f2LInc, hmem_K, List.mem_map]
                          have hφ : φ_K (σ v) = kSubActHom K S.d res.k π_P (φ_K v) := by simp [σ, permCongr]
                          rw [hφ, mem_kSubActHom_pt_iff (by rw [hSd]; omega)]
                          constructor
                          · intro hx; exact ⟨G.ι.symm (π₁⁻¹ (G.ι x)), by simpa using hx, by simp [permCongr]⟩
                          · rintro ⟨y, hy, rfl⟩; simpa [permCongr, π_P] using hy
                        exact ⟨σ, f2LLiftPerm?_complete hinc_inj hact⟩
                      have hact_of_gal : ∀ (π : Perm (Fin N)) (hπ : π ∈ GalLab f ℓ),
                          ∀ v, inc (π v) = canonFinList ((inc v).map (permOnSubsetFamily (f2LBpts res.psiTop) π)) := by
                        intro π hπ v
                        obtain ⟨σ_P, hσ_P⟩ := hchow_each π hπ
                        have hg_eq := hperm_eq π hπ σ_P hσ_P
                        rw [hinc_canon (π v), f2L_canonFinList_eq_iff]
                        intro x
                        simp only [inc, f2LInc, hmem_K, List.mem_map]
                        have hφ : φ_K (π v) = kSubActHom K S.d res.k σ_P (φ_K v) := by
                          have := Equiv.congr_fun hσ_P (φ_K v); simpa [permCongr] using this
                        rw [hφ, mem_kSubActHom_pt_iff (by rw [hSd]; omega), hg_eq]
                        constructor
                        · intro hx; exact ⟨G.ι.symm (σ_P.1⁻¹ (G.ι x)), by simpa using hx, by simp [permCongr]⟩
                        · rintro ⟨y, hy, rfl⟩; simpa [permCongr] using hy
                      have hlift_iff_1 : ∀ π ∈ GalLab f ℓ, ∃ g ∈ H_M,
                          ∀ v, inc (π v) = canonFinList ((inc v).map g) := fun π hπ =>
                        ⟨permOnSubsetFamily (f2LBpts res.psiTop) π, hHM_eq ▸ ⟨⟨π, hπ⟩, rfl⟩, hact_of_gal π hπ⟩
                      have hlift_uniq : ∀ (g : Perm (Fin res.numPts)) (σ₁ σ₂ : Perm (Fin N)),
                          (∀ v, inc (σ₁ v) = canonFinList ((inc v).map g)) →
                          (∀ v, inc (σ₂ v) = canonFinList ((inc v).map g)) → σ₁ = σ₂ := fun g σ₁ σ₂ h1 h2 =>
                        Equiv.ext fun v => hinc_inj ((h1 v).trans (h2 v).symm)
                      have hlift_eq_gal : ∀ (g : Perm (Fin res.numPts)) (σ : Perm (Fin N)),
                          (∀ v, inc (σ v) = canonFinList ((inc v).map g)) →
                          (g ∈ H_M ↔ σ ∈ GalLab f ℓ) := fun g σ hact => by
                        constructor
                        · intro hgM
                          rw [hHM_eq] at hgM
                          obtain ⟨⟨π, hπ⟩, rfl⟩ := hgM
                          exact (hlift_uniq _ σ π hact (hact_of_gal π hπ)).symm ▸ hπ
                        · intro hσ
                          let g' := permOnSubsetFamily (f2LBpts res.psiTop) σ
                          have hg'_mem : g' ∈ H_M := hHM_eq ▸ ⟨⟨σ, hσ⟩, rfl⟩
                          have hact' : ∀ v, inc (σ v) = canonFinList ((inc v).map g') := hact_of_gal σ hσ
                          have hgg' : g = g' := by
                            apply Equiv.ext; intro x
                            by_contra hne
                            have hne_pt : G.ι x ≠ G.ι (g'⁻¹ (g x)) := fun heq => hne (by
                              have h1 := G.ι.injective heq
                              have h2 := congrArg g' h1
                              simpa using h2.symm)
                            obtain ⟨W0, hW1, hW2⟩ := exists_kSubspace_mem_notMem (k := res.k) (by omega) (by rw [hSd]; omega) hne_pt
                            let v := φ_K.symm W0
                            have hxv : x ∈ inc v := by simp [inc, f2LInc, hmem_K, v, hW1]
                            have hgx : g x ∈ canonFinList ((inc v).map g) :=
                              (f2L_canonFinList_mem _ _).2 (List.mem_map.2 ⟨x, hxv, rfl⟩)
                            rw [← hact v, hact' v, f2L_canonFinList_mem, List.mem_map] at hgx
                            obtain ⟨y, hyv, hyg⟩ := hgx
                            have hy_eq : y = g'⁻¹ (g x) := by rw [← hyg]; simp
                            rw [hy_eq] at hyv
                            have : (G.ι (g'⁻¹ (g x))).rep ∈ W0.1 := by simpa [inc, f2LInc, hmem_K, v] using hyv
                            exact hW2 this
                          rwa [hgg']
                      have hlift_iff_0 : ∀ g : Perm (Fin res.numPts), g ∈ H_M ↔
                          ∃ π ∈ GalLab f ℓ, ∀ v, inc (π v) = canonFinList ((inc v).map g) := fun g => by
                        constructor
                        · intro hgM
                          rw [hHM_eq] at hgM
                          obtain ⟨⟨π, hπ⟩, rfl⟩ := hgM
                          exact ⟨π, hπ, hact_of_gal π hπ⟩
                        · rintro ⟨π, hπ, hact⟩
                          exact (hlift_eq_gal g π hact).2 hπ
                      have hs_le : genGroup ((sGensM.map (f2LLiftPerm? inc)).filterMap id) ≤ GalLab f ℓ := by
                        rw [genGroup, Subgroup.closure_le]
                        intro σ hσ
                        obtain ⟨g, hg, hfg⟩ := (filterMap_id_of_no_none sGensM (f2LLiftPerm? inc) hlift_noS).2 σ hσ
                        have hgM : g ∈ H_M := hs_le_HM (Subgroup.subset_closure hg)
                        exact (hlift_eq_gal g σ (f2LLiftPerm?_sound hfg)).1 hgM
                      have hle_a : GalLab f ℓ ≤ genGroup ((aGensM.map (f2LLiftPerm? inc)).filterMap id) := by
                        have hlift_gen : ∀ g ∈ genGroup aGensM,
                            ∃ σ ∈ genGroup ((aGensM.map (f2LLiftPerm? inc)).filterMap id),
                              ∀ v, inc (σ v) = canonFinList ((inc v).map g) := by
                          intro g hgA
                          unfold genGroup at hgA
                          induction hgA using Subgroup.closure_induction with
                          | mem x hx =>
                            obtain ⟨σ, hfx, hmem⟩ := (filterMap_id_of_no_none aGensM (f2LLiftPerm? inc) hlift_noA).1 x hx
                            exact ⟨σ, Subgroup.subset_closure hmem, f2LLiftPerm?_sound hfx⟩
                          | one =>
                            exact ⟨1, Subgroup.one_mem _, fun v => by
                              change inc v = canonFinList ((inc v).map id)
                              rw [List.map_id, ← hinc_canon v]⟩
                          | mul x y _ _ ihx ihy =>
                            obtain ⟨σ₁, hσ₁, h1⟩ := ihx
                            obtain ⟨σ₂, hσ₂, h2⟩ := ihy
                            exact ⟨σ₁ * σ₂, Subgroup.mul_mem _ hσ₁ hσ₂, inc_canon_mul inc hinc_canon h1 h2⟩
                          | inv x _ ihx =>
                            obtain ⟨σ, hσ, h1⟩ := ihx
                            exact ⟨σ⁻¹, Subgroup.inv_mem _ hσ, inc_canon_inv inc hinc_canon h1⟩
                        intro π hπ
                        obtain ⟨g, hgM, hact⟩ := hlift_iff_1 π hπ
                        obtain ⟨σ, hσA, hact'⟩ := hlift_gen g (hHM_le_a hgM)
                        exact (hlift_uniq g π σ hact hact') ▸ hσA
                      have hM_eq : res.numPts = qBinom res.q res.d 1 := by
                        have hcPG := card_PG_eq_qBinom_one K S.d
                        rw [← Nat.card_congr G.ι, Nat.card_eq_fintype_card, Fintype.card_fin,
                          GaloisField.card S.p S.e (by have := G.he; omega),
                          G.hq, hSq, hSd] at hcPG
                        exact hcPG
                      have hn_eq : N = qBinom res.q res.d res.k := by
                        have hcK := card_kSubspace_eq_qBinom K S.d res.k
                        rw [← Nat.card_congr φ_K, Nat.card_eq_fintype_card, Fintype.card_fin,
                          GaloisField.card S.p S.e (by have := G.he; omega), G.hq, hSq, hSd] at hcK
                        exact hcK
                      have hf2l : IsF2LKSpace f ℓ := by
                        refine ⟨S.p, S.e, S.d, res.k, G.hp.out, G.he, hk2, by rw [hSd]; omega, φ_K, ?_, ?_⟩
                        · rintro _ ⟨π, hπ_psl, rfl⟩
                          have hπ_HP : π.1 ∈ H_P := hPSL_le hπ_psl
                          obtain ⟨g, hgM, hg_eq⟩ := hπ_HP
                          obtain ⟨σ, hσG, hact⟩ := (hlift_iff_0 g).1 hgM
                          obtain ⟨σ_P, hσ_P⟩ := hchow_each σ hσG
                          have hgp : g = permCongr G.ι.symm σ_P.1 := by
                            have h1 : permOnSubsetFamily (f2LBpts res.psiTop) σ = permCongr G.ι.symm σ_P.1 :=
                              hperm_eq σ hσG σ_P hσ_P
                            have h2 : g = permOnSubsetFamily (f2LBpts res.psiTop) σ := by
                              -- Both act identically on `inc` for `σ`!
                              have hg'_mem : permOnSubsetFamily (f2LBpts res.psiTop) σ ∈ H_M :=
                                hHM_eq ▸ ⟨⟨σ, hσG⟩, rfl⟩
                              apply Equiv.ext; intro x
                              by_contra hne
                              let g' := permOnSubsetFamily (f2LBpts res.psiTop) σ
                              have hne_pt : G.ι x ≠ G.ι (g'⁻¹ (g x)) := fun heq => hne (by
                                have h3 := G.ι.injective heq
                                have h4 := congrArg g' h3
                                simpa using h4.symm)
                              obtain ⟨W0, hW1, hW2⟩ := exists_kSubspace_mem_notMem (k := res.k) (by omega) (by rw [hSd]; omega) hne_pt
                              let v := φ_K.symm W0
                              have hxv : x ∈ inc v := by simp [inc, f2LInc, hmem_K, v, hW1]
                              have hgx : g x ∈ canonFinList ((inc v).map g) :=
                                (f2L_canonFinList_mem _ _).2 (List.mem_map.2 ⟨x, hxv, rfl⟩)
                              rw [← hact v, hact_of_gal σ hσG v, f2L_canonFinList_mem, List.mem_map] at hgx
                              obtain ⟨y, hyv, hyg⟩ := hgx
                              have hy_eq : y = g'⁻¹ (g x) := by
                                have := congrArg (g'⁻¹ : Perm (Fin res.numPts)) hyg
                                simpa [g'] using this
                              rw [hy_eq] at hyv
                              exact hW2 (by simpa [inc, f2LInc, hmem_K, v] using hyv)
                            exact h2.trans h1
                          have hπ_eq : π = σ_P := by
                            apply Subtype.ext
                            have h1 : permCongr G.ι g = π.1 := hg_eq
                            rw [hgp] at h1
                            ext p; simpa [permCongr] using Equiv.congr_fun h1.symm p
                          refine ⟨σ, hσG, ?_⟩
                          change permCongr φ_K σ = kSubActHom K S.d res.k π
                          rw [hσ_P, hπ_eq]
                        · have hne2k : ¬ (2 * res.k = S.d) := by rw [hSd]; omega
                          rw [AutKSubspace, dite_eq_right hne2k]
                          rintro _ ⟨π, hπG, rfl⟩
                          obtain ⟨σ_P, hσ_P⟩ := hchow_each π hπG
                          exact ⟨σ_P, hσ_P.symm⟩
                      exact
                        { hp := G.hp.out
                          he := G.he
                          hq := G.hq.trans hSq
                          hd9 := hd9
                          hk2 := hk2
                          hdk := hdk
                          hM4 := hM4
                          hdM := hdM
                          hMn := hMn
                          hM_eq := hM_eq
                          hn_eq := hn_eq
                          hSq := hSq
                          hSp := rfl
                          hSe := rfl
                          hSd := hSd
                          hvp := hvp
                          hdeg := hdeg
                          hsLen := (simsReduceP_spec O _).2
                          haLen := (simsReduceP_spec O _).2
                          hinc_inj := hinc_inj
                          hf2l := hf2l
                          hs_le := hs_le
                          hle_a := hle_a
                          hcore := ⟨G, ℓ_M, hgood_M, hsGensM_eq, haGensM_eq, hs_le_HM, hHM_le_a,
                            hlift_iff_0, hlift_iff_1, hlift_eq_gal, hlift_of_a⟩ }
                  · simp only [Prog.run_mapM, run_numComponentsP, hcomps, Bool.not_false, ↓reduceIte,
                      Prog.run_pure'] at hrun; cases hrun
                · simp only [hfac_deg, Bool.not_false, ↓reduceIte, Prog.run_pure'] at hrun; cases hrun
            · simp only [hinjB, Bool.not_false, ↓reduceIte, Prog.run_pure'] at hrun; cases hrun
          · rw [dite_eq_right hS] at hrun; simp [Prog.run_pure'] at hrun
      · rw [dite_eq_right hpar] at hrun; simp [Prog.run_pure'] at hrun
  · rw [dite_eq_right hN] at hrun; simp [Prog.run_pure'] at hrun

/-- **Soundness of `f2LRecogP`**: if `f2LRecogP` returns `some mdl` on a `GoodInput` with
`f.natDegree ^ 8 < |GalLab f ℓ|`, then `F2LModelValid f a ℓ mdl`. -/
theorem f2LRecogP_sound {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    {mdl : F2LModel f.natDegree} (hrun : (f2LRecogP f a).run O = some mdl) :
    F2LModelValid f a ℓ mdl := by
  simp only [f2LRecogP, Prog.run_bind] at hrun
  obtain ⟨Γ, hΓ_mem, hΓ_run⟩ := firstSomeM_eq_some hrun
  obtain ⟨hN, _, _, hinv, _, _⟩ := (symOrbitalGraphsP_spec hO hg).1 Γ hΓ_mem
  refine tryF2LGraphP_sound hO hLit hPrimLit hg hbig (fun g hgG hN' i j => ?_) hΓ_run
  exact hinv g hgG i j

/-! ## 3. Completeness of `f2LRecogP` on all `IsF2LKSpace` instances with `|G| > n^8` -/

theorem f2LRecogP_complete_witness {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e d k : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hd9 : 9 ≤ d) (hk2 : 2 ≤ k) (hdk : 2 * k < d)
    (φ : letI : Fact p.Prime := ⟨hp⟩; Fin f.natDegree ≃ KSubspace (GaloisField p e) d k)
    (hPSL_le : letI : Fact p.Prime := ⟨hp⟩;
      PSLKSubspace (GaloisField p e) d k ≤ (GalLab f ℓ).map (permCongrHom φ).toMonoidHom)
    (hle_Aut : letI : Fact p.Prime := ⟨hp⟩;
      (GalLab f ℓ).map (permCongrHom φ).toMonoidHom ≤ (kSubActHom (GaloisField p e) d k).range) :
    ∃ Γ ∈ (symOrbitalGraphsP f a).run O, ∃ mdl,
      (tryF2LGraphP f a Γ).run O = some mdl ∧ mdl.q = p ^ e ∧ mdl.d = d ∧ mdl.k = k := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  set q := p ^ e
  have hcardK : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p e (by omega)
  have hq2 : 2 ≤ q := by
    have hp2 : 2 ≤ p := hp.two_le
    exact hp2.trans (Nat.le_self_pow (by omega) p)
  -- Pick an adjacent pair `(W₀, W₁)` in `KSubspace K d k` and obtain its symmetrized orbital `Γ`.
  obtain ⟨W₀, W₁, hadj01⟩ := exists_grassAdj_pair (K := K) (d := d) (k := k) (by omega) (by omega)
  have hne01 : W₀ ≠ W₁ := hadj01.1
  let x₀ : Fin 2 ↪ Fin f.natDegree :=
    ⟨![φ.symm W₀, φ.symm W₁], fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [φ.symm.injective.eq_iff, hne01.symm]⟩
  obtain ⟨Γ, hΓ_mem, hN, _, _, hadj_Γ⟩ := (symOrbitalGraphsP_spec hO hg).2 x₀
  -- Show `tryF2LGraphP f a Γ` returns `some mdl` with `(mdl.q, mdl.d, mdl.k) = (q, d, k)`!
  have htry_ne : ∃ mdl, (tryF2LGraphP f a Γ).run O = some mdl ∧ mdl.q = q ∧ mdl.d = d ∧ mdl.k = k := by
    unfold tryF2LGraphP
    rcases Γ with ⟨N, adj⟩
    dsimp only at hN hadj_Γ ⊢
    subst hN
    let N := f.natDegree
    simp only [↓reduceDIte, Prog.run_bind]
    let G_comp : CompGraph N := ⟨fun u w => u != w && (adj u w || adj w u)⟩
    have hG_adj : ∀ u w : Fin N, G_comp.adj u w = true ↔ grassAdj (φ u) (φ w) := by
      intro u w
      have h1 : G_comp.adj u w = true ↔ (⟨N, adj⟩ : GraphData).toGraph.Adj u w := by
        simp [G_comp, GraphData.toGraph, Bool.and_eq_true, bne_iff_ne]
      have hΓ' : (⟨N, adj⟩ : GraphData).toGraph.Adj u w ↔
          (∃ π ∈ GalLab f ℓ, π (x₀ 0) = u ∧ π (x₀ 1) = w) ∨
          (∃ π ∈ GalLab f ℓ, π (x₀ 0) = w ∧ π (x₀ 1) = u) := by
        simpa [N] using hadj_Γ u w
      have hx0 : x₀ 0 = φ.symm W₀ := rfl
      have hx1 : x₀ 1 = φ.symm W₁ := rfl
      have hgrass_act : ∀ (σ_P : PGammaL K V) {U W : KSubspace K d k},
          grassAdj U W → grassAdj (kSubActHom K d k σ_P U) (kSubActHom K d k σ_P W) := by
        intro σ_P U W hUW
        rw [grassAdj_iff_card_inter (K := K) (d := d) (k := k)] at hUW ⊢
        refine ⟨(kSubActHom K d k σ_P).injective.ne hUW.1, ?_⟩
        rw [← hUW.2]
        refine Finset.card_bij (fun p _ => σ_P.1⁻¹ p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_inter, mem_ptFinset] at hp ⊢
          rw [mem_kSubActHom_pt_iff (d := d) (by omega), mem_kSubActHom_pt_iff (d := d) (by omega)] at hp
          exact hp
        · intro p₁ _ p₂ _ h; exact σ_P.1⁻¹.injective h
        · intro p hp
          refine ⟨σ_P.1 p, ?_, by simp⟩
          simp only [Finset.mem_inter, mem_ptFinset] at hp ⊢
          rw [mem_kSubActHom_pt_iff (d := d) (by omega), mem_kSubActHom_pt_iff (d := d) (by omega)]
          simpa using hp
      rw [h1, hΓ']
      constructor
      · rintro (⟨π, hπ, hu, hw⟩ | ⟨π, hπ, hw, hu⟩)
        · obtain ⟨σ_P, hσ_P⟩ := hle_Aut ⟨π, hπ, rfl⟩
          rw [hx0] at hu; rw [hx1] at hw
          have hfu : φ u = kSubActHom K d k σ_P W₀ := by
            have := Equiv.congr_fun hσ_P W₀
            simpa [permCongr, ← hu] using this.symm
          have hfw : φ w = kSubActHom K d k σ_P W₁ := by
            have := Equiv.congr_fun hσ_P W₁
            simpa [permCongr, ← hw] using this.symm
          rw [hfu, hfw]
          exact hgrass_act σ_P hadj01
        · obtain ⟨σ_P, hσ_P⟩ := hle_Aut ⟨π, hπ, rfl⟩
          rw [hx0] at hw; rw [hx1] at hu
          have hfu : φ u = kSubActHom K d k σ_P W₁ := by
            have := Equiv.congr_fun hσ_P W₁
            simpa [permCongr, ← hu] using this.symm
          have hfw : φ w = kSubActHom K d k σ_P W₀ := by
            have := Equiv.congr_fun hσ_P W₀
            simpa [permCongr, ← hw] using this.symm
          rw [hfu, hfw]
          exact grassAdj_symm (hgrass_act σ_P hadj01)
      · intro hUW
        obtain ⟨g, hg_psl, h1, h2⟩ := psl_trans_grassAdj (by omega) (by omega) hadj01 hUW
        have hmem : g ∈ (GalLab f ℓ).map (permCongrHom φ).toMonoidHom := hPSL_le hg_psl
        obtain ⟨π, hπ, hπeq⟩ := hmem
        left
        refine ⟨π, hπ, ?_, ?_⟩
        · rw [hx0]
          have := Equiv.congr_fun hπeq W₀
          change φ (π (φ.symm W₀)) = g W₀ at this
          rw [h1] at this; exact φ.injective this
        · rw [hx1]
          have := Equiv.congr_fun hπeq W₁
          change φ (π (φ.symm W₁)) = g W₁ at this
          rw [h2] at this; exact φ.injective this
    -- Step 1: `grassDescent G_comp` and `verifyGrassB` succeed.
    obtain ⟨M0, lines0, psi0, ι0, hgd, hnd0, hpsi0, hline0⟩ :=
      grassDescent_complete (p := p) (e := e) (d := d) he hk2 hdk G_comp φ hG_adj
    have hvb : verifyGrassB G_comp q M0 lines0 psi0 = some (d, k) :=
      verifyGrassB_complete he (by omega) hk2 hdk G_comp φ hG_adj lines0 psi0 ι0 hpsi0 hline0 hnd0
    have halg : (algorithmGP ⟨N, adj⟩).run O = some ⟨q, d, k, M0, lines0, psi0⟩ := by
      have hgd' := hgd; dsimp only [G_comp] at hgd'
      rw [show p ^ e = q from rfl] at hgd'
      have hvb' := hvb; dsimp only [G_comp] at hvb'
      simp only [algorithmGP, Prog.run_bind, hgd', hvb', Prog.run_pure']
    rw [halg]
    dsimp only
    -- Step 2: Check `hpar`.
    have hM_eq : M0 = qBinom q d 1 := by
      have hc := card_PG_eq_qBinom_one K d
      rw [← Nat.card_congr ι0, Nat.card_eq_fintype_card, Fintype.card_fin,
        Nat.card_eq_fintype_card, hcardK] at hc
      exact hc
    have hn_eq : N = qBinom q d k := by
      have hc := card_kSubspace_eq_qBinom K d k
      rw [← Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_fin,
        Nat.card_eq_fintype_card, hcardK] at hc
      exact hc
    have hdM : d ≤ M0 := by
      rw [hM_eq, qBinom_one_eq]
      calc d = ∑ _i ∈ Finset.range d, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range d, q ^ i := Finset.sum_le_sum fun i _ => Nat.one_le_pow i q (by omega)
    have hMn : M0 ≤ N := by
      rw [hM_eq, hn_eq]; exact qBinom_one_le_qBinom hq2 hk2 (by omega)
    have hpar : 9 ≤ d ∧ 2 ≤ k ∧ 2 * k < d ∧ 4 ≤ M0 ∧ d ≤ M0 ∧ M0 ≤ N :=
      ⟨hd9, hk2, hdk, by omega, hdM, hMn⟩
    rw [dite_eq_left hpar]
    -- Step 3: `buildProjSpaceData?` succeeds and `verifyProjSpaceB = true`.
    let lb := grassLineB lines0
    have hlb_iso : IsLineIso (LR lb) OnLine ι0 := by
      intro x y z hxy
      have hne_ι : ι0 x ≠ ι0 y := ι0.injective.ne hxy
      have hdim_xy : Module.finrank K ↥((ι0 x).submodule ⊔ (ι0 y).submodule) = 2 := by
        have hinf : (ι0 x).submodule ⊓ (ι0 y).submodule = ⊥ := by
          rw [eq_bot_iff]; intro v ⟨hvx, hvy⟩
          by_contra hv0
          have hx1 : (ι0 x).submodule = K ∙ v :=
            (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hvx)
              (by rw [finrank_span_singleton hv0, finrank_submodule])).symm
          have hy1 : (ι0 y).submodule = K ∙ v :=
            (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hvy)
              (by rw [finrank_span_singleton hv0, finrank_submodule])).symm
          exact hne_ι (Projectivization.submodule_injective (hx1.trans hy1.symm))
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (ι0 x).submodule (ι0 y).submodule
        rw [hinf, finrank_bot, add_zero, finrank_submodule, finrank_submodule] at hmod
        exact hmod
      let L_xy : KSubspace K d 2 := ⟨(ι0 x).submodule ⊔ (ι0 y).submodule, hdim_xy⟩
      let l_xy : List (Fin M0) := (List.finRange M0).filter fun w => decide ((ι0 w).rep ∈ L_xy.1)
      have hl_mem : ∀ w : Fin M0, w ∈ l_xy ↔ (ι0 w).rep ∈ L_xy.1 := fun w => by
        simp [l_xy]
      have hl_canon : l_xy = canonFinList l_xy := by
        unfold canonFinList
        change List.filter _ (List.finRange M0) = _
        congr 1; funext w; simp [hl_mem]
      have hl_in : l_xy ∈ lines0 := (hline0 l_xy).2 ⟨L_xy, hl_canon, hl_mem⟩
      have hx_l : x ∈ l_xy := (hl_mem x).2 (Submodule.mem_sup_left
        (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _))
      have hy_l : y ∈ l_xy := (hl_mem y).2 (Submodule.mem_sup_right
        (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _))
      have hfilt_eq : lines0.filter (fun l => decide (x ∈ l) && decide (y ∈ l)) = [l_xy] := by
        have hnd_f : (lines0.filter fun l => decide (x ∈ l) && decide (y ∈ l)).Nodup := hnd0.filter _
        have hmem_f : ∀ l, l ∈ lines0.filter (fun l => decide (x ∈ l) && decide (y ∈ l)) ↔ l = l_xy := by
          intro l
          simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hl0, hxl, hyl⟩
            obtain ⟨L, hlc, hLm⟩ := (hline0 l).1 hl0
            have hle : L_xy.1 ≤ L.1 := sup_le
              (by rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]; exact (hLm x).1 hxl)
              (by rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]; exact (hLm y).1 hyl)
            have hLeq : L_xy.1 = L.1 := Submodule.eq_of_le_of_finrank_eq hle (by rw [L_xy.2, L.2])
            rw [hlc, hl_canon]; apply (f2L_canonFinList_eq_iff l l_xy).2
            intro w; rw [hLm w, hl_mem w, hLeq]
          · rintro rfl; exact ⟨hl_in, hx_l, hy_l⟩
        cases hf : lines0.filter (fun l => decide (x ∈ l) && decide (y ∈ l)) with
        | nil => exact absurd ((hmem_f l_xy).2 rfl) (by rw [hf]; simp)
        | cons l1 ls =>
          have h1 : l1 = l_xy := (hmem_f l1).1 (by rw [hf]; exact List.mem_cons_self)
          subst h1
          cases ls with
          | nil => rfl
          | cons l2 ls' =>
            exfalso
            have h2 : l2 = l_xy := (hmem_f l2).1 (by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            rw [hf, List.nodup_cons] at hnd_f
            exact hnd_f.1 (h2 ▸ List.mem_cons_self)
      show grassLineB lines0 x y z = true ↔ OnLine (ι0 x) (ι0 y) (ι0 z)
      unfold grassLineB
      simp only [beq_eq_false_iff_ne.2 hxy, Bool.false_eq_true, ↓reduceIte, hfilt_eq,
        decide_eq_true_eq, hl_mem z]
      rw [OnLine, Projectivization.submodule_eq (ι0 z), Submodule.span_singleton_le_iff_mem]
    obtain ⟨S, hbp, hvp⟩ := buildProjSpaceData?_complete he hd9 hMn ι0 hlb_iso
    have hSqd : S.q = q ∧ S.d = d := by
      have hbp' := hbp
      unfold buildProjSpaceData? at hbp'
      have hM0_ne : M0 ≠ 0 := by omega
      rw [dite_eq_right hM0_ne, dite_eq_left hd9, dite_eq_left hq2] at hbp'
      dsimp only at hbp'
      split_ifs at hbp'
      injection hbp' with hS_eq
      subst hS_eq; exact ⟨rfl, rfl⟩
    obtain ⟨hSq, hSd⟩ := hSqd
    rw [hbp]
    dsimp only
    have hScond : verifyProjSpaceB f.natDegree M0 (grassLineB lines0) S = true ∧ S.q = q ∧ S.d = d :=
      ⟨hvp, hSq, hSd⟩
    rw [dite_eq_left hScond]
    -- Step 4: `isInjectiveSubsetsB` and `IsSubsetFamily`.
    have hmem_psi : ∀ (v : Fin N) (x : Fin M0), x ∈ f2LInc psi0 v ↔ (ι0 x).rep ∈ (φ v).1 := fun v x => by
      simp only [f2LInc, f2L_canonFinList_mem, hpsi0]
    have hB_mem : ∀ (x : Fin M0) (v : Fin N), v ∈ (f2LBpts psi0 x).toFinset ↔ (ι0 x).rep ∈ (φ v).1 := fun x v => by
      simp only [List.mem_toFinset, f2LBpts, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, hpsi0]
    have hB_inj : Function.Injective fun x : Fin M0 => (f2LBpts psi0 x).toFinset := by
      intro x₁ x₂ heq
      dsimp only at heq
      by_contra hne
      obtain ⟨W, hW1, hW2⟩ := exists_kSubspace_mem_notMem (k := k) (by omega) (by omega)
        (p := ι0 x₁) (q := ι0 x₂) (fun h => hne (ι0.injective h))
      have h1 : φ.symm W ∈ (f2LBpts psi0 x₁).toFinset := by rw [hB_mem, φ.apply_symm_apply]; exact hW1
      rw [heq, hB_mem, φ.apply_symm_apply] at h1
      exact hW2 h1
    have hinjB : isInjectiveSubsetsB (f2LBpts psi0) = true := (isInjectiveSubsetsB_iff _).2 hB_inj
    simp only [hinjB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
    have hB_fam : IsSubsetFamily (GalLab f ℓ) (f2LBpts psi0) := by
      refine ⟨hB_inj, fun π hπ x => ?_⟩
      obtain ⟨σ_P, hσ_P⟩ := hle_Aut ⟨π, hπ, rfl⟩
      let g_M : Perm (Fin M0) := permCongr ι0.symm σ_P.1
      refine ⟨g_M x, ?_⟩
      ext v
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, hB_mem]
      have hg' : ι0 (g_M x) = σ_P.1 (ι0 x) := by simp [g_M, permCongr]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hφ : φ (π u) = kSubActHom K d k σ_P (φ u) := by
          have := Equiv.congr_fun hσ_P (φ u); simpa [permCongr] using this.symm
        rw [hφ, mem_kSubActHom_pt_iff (by omega), hg']; simpa using hu
      · intro hv
        refine ⟨π⁻¹ v, ?_, by simp⟩
        have hφ : φ v = kSubActHom K d k σ_P (φ (π⁻¹ v)) := by
          have := Equiv.congr_fun hσ_P (φ (π⁻¹ v)); simpa [permCongr] using this.symm
        rw [hφ, mem_kSubActHom_pt_iff (by omega), hg'] at hv; simpa using hv
    have hperm_eq : ∀ (π : Perm (Fin N)) (hπ : π ∈ GalLab f ℓ) (σ_P : PGammaL K V),
        permCongr φ π = kSubActHom K d k σ_P →
        permOnSubsetFamily (f2LBpts psi0) π = permCongr ι0.symm σ_P.1 := by
      intro π hπ σ_P hσ_P
      apply Equiv.ext; intro x
      apply hB_fam.1
      dsimp only
      rw [← permOnSubsetFamily_apply hB_fam hπ x]
      ext v
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, hB_mem]
      have hg' : ι0 (permCongr ι0.symm σ_P.1 x) = σ_P.1 (ι0 x) := by simp [permCongr]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hφ : φ (π u) = kSubActHom K d k σ_P (φ u) := by
          have := Equiv.congr_fun hσ_P (φ u); simpa [permCongr] using this
        rw [hφ, mem_kSubActHom_pt_iff (by omega), hg']; simpa using hu
      · intro hv
        refine ⟨π⁻¹ v, ?_, by simp⟩
        have hφ : φ v = kSubActHom K d k σ_P (φ (π⁻¹ v)) := by
          have := Equiv.congr_fun hσ_P (φ (π⁻¹ v)); simpa [permCongr] using this
        rw [hφ, mem_kSubActHom_pt_iff (by omega), hg'] at hv; simpa using hv
    -- Step 5: `subsetFamilyResolventP` succeeds, `h_pts` is irreducible of degree `M0`,
    -- and every symmetrized orbital of `(h_pts, b_pts)` is connected (Higman).
    obtain ⟨h_pts, b_pts, hresPts⟩ := subsetFamilyResolventP_complete hO hg M0 (f2LBpts psi0) hB_fam
    rw [hresPts]
    dsimp only
    obtain ⟨c, hv_slp, hH_prod, hHm, _, hdeg, hLab, hGal_H⟩ :=
      subsetFamilyResolventP_galois_hom hO hg M0 (f2LBpts psi0) hB_fam hresPts
    let ℓ_M : Labelling h_pts := labelOfProd hv_slp hH_prod
    let eTot : Fin h_pts.natDegree ≃ ℙ K V := (finCongr hdeg).trans ι0
    have hPSL_le_pts : PSL K V ≤ (GalLab h_pts ℓ_M).map (permCongrHom eTot).toMonoidHom := by
      let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      intro g_P hg_psl
      let σ_P : PGammaL K V := ⟨g_P, PSL_le_PGammaL hg_psl⟩
      have hmem : kSubActHom K d k σ_P ∈ (GalLab f ℓ).map (permCongrHom φ).toMonoidHom :=
        hPSL_le ⟨σ_P, hg_psl, rfl⟩
      obtain ⟨π, hπ, hπeq⟩ := hmem
      have hp := hperm_eq π hπ σ_P hπeq
      let τ : Perm (Fin h_pts.natDegree) :=
        permCongr (finCongr (natDegree_of_prod hH_prod)).symm (permOnSubsetFamily (f2LBpts psi0) π)
      have hτ_mem : τ ∈ GalLab h_pts ℓ_M := (hGal_H τ).2 ⟨π, hπ, rfl⟩
      refine ⟨τ, hτ_mem, ?_⟩
      apply Equiv.ext; intro p
      change ι0 (finCongr hdeg (τ ((finCongr hdeg).symm (ι0.symm p)))) = g_P p
      simp only [τ, permCongr_apply, Equiv.symm_symm]
      have hfin : (finCongr hdeg) ((finCongr (natDegree_of_prod hH_prod)).symm
          (permOnSubsetFamily (f2LBpts psi0) π
            ((finCongr (natDegree_of_prod hH_prod)) ((finCongr hdeg).symm (ι0.symm p))))) =
          permOnSubsetFamily (f2LBpts psi0) π (ι0.symm p) := by
        have : finCongr hdeg = finCongr (natDegree_of_prod hH_prod) := rfl
        rw [this]; simp
      rw [hfin, hp]; simp [permCongr, σ_P]
    have hprim_PG : IsPreprimitive ((GalLab h_pts ℓ_M).map (permCongrHom eTot).toMonoidHom) (ℙ K V) :=
      isPreprimitive_PG_of_PSL_le (by omega) hPSL_le_pts
    have htrans_pts : IsPretransitive (GalLab h_pts ℓ_M) (Fin h_pts.natDegree) := by
      refine ⟨fun i j => ?_⟩
      obtain ⟨⟨_, ⟨τ, hτ, rfl⟩⟩, hτeq⟩ := MulAction.exists_smul_eq
        ((GalLab h_pts ℓ_M).map (permCongrHom eTot).toMonoidHom) (eTot i) (eTot j)
      refine ⟨⟨τ, hτ⟩, eTot.injective ?_⟩
      have h' : permCongr eTot τ (eTot i) = eTot j := hτeq
      simpa [permCongr] using h'
    have hirr_M : Irreducible h_pts :=
      irreducible_of_transitive hv_slp hH_prod (by omega) fun i j => by
        obtain ⟨⟨τ, hτ⟩, h⟩ := htrans_pts.exists_smul_eq i j
        exact ⟨τ, hτ, h⟩
    have hgood_M : GoodInput h_pts b_pts ℓ_M := ⟨hHm, hirr_M, hLab⟩
    have hfac1 : (ansFactorQ O h_pts).length = 1 := factorQ_length_eq_one hO.lll hHm hirr_M
    have hprim_pts : IsPreprimitive (GalLab h_pts ℓ_M) (Fin h_pts.natDegree) := by
      refine ⟨fun {B} hB => ?_⟩
      let BP : Set (ℙ K V) := eTot '' B
      have hBP_block : MulAction.IsBlock ((GalLab h_pts ℓ_M).map (permCongrHom eTot).toMonoidHom) BP := by
        rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
        rintro ⟨_, ⟨τ, hτ, rfl⟩⟩ ⟨p, ⟨q, ⟨u, hu, rfl⟩, hpq⟩, ⟨v, hv, rfl⟩⟩
        let gτ : GalLab h_pts ℓ_M := ⟨τ, hτ⟩
        have hmeet : (gτ • B ∩ B).Nonempty := ⟨τ u, ⟨u, hu, rfl⟩, by
          have hpq' : permCongr eTot τ (eTot u) = eTot v := hpq
          have : eTot (τ u) = eTot v := by simpa [permCongr] using hpq'
          rwa [eTot.injective this]⟩
        have heq := (MulAction.isBlock_iff_smul_eq_of_nonempty.1 hB) hmeet
        ext w; constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          refine ⟨τ z, ?_, by change eTot (τ z) = permCongr eTot τ (eTot z); simp [permCongr]⟩
          rw [← heq]; exact ⟨z, hz, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          rw [← heq] at hz
          obtain ⟨u', hu', rfl⟩ := hz
          exact ⟨eTot u', ⟨u', hu', rfl⟩, by
            change permCongr eTot τ (eTot u') = eTot (τ u'); simp [permCongr]⟩
      rcases hprim_PG.isTrivialBlock_of_isBlock hBP_block with hsub | huniv
      · left; intro i hi j hj
        exact eTot.injective (hsub ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩)
      · right; rw [Set.eq_univ_iff_forall]; intro i
        have : eTot i ∈ BP := huniv ▸ Set.mem_univ _
        obtain ⟨j, hj, hji⟩ := this
        rwa [eTot.injective hji] at hj
    have hcomps : ((((symOrbitalGraphsP h_pts b_pts).run O).map fun Γ' =>
        (graphComponents Γ').length).all fun len => len == 1) = true := by
      rw [List.all_eq_true]
      intro len hlen
      obtain ⟨Γ', hΓ', rfl⟩ := List.mem_map.1 hlen
      rw [beq_iff_eq]
      exact (higman_preprimitive_iff hO hgood_M (by omega)).1 hprim_pts Γ' hΓ'
    simp only [Prog.run_bind, run_factorQP, hfac1, hdeg, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_mapM, run_numComponentsP, hcomps]
    -- Step 6: Both `sGensM` and `aGensM` lift cleanly along `f2LInc psi0`!
    obtain ⟨G⟩ := verifyProjSpaceB_geom hvp
    have : Fact S.p.Prime := G.hp
    have : NeZero M0 := ⟨by omega⟩
    let F := Geometry.gFrame lb (d - 3)
    have hF_t : Geometry.transvList lb F = Geometry.transvList lb (Geometry.gFrame lb (S.d - 3)) := by
      have h : ∀ d1 d2, d1 = d2 →
          Geometry.transvList lb (Geometry.gFrame lb (d1 - 3)) =
            Geometry.transvList lb (Geometry.gFrame lb (d2 - 3)) := fun _ _ h => by subst h; rfl
      exact h d S.d hSd.symm
    have hF_a : Geometry.gensA lb F = Geometry.gensA lb (Geometry.gFrame lb (S.d - 3)) := by
      have h : ∀ d1 d2, d1 = d2 →
          Geometry.gensA lb (Geometry.gFrame lb (d1 - 3)) =
            Geometry.gensA lb (Geometry.gFrame lb (d2 - 3)) := fun _ _ h => by subst h; rfl
      exact h d S.d hSd.symm
    have hgens_eq := projGeom_gens_eq G
    have hvs := verifyGrassB_sound G_comp hvb
    have hinc_inj : Function.Injective (f2LInc psi0) := hvs.2.2.2.2.2.2.2.2.1
    have hv_grass' : verifyGrassB G_comp S.q M0 lines0 psi0 = some (S.d, k) := by rw [hSq, hSd]; exact hvb
    obtain ⟨φ_K, hmem_K, _, _⟩ := kSubEquiv_of_verifyGrass G hv_grass'
    have hinc_canon : ∀ v, f2LInc psi0 v = canonFinList (f2LInc psi0 v) := fun v => by
      dsimp only [f2LInc]; rw [f2L_canonFinList_eq_iff]; intro x; exact (f2L_canonFinList_mem _ x).symm
    have hlift_of_PG : ∀ g ∈ tr G.ι.symm (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)),
        (f2LLiftPerm? (f2LInc psi0) g).isNone = false := by
      rintro _ ⟨π₁, hπ₁, rfl⟩
      let π_P : PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e) := ⟨π₁, hπ₁⟩
      let σ : Perm (Fin N) := permCongr φ_K.symm (kSubActHom (GaloisField S.p S.e) S.d k π_P)
      have hact : ∀ v : Fin N, f2LInc psi0 (σ v) = canonFinList ((f2LInc psi0 v).map (permCongr G.ι.symm π₁)) := by
        intro v
        rw [hinc_canon (σ v), f2L_canonFinList_eq_iff]
        intro x
        simp only [f2LInc, hmem_K, List.mem_map]
        have hφ : φ_K (σ v) = kSubActHom (GaloisField S.p S.e) S.d k π_P (φ_K v) := by simp [σ, permCongr]
        rw [hφ, mem_kSubActHom_pt_iff (by rw [hSd]; omega)]
        constructor
        · intro hx; exact ⟨G.ι.symm (π₁⁻¹ (G.ι x)), by simpa using hx, by simp [permCongr]⟩
        · rintro ⟨y, hy, rfl⟩; simpa [permCongr, π_P] using hy
      change (f2LLiftPerm? (f2LInc psi0) (permCongr G.ι.symm π₁)).isNone = false
      rw [f2LLiftPerm?_complete hinc_inj hact]; rfl
    have hnoS : (((simsReduceP (Geometry.transvList lb F)).run O).map (f2LLiftPerm? (f2LInc psi0))).any
        Option.isNone = false := by
      rw [Bool.eq_false_iff]; intro htrue
      obtain ⟨o, ho, his⟩ := List.any_eq_true.1 htrue
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ho
      have hgP : g ∈ tr G.ι.symm (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) := by
        have hg1 : g ∈ genGroup ((simsReduceP (Geometry.transvList lb F)).run O) := Subgroup.subset_closure hg
        rw [(simsReduceP_spec O _).1, hF_t, hgens_eq.1] at hg1
        obtain ⟨π, hπ, rfl⟩ := hg1
        let _ : Nontrivial (Fin S.d → GaloisField S.p S.e) :=
          ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by rw [hSd]; omega⟩)⟩⟩
        exact ⟨π, PSL_le_PGammaL hπ, rfl⟩
      rw [hlift_of_PG g hgP] at his; exact Bool.false_ne_true his
    have hnoA : (((simsReduceP (Geometry.gensA lb F)).run O).map (f2LLiftPerm? (f2LInc psi0))).any
        Option.isNone = false := by
      rw [Bool.eq_false_iff]; intro htrue
      obtain ⟨o, ho, his⟩ := List.any_eq_true.1 htrue
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ho
      have hgP : g ∈ tr G.ι.symm (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) := by
        have hg1 : g ∈ genGroup ((simsReduceP (Geometry.gensA lb F)).run O) := Subgroup.subset_closure hg
        rw [(simsReduceP_spec O _).1, hF_a, hgens_eq.2] at hg1
        exact hg1
      rw [hlift_of_PG g hgP] at his; exact Bool.false_ne_true his
    dsimp only [F, lb] at hnoS hnoA
    simp only [hnoS, hnoA, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Prog.run_pure']
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  exact ⟨Γ, hΓ_mem, htry_ne⟩

theorem f2LRecogP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (hf2l : IsF2LKSpace f ℓ) :
    ∃ mdl, (f2LRecogP f a).run O = some mdl := by
  obtain ⟨p, e, d, k, hp, he, hd9, hk2, hdk, φ, hPSL_le, hle_Aut⟩ :=
    f2l_params_ge9_of_card_gt_pow8 hf2l hbig
  obtain ⟨Γ, hΓ_mem, mdl, hmdl, _, _, _⟩ :=
    f2LRecogP_complete_witness hO hg hp he hd9 hk2 hdk φ hPSL_le hle_Aut
  simp only [f2LRecogP, Prog.run_bind]
  exact firstSomeM_isSome hΓ_mem hmdl

/-! ## 4. Polynomial cost and output size bound for `f2LRecogP` -/

private lemma natDegree_le_inSize (f : ℤ[X]) (a : List (ℚ × ℚ)) : f.natDegree ≤ inSize f a := by
  have h1 : f.natDegree + 1 ≤ polySize f := by
    unfold polySize
    calc f.natDegree + 1 = ∑ _i ∈ Finset.range (f.natDegree + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) :=
          Finset.sum_le_sum fun i _ => by simp [bitLen]
  have h2 : polySize f ≤ inSize f a := Nat.le_add_right _ _
  omega

/-- **Polynomial oracle cost and output-size bound for `f2LRecogP`**:
both `(f2LRecogP f a).cost O` and the output resolvent size `inSize mdl.h_pts mdl.b_pts` are
bounded by `K * (inSize f a + 2) ^ K`. -/
theorem f2LRecogP_cost_full {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (f2LRecogP f a).cost O ≤ K * (inSize f a + 2) ^ K ∧
      (∀ mdl, (f2LRecogP f a).run O = some mdl →
        inSize mdl.h_pts mdl.b_pts ≤ K * (inSize f a + 2) ^ K) ∧
      (∀ Γ : GraphData, (tryF2LGraphP f a Γ).cost O ≤ K * (inSize f a + 2) ^ K ∧
        ∀ mdl, (tryF2LGraphP f a Γ).run O = some mdl →
          inSize mdl.h_pts mdl.b_pts ≤ K * (inSize f a + 2) ^ K) := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Korb, hKorb⟩ := symOrbitalGraphsP_cost hO hA
  obtain ⟨KorbSz, hKorbSz⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨Kalg, hKalg⟩ := algorithmGP_cost hO
  obtain ⟨Ksub, hKsub⟩ := subsetFamilyResolventP_cost hO hA
  obtain ⟨Kcomp, hKcomp⟩ := graphComponentsP_cost hO
  obtain ⟨Ksims, hKsims⟩ := cost_simsReduceP hO
  -- First build a uniform polynomial bound on `tryF2LGraphP f a Γ` whenever `Γ.N = f.natDegree`
  -- (and `0` otherwise).
  let Sfn : ℕ → ℕ := fun X => Ksub * (3 * X + 2) ^ Ksub
  let Xpts : ℕ → ℕ := fun X => X ^ 2 + Sfn X
  let Npts : ℕ → ℕ := fun X => KorbSz * (Xpts X + 2) ^ KorbSz
  let Tfn : ℕ → ℕ := fun X =>
    Kalg * (X + 2) ^ Kalg +
    Sfn X +
    K₀ * (Sfn X + 2) ^ K₀ +
    Korb * (Xpts X + 2) ^ Korb +
    Npts X * (Kcomp * (X + 2) ^ Kcomp) +
    Ksims * (X + X ^ 3 + 2) ^ Ksims +
    Ksims * (X + X ^ 3 + X + 1 + 2) ^ Ksims +
    (2 * X ^ 2 * (X ^ 3 + 1) + X ^ 4 + 1) * (K₀ * 3 ^ K₀)
  let Ntop : ℕ → ℕ := fun X => KorbSz * (X ^ 2 + X + 2) ^ KorbSz
  let Gtot : ℕ → ℕ := fun X => Korb * (X ^ 2 + X + 2) ^ Korb + Ntop X * Tfn X + Tfn X + Sfn X
  have hSfn : PolyB Sfn := polyB_mul (polyB_const Ksub)
    (polyB_pow (polyB_add (polyB_mul (polyB_const 3) polyB_id) (polyB_const 2)) Ksub)
  have hXpts : PolyB Xpts := polyB_add (polyB_pow polyB_id 2) hSfn
  have hNpts : PolyB Npts := polyB_mul (polyB_const KorbSz)
    (polyB_pow (polyB_add hXpts (polyB_const 2)) KorbSz)
  have hTfn : PolyB Tfn := by
    refine polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add ?_ hSfn) ?_) ?_) ?_) ?_) ?_) ?_
    · exact polyB_mul (polyB_const Kalg) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kalg)
    · exact polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hSfn (polyB_const 2)) K₀)
    · exact polyB_mul (polyB_const Korb) (polyB_pow (polyB_add hXpts (polyB_const 2)) Korb)
    · exact polyB_mul hNpts (polyB_mul (polyB_const Kcomp) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kcomp))
    · exact polyB_mul (polyB_const Ksims)
        (polyB_pow (polyB_add (polyB_add polyB_id (polyB_pow polyB_id 3)) (polyB_const 2)) Ksims)
    · exact polyB_mul (polyB_const Ksims)
        (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id (polyB_pow polyB_id 3)) polyB_id)
          (polyB_const 1)) (polyB_const 2)) Ksims)
    · exact polyB_mul
        (polyB_add (polyB_add (polyB_mul (polyB_mul (polyB_const 2) (polyB_pow polyB_id 2))
          (polyB_add (polyB_pow polyB_id 3) (polyB_const 1))) (polyB_pow polyB_id 4)) (polyB_const 1))
        (polyB_const _)
  have hNtop : PolyB Ntop := polyB_mul (polyB_const KorbSz)
    (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) KorbSz)
  have hGtot : PolyB Gtot := polyB_add (polyB_add (polyB_add
    (polyB_mul (polyB_const Korb) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Korb))
    (polyB_mul hNtop hTfn)) hTfn) hSfn
  obtain ⟨K, hK⟩ := hGtot
  refine ⟨K, fun f a => ?_⟩
  set X := inSize f a
  have hdegX : f.natDegree ≤ X := natDegree_le_inSize f a
  have htry_bound : ∀ Γ : GraphData,
      (tryF2LGraphP f a Γ).cost O ≤ Tfn X ∧
      ∀ mdl, (tryF2LGraphP f a Γ).run O = some mdl → inSize mdl.h_pts mdl.b_pts ≤ Sfn X := by
    intro Γ
    rcases Γ with ⟨N, adj⟩
    unfold tryF2LGraphP
    dsimp only
    by_cases hN : N = f.natDegree
    · subst hN
      rw [dite_eq_left rfl, Prog.cost_bind, Prog.run_bind]
      have hc_alg : (algorithmGP ⟨f.natDegree, adj⟩).cost O ≤ Kalg * (X + 2) ^ Kalg :=
        (hKalg ⟨f.natDegree, adj⟩).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by show f.natDegree + 2 ≤ X + 2; omega) _))
      cases halg : (algorithmGP ⟨f.natDegree, adj⟩).run O with
      | none =>
        refine ⟨?_, fun mdl h => by simp [Prog.run_pure'] at h⟩
        simp only [Prog.cost_pure', add_zero]
        exact hc_alg.trans (by simp only [Tfn]; omega)
      | some res =>
        dsimp only
        by_cases hpar : 9 ≤ res.d ∧ 2 ≤ res.k ∧ 2 * res.k < res.d ∧ 4 ≤ res.numPts ∧
            res.d ≤ res.numPts ∧ res.numPts ≤ f.natDegree
        · rw [dite_eq_left hpar]
          obtain ⟨hd9, hk2, hdk, hM4, hdM, hMn⟩ := hpar
          cases hbp : buildProjSpaceData? res.q res.d (grassLineB res.lines) with
          | none =>
            refine ⟨?_, fun mdl h => by simp [Prog.run_pure'] at h⟩
            simp only [Prog.cost_pure', add_zero]
            exact hc_alg.trans (by simp only [Tfn]; omega)
          | some S =>
            dsimp only
            by_cases hS : verifyProjSpaceB f.natDegree res.numPts (grassLineB res.lines) S = true ∧
                S.q = res.q ∧ S.d = res.d
            · rw [dite_eq_left hS]
              by_cases hinjB : isInjectiveSubsetsB (f2LBpts res.psiTop) = true
              · simp only [hinjB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind, Prog.run_bind]
                obtain ⟨hsz_sub, hc_sub⟩ := hKsub f a res.numPts (f2LBpts res.psiTop)
                have hMX : res.numPts ≤ X := hMn.trans hdegX
                have hc_sub' : (subsetFamilyResolventP f a res.numPts (f2LBpts res.psiTop)).cost O ≤ Sfn X :=
                  hc_sub.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
                cases hresPts : (subsetFamilyResolventP f a res.numPts (f2LBpts res.psiTop)).run O with
                | none =>
                  refine ⟨?_, fun mdl h => by simp [Prog.run_pure'] at h⟩
                  simp only [Prog.cost_pure', add_zero]
                  exact (Nat.add_le_add hc_alg hc_sub').trans (by simp only [Tfn]; omega)
                | some hb =>
                  rcases hb with ⟨h_pts, b_pts⟩
                  dsimp only
                  have hsz_pts : inSize h_pts b_pts ≤ Sfn X :=
                    (hsz_sub h_pts b_pts hresPts).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
                  have hps_pts : polySize h_pts ≤ Sfn X := (Nat.le_add_right _ _).trans hsz_pts
                  rw [Prog.cost_bind, Prog.run_bind, run_factorQP]
                  have hc_fac : (Core.factorQP h_pts).cost O ≤ K₀ * (Sfn X + 2) ^ K₀ := by
                    change O.cost (.factorQ h_pts) ≤ _
                    exact (hK₀ (.factorQ h_pts)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
                      (by show polySize h_pts + 2 ≤ Sfn X + 2; omega) _))
                  by_cases hfac_deg : ((ansFactorQ O h_pts).length == 1 && h_pts.natDegree == res.numPts) = true
                  · simp only [hfac_deg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind, Prog.run_bind]
                    have hdeg_pts : h_pts.natDegree = res.numPts := by
                      simp only [Bool.and_eq_true, beq_iff_eq] at hfac_deg; exact hfac_deg.2
                    have hc_orbPts : (symOrbitalGraphsP h_pts b_pts).cost O ≤ Korb * (Xpts X + 2) ^ Korb := by
                      refine (hKorb h_pts b_pts).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
                      have hsq : h_pts.natDegree ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
                      simp only [Xpts]; omega
                    set orbsPts := (symOrbitalGraphsP h_pts b_pts).run O
                    have horbs_len : orbsPts.length ≤ Npts X := by
                      have hdef : orbsPts = (((tupleOrbFastP h_pts b_pts 2).run O).filterMap List.head?).map
                          (symOrbitalGraph ((tupleOrbFastP h_pts b_pts 2).run O)) := by
                        simp only [orbsPts, symOrbitalGraphsP, Prog.run_bind, Prog.run_pure']
                      rw [hdef, List.length_map]
                      refine (length_filterMap_head_le_sum _).trans ((hKorbSz h_pts b_pts).trans ?_)
                      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
                      have hsq : h_pts.natDegree ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
                      simp only [Xpts]; omega
                    have horbs_N : ∀ Γ' ∈ orbsPts, Γ'.N = res.numPts := fun Γ' hΓ' => by
                      have hdef : orbsPts = (((tupleOrbFastP h_pts b_pts 2).run O).filterMap List.head?).map
                          (symOrbitalGraph ((tupleOrbFastP h_pts b_pts 2).run O)) := by
                        simp only [orbsPts, symOrbitalGraphsP, Prog.run_bind, Prog.run_pure']
                      rw [hdef] at hΓ'
                      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hΓ'
                      exact hdeg_pts
                    have hc_comps : (orbsPts.mapM numComponentsP).cost O ≤
                        Npts X * (Kcomp * (X + 2) ^ Kcomp) := by
                      refine (Prog.cost_mapM_le O numComponentsP orbsPts (c := Kcomp * (X + 2) ^ Kcomp)
                        fun Γ' hΓ' => ?_).trans (Nat.mul_le_mul_right _ horbs_len)
                      rw [cost_numComponentsP]
                      exact (hKcomp Γ').trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [horbs_N Γ' hΓ']; omega) _))
                    by_cases hcomps : ((orbsPts.map fun Γ' =>
                        (graphComponents Γ').length).all fun len => len == 1) = true
                    · simp only [Prog.run_mapM, run_numComponentsP, hcomps, Bool.not_true,
                        Bool.false_eq_true, ↓reduceIte, Prog.cost_bind, Prog.run_bind]
                      have : NeZero res.numPts := ⟨by omega⟩
                      let lb := grassLineB res.lines
                      let F := Geometry.gFrame lb (res.d - 3)
                      have hdk3 : (res.d - 3) + 3 = res.d := by omega
                      have hlen_tg := length_transvList_and_gensA_le lb F
                      rw [hdk3] at hlen_tg
                      have hddM : res.d * res.d * res.numPts ≤ X ^ 3 := by
                        have hdX : res.d ≤ X := hdM.trans hMX
                        calc res.d * res.d * res.numPts ≤ X * X * X :=
                              Nat.mul_le_mul (Nat.mul_le_mul hdX hdX) hMX
                          _ = X ^ 3 := by ring
                      have hc_sM : (simsReduceP (Geometry.transvList lb F)).cost O ≤
                          Ksims * (X + X ^ 3 + 2) ^ Ksims :=
                        (hKsims res.numPts _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
                      have hc_aM : (simsReduceP (Geometry.gensA lb F)).cost O ≤
                          Ksims * (X + X ^ 3 + X + 1 + 2) ^ Ksims :=
                        (hKsims res.numPts _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
                      set sGensM := (simsReduceP (Geometry.transvList lb F)).run O
                      set aGensM := (simsReduceP (Geometry.gensA lb F)).run O
                      have hs_len : sGensM.length ≤ X ^ 2 :=
                        (simsReduceP_spec O _).2.trans (by rw [sq]; exact Nat.mul_le_mul hMX hMX)
                      have ha_len : aGensM.length ≤ X ^ 2 :=
                        (simsReduceP_spec O _).2.trans (by rw [sq]; exact Nat.mul_le_mul hMX hMX)
                      have hc_stp : (stepsP ((sGensM.length + aGensM.length) * (f.natDegree ^ 2 * res.numPts + 1) +
                          res.numPts ^ 4 + 1)).cost O ≤
                          (2 * X ^ 2 * (X ^ 3 + 1) + X ^ 4 + 1) * (K₀ * 3 ^ K₀) := by
                        refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
                        have h1 : sGensM.length + aGensM.length ≤ 2 * X ^ 2 := by omega
                        have h2 : f.natDegree ^ 2 * res.numPts ≤ X ^ 3 := by
                          calc f.natDegree ^ 2 * res.numPts ≤ X ^ 2 * X :=
                                Nat.mul_le_mul (Nat.pow_le_pow_left hdegX 2) hMX
                            _ = X ^ 3 := by ring
                        have h3 : res.numPts ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hMX 4
                        have h4 := Nat.mul_le_mul h1 (Nat.add_le_add_right h2 1)
                        omega
                      have hc_tail : ∀ (b : Bool) (m : F2LModel f.natDegree),
                          (if b then (pure none : GProg (Option (F2LModel f.natDegree)))
                           else pure (some m)).cost O = 0 := fun b m => by split_ifs <;> simp
                      refine ⟨?_, ?_⟩
                      · rw [hc_tail, add_zero]
                        have := Nat.add_le_add hc_alg (Nat.add_le_add hc_sub' (Nat.add_le_add hc_fac
                          (Nat.add_le_add hc_orbPts (Nat.add_le_add hc_comps
                            (Nat.add_le_add hc_sM (Nat.add_le_add hc_aM hc_stp))))))
                        exact this.trans (by simp only [Tfn]; omega)
                      · intro mdl hmdl
                        split_ifs at hmdl
                        · simp [Prog.run_pure'] at hmdl
                        · simp only [Prog.run_pure', Option.some.injEq] at hmdl
                          subst hmdl; exact hsz_pts
                    · simp only [Prog.run_mapM, run_numComponentsP, hcomps, Bool.not_false, ↓reduceIte,
                        Prog.cost_pure', add_zero]
                      refine ⟨?_, fun mdl h => by simp [Prog.run_pure'] at h⟩
                      have := Nat.add_le_add hc_alg (Nat.add_le_add hc_sub'
                        (Nat.add_le_add hc_fac (Nat.add_le_add hc_orbPts hc_comps)))
                      exact this.trans (by simp only [Tfn]; omega)
                  · simp only [hfac_deg, Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]
                    refine ⟨?_, fun mdl h => by simp [Prog.run_pure'] at h⟩
                    have := Nat.add_le_add hc_alg (Nat.add_le_add hc_sub' hc_fac)
                    exact this.trans (by simp only [Tfn]; omega)
              · simp only [hinjB, Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]
                exact ⟨hc_alg.trans (by simp only [Tfn]; omega), fun mdl h => by simp [Prog.run_pure'] at h⟩
            · rw [dite_eq_right hS]
              simp only [Prog.cost_pure', add_zero]
              exact ⟨hc_alg.trans (by simp only [Tfn]; omega), fun mdl h => by simp [Prog.run_pure'] at h⟩
        · rw [dite_eq_right hpar]
          simp only [Prog.cost_pure', add_zero]
          exact ⟨hc_alg.trans (by simp only [Tfn]; omega), fun mdl h => by simp [Prog.run_pure'] at h⟩
    · rw [dite_eq_right hN]
      simp only [Prog.cost_pure']
      exact ⟨Nat.zero_le _, fun mdl h => by simp [Prog.run_pure'] at h⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [f2LRecogP, Prog.cost_bind]
    have hc1 : (symOrbitalGraphsP f a).cost O ≤ Korb * (X ^ 2 + X + 2) ^ Korb :=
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
      have := Nat.pow_le_pow_left hdegX 2
      omega
    have hc2 : (firstSomeM (tryF2LGraphP f a) Gs).cost O ≤ Ntop X * Tfn X :=
      (cost_firstSomeM_le O (tryF2LGraphP f a) Gs (c := Tfn X) fun Γ _ => (htry_bound Γ).1).trans
        (Nat.mul_le_mul_right _ hGs_len)
    exact (Nat.add_le_add hc1 hc2).trans ((by simp only [Gtot]; omega : _ ≤ Gtot X).trans (hK X))
  · intro mdl hrun
    simp only [f2LRecogP, Prog.run_bind] at hrun
    obtain ⟨Γ, _, hΓ_run⟩ := firstSomeM_eq_some hrun
    exact ((htry_bound Γ).2 mdl hΓ_run).trans ((by simp only [Gtot]; omega : Sfn X ≤ Gtot X).trans (hK X))
  · intro Γ
    refine ⟨(htry_bound Γ).1.trans ((by simp only [Gtot]; omega : Tfn X ≤ Gtot X).trans (hK X)),
      fun mdl hmdl => ((htry_bound Γ).2 mdl hmdl).trans ((by simp only [Gtot]; omega : Sfn X ≤ Gtot X).trans (hK X))⟩

theorem f2LRecogP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (f2LRecogP f a).cost O ≤ K * (inSize f a + 2) ^ K ∧
      ∀ mdl, (f2LRecogP f a).run O = some mdl →
        inSize mdl.h_pts mdl.b_pts ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := f2LRecogP_cost_full hO hA
  exact ⟨K, fun f a => ⟨(hK f a).1, (hK f a).2.1⟩⟩

end F2LRecogProofs

end GaloisGroups.E2E.Primitive

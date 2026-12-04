import Mathlib
import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarGeomSound
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Branch

/-!
# Unconditional Soundness of `g4RecogCandsP` and `g4RecogP`
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Sound`)

Defines `G4ModelValid f a ℓ mdl` and proves unconditionally (no `IsF2P_G4` assumption):
- `verifySingSpaceP_sound`: every model returned by `verifySingSpaceP` on a valid resolvent
  `(h_pts, b_pts)` satisfies `G4ModelValid`.
- `trySingCandP_sound`: every model returned by `trySingCandP` on a `GalLab f ℓ`-stable subset
  family `B_pts` satisfies `G4ModelValid`.
- `g4RecogCandsP_sound`: every model returned by `g4RecogCandsP f a` satisfies `G4ModelValid`.
- `g4RecogP_sound`: if `g4RecogP f a` returns `some mdl`, then `G4ModelValid f a ℓ mdl`.

ZERO `SymplecticTransvectionsGenerate` parameter; QRH-free certification via `PolarGeomSound`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4Sound

/-- Exact validity certificate for a recognized `G4Model` `mdl` of `(f, a, ℓ)`. -/
structure G4ModelValid (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f)
    (mdl : G4Model f.natDegree) : Prop where
  hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ)
  hB_fam : IsSubsetFamily (GalLab f ℓ) mdl.B_pts
  hinc_eq : mdl.inc = fun r => (List.finRange mdl.M).filter fun y => decide (r ∈ mdl.B_pts y)
  hlift_inj : ∀ π₁ ∈ GalLab f ℓ, ∀ π₂ ∈ GalLab f ℓ,
    permOnSubsetFamily mdl.B_pts π₁ = permOnSubsetFamily mdl.B_pts π₂ → π₁ = π₂
  hlift_ok : ∀ π ∈ GalLab f ℓ, liftPermViaInc? mdl.inc (permOnSubsetFamily mdl.B_pts π) = some π
  hgeom : Nonempty (VerifiedProjPolarGeom f.natDegree mdl.M mdl.perpS mdl.data)
  hdeg : mdl.h_pts.natDegree = mdl.M
  hres : ∃ (ℓ_M : Labelling mdl.h_pts),
    GoodInput mdl.h_pts mdl.b_pts ℓ_M ∧
    (∀ σ : Perm (Fin mdl.h_pts.natDegree), σ ∈ GalLab mdl.h_pts ℓ_M ↔
      ∃ π ∈ GalLab f ℓ, σ = Equiv.permCongr (finCongr hdeg).symm (permOnSubsetFamily mdl.B_pts π)) ∧
    IsPreprimitive (subsetFamilyHom ℓ hB_fam).range (Fin mdl.M) ∧
    (∀ π ∈ GalLab f ℓ, ∀ x y : Fin mdl.M,
      mdl.perpS (permOnSubsetFamily mdl.B_pts π x) (permOnSubsetFamily mdl.B_pts π y) = mdl.perpS x y)
  hcert : ∀ G : VerifiedProjPolarGeom f.natDegree mdl.M mdl.perpS mdl.data,
    haveI : Fact mdl.data.p.Prime := G.hp
    let K := GaloisField mdl.data.p mdl.data.e
    let V := Fin mdl.data.d → K
    let ρ : Fin mdl.data.q → K := fun x => G.eF ⟨x⟩
    ∃ H : Subgroup (Perm (ℙ K V)),
      Nat.card H = Nat.card (GalLab f ℓ) ∧
      (∀ π ∈ GalLab f ℓ, ∃ τ ∈ H, ∀ x : Fin mdl.M,
        τ (G.ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩) =
          G.ιPG ⟨(permOnSubsetFamily mdl.B_pts π x).1, Nat.lt_of_lt_of_le (permOnSubsetFamily mdl.B_pts π x).2 G.hMleN⟩) ∧
      (∀ τ ∈ H, ∃ π ∈ GalLab f ℓ, ∀ x : Fin mdl.M,
        τ (G.ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩) =
          G.ιPG ⟨(permOnSubsetFamily mdl.B_pts π x).1, Nat.lt_of_lt_of_le (permOnSubsetFamily mdl.B_pts π x).2 G.hMleN⟩) ∧
      match mdl.data.kind with
      | .sp =>
        let B := altFormOfMat ρ mdl.data.formMat
        PSp K V B ≤ H ∧ H ≤ PGammaSp K V B
      | .orth =>
        let Q := PhaseC_HA.quadFormOfMat ρ mdl.data.formMat
        POmega K V Q ≤ H ∧ H ≤ PGammaO K V Q
      | .su =>
        ∃ σ : K ≃+* K, σ.symm = σ ∧ σ ≠ RingEquiv.refl K ∧ (∀ x, σ (ρ x) = ρ (mdl.data.frob x)) ∧
          let B := PhaseC_HA.hermFormOfMat σ ρ mdl.data.formMat
          IsHermitianForm σ B ∧ PSU K V B ≤ H ∧ H ≤ PGammaU K V B

private theorem graphComponents_len_one_iff_g4 (Γ : GraphData) :
    (graphComponents Γ).length = 1 ↔ Γ.toGraph.Connected := by
  constructor
  · intro hlen
    obtain ⟨B, hB⟩ := List.length_eq_one_iff.1 hlen
    have hBmem : B ∈ graphComponents Γ := by rw [hB]; exact List.mem_cons_self
    obtain ⟨u₀, _⟩ := List.exists_mem_of_ne_nil B (graphComponents_nonempty Γ B hBmem)
    have : Nonempty (Fin Γ.N) := ⟨u₀⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨B₁, hB₁, hu⟩ := graphComponents_cover Γ u
    obtain ⟨B₂, hB₂, hv⟩ := graphComponents_cover Γ v
    rw [hB, List.mem_singleton] at hB₁ hB₂
    rw [hB₁] at hu; rw [hB₂] at hv
    exact (graphComponents_same_iff Γ u v).1 ⟨B, hBmem, hu, hv⟩
  · intro hconn
    obtain ⟨u₀⟩ := hconn.nonempty
    let z : Fin Γ.N := ⟨0, Fin.pos u₀⟩
    have hz : z ∈ compReps Γ := (mem_compReps_iff Γ z).2 fun j _ => Nat.zero_le j.1
    have huniq : ∀ i ∈ compReps Γ, i = z := fun i hi =>
      Fin.ext (Nat.le_zero.1 ((mem_compReps_iff Γ i).1 hi z (hconn.preconnected i z)))
    have hnodup : (compReps Γ).Nodup := (List.nodup_finRange Γ.N).filter _
    have hreps : compReps Γ = [z] := by
      cases hcr : compReps Γ with
      | nil => rw [hcr] at hz; cases hz
      | cons a l =>
        have ha : a = z := huniq a (hcr ▸ List.mem_cons_self)
        subst ha
        cases hl : l with
        | nil => rfl
        | cons b l' =>
          have hb : b = z := huniq b (hcr ▸ List.mem_cons_of_mem _ (hl ▸ List.mem_cons_self))
          rw [hcr, hl, hb] at hnodup
          exact absurd List.mem_cons_self (List.nodup_cons.1 hnodup).1
    rw [graphComponents_eq, hreps]; rfl

/-- Running `mapM` of `graphComponentsP (pairOrbGraph M ·)` equals mapping `graphComponents`. -/
theorem run_mapM_graphComponentsP (O : GOracle) (M : ℕ) (L : List (List (Fin 2 ↪ Fin M))) :
    Prog.run O (List.mapM (m := GProg) (β := List (List (Fin M)))
      (fun O₂ => graphComponentsP (pairOrbGraph M O₂)) L) =
      L.map fun O₂ => (graphComponents (pairOrbGraph M O₂) : List (List (Fin M))) := by
  let f : List (Fin 2 ↪ Fin M) → GProg (List (List (Fin M))) :=
    fun O₂ => graphComponentsP (pairOrbGraph M O₂)
  change (L.mapM f).run O = _
  rw [Prog.run_mapM]
  exact List.map_congr_left fun O₂ _ => run_graphComponentsP O (pairOrbGraph M O₂)

/-- Soundness of `verifySingSpaceP`: every model returned on a valid degree-`M` resolvent
`(h_pts, b_pts)` with `g4Cutoff n < |GalLab f ℓ|` satisfies `G4ModelValid`. -/
theorem verifySingSpaceP_sound (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ))
    {M : ℕ} {B_pts : Fin M → List (Fin f.natDegree)} (hB : IsSubsetFamily (GalLab f ℓ) B_pts)
    {h_pts : ℤ[X]} {b_pts : List (ℚ × ℚ)} {ℓ_M : Labelling h_pts}
    (hHm : h_pts.Monic) (hHs : (fQ h_pts).Separable) (hLab : LabelledBy (fQ h_pts) b_pts ℓ_M)
    (hdeg : h_pts.natDegree = M)
    (hGal_H : ∀ σ : Perm (Fin h_pts.natDegree), σ ∈ GalLab h_pts ℓ_M ↔
      ∃ π ∈ GalLab f ℓ, σ = Equiv.permCongr (finCongr hdeg).symm (permOnSubsetFamily B_pts π))
    {mdl : G4Model f.natDegree}
    (hmem : mdl ∈ (verifySingSpaceP f M B_pts h_pts b_pts).run O) :
    G4ModelValid f a ℓ mdl := by
  classical
  unfold verifySingSpaceP at hmem
  dsimp only at hmem
  by_cases hguard : (decide (4 ≤ M) && decide (M ≤ 6 * f.natDegree) && isIncInjectiveB B_pts) = true
  · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdeg, ↓reduceDIte,
      Prog.run_bind, Core.run_factorQP] at hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    obtain ⟨⟨hM4, hM6n⟩, hinc_b⟩ := hguard
    have hinc_nd := (isIncInjectiveB_iff_nodup B_pts).1 hinc_b
    by_cases hfac1 : (ansFactorQ O h_pts).length = 1
    · simp only [bne_iff_ne, ne_eq, hfac1, not_true_eq_false, ↓reduceIte, Prog.run_bind] at hmem
      -- Irreducibility of `h_pts` from `ansFactorQ O h_pts` having length 1!
      have hirr_H : Irreducible h_pts := by
        obtain ⟨hF1, hF2⟩ := hO.lll h_pts hHm
        obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 hfac1
        rw [hq] at hF1 hF2
        simp only [List.prod_singleton] at hF2
        have hq_mem : q ∈ [q] := List.mem_cons_self
        have hq_irr := (hF1 q hq_mem).2
        rw [← hF2]; exact hq_irr
      have hgood_H : GoodInput h_pts b_pts ℓ_M := ⟨hHm, hirr_H, hLab⟩
      let eH : Fin h_pts.natDegree ≃ Fin M := finCongr hdeg
      let castOrb (B : List (Fin 2 ↪ Fin h_pts.natDegree)) : List (Fin 2 ↪ Fin M) :=
        B.map fun ω =>
          ⟨fun i => ⟨(ω i).1, hdeg ▸ (ω i).2⟩, fun _i _j h =>
            ω.injective (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))⟩
      set orbs2_pts := (((tupleOrbFastP h_pts b_pts 2).run O).filter fun B => !B.isEmpty).map castOrb
      by_cases hemp : orbs2_pts.isEmpty = true
      · simp [orbs2_pts, hemp] at hmem
      · simp only [orbs2_pts, hemp, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hmem
        let gcs : List (List (List (Fin M))) := orbs2_pts.map fun O₂ =>
          (graphComponents (pairOrbGraph M O₂) : List (List (Fin M)))
        have hgc : Prog.run O (List.mapM (m := GProg) (β := List (List (Fin M)))
            (fun O₂ => graphComponentsP (pairOrbGraph M O₂)) orbs2_pts) = gcs :=
          run_mapM_graphComponentsP O M orbs2_pts
        rw [hgc] at hmem
        by_cases hall_conn : (gcs.all fun cs => cs.length == 1) = true
        · simp only [hall_conn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_pure',
            List.mem_flatMap, List.mem_filterMap] at hmem
          obtain ⟨O₂, hO₂_mem, D, -, hif⟩ := hmem
          by_cases hv : verifyProjPolarB f.natDegree M (fun x y => (x == y) || (pairOrbGraph M O₂).adj x y) D = true
          · simp only [hv, ↓reduceIte, Option.some.injEq] at hif
            subst hif
            let H_M : Subgroup (Perm (Fin M)) := (subsetFamilyHom ℓ hB).range
            -- Closedness of every `castOrb B` under `H_M`:
            have hcast_closed : ∀ B ∈ (tupleOrbFastP h_pts b_pts 2).run O, ∀ ω₁ ∈ castOrb B, ∀ ω₂ : Fin 2 ↪ Fin M,
                ω₂ ∈ castOrb B ↔ ∃ h ∈ H_M, ω₁.trans h.toEmbedding = ω₂ := by
              intro B hB_in ω₁ hω₁ ω₂
              obtain ⟨ω₁', hω₁'B, hω₁'_eq⟩ := List.mem_map.1 hω₁
              have h1' : ω₁' = ω₁.trans eH.symm.toEmbedding := by
                ext i; exact congrArg (fun g : Fin 2 ↪ Fin M => (g i).1) hω₁'_eq
              rw [h1'] at hω₁'B
              have hcl := tupleOrbFastP_block_closed hO hgood_H 2 B hB_in (ω₁.trans eH.symm.toEmbedding) hω₁'B
                (ω₂.trans eH.symm.toEmbedding)
              constructor
              · intro hω₂
                obtain ⟨ω₂', hω₂'B, hω₂'_eq⟩ := List.mem_map.1 hω₂
                have h2' : ω₂' = ω₂.trans eH.symm.toEmbedding := by
                  ext i; exact congrArg (fun g : Fin 2 ↪ Fin M => (g i).1) hω₂'_eq
                rw [h2'] at hω₂'B
                obtain ⟨σ, hσ, hσeq⟩ := hcl.1 hω₂'B
                obtain ⟨π, hπ, rfl⟩ := (hGal_H σ).1 hσ
                refine ⟨permOnSubsetFamily B_pts π, ⟨⟨π, hπ⟩, rfl⟩, ?_⟩
                ext i
                have hi := congrArg (fun g : Fin 2 ↪ Fin h_pts.natDegree => g i) hσeq
                exact congrArg Fin.val (by simpa [eH, Equiv.permCongr_apply] using congrArg eH hi)
              · rintro ⟨h, ⟨⟨π, hπ⟩, rfl⟩, rfl⟩
                let σ : Perm (Fin h_pts.natDegree) := Equiv.permCongr eH.symm (permOnSubsetFamily B_pts π)
                have hσ : σ ∈ GalLab h_pts ℓ_M := (hGal_H σ).2 ⟨π, hπ, rfl⟩
                have hσ_eq : (ω₁.trans eH.symm.toEmbedding).trans σ.toEmbedding =
                    (ω₁.trans (permOnSubsetFamily B_pts π).toEmbedding).trans eH.symm.toEmbedding := by
                  ext i; simp [σ, Equiv.permCongr_apply]
                exact List.mem_map.2 ⟨_, hcl.2 ⟨σ, hσ, hσ_eq⟩, by ext i; rfl⟩
            have hHM_trans : MulAction.IsPretransitive H_M (Fin M) := by
              have hH_trans := galPermGroup_isPretransitive (fQ h_pts) ℂ
                (irreducible_map_rat hHm.isPrimitive hirr_H) ℓ_M
              refine ⟨fun x y => ?_⟩
              obtain ⟨⟨σ, hσ⟩, hσxy⟩ := hH_trans.exists_smul_eq (eH.symm x) (eH.symm y)
              obtain ⟨π, hπ, rfl⟩ := (hGal_H σ).1 hσ
              refine ⟨⟨permOnSubsetFamily B_pts π, ⟨⟨π, hπ⟩, rfl⟩⟩, ?_⟩
              change permOnSubsetFamily B_pts π x = y
              exact eH.symm.injective (by simpa [eH, Equiv.permCongr_apply] using hσxy)
            have hHM_prim : IsPreprimitive H_M (Fin M) := by
              refine isPreprimitive_of_connected_pairOrbs (by omega) H_M hHM_trans ?_
              intro x y hxy w
              let ω : Fin 2 ↪ Fin M := ⟨![x, y], fun i j h => by
                fin_cases i <;> fin_cases j <;> try rfl
                · exact absurd h hxy
                · exact absurd h.symm hxy⟩
              obtain ⟨B, hB_in, hωB⟩ := (tupleOrbFastP_spec hO hgood_H 2).1 (ω.trans eH.symm.toEmbedding)
              have hB_ne : (!B.isEmpty) = true := by cases B with | nil => cases hωB | cons _ _ => rfl
              have hO_in : castOrb B ∈ orbs2_pts := List.mem_map.2 ⟨B, List.mem_filter.2 ⟨hB_in, hB_ne⟩, rfl⟩
              have hlen1 : (graphComponents (pairOrbGraph M (castOrb B))).length = 1 := by
                simp only [gcs, List.all_eq_true, beq_iff_eq] at hall_conn
                exact hall_conn _ (List.mem_map.2 ⟨castOrb B, hO_in, rfl⟩)
              have hconn := (graphComponents_len_one_iff_g4 _).1 hlen1
              have hω_in : ω ∈ castOrb B := List.mem_map.2 ⟨_, hωB, by ext i; rfl⟩
              have hwalk : ∀ {a b : Fin M}, (pairOrbGraph M (castOrb B)).toGraph.Walk a b →
                  Relation.ReflTransGen (fun u v => ∃ π ∈ H_M, (π x = u ∧ π y = v) ∨ (π x = v ∧ π y = u)) a b := by
                intro a b p; induction p with
                | nil => exact Relation.ReflTransGen.refl
                | @cons u v z hadj _ ih =>
                  refine Relation.ReflTransGen.head ?_ ih
                  have hadj' : (pairOrbGraph M (castOrb B)).adj u v = true := by
                    rcases hadj with ⟨-, h | h⟩
                    · exact h
                    · simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
                        Bool.or_eq_true, beq_iff_eq] at h ⊢
                      exact ⟨Ne.symm h.1, let ⟨ω', hω', hcases⟩ := h.2; ⟨ω', hω', hcases.symm⟩⟩
                  simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
                    Bool.or_eq_true, beq_iff_eq] at hadj'
                  obtain ⟨-, ω', hω'B, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hadj'
                  · obtain ⟨g, hgH, hg_eq⟩ := (hcast_closed B hB_in ω hω_in ω').1 hω'B
                    exact ⟨g, hgH, Or.inl ⟨(congrArg (fun k : Fin 2 ↪ Fin M => k 0) hg_eq).trans h0,
                      (congrArg (fun k : Fin 2 ↪ Fin M => k 1) hg_eq).trans h1⟩⟩
                  · obtain ⟨g, hgH, hg_eq⟩ := (hcast_closed B hB_in ω hω_in ω').1 hω'B
                    exact ⟨g, hgH, Or.inr ⟨(congrArg (fun k : Fin 2 ↪ Fin M => k 0) hg_eq).trans h0,
                      (congrArg (fun k : Fin 2 ↪ Fin M => k 1) hg_eq).trans h1⟩⟩
              obtain ⟨walk⟩ := hconn x w; exact hwalk walk
            -- `perpS` is `H_M`-invariant because `O₂ = castOrb B₀` is `H_M`-closed!
            obtain ⟨B₀, hB₀_f, rfl⟩ := List.mem_map.1 hO₂_mem
            obtain ⟨hB₀_in, hB₀_ne⟩ := List.mem_filter.1 hB₀_f
            have hperp_inv : ∀ h ∈ H_M, ∀ x y : Fin M,
                ((h x == h y) || (pairOrbGraph M (castOrb B₀)).adj (h x) (h y)) =
                ((x == y) || (pairOrbGraph M (castOrb B₀)).adj x y) := fun h hh x y => by
              apply Bool.eq_iff_iff.2
              simp only [Bool.or_eq_true, beq_iff_eq, pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq,
                List.any_eq_true]
              refine or_congr ⟨fun e => h.injective e, fun e => congrArg h e⟩
                (and_congr ⟨fun ne e => ne (congrArg h e), fun ne e => ne (h.injective e)⟩ ?_)
              constructor
              · rintro ⟨ω', hω', hc⟩
                refine ⟨ω'.trans h⁻¹.toEmbedding, ?_, ?_⟩
                · exact (hcast_closed B₀ hB₀_in ω' hω' _).2 ⟨h⁻¹, H_M.inv_mem hh, rfl⟩
                · rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
                  · left; exact ⟨by simp [h0], by simp [h1]⟩
                  · right; exact ⟨by simp [h0], by simp [h1]⟩
              · rintro ⟨ω', hω', hc⟩
                refine ⟨ω'.trans h.toEmbedding, (hcast_closed B₀ hB₀_in ω' hω' _).2 ⟨h, hh, rfl⟩, ?_⟩
                rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
                · left; exact ⟨by simp [h0], by simp [h1]⟩
                · right; exact ⟨by simp [h0], by simp [h1]⟩
            obtain ⟨hhom_inj, hlift_ok⟩ := liftPermViaInc?_spec hB hinc_nd
            have hcard_HM : Nat.card H_M = Nat.card (GalLab f ℓ) :=
              (Nat.card_congr (Equiv.ofBijective
                (fun g : GalLab f ℓ => (⟨permOnSubsetFamily B_pts g.1, ⟨g, rfl⟩⟩ : H_M))
                ⟨fun a b h => Subtype.ext (hhom_inj a.1 a.2 b.1 b.2 (congrArg Subtype.val h)),
                 fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩)).symm
            refine ⟨hbig, hB, rfl, hhom_inj, hlift_ok, verifyProjPolarB_geom hv, hdeg,
              ⟨ℓ_M, hgood_H, hGal_H, hHM_prim, fun π hπ => hperp_inv _ ⟨⟨π, hπ⟩, rfl⟩⟩, fun G => ?_⟩
            obtain ⟨H, hcardH, hfwd, hbwd, hcert⟩ := cert_PSX_PGammaX_of_verified hLit hPrimLit G H_M
              hHM_prim hperp_inv (hcard_HM.symm ▸ hbig)
            refine ⟨H, hcardH.trans hcard_HM, fun π hπ => hfwd ⟨permOnSubsetFamily B_pts π, ⟨⟨π, hπ⟩, rfl⟩⟩,
              fun τ hτ => by
                obtain ⟨⟨_, ⟨π, hπ⟩, rfl⟩, hτeq⟩ := hbwd τ hτ
                exact ⟨π, hπ, hτeq⟩, hcert⟩
          · simp [hv] at hif
        · simp only [hall_conn, Bool.not_false, ↓reduceIte, Prog.run_pure', List.not_mem_nil] at hmem
    · simp only [bne_iff_ne, ne_eq, hfac1, not_false_eq_true, ↓reduceIte, Prog.run_pure', List.not_mem_nil] at hmem
  · simp [hguard] at hmem

/-- Soundness of `trySingCandP` on any `GalLab f ℓ`-stable subset family `B_pts`. -/
theorem trySingCandP_sound (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ))
    {M : ℕ} {B_pts : Fin M → List (Fin f.natDegree)} (hB : IsSubsetFamily (GalLab f ℓ) B_pts)
    {mdl : G4Model f.natDegree}
    (hmem : mdl ∈ (trySingCandP f a M B_pts).run O) :
    G4ModelValid f a ℓ mdl := by
  unfold trySingCandP at hmem
  by_cases hguard : (decide (4 ≤ M) && decide (M ≤ 6 * f.natDegree) && isIncInjectiveB B_pts) = true
  · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hmem
    cases hres : (subsetFamilyResolventP f a M B_pts).run O with
    | none => simp [hres] at hmem
    | some hb =>
      rcases hb with ⟨h_pts, b_pts⟩
      rw [hres] at hmem; dsimp only at hmem
      obtain ⟨c, hv, hH, hHm, hHs, hdeg, hLab, hGal⟩ :=
        subsetFamilyResolventP_galois_hom hO hg M B_pts hB hres
      exact verifySingSpaceP_sound hLit hPrimLit hO hg hbig hB hHm hHs hLab hdeg hGal hmem
  · simp [hguard] at hmem

/-- **Unconditional Soundness of `g4RecogCandsP`**: every model returned by `g4RecogCandsP f a`
on a valid `GoodInput f a ℓ` satisfies `G4ModelValid f a ℓ mdl` (QRH-free, zero `IsF2P_G4` hypothesis). -/
theorem g4RecogCandsP_sound (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {mdl : G4Model f.natDegree}
    (hmem : mdl ∈ (g4RecogCandsP f a).run O) :
    G4ModelValid f a ℓ mdl := by
  unfold g4RecogCandsP at hmem
  dsimp only at hmem
  by_cases hn4 : f.natDegree < 4
  · simp [hn4] at hmem
  · simp only [hn4, ↓reduceIte, Prog.run_bind] at hmem
    cases hl : (Core.landauLabP f a (g4Cutoff f.natDegree)).run O with
    | some _ => simp [hl] at hmem
    | none =>
      rw [hl] at hmem
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Prog.run_bind, Prog.run_pure',
        Prog.run_mapM, List.mem_append, List.mem_flatten, List.mem_map] at hmem
      have hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ) := by
        by_contra hle; push Not at hle
        have hpos : 0 < g4Cutoff f.natDegree := by unfold g4Cutoff; exact pow_pos (by omega) 16
        obtain ⟨els, hrun, -⟩ := ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ (g4Cutoff f.natDegree) hg hpos).1 hle
        rw [hrun] at hl; cases hl
      -- Direct subset family `B_id i = [i]` for Path 1:
      have hB_id : IsSubsetFamily (GalLab f ℓ) (fun i : Fin f.natDegree => [i]) := by
        refine ⟨fun i j h => by simpa using h, fun π _ i => ⟨π i, by ext z; simp⟩⟩
      rcases hmem with (hS | ⟨L, ⟨⟨M, B⟩, hts, rfl⟩, hM⟩) | ⟨L, ⟨⟨M, B⟩, hnk, rfl⟩, hM⟩
      · -- Path 1: direct `S`.
        have hperm_gal : ∀ π ∈ GalLab f ℓ, permOnSubsetFamily (fun i : Fin f.natDegree => [i]) π = π := fun π hπ => by
          apply Equiv.ext; intro i
          have h1 := permOnSubsetFamily_apply hB_id hπ i
          simpa using h1.symm
        have hsep : (fQ f).Separable := (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable
        exact verifySingSpaceP_sound hLit hPrimLit hO hg hbig hB_id hg.1 hsep hg.2.2 rfl
          (fun σ => ⟨fun hσ => ⟨σ, hσ, by rw [hperm_gal σ hσ]; ext i; simp⟩,
            fun ⟨π, hπ, hσ⟩ => by
              have hpeq : Equiv.permCongr (finCongr (rfl : f.natDegree = f.natDegree)).symm π = π := by ext i; simp
              rw [hσ, hperm_gal π hπ, hpeq]; exact hπ⟩) hS
      · -- Path 2: `TS_k` polar-Grassmann descent.
        obtain ⟨O₂, hO₂_f, hres_eq⟩ := hts
        obtain ⟨hO₂_in, hO₂_ne⟩ := List.mem_filter.1 hO₂_f
        have hcl := tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_in
        have hadj_inv : ∀ π ∈ GalLab f ℓ, ∀ x y : Fin f.natDegree,
            (pairOrbGraph f.natDegree O₂).adj (π x) (π y) = (pairOrbGraph f.natDegree O₂).adj x y := fun π hπ x y => by
          apply Bool.eq_iff_iff.2
          simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
          refine and_congr ⟨fun ne e => ne (congrArg π e), fun ne e => ne (π.injective e)⟩ ?_
          constructor
          · rintro ⟨ω, hω, hc⟩
            refine ⟨ω.trans π⁻¹.toEmbedding, (hcl ω hω _).2 ⟨π⁻¹, (GalLab f ℓ).inv_mem hπ, rfl⟩, ?_⟩
            rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · left; exact ⟨by simp [h0], by simp [h1]⟩
            · right; exact ⟨by simp [h0], by simp [h1]⟩
          · rintro ⟨ω, hω, hc⟩
            refine ⟨ω.trans π.toEmbedding, (hcl ω hω _).2 ⟨π, hπ, rfl⟩, ?_⟩
            rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · left; exact ⟨by simp [h0], by simp [h1]⟩
            · right; exact ⟨by simp [h0], by simp [h1]⟩
        have hsym : ∀ x y : Fin f.natDegree,
            (pairOrbGraph f.natDegree O₂).adj x y = (pairOrbGraph f.natDegree O₂).adj y x := fun x y => by
          apply Bool.eq_iff_iff.2
          simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
          exact ⟨fun ⟨h, ω, hω, hc⟩ => ⟨Ne.symm h, ω, hω, hc.symm⟩,
            fun ⟨h, ω, hω, hc⟩ => ⟨Ne.symm h, ω, hω, hc.symm⟩⟩
        have hirr : ∀ x : Fin f.natDegree, (pairOrbGraph f.natDegree O₂).adj x x = false := fun x => by
          simp [pairOrbGraph]
        have hds := polarGrassDescent_sound (G := GalLab f ℓ) (adj := (pairOrbGraph f.natDegree O₂).adj) hsym hirr hadj_inv
        obtain ⟨rfl, hB_eq⟩ := Sigma.mk.inj_iff.1 hres_eq
        rw [← eq_of_heq hB_eq] at hM
        exact trySingCandP_sound hLit hPrimLit hO hg hbig hds.2.2.2.1 hM
      · -- Path 3: `N_k` orbital-join block reduction.
        have hblock := nKBlockCands_sound hO hg hnk
        exact trySingCandP_sound hLit hPrimLit hO hg hbig hblock.2.2.1 hM

/-- **Unconditional Soundness of `g4RecogP`**. -/
theorem g4RecogP_sound (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {mdl : G4Model f.natDegree}
    (hrun : (g4RecogP f a).run O = some mdl) :
    G4ModelValid f a ℓ mdl := by
  unfold g4RecogP at hrun
  simp only [Prog.run_bind, Prog.run_pure'] at hrun
  exact g4RecogCandsP_sound hLit hPrimLit hO hg (List.mem_of_head? hrun)

end G4Sound

end GaloisGroups.E2E.Primitive

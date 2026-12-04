import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarGeomComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Nondeg1Bounds
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Sound

/-!
# Rank-3 Polar-Space Transitivity & Completeness of `verifySingSpaceP` / `trySingCandP`
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.SingComplete`)
-/
set_option autoImplicit false
namespace GaloisGroups.E2E.Primitive
open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization
noncomputable section G4SingComplete
/-! ## 1. Abstract Rank-3 Completeness of `verifySingSpaceP` and `trySingCandP` -/

/-- Rank-3 polar orbital specification for a subgroup `H_M ≤ Perm (Fin M)` and relation `perpS`. -/
structure Rank3PolarAction {M : ℕ} (H_M : Subgroup (Perm (Fin M))) (perpS : Fin M → Fin M → Bool) : Prop where
  refl : ∀ x, perpS x x = true
  symm : ∀ x y, perpS x y = perpS y x
  inv : ∀ h ∈ H_M, ∀ x y, perpS (h x) (h y) = perpS x y
  trans_pts : MulAction.IsPretransitive H_M (Fin M)
  exists_col : ∃ x y : Fin M, x ≠ y ∧ perpS x y = true
  exists_non : ∃ x y : Fin M, x ≠ y ∧ perpS x y = false
  trans_col : ∀ x₁ y₁ x₂ y₂ : Fin M, x₁ ≠ y₁ → perpS x₁ y₁ = true → x₂ ≠ y₂ → perpS x₂ y₂ = true →
    ∃ h ∈ H_M, h x₁ = x₂ ∧ h y₁ = y₂
  trans_non : ∀ x₁ y₁ x₂ y₂ : Fin M, x₁ ≠ y₁ → perpS x₁ y₁ = false → x₂ ≠ y₂ → perpS x₂ y₂ = false →
    ∃ h ∈ H_M, h x₁ = x₂ ∧ h y₁ = y₂
  conn_col : ∀ x y : Fin M, x ≠ y → perpS x y = false → ∃ z : Fin M, z ≠ x ∧ z ≠ y ∧ perpS x z = true ∧ perpS z y = true
  conn_non : ∀ x y : Fin M, x ≠ y → perpS x y = true → ∃ z : Fin M, z ≠ x ∧ z ≠ y ∧ perpS x z = false ∧ perpS z y = false

theorem verifySingSpaceP_complete_of_rank3 {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {M : ℕ} {B_pts : Fin M → List (Fin f.natDegree)}
    {h_pts : ℤ[X]} {b_pts : List (ℚ × ℚ)} {ℓ_M : Labelling h_pts}
    (hgood_H : GoodInput h_pts b_pts ℓ_M) (hdeg : h_pts.natDegree = M)
    (hM4 : 4 ≤ M) (hM6n : M ≤ 6 * f.natDegree) (hinc : isIncInjectiveB B_pts = true)
    {H_M : Subgroup (Perm (Fin M))}
    (hGal : ∀ σ : Perm (Fin h_pts.natDegree),
      σ ∈ GalLab h_pts ℓ_M ↔ ∃ h ∈ H_M, σ = Equiv.permCongr (finCongr hdeg.symm) h)
    {perpS : Fin M → Fin M → Bool} (hR3 : Rank3PolarAction H_M perpS)
    {D : ProjPolarData M} (hD_mem : D ∈ buildProjPolarData? f.natDegree M perpS)
    (hD_ver : verifyProjPolarB f.natDegree M perpS D = true) :
    ∃ mdl ∈ (verifySingSpaceP f M B_pts h_pts b_pts).run O,
      mdl.M = M ∧ mdl.data.kind = D.kind ∧ mdl.data.p = D.p ∧ mdl.data.e = D.e ∧ mdl.data.d = D.d := by
  classical
  have hfac1 : (ansFactorQ O h_pts).length = 1 :=
    factorQ_length_eq_one hO.lll hgood_H.1 hgood_H.2.1
  let eH : Fin h_pts.natDegree ≃ Fin M := finCongr hdeg
  let castOrb : List (Fin 2 ↪ Fin h_pts.natDegree) → List (Fin 2 ↪ Fin M) :=
    fun B => B.map fun ω =>
      ⟨fun i => ⟨(ω i).1, hdeg ▸ (ω i).2⟩, fun _ _ h =>
        ω.injective (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))⟩
  have hcast_closed : ∀ (B : List (Fin 2 ↪ Fin h_pts.natDegree)),
      B ∈ (tupleOrbFastP h_pts b_pts 2).run O →
      ∀ ω₁ ∈ castOrb B, ∀ ω₂ : Fin 2 ↪ Fin M,
        ω₂ ∈ castOrb B ↔ ∃ h ∈ H_M, ω₁.trans h.toEmbedding = ω₂ := by
    intro B hB_in ω₁ hω₁ ω₂
    obtain ⟨ω₁', hω₁'B, hω₁'_eq⟩ := List.mem_map.1 hω₁
    have h1' : ω₁' = ω₁.trans eH.symm.toEmbedding := by
      ext i; exact congrArg (fun k : Fin 2 ↪ Fin M => (k i).1) hω₁'_eq
    rw [h1'] at hω₁'B
    have hcl := tupleOrbFastP_block_closed hO hgood_H 2 B hB_in
      (ω₁.trans eH.symm.toEmbedding) hω₁'B (ω₂.trans eH.symm.toEmbedding)
    constructor
    · intro hω₂
      obtain ⟨ω₂', hω₂'B, hω₂'_eq⟩ := List.mem_map.1 hω₂
      have h2' : ω₂' = ω₂.trans eH.symm.toEmbedding := by
        ext i; exact congrArg (fun k : Fin 2 ↪ Fin M => (k i).1) hω₂'_eq
      rw [h2'] at hω₂'B
      obtain ⟨σ, hσ, hσeq⟩ := hcl.1 hω₂'B
      obtain ⟨h, hhH, rfl⟩ := (hGal σ).1 hσ
      refine ⟨h, hhH, ?_⟩
      ext i; have hi := congrArg (fun k : Fin 2 ↪ Fin h_pts.natDegree => k i) hσeq
      exact congrArg Fin.val (by simpa [eH, Equiv.permCongr_apply] using congrArg eH hi)
    · rintro ⟨h, hhH, rfl⟩
      let σ : Perm (Fin h_pts.natDegree) := Equiv.permCongr eH.symm h
      have hσ : σ ∈ GalLab h_pts ℓ_M := (hGal σ).2 ⟨h, hhH, rfl⟩
      have hσ_eq : (ω₁.trans eH.symm.toEmbedding).trans σ.toEmbedding =
          (ω₁.trans h.toEmbedding).trans eH.symm.toEmbedding := by
        ext i; simp [σ, Equiv.permCongr_apply]
      exact List.mem_map.2 ⟨_, hcl.2 ⟨σ, hσ, hσ_eq⟩, by ext i; rfl⟩
  set orbs2_pts := (((tupleOrbFastP h_pts b_pts 2).run O).filter fun B => !B.isEmpty).map castOrb
  -- Extract the collinear pair orbital `O₂_col ∈ orbs2_pts`.
  obtain ⟨x₀, y₀, hxy₀, hcol₀⟩ := hR3.exists_col
  let ω₀ : Fin 2 ↪ Fin M := ⟨fun i => if i = 0 then x₀ else y₀, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [hxy₀.symm]⟩
  obtain ⟨B₀, hB₀_in, hω₀B₀⟩ := (tupleOrbFastP_spec hO hgood_H 2).1 (ω₀.trans eH.symm.toEmbedding)
  have hB₀_ne : (!B₀.isEmpty) = true := by
    cases B₀ with
    | nil => cases hω₀B₀
    | cons _ _ => rfl
  have hO₀_mem : castOrb B₀ ∈ orbs2_pts :=
    List.mem_map.2 ⟨B₀, List.mem_filter.2 ⟨hB₀_in, hB₀_ne⟩, rfl⟩
  have hω₀_in : ω₀ ∈ castOrb B₀ := List.mem_map.2 ⟨_, hω₀B₀, by ext i; rfl⟩
  have hO₀_perp : (fun x y : Fin M => (x == y) || (pairOrbGraph M (castOrb B₀)).adj x y) = perpS := by
    funext x y; apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, beq_iff_eq, pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq,
      List.any_eq_true]
    constructor
    · rintro (rfl | ⟨hne, ω, hωB, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩)
      · exact hR3.refl x
      · obtain ⟨h, hhH, rfl⟩ := (hcast_closed B₀ hB₀_in ω₀ hω₀_in ω).1 hωB
        have hx : h x₀ = x := h0
        have hy : h y₀ = y := h1
        rw [← hx, ← hy, hR3.inv h hhH]; exact hcol₀
      · obtain ⟨h, hhH, rfl⟩ := (hcast_closed B₀ hB₀_in ω₀ hω₀_in ω).1 hωB
        have hx : h x₀ = y := h0
        have hy : h y₀ = x := h1
        rw [hR3.symm, ← hx, ← hy, hR3.inv h hhH]; exact hcol₀
    · intro hp
      by_cases hxy : x = y
      · exact Or.inl hxy
      · right; refine ⟨hxy, ?_⟩
        obtain ⟨h, hhH, hx, hy⟩ := hR3.trans_col x₀ y₀ x y hxy₀ hcol₀ hxy hp
        exact ⟨ω₀.trans h.toEmbedding, (hcast_closed B₀ hB₀_in ω₀ hω₀_in _).2 ⟨h, hhH, rfl⟩,
          Or.inl ⟨by change h x₀ = x; exact hx, by change h y₀ = y; exact hy⟩⟩
  -- Every `O₂ ∈ orbs2_pts` is either the collinear or non-collinear orbital, both connected.
  have hall_conn : ∀ O₂ ∈ orbs2_pts, (graphComponents (pairOrbGraph M O₂)).length = 1 := by
    intro O₂ hO₂
    obtain ⟨B, hBf, rfl⟩ := List.mem_map.1 hO₂
    obtain ⟨hB_in, hB_ne⟩ := List.mem_filter.1 hBf
    have hne_c : ∃ ω, ω ∈ castOrb B := by
      cases B with
      | nil => simp at hB_ne
      | cons a _ => exact ⟨_, List.mem_cons_self⟩
    obtain ⟨ω, hω⟩ := hne_c
    have h01 : ω 0 ≠ ω 1 := fun h => by have := ω.injective h; simp at this
    have : Nonempty (Fin (pairOrbGraph M (castOrb B)).N) := ⟨⟨0, by dsimp [pairOrbGraph]; omega⟩⟩
    have hconn : (pairOrbGraph M (castOrb B)).toGraph.Connected := by
      refine SimpleGraph.Connected.mk fun a b => ?_
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.refl a
      · cases hcol : perpS (ω 0) (ω 1) with
        | true =>
          have hadj_of_col : ∀ u v : Fin M, u ≠ v → perpS u v = true → (pairOrbGraph M (castOrb B)).toGraph.Adj u v := by
            intro u v huv hp
            obtain ⟨h, hhH, hu, hv⟩ := hR3.trans_col (ω 0) (ω 1) u v h01 hcol huv hp
            refine ⟨huv, Or.inl ?_⟩
            simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
            exact ⟨huv, ω.trans h.toEmbedding, (hcast_closed B hB_in ω hω _).2 ⟨h, hhH, rfl⟩,
              Or.inl ⟨by simpa using hu, by simpa using hv⟩⟩
          cases habp : perpS a b with
          | true => exact (hadj_of_col a b hab habp).reachable
          | false =>
            obtain ⟨z, hza, hzb, haz, hzb'⟩ := hR3.conn_col a b hab habp
            exact (hadj_of_col a z hza.symm haz).reachable.trans (hadj_of_col z b hzb hzb').reachable
        | false =>
          have hadj_of_non : ∀ u v : Fin M, u ≠ v → perpS u v = false → (pairOrbGraph M (castOrb B)).toGraph.Adj u v := by
            intro u v huv hp
            obtain ⟨h, hhH, hu, hv⟩ := hR3.trans_non (ω 0) (ω 1) u v h01 hcol huv hp
            refine ⟨huv, Or.inl ?_⟩
            simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
            exact ⟨huv, ω.trans h.toEmbedding, (hcast_closed B hB_in ω hω _).2 ⟨h, hhH, rfl⟩,
              Or.inl ⟨by simpa using hu, by simpa using hv⟩⟩
          cases habp : perpS a b with
          | false => exact (hadj_of_non a b hab habp).reachable
          | true =>
            obtain ⟨z, hza, hzb, haz, hzb'⟩ := hR3.conn_non a b hab habp
            exact (hadj_of_non a z hza.symm haz).reachable.trans (hadj_of_non z b hzb hzb').reachable
    let Γ := pairOrbGraph M (castOrb B)
    obtain ⟨u₀⟩ := hconn.nonempty
    let z0 : Fin Γ.N := ⟨0, Fin.pos u₀⟩
    have hz0 : z0 ∈ compReps Γ := (mem_compReps_iff Γ z0).2 fun j _ => Nat.zero_le j.1
    have huniq : ∀ i ∈ compReps Γ, i = z0 := fun i hi =>
      Fin.ext (Nat.le_zero.1 ((mem_compReps_iff Γ i).1 hi z0 (hconn.preconnected i z0)))
    have hnodup : (compReps Γ).Nodup := (List.nodup_finRange Γ.N).filter _
    have hreps : compReps Γ = [z0] := by
      cases hcr : compReps Γ with
      | nil => rw [hcr] at hz0; cases hz0
      | cons a l =>
        have ha : a = z0 := huniq a (hcr ▸ List.mem_cons_self)
        subst ha
        cases hl : l with
        | nil => rfl
        | cons b l' =>
          have hb : b = z0 := huniq b (hcr ▸ List.mem_cons_of_mem _ (hl ▸ List.mem_cons_self))
          rw [hcr, hl, hb] at hnodup; simp at hnodup
    have hgc : (graphComponents Γ).length = (compReps Γ).length := List.length_map _
    change (graphComponents Γ).length = 1; rw [hgc, hreps]; rfl
  have horbs_ne : orbs2_pts.isEmpty = false := by
    cases h : orbs2_pts with
    | nil => rw [h] at hO₀_mem; cases hO₀_mem
    | cons _ _ => rfl
  refine ⟨⟨M, perpS, D, h_pts, b_pts, B_pts, fun r => (List.finRange M).filter fun y => decide (r ∈ B_pts y)⟩,
    ?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold verifySingSpaceP
  have hguard : (!(decide (4 ≤ M) && decide (M ≤ 6 * f.natDegree) && isIncInjectiveB B_pts)) = false := by
    simp [hM4, hM6n, hinc]
  rw [ite_eq_right (by simp [hguard]), dite_eq_left hdeg, Prog.run_bind]
  change _ ∈ Prog.run O (if (ansFactorQ O h_pts).length != 1 then _ else _)
  rw [ite_eq_right (by simp [hfac1]), Prog.run_bind]
  change _ ∈ Prog.run O (if orbs2_pts.isEmpty then _ else _)
  rw [ite_eq_right (by simp [horbs_ne]), Prog.run_bind]
  have hmapM : Prog.run O (List.mapM (m := GProg) (β := List (List (Fin M)))
      (fun O₂ => graphComponentsP (pairOrbGraph M O₂)) orbs2_pts) =
      orbs2_pts.map fun O₂ => (graphComponents (pairOrbGraph M O₂) : List (List (Fin M))) :=
    run_mapM_graphComponentsP O M orbs2_pts
  have hall_b : ((orbs2_pts.map fun O₂ => (graphComponents (pairOrbGraph M O₂) : List (List (Fin M)))).all
      fun (cs : List (List (Fin M))) => cs.length == 1) = true := by
    simp only [List.all_eq_true, beq_iff_eq]
    intro cs hcs; obtain ⟨O₂, hO₂, rfl⟩ := List.mem_map.1 hcs
    exact hall_conn O₂ hO₂
  rw [hmapM]
  simp only [hall_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_pure',
    List.mem_flatMap, List.mem_filterMap]
  refine ⟨castOrb B₀, hO₀_mem, D, ?_, ?_⟩
  · rw [hO₀_perp]; exact hD_mem
  · simp [hO₀_perp, hD_ver]

/-- Completeness of `trySingCandP` from `Rank3PolarAction` on `H_M = (subsetFamilyHom ℓ hB).range`. -/
theorem trySingCandP_complete_of_rank3 {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {B_pts : Fin M → List (Fin f.natDegree)} (hB : IsSubsetFamily (GalLab f ℓ) B_pts)
    (hM4 : 4 ≤ M) (hM6n : M ≤ 6 * f.natDegree) (hinc : isIncInjectiveB B_pts = true)
    {perpS : Fin M → Fin M → Bool} (hR3 : Rank3PolarAction (subsetFamilyHom ℓ hB).range perpS)
    {D : ProjPolarData M} (hD_mem : D ∈ buildProjPolarData? f.natDegree M perpS)
    (hD_ver : verifyProjPolarB f.natDegree M perpS D = true) :
    ∃ mdl ∈ (trySingCandP f a M B_pts).run O,
      mdl.M = M ∧ mdl.data.kind = D.kind ∧ mdl.data.p = D.p ∧ mdl.data.e = D.e ∧ mdl.data.d = D.d := by
  obtain ⟨h_pts, b_pts, hres⟩ := subsetFamilyResolventP_complete hO hg M B_pts hB
  obtain ⟨c, hv_slp, hH, hHm, hHs, hdeg, hLab, hGal_H⟩ :=
    subsetFamilyResolventP_galois_hom hO hg M B_pts hB hres
  let ℓ_M : Labelling h_pts := labelOfProd hv_slp hH
  let eH : Fin h_pts.natDegree ≃ Fin M := finCongr hdeg
  have hGal' : ∀ σ : Perm (Fin h_pts.natDegree),
      σ ∈ GalLab h_pts ℓ_M ↔ ∃ h ∈ (subsetFamilyHom ℓ hB).range, σ = Equiv.permCongr (finCongr hdeg.symm) h := by
    intro σ; rw [hGal_H σ]
    exact ⟨fun ⟨π, hπ, hσ⟩ => ⟨permOnSubsetFamily B_pts π, ⟨⟨π, hπ⟩, rfl⟩, hσ⟩,
      fun ⟨_, ⟨⟨π, hπ⟩, rfl⟩, hσ⟩ => ⟨π, hπ, hσ⟩⟩
  have : IsPretransitive (subsetFamilyHom ℓ hB).range (Fin M) := hR3.trans_pts
  have hirr_H : Irreducible h_pts :=
    irreducible_of_transitive hv_slp hH (by omega) fun i j => by
      obtain ⟨⟨h, hh⟩, hij⟩ := MulAction.exists_smul_eq (subsetFamilyHom ℓ hB).range (eH i) (eH j)
      let σ : Perm (Fin h_pts.natDegree) := Equiv.permCongr (finCongr hdeg.symm) h
      refine ⟨σ, (hGal' σ).2 ⟨h, hh, rfl⟩, ?_⟩
      change eH.symm (h (eH i)) = j; rw [show h (eH i) = eH j from hij, Equiv.symm_apply_apply]
  have hgood_H : GoodInput h_pts b_pts ℓ_M := ⟨hHm, hirr_H, hLab⟩
  obtain ⟨mdl, hmdl, h1, h2, h3, h4, h5⟩ :=
    verifySingSpaceP_complete_of_rank3 hO hgood_H hdeg hM4 hM6n hinc hGal' hR3 hD_mem hD_ver
  refine ⟨mdl, ?_, h1, h2, h3, h4, h5⟩
  unfold trySingCandP
  rw [ite_eq_right (by simp [hM4, hM6n, hinc]), Prog.run_bind, hres]
  exact hmdl

/-! ## 2. Rank-3 Polar Action Proofs for `PSp`, `PΩ`, and `PSU` (`d ≥ 10`) -/

/-- For `PSp ≤ H ≤ PΓSp` (`d ≥ 10`), the projective point action is `Rank3PolarAction`. -/
theorem polar_rank3_sp (hLit : Literature) {p e d M : ℕ} [Fact p.Prime] (_he : 1 ≤ e) (hd10 : 10 ≤ d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hPSp : PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H)
    (hH_le : H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)
    {H_M : Subgroup (Perm (Fin M))} (φ : Fin M ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e))
    (hconj : H_M.map (Equiv.permCongrHom φ).toMonoidHom = H)
    {perpS : Fin M → Fin M → Bool}
    (hperp : ∀ x y : Fin M, perpS x y = true ↔ B (φ x).rep (φ y).rep = 0) :
    Rank3PolarAction H_M perpS := by
  classical
  let K := GaloisField p e; let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hlift : ∀ gL : V ≃ₗ[K] V, (∀ x y, B (gL x) (gL y) = B x y) →
      ∃ h ∈ H_M, ∀ x, φ (h x) = Projectivization.mk K (gL (φ x).rep) (gL.map_ne_zero_iff.2 (φ x).rep_ne_zero) := by
    intro gL hgB
    have hgSp : gL.toEquiv ∈ Sp K V B := ⟨gL, hgB, rfl⟩
    let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    let gG : GammaL K V := ⟨gL.toEquiv, GLV_le_GammaL K V (Sp_le_GLV K V B hgSp)⟩
    have hπH : projHom K V gG ∈ H := hPSp ⟨gL.toEquiv, hgSp, fun v hv =>
      ⟨GammaL_apply_ne_zero gG hv, projPerm_mk gG v hv (GammaL_apply_ne_zero gG hv)⟩⟩
    rw [← hconj] at hπH
    obtain ⟨h, hh, hheq⟩ := hπH
    refine ⟨h, hh, fun x => ?_⟩
    have h1 : φ (h (φ.symm (φ x))) = projHom K V gG (φ x) := Equiv.congr_fun hheq (φ x)
    rw [Equiv.symm_apply_apply] at h1
    conv_lhs => rw [h1, ← Projectivization.mk_rep (φ x)]
    rw [show projHom K V gG = projPerm gG from rfl,
      projPerm_mk gG (φ x).rep (φ x).rep_ne_zero (GammaL_apply_ne_zero gG (φ x).rep_ne_zero)]
    rfl
  have hB_perp_iff : ∀ x y : Fin M, perpS x y = false ↔ B (φ x).rep (φ y).rep ≠ 0 := fun x y => by
    rw [Bool.eq_false_iff, ne_eq, hperp]
  have hinv : ∀ h ∈ H_M, ∀ x y, perpS (h x) (h y) = perpS x y := fun h hh x y => by
    apply Bool.eq_iff_iff.2; rw [hperp, hperp]
    have hπ : Equiv.permCongr φ h ∈ PGammaSp K V B := hH_le (hconj ▸ Subgroup.mem_map_of_mem _ hh)
    obtain ⟨g, ⟨σ, c, hc0, hadd, hsmul, hgB⟩, hproj⟩ := hπ
    have hmk : ∀ z : Fin M, ∃ t : Kˣ, (φ (h z)).rep = (t : K) • g (φ z).rep := fun z => by
      obtain ⟨hne, h1⟩ := hproj (φ z).rep (φ z).rep_ne_zero
      have h2 : Projectivization.mk K (φ (h z)).rep (φ (h z)).rep_ne_zero =
          Projectivization.mk K (g (φ z).rep) hne := by
        rw [Projectivization.mk_rep, ← h1, Projectivization.mk_rep]; simp [Equiv.permCongr_apply]
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2; exact ⟨t, ht.symm⟩
    obtain ⟨tx, htx⟩ := hmk x; obtain ⟨ty, hty⟩ := hmk y
    rw [htx, hty, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hgB]
    simp only [mul_eq_zero, tx.ne_zero, ty.ne_zero, hc0, false_or]
    exact ⟨fun h0 => σ.injective (h0.trans (map_zero σ).symm), fun h0 => by rw [h0, map_zero]⟩
  have htrans_pair : ∀ (c : K) (u₁ v₁ u₂ v₂ : V), u₁ ≠ 0 → v₁ ≠ 0 → u₂ ≠ 0 → v₂ ≠ 0 →
      (∀ a : K, v₁ ≠ a • u₁) → (∀ a : K, v₂ ≠ a • u₂) → B u₁ v₁ = c → B u₂ v₂ = c →
      ∃ gL : V ≃ₗ[K] V, (∀ x y, B (gL x) (gL y) = B x y) ∧ gL u₁ = u₂ ∧ gL v₁ = v₂ := by
    intro c u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2 hind1 hind2 hB1 hB2
    let U := Submodule.span K ({u₁, v₁} : Set V)
    let W := Submodule.span K ({u₂, v₂} : Set V)
    have hli1 : LinearIndependent K (![u₁, v₁] : Fin 2 → V) := by
      rw [Fintype.linearIndependent_iff]; intro a ha i
      have hsum : a 0 • u₁ + a 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using ha
      have ha1 : a 1 = 0 := by
        by_contra h1; exact hind1 (-(a 0) / a 1) (by
          have h2 : a 1 • v₁ = (-(a 0)) • u₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
          rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ h1, one_smul])
      have ha0 : a 0 = 0 := (smul_eq_zero.1 (by simpa [ha1] using hsum)).resolve_right hu1
      fin_cases i <;> assumption
    have hli2 : LinearIndependent K (![u₂, v₂] : Fin 2 → V) := by
      rw [Fintype.linearIndependent_iff]; intro a ha i
      have hsum : a 0 • u₂ + a 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using ha
      have ha1 : a 1 = 0 := by
        by_contra h1; exact hind2 (-(a 0) / a 1) (by
          have h2 : a 1 • v₂ = (-(a 0)) • u₂ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
          rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ h1, one_smul])
      have ha0 : a 0 = 0 := (smul_eq_zero.1 (by simpa [ha1] using hsum)).resolve_right hu2
      fin_cases i <;> assumption
    let b1 : Module.Basis (Fin 2) K U := (Module.Basis.span hli1).map
      (LinearEquiv.ofEq _ _ (by simp [U, Matrix.range_cons, Set.pair_comm]))
    let b2 : Module.Basis (Fin 2) K W := (Module.Basis.span hli2).map
      (LinearEquiv.ofEq _ _ (by simp [W, Matrix.range_cons, Set.pair_comm]))
    let ψ : U ≃ₗ[K] W := b1.equiv b2 (Equiv.refl (Fin 2))
    have hb1_0 : (b1 0).1 = u₁ := by simp [b1, Module.Basis.span_apply]
    have hb1_1 : (b1 1).1 = v₁ := by simp [b1, Module.Basis.span_apply]
    have hb2_0 : (b2 0).1 = u₂ := by simp [b2, Module.Basis.span_apply]
    have hb2_1 : (b2 1).1 = v₂ := by simp [b2, Module.Basis.span_apply]
    have hψB : ∀ x y : U, B (ψ x).1 (ψ y).1 = B x.1 y.1 := fun x y => by
      have hx : x = b1.repr x 0 • b1 0 + b1.repr x 1 • b1 1 := by
        rw [← Fin.sum_univ_two (fun i => b1.repr x i • b1 i)]; exact (b1.sum_repr x).symm
      have hy : y = b1.repr y 0 • b1 0 + b1.repr y 1 • b1 1 := by
        rw [← Fin.sum_univ_two (fun i => b1.repr y i • b1 i)]; exact (b1.sum_repr y).symm
      have hψ0 : ψ (b1 0) = b2 0 := by simp [ψ]
      have hψ1 : ψ (b1 1) = b2 1 := by simp [ψ]
      rw [hx, hy, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hψ0, hψ1]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, hb1_0, hb1_1, hb2_0, hb2_1,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hAlt u₁, hAlt v₁, hAlt u₂, hAlt v₂, hB1, hB2,
        ← LinearMap.BilinForm.IsAlt.neg_eq hAlt u₁ v₁, ← LinearMap.BilinForm.IsAlt.neg_eq hAlt u₂ v₂]
    obtain ⟨gL, hgB, hgU⟩ := hLit.wittSymplectic K d B hAlt hNd U W ψ hψB
    refine ⟨gL, hgB, ?_, ?_⟩
    · have := hgU (b1 0); rw [hb1_0, b1.equiv_apply, Equiv.refl_apply, hb2_0] at this; exact this
    · have := hgU (b1 1); rw [hb1_1, b1.equiv_apply, Equiv.refl_apply, hb2_1] at this; exact this
  have hind_of_ne : ∀ x y : Fin M, x ≠ y → ∀ a : K, (φ y).rep ≠ a • (φ x).rep := fun x y hxy a h => by
    have ha : a ≠ 0 := fun h0 => (φ y).rep_ne_zero (by rw [h, h0, zero_smul])
    apply hxy; apply φ.injective
    rw [← Projectivization.mk_rep (φ x), ← Projectivization.mk_rep (φ y)]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨(Units.mk0 a ha)⁻¹, by
      change a⁻¹ • (φ y).rep = (φ x).rep; rw [h, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩
  -- Nonempty collinear and non-collinear pairs via `dim V ≥ 10`.
  have hex_non : ∃ x y : Fin M, x ≠ y ∧ perpS x y = false := by
    let u : V := Pi.single ⟨0, by omega⟩ 1
    have hu : u ≠ 0 := fun h => one_ne_zero (by have h0 := congrFun h ⟨0, by omega⟩; simp only [u, Pi.single_eq_same] at h0; exact h0)
    obtain ⟨v, hv⟩ : ∃ v : V, B u v ≠ 0 := by by_contra h; push Not at h; exact hu (hNd.1 u h)
    have hv0 : v ≠ 0 := fun h0 => hv (by rw [h0, map_zero])
    let x := φ.symm (Projectivization.mk K u hu)
    let y := φ.symm (Projectivization.mk K v hv0)
    have hBxy : B (φ x).rep (φ y).rep ≠ 0 := by
      obtain ⟨cx, hcx⟩ := (Projectivization.mk_eq_mk_iff K (φ x).rep u (φ x).rep_ne_zero hu).1 (by rw [Projectivization.mk_rep]; exact φ.apply_symm_apply _)
      obtain ⟨cy, hcy⟩ := (Projectivization.mk_eq_mk_iff K (φ y).rep v (φ y).rep_ne_zero hv0).1 (by rw [Projectivization.mk_rep]; exact φ.apply_symm_apply _)
      rw [← hcx, ← hcy, Units.smul_def, Units.smul_def, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      exact mul_ne_zero cx.ne_zero (mul_ne_zero cy.ne_zero hv)
    exact ⟨x, y, fun h => hBxy (by rw [h, hAlt]), (hB_perp_iff x y).2 hBxy⟩
  have hconn_col : ∀ x y : Fin M, x ≠ y → perpS x y = false →
      ∃ z : Fin M, z ≠ x ∧ z ≠ y ∧ perpS x z = true ∧ perpS z y = true := by
    intro x y hxy hnon
    let W : Submodule K V := LinearMap.ker (B (φ x).rep) ⊓ LinearMap.ker (B (φ y).rep)
    have hdimW : 1 ≤ Module.finrank K W := by
      let ev := LinearMap.prod (B (φ x).rep) (B (φ y).rep)
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      have hrg : Module.finrank K (LinearMap.range ev) ≤ 2 := by
        simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ev)
      have hker : LinearMap.ker ev = W := by ext v; exact Prod.ext_iff
      rw [hker] at h1
      have hdV : Module.finrank K V = d := Module.finrank_fin_fun K
      change Module.finrank K (LinearMap.range ev) + Module.finrank K W = Module.finrank K V at h1
      omega
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hw0 : w.1 ≠ 0 := fun h => hw (Subtype.ext h)
    let z := φ.symm (Projectivization.mk K w.1 hw0)
    obtain ⟨cz, hcz⟩ := (Projectivization.mk_eq_mk_iff K (φ z).rep w.1 (φ z).rep_ne_zero hw0).1 (by rw [Projectivization.mk_rep]; exact φ.apply_symm_apply _)
    have hxz : B (φ x).rep (φ z).rep = 0 := by rw [← hcz, Units.smul_def, map_smul, smul_eq_mul, w.2.1, mul_zero]
    have hzy : B (φ z).rep (φ y).rep = 0 := by
      rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt, ← hcz, Units.smul_def, map_smul, smul_eq_mul, w.2.2, mul_zero, neg_zero]
    have hBxy := (hB_perp_iff x y).1 hnon
    exact ⟨z, fun h => hBxy (by rw [← h]; exact hzy), fun h => hBxy (by rw [← h]; exact hxz),
      (hperp x z).2 hxz, (hperp z y).2 hzy⟩
  refine ⟨fun x => (hperp x x).2 (hAlt _), fun x y => Bool.eq_iff_iff.2 (by
      rw [hperp, hperp, ← LinearMap.BilinForm.IsAlt.neg_eq hAlt]; simp), hinv,
    ⟨fun x y => ?_⟩, ?_, hex_non, ?_, ?_, hconn_col, ?_⟩
  · -- Transitivity on points via `hLit.wittSymplectic`.
    let U := K ∙ (φ x).rep; let W := K ∙ (φ y).rep
    let ψ : U ≃ₗ[K] W := (LinearEquiv.toSpanNonzeroSingleton K V _ (φ x).rep_ne_zero).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton K V _ (φ y).rep_ne_zero)
    have hψB : ∀ a b : U, B (ψ a).1 (ψ b).1 = B a.1 b.1 := fun a b => by
      obtain ⟨ca, hca⟩ := Submodule.mem_span_singleton.1 a.2
      obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.1 b.2
      obtain ⟨da, hda⟩ := Submodule.mem_span_singleton.1 (ψ a).2
      obtain ⟨db, hdb⟩ := Submodule.mem_span_singleton.1 (ψ b).2
      rw [← hca, ← hcb, ← hda, ← hdb, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hAlt, hAlt]; ring
    obtain ⟨gL, hgB, hgU⟩ := hLit.wittSymplectic K d B hAlt hNd U W ψ hψB
    obtain ⟨h, hh, hheq⟩ := hlift gL hgB
    refine ⟨⟨h, hh⟩, φ.injective ?_⟩
    have hgx : gL (φ x).rep = (φ y).rep := by
      have h1 := hgU ⟨(φ x).rep, Submodule.mem_span_singleton_self _⟩
      have h0 : LinearEquiv.toSpanNonzeroSingleton K V (φ x).rep (φ x).rep_ne_zero 1 =
          ⟨(φ x).rep, Submodule.mem_span_singleton_self _⟩ := Subtype.ext (one_smul K _)
      rw [← h0] at h1
      have hψ1 : (ψ (LinearEquiv.toSpanNonzeroSingleton K V (φ x).rep (φ x).rep_ne_zero 1)).1 = (φ y).rep := by
        change (LinearEquiv.toSpanNonzeroSingleton K V (φ y).rep (φ y).rep_ne_zero
          ((LinearEquiv.toSpanNonzeroSingleton K V (φ x).rep (φ x).rep_ne_zero).symm
            (LinearEquiv.toSpanNonzeroSingleton K V (φ x).rep (φ x).rep_ne_zero 1))).1 = _
        rw [LinearEquiv.symm_apply_apply]; exact one_smul K _
      rw [hψ1, h0] at h1; exact h1
    change φ (h x) = φ y
    rw [hheq x, ← Projectivization.mk_rep (φ y)]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul]; exact hgx.symm⟩
  · obtain ⟨x, y, hxy, hnon⟩ := hex_non
    obtain ⟨z, hzx, -, hxz, -⟩ := hconn_col x y hxy hnon
    exact ⟨x, z, hzx.symm, hxz⟩
  · intro x₁ y₁ x₂ y₂ hne1 h1 hne2 h2
    obtain ⟨gL, hgB, hgu, hgv⟩ := htrans_pair 0 (φ x₁).rep (φ y₁).rep (φ x₂).rep (φ y₂).rep
      (φ x₁).rep_ne_zero (φ y₁).rep_ne_zero (φ x₂).rep_ne_zero (φ y₂).rep_ne_zero
      (hind_of_ne x₁ y₁ hne1) (hind_of_ne x₂ y₂ hne2) ((hperp x₁ y₁).1 h1) ((hperp x₂ y₂).1 h2)
    obtain ⟨h, hh, hheq⟩ := hlift gL hgB
    refine ⟨h, hh, φ.injective ?_, φ.injective ?_⟩
    · rw [hheq x₁, ← Projectivization.mk_rep (φ x₂)]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul]; exact hgu.symm⟩
    · rw [hheq y₁, ← Projectivization.mk_rep (φ y₂)]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul]; exact hgv.symm⟩
  · intro x₁ y₁ x₂ y₂ hne1 h1 hne2 h2
    have hB1 := (hB_perp_iff x₁ y₁).1 h1; have hB2 := (hB_perp_iff x₂ y₂).1 h2
    let v₁ := (B (φ x₁).rep (φ y₁).rep)⁻¹ • (φ y₁).rep
    let v₂ := (B (φ x₂).rep (φ y₂).rep)⁻¹ • (φ y₂).rep
    have hv1 : v₁ ≠ 0 := smul_ne_zero (inv_ne_zero hB1) (φ y₁).rep_ne_zero
    have hv2 : v₂ ≠ 0 := smul_ne_zero (inv_ne_zero hB2) (φ y₂).rep_ne_zero
    obtain ⟨gL, hgB, hgu, hgv⟩ := htrans_pair 1 (φ x₁).rep v₁ (φ x₂).rep v₂
      (φ x₁).rep_ne_zero hv1 (φ x₂).rep_ne_zero hv2
      (fun a h => hind_of_ne x₁ y₁ hne1 (B (φ x₁).rep (φ y₁).rep * a) (by
        have := congrArg (B (φ x₁).rep (φ y₁).rep • ·) h
        simpa [v₁, smul_smul, mul_inv_cancel₀ hB1] using this))
      (fun a h => hind_of_ne x₂ y₂ hne2 (B (φ x₂).rep (φ y₂).rep * a) (by
        have := congrArg (B (φ x₂).rep (φ y₂).rep • ·) h
        simpa [v₂, smul_smul, mul_inv_cancel₀ hB2] using this))
      (by simp [v₁, inv_mul_cancel₀ hB1]) (by simp [v₂, inv_mul_cancel₀ hB2])
    obtain ⟨h, hh, hheq⟩ := hlift gL hgB
    refine ⟨h, hh, φ.injective ?_, φ.injective ?_⟩
    · rw [hheq x₁, ← Projectivization.mk_rep (φ x₂)]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul]; exact hgu.symm⟩
    · rw [hheq y₁, ← Projectivization.mk_rep (φ y₂)]
      have hgy : gL (φ y₁).rep = (B (φ x₁).rep (φ y₁).rep * (B (φ x₂).rep (φ y₂).rep)⁻¹) • (φ y₂).rep := by
        have := congrArg (B (φ x₁).rep (φ y₁).rep • ·) hgv
        rw [← map_smul] at this; simpa [v₁, v₂, smul_smul, mul_inv_cancel₀ hB1] using this
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2
        ⟨Units.mk0 (B (φ x₁).rep (φ y₁).rep * (B (φ x₂).rep (φ y₂).rep)⁻¹)
          (mul_ne_zero hB1 (inv_ne_zero hB2)), hgy.symm⟩
  · -- Diameter 2 for non-collinear graph: given `x ≠ y`, `x ⊥ y`, find `z` with `B x z ≠ 0` and `B y z ≠ 0`.
    intro x y hxy hcol
    have h1 : ∃ u, B (φ x).rep u ≠ 0 := by by_contra h; push Not at h; exact (φ x).rep_ne_zero (hNd.1 _ h)
    obtain ⟨u, hu⟩ := h1
    by_cases huy : B (φ y).rep u ≠ 0
    · have hu0 : u ≠ 0 := fun h0 => hu (by rw [h0, map_zero])
      let z := φ.symm (Projectivization.mk K u hu0)
      obtain ⟨cz, hcz⟩ := (Projectivization.mk_eq_mk_iff K (φ z).rep u (φ z).rep_ne_zero hu0).1 (by rw [Projectivization.mk_rep]; exact φ.apply_symm_apply _)
      have hxz : B (φ x).rep (φ z).rep ≠ 0 := by rw [← hcz, Units.smul_def, map_smul, smul_eq_mul]; exact mul_ne_zero cz.ne_zero hu
      have hzy : B (φ z).rep (φ y).rep ≠ 0 := by
        rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt, ← hcz, Units.smul_def, map_smul, smul_eq_mul]; exact neg_ne_zero.2 (mul_ne_zero cz.ne_zero huy)
      exact ⟨z, fun h => hxz (by rw [h, hAlt]), fun h => hzy (by rw [h, hAlt]),
        (hB_perp_iff x z).2 hxz, (hB_perp_iff z y).2 hzy⟩
    · push Not at huy
      -- Find `v` with `B(φ y, v) ≠ 0` and `B(φ x, v) = 0`: since `φ x ≠ φ y`, `ker(B x) ≠ ker(B y)`.
      have hex_v : ∃ v : V, B (φ x).rep v = 0 ∧ B (φ y).rep v ≠ 0 := by
        by_contra hall; push Not at hall
        have hcollin : ∃ c : K, B (φ y).rep = c • B (φ x).rep := by
          refine ⟨B (φ y).rep u / B (φ x).rep u, LinearMap.ext fun w => ?_⟩
          let a := B (φ x).rep w / B (φ x).rep u
          have h0 : B (φ x).rep (w - a • u) = 0 := by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu, sub_self]
          have h0' : B (φ y).rep (w - a • u) = 0 := hall _ h0
          rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0'
          simp only [LinearMap.smul_apply, smul_eq_mul, h0', a]; field_simp [hu]
        obtain ⟨c, hc⟩ := hcollin
        have hvec : (φ y).rep = c • (φ x).rep := sub_eq_zero.1 (hNd.1 _ fun w => by
          have := LinearMap.congr_fun hc w
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this ⊢; rw [this, sub_self])
        exact hind_of_ne x y hxy c hvec
      obtain ⟨v, hvx, hvy⟩ := hex_v
      let w := u + v
      have hwx : B (φ x).rep w ≠ 0 := by rw [map_add, hvx, add_zero]; exact hu
      have hwy : B (φ y).rep w ≠ 0 := by rw [map_add, huy, zero_add]; exact hvy
      have hw0 : w ≠ 0 := fun h0 => hwx (by rw [h0, map_zero])
      let z := φ.symm (Projectivization.mk K w hw0)
      obtain ⟨cz, hcz⟩ := (Projectivization.mk_eq_mk_iff K (φ z).rep w (φ z).rep_ne_zero hw0).1 (by rw [Projectivization.mk_rep]; exact φ.apply_symm_apply _)
      have hxz : B (φ x).rep (φ z).rep ≠ 0 := by rw [← hcz, Units.smul_def, map_smul, smul_eq_mul]; exact mul_ne_zero cz.ne_zero hwx
      have hzy : B (φ z).rep (φ y).rep ≠ 0 := by
        rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt, ← hcz, Units.smul_def, map_smul, smul_eq_mul]; exact neg_ne_zero.2 (mul_ne_zero cz.ne_zero hwy)
      exact ⟨z, fun h => hxz (by rw [h, hAlt]), fun h => hzy (by rw [h, hAlt]),
        (hB_perp_iff x z).2 hxz, (hB_perp_iff z y).2 hzy⟩

/-- For `PΩ ≤ H ≤ PΓO` (`d ≥ 10`), the singular-point action is `Rank3PolarAction`. -/
theorem polar_rank3_orth (hPrimLit : PrimitiveLiterature) {p e d M : ℕ} [Fact p.Prime]
    (he : 1 ≤ e) (hd10 : 10 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hOm : POmega (GaloisField p e) (Fin d → GaloisField p e) Q ≤ H)
    (hH_le : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    (hinvS : ∀ π ∈ H, ∀ P, P ∈ SingPtsO Q ↔ π P ∈ SingPtsO Q)
    {H_M : Subgroup (Perm (Fin M))}
    (ιS : Fin M ≃ {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // P ∈ SingPtsO Q})
    (hconj : H_M.map (Equiv.permCongrHom ιS).toMonoidHom = (restrictPermSub (H := H) (SingPtsO Q) hinvS).range)
    {perpS : Fin M → Fin M → Bool}
    (hperp : ∀ x y : Fin M, perpS x y = true ↔ QuadraticMap.polarBilin Q (ιS x).1.rep (ιS y).1.rep = 0) :
    Rank3PolarAction H_M perpS := by
  classical
  let K := GaloisField p e; let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hB_perp_iff : ∀ x y : Fin M, perpS x y = false ↔ QuadraticMap.polarBilin Q (ιS x).1.rep (ιS y).1.rep ≠ 0 :=
    fun x y => by rw [Bool.eq_false_iff, ne_eq, hperp]
  have hidxOf : ∀ v : V, v ≠ 0 → Q v = 0 → ∃ (idx : Fin M) (c : Kˣ), (ιS idx).1.rep = (c : K) • v := by
    intro v hv0 hQv
    let P : ℙ K V := Projectivization.mk K v hv0
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P)
    have hPs : P ∈ SingPtsO Q := by
      change Q P.rep = 0
      rw [← hc, Units.smul_def, QuadraticMap.map_smul, hQv, smul_zero]
    let idx := ιS.symm ⟨P, hPs⟩
    have heq : (ιS idx).1 = P := congrArg Subtype.val (ιS.apply_symm_apply ⟨P, hPs⟩)
    exact ⟨idx, c, by rw [heq, ← hc]; rfl⟩
  have hlift : ∀ g ∈ OmegaV K V Q, ∃ h ∈ H_M, ∀ x : Fin M, ∃ c : Kˣ, (ιS (h x)).1.rep = (c : K) • g (ιS x).1.rep := by
    intro g hgOm
    have hgGL : g ∈ GammaL K V := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hgOm)
    let gG : GammaL K V := ⟨g, hgGL⟩
    have hπH : projHom K V gG ∈ H := hOm ⟨g, hgOm, fun v hv =>
      ⟨GammaL_apply_ne_zero gG hv, projPerm_mk gG v hv (GammaL_apply_ne_zero gG hv)⟩⟩
    have hmem : restrictPermSub (H := H) (SingPtsO Q) hinvS ⟨projHom K V gG, hπH⟩ ∈
        H_M.map (Equiv.permCongrHom ιS).toMonoidHom := hconj ▸ ⟨⟨projHom K V gG, hπH⟩, rfl⟩
    obtain ⟨h, hh, hheq⟩ := hmem
    refine ⟨h, hh, fun x => ?_⟩
    have h1 : (ιS (h (ιS.symm (ιS x)))).1 = projHom K V gG (ιS x).1 :=
      congrArg Subtype.val (Equiv.congr_fun hheq (ιS x))
    rw [Equiv.symm_apply_apply] at h1
    have hmk : Projectivization.mk K (ιS (h x)).1.rep (ιS (h x)).1.rep_ne_zero =
        Projectivization.mk K (g (ιS x).1.rep) (GammaL_apply_ne_zero gG (ιS x).1.rep_ne_zero) := by
      conv_lhs => rw [Projectivization.mk_rep, h1, ← Projectivization.mk_rep (ιS x).1]
      rw [show projHom K V gG = projPerm gG from rfl,
        projPerm_mk gG (ιS x).1.rep (ιS x).1.rep_ne_zero (GammaL_apply_ne_zero gG (ιS x).1.rep_ne_zero)]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hmk
    exact ⟨c, hc.symm⟩
  have hinv : ∀ h ∈ H_M, ∀ x y, perpS (h x) (h y) = perpS x y := fun h hh x y => by
    apply Bool.eq_iff_iff.2; rw [hperp, hperp]
    have hmem : Equiv.permCongr ιS h ∈ (restrictPermSub (H := H) (SingPtsO Q) hinvS).range :=
      hconj ▸ Subgroup.mem_map_of_mem _ hh
    obtain ⟨⟨π, hπH⟩, hπeq⟩ := hmem
    obtain ⟨g, ⟨⟨_, hadd, _⟩, σ, c, hc0, _, hgQ⟩, hproj⟩ := hH_le hπH
    have hmk : ∀ z : Fin M, ∃ t : Kˣ, (ιS (h z)).1.rep = (t : K) • g (ιS z).1.rep := fun z => by
      have h1 := congrArg Subtype.val (Equiv.congr_fun hπeq (ιS z))
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, restrictPermSub_apply] at h1
      obtain ⟨hne, h2⟩ := hproj (ιS z).1.rep (ιS z).1.rep_ne_zero
      have h3 : Projectivization.mk K (ιS (h z)).1.rep (ιS (h z)).1.rep_ne_zero = Projectivization.mk K (g (ιS z).1.rep) hne := by
        rw [Projectivization.mk_rep, ← h1, ← h2, Projectivization.mk_rep]
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h3; exact ⟨t, ht.symm⟩
    obtain ⟨tx, htx⟩ := hmk x; obtain ⟨ty, hty⟩ := hmk y
    have hgB : ∀ u v, QuadraticMap.polarBilin Q (g u) (g v) = c * σ (QuadraticMap.polarBilin Q u v) := fun u v => by
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← hadd, hgQ, map_sub]; ring
    rw [htx, hty, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hgB]
    simp only [mul_eq_zero, tx.ne_zero, ty.ne_zero, hc0, false_or]
    exact ⟨fun h0 => σ.injective (h0.trans (map_zero σ).symm), fun h0 => by rw [h0, map_zero]⟩
  have htrans := hPrimLit.classicalPolarTrans.2 p e d Q he (by omega) hQ
  have hind_of_ne : ∀ x y : Fin M, x ≠ y → ∀ a : K, (ιS y).1.rep ≠ a • (ιS x).1.rep := fun x y hxy a h => by
    have ha : a ≠ 0 := fun h0 => (ιS y).1.rep_ne_zero (by rw [h, h0, zero_smul])
    apply hxy; apply ιS.injective; apply Subtype.ext
    rw [← Projectivization.mk_rep (ιS x).1, ← Projectivization.mk_rep (ιS y).1]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨(Units.mk0 a ha)⁻¹, by
      change a⁻¹ • (ιS y).1.rep = (ιS x).1.rep; rw [h, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩
  -- Existence of a singular hyperbolic pair and diameter-2 connectivity.
  have hex_non : ∃ x y : Fin M, x ≠ y ∧ perpS x y = false := by
    have hcard0 := PhaseC_HA.card_quad_eq_c_ge Q hQ (by rw [Module.finrank_fin_fun]; omega) 0
    have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2) := by
      have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
    obtain ⟨⟨u, hu0, hQu⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hcard0)
    obtain ⟨z, hz⟩ : ∃ z : V, QuadraticMap.polarBilin Q u z ≠ 0 := by by_contra h; push Not at h; exact hu0 (hQ.1 u h)
    let z' := (QuadraticMap.polarBilin Q u z)⁻¹ • z
    have hBz' : QuadraticMap.polarBilin Q u z' = 1 := by
      dsimp only [z']; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
    let v := z' - Q z' • u
    have hQv : Q v = 0 := by
      change Q (z' - Q z' • u) = 0; generalize hz'_eq : z' = z0; rw [hz'_eq] at hBz'
      rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQu, smul_zero, add_zero,
        ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBz']; ring
    have hBuv : QuadraticMap.polarBilin Q u v = 1 := by
      change QuadraticMap.polarBilin Q u (z' - Q z' • u) = 1
      rw [map_sub, hBz', map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
        hQu, smul_zero, mul_zero, sub_zero]
    have hv0 : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hBuv, h0, map_zero])
    obtain ⟨x, cx, hcx⟩ := hidxOf u hu0 hQu
    obtain ⟨y, cy, hcy⟩ := hidxOf v hv0 hQv
    have hBxy : QuadraticMap.polarBilin Q (ιS x).1.rep (ιS y).1.rep ≠ 0 := by
      rw [hcx, hcy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hBuv, mul_one]
      exact mul_ne_zero cx.ne_zero cy.ne_zero
    exact ⟨x, y, fun h => hBxy (by rw [h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, (ιS y).2, smul_zero]),
      (hB_perp_iff x y).2 hBxy⟩
  have hconn_col : ∀ x y : Fin M, x ≠ y → perpS x y = false →
      ∃ z : Fin M, z ≠ x ∧ z ≠ y ∧ perpS x z = true ∧ perpS z y = true := by
    intro x y hxy hnon
    have hBxy := (hB_perp_iff x y).1 hnon
    let W : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q (ιS x).1.rep) ⊓
      LinearMap.ker (QuadraticMap.polarBilin Q (ιS y).1.rep)
    have hdimW : d - 2 ≤ Module.finrank K W := by
      let ev := LinearMap.prod (QuadraticMap.polarBilin Q (ιS x).1.rep) (QuadraticMap.polarBilin Q (ιS y).1.rep)
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      have hrg : Module.finrank K (LinearMap.range ev) ≤ 2 := by
        simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ev)
      have hker : LinearMap.ker ev = W := by ext v; exact Prod.ext_iff
      rw [hker] at h1
      have hdV : Module.finrank K V = d := Module.finrank_fin_fun K
      change Module.finrank K (LinearMap.range ev) + Module.finrank K W = Module.finrank K V at h1
      omega
    have hW_nd : (QuadraticMap.polarBilin (Q.comp W.subtype)).Nondegenerate := by
      have hsep : ∀ u : W, (∀ v : W, QuadraticMap.polarBilin Q u.1 v.1 = 0) → u = 0 := fun u hu => by
        apply Subtype.ext; apply hQ.1 u.1; intro v
        let a := QuadraticMap.polarBilin Q (ιS x).1.rep v / QuadraticMap.polarBilin Q (ιS x).1.rep (ιS y).1.rep
        let b := QuadraticMap.polarBilin Q (ιS y).1.rep v / QuadraticMap.polarBilin Q (ιS x).1.rep (ιS y).1.rep
        have hByx : QuadraticMap.polarBilin Q (ιS y).1.rep (ιS x).1.rep = QuadraticMap.polarBilin Q (ιS x).1.rep (ιS y).1.rep := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]
        have hxx : QuadraticMap.polarBilin Q (ιS x).1.rep (ιS x).1.rep = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, (ιS x).2, smul_zero]
        have hyy : QuadraticMap.polarBilin Q (ιS y).1.rep (ιS y).1.rep = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, (ιS y).2, smul_zero]
        let v0 : W := ⟨v - b • (ιS x).1.rep - a • (ιS y).1.rep, ⟨by
          change QuadraticMap.polarBilin Q (ιS x).1.rep _ = 0
          simp only [map_sub, map_smul, smul_eq_mul, hxx, mul_zero, sub_zero, a, div_mul_cancel₀ _ hBxy, sub_self], by
          change QuadraticMap.polarBilin Q (ιS y).1.rep _ = 0
          simp only [map_sub, map_smul, smul_eq_mul, hyy, hByx, mul_zero, b, div_mul_cancel₀ _ hBxy, sub_self]⟩⟩
        have hv : v = v0.1 + b • (ιS x).1.rep + a • (ιS y).1.rep := by dsimp only [v0]; abel
        have hux : QuadraticMap.polarBilin Q u.1 (ιS x).1.rep = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact u.2.1
        have huy : QuadraticMap.polarBilin Q u.1 (ιS y).1.rep = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact u.2.2
        rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hux, huy, mul_zero, mul_zero, add_zero, add_zero]
        exact hu v0
      exact ⟨hsep, fun u hu => hsep u fun v => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hu v⟩
    have hcard0 := PhaseC_HA.card_quad_eq_c_ge (Q.comp W.subtype) hW_nd (by change 3 ≤ Module.finrank K W; omega) 0
    have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W - 2) := by
      have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
    obtain ⟨⟨w, hw0, hQw⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hcard0)
    obtain ⟨z, cz, hcz⟩ := hidxOf w.1 (fun h => hw0 (Subtype.ext h)) hQw
    have hxz : QuadraticMap.polarBilin Q (ιS x).1.rep (ιS z).1.rep = 0 := by rw [hcz, map_smul, smul_eq_mul, w.2.1, mul_zero]
    have hzy : QuadraticMap.polarBilin Q (ιS z).1.rep (ιS y).1.rep = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hcz, map_smul, smul_eq_mul, w.2.2, mul_zero]
    exact ⟨z, fun h => hBxy (by rw [← h]; exact hzy), fun h => hBxy (by rw [← h]; exact hxz),
      (hperp x z).2 hxz, (hperp z y).2 hzy⟩
  refine ⟨fun x => (hperp x x).2 (by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, (ιS x).2, smul_zero]),
    fun x y => Bool.eq_iff_iff.2 (by rw [hperp, hperp, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]),
    hinv, ⟨fun x y => ?_⟩, ?_, hex_non, ?_, ?_, hconn_col, ?_⟩
  · -- Transitivity on points via `htrans.1`.
    obtain ⟨g, hgOm, hgeq⟩ := htrans.1 (ιS x).1.rep (ιS y).1.rep (ιS x).1.rep_ne_zero (ιS y).1.rep_ne_zero (ιS x).2 (ιS y).2
    obtain ⟨h, hh, hheq⟩ := hlift g hgOm
    obtain ⟨c, hc⟩ := hheq x
    refine ⟨⟨h, hh⟩, ιS.injective (Subtype.ext ?_)⟩
    change (ιS (h x)).1 = (ιS y).1
    rw [← Projectivization.mk_rep (ιS (h x)).1, ← Projectivization.mk_rep (ιS y).1]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, by rw [← hgeq]; exact hc.symm⟩
  · obtain ⟨x, y, hxy, hnon⟩ := hex_non
    obtain ⟨z, hzx, -, hxz, -⟩ := hconn_col x y hxy hnon
    exact ⟨x, z, hzx.symm, hxz⟩
  · -- Transitivity on ordered collinear pairs via `hPrimLit.wittGeneral.2` + `OmegaV` adjustment on `⟨u₁, v₁⟩^⊥`.
    intro x₁ y₁ x₂ y₂ hne1 h1 hne2 h2
    set u₁ := (ιS x₁).1.rep; set v₁ := (ιS y₁).1.rep; set u₂ := (ιS x₂).1.rep; set v₂ := (ιS y₂).1.rep
    have hli1 : LinearIndependent K (![u₁, v₁] : Fin 2 → V) := by
      rw [Fintype.linearIndependent_iff]; intro a ha i
      have hsum : a 0 • u₁ + a 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using ha
      have ha1 : a 1 = 0 := by
        by_contra h1'; exact hind_of_ne x₁ y₁ hne1 (-(a 0) / a 1) (by
          have h2' : a 1 • v₁ = (-(a 0)) • u₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
          rw [div_eq_inv_mul, mul_smul, ← h2', smul_smul, inv_mul_cancel₀ h1', one_smul])
      have ha0 : a 0 = 0 := (smul_eq_zero.1 (by simpa [ha1] using hsum)).resolve_right (ιS x₁).1.rep_ne_zero
      fin_cases i <;> assumption
    have hli2 : LinearIndependent K (![u₂, v₂] : Fin 2 → V) := by
      rw [Fintype.linearIndependent_iff]; intro a ha i
      have hsum : a 0 • u₂ + a 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using ha
      have ha1 : a 1 = 0 := by
        by_contra h1'; exact hind_of_ne x₂ y₂ hne2 (-(a 0) / a 1) (by
          have h2' : a 1 • v₂ = (-(a 0)) • u₂ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
          rw [div_eq_inv_mul, mul_smul, ← h2', smul_smul, inv_mul_cancel₀ h1', one_smul])
      have ha0 : a 0 = 0 := (smul_eq_zero.1 (by simpa [ha1] using hsum)).resolve_right (ιS x₂).1.rep_ne_zero
      fin_cases i <;> assumption
    let U := Submodule.span K ({u₁, v₁} : Set V); let W := Submodule.span K ({u₂, v₂} : Set V)
    let b1 : Module.Basis (Fin 2) K U := (Module.Basis.span hli1).map (LinearEquiv.ofEq _ _ (by simp [U, Matrix.range_cons, Set.pair_comm]))
    let b2 : Module.Basis (Fin 2) K W := (Module.Basis.span hli2).map (LinearEquiv.ofEq _ _ (by simp [W, Matrix.range_cons, Set.pair_comm]))
    let ψ : U ≃ₗ[K] W := b1.equiv b2 (Equiv.refl (Fin 2))
    have hb1_0 : (b1 0).1 = u₁ := by simp [b1, Module.Basis.span_apply]
    have hb1_1 : (b1 1).1 = v₁ := by simp [b1, Module.Basis.span_apply]
    have hb2_0 : (b2 0).1 = u₂ := by simp [b2, Module.Basis.span_apply]
    have hb2_1 : (b2 1).1 = v₂ := by simp [b2, Module.Basis.span_apply]
    have hψQ : ∀ z : U, Q (ψ z).1 = Q z.1 := fun z => by
      have hz : z = b1.repr z 0 • b1 0 + b1.repr z 1 • b1 1 := by
        rw [← Fin.sum_univ_two (fun i => b1.repr z i • b1 i)]; exact (b1.sum_repr z).symm
      have hQu1 : Q u₁ = 0 := (ιS x₁).2; have hQv1 : Q v₁ = 0 := (ιS y₁).2
      have hQu2 : Q u₂ = 0 := (ιS x₂).2; have hQv2 : Q v₂ = 0 := (ιS y₂).2
      have hB1 : QuadraticMap.polarBilin Q u₁ v₁ = 0 := (hperp x₁ y₁).1 h1
      have hB2 : QuadraticMap.polarBilin Q u₂ v₂ = 0 := (hperp x₂ y₂).1 h2
      rw [hz, map_add, map_smul, map_smul, b1.equiv_apply, b1.equiv_apply, Equiv.refl_apply, Equiv.refl_apply]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, hb1_0, hb1_1, hb2_0, hb2_1,
        QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQu1, hQv1, hQu2, hQv2,
        ← QuadraticMap.polarBilin_apply_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hB1, hB2]
    obtain ⟨gL, hgQ, hgU⟩ := hPrimLit.wittGeneral.2 K d Q hQ U W ψ hψQ
    have hgu : gL u₁ = u₂ := by have := hgU (b1 0); rw [hb1_0, b1.equiv_apply, Equiv.refl_apply, hb2_0] at this; exact this
    have hgv : gL v₁ = v₂ := by have := hgU (b1 1); rw [hb1_1, b1.equiv_apply, Equiv.refl_apply, hb2_1] at this; exact this
    have hgGOV : gL.toEquiv ∈ GOV K V Q := ⟨gL, rfl, hgQ⟩
    -- Build a nondegenerate subspace `W'` inside `⟨u₁, v₁⟩^⊥` of dim `≥ d - 4 ≥ 6`.
    let UVp : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q u₁) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q v₁)
    have hdimUVp : d - 2 ≤ Module.finrank K UVp := by
      let ev := LinearMap.prod (QuadraticMap.polarBilin Q u₁) (QuadraticMap.polarBilin Q v₁)
      have h1' := LinearMap.finrank_range_add_finrank_ker ev
      have hrg : Module.finrank K (LinearMap.range ev) ≤ 2 := by
        simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ev)
      have hker : LinearMap.ker ev = UVp := by ext z; exact Prod.ext_iff
      rw [hker] at h1'
      have hdV : Module.finrank K V = d := Module.finrank_fin_fun K
      change Module.finrank K (LinearMap.range ev) + Module.finrank K UVp = Module.finrank K V at h1'
      omega
    let radUV : Submodule K UVp :=
      { carrier := {w | ∀ z : UVp, QuadraticMap.polarBilin Q w.1 z.1 = 0}
        add_mem' := fun ha hb z => by simp [ha z, hb z]
        zero_mem' := fun z => by simp
        smul_mem' := fun c _ ha z => by simp [ha z] }
    have hrad_dim : Module.finrank K radUV ≤ 2 := by
      have hle : radUV.map UVp.subtype ≤ U := by
        rintro _ ⟨w, hw, rfl⟩
        have hker : UVp ≤ LinearMap.ker (QuadraticMap.polarBilin Q w.1) := fun z hz => hw ⟨z, hz⟩
        -- `ker (B u₁) ⊓ ker (B v₁) ≤ ker (B w)` implies `w ∈ span {u₁, v₁} = U`.
        let ev := LinearMap.prod (QuadraticMap.polarBilin Q u₁) (QuadraticMap.polarBilin Q v₁)
        obtain ⟨Rc, hRc⟩ := Submodule.exists_isCompl (LinearMap.range ev)
        let proj := Submodule.projectionOnto _ _ hRc
        let gR : LinearMap.range ev →ₗ[K] K :=
          { toFun := fun p => QuadraticMap.polarBilin Q w.1 p.2.choose
            map_add' := fun p q => by
              have hd : (p + q).2.choose - (p.2.choose + q.2.choose) ∈ UVp := by
                have h0 : ev ((p + q).2.choose - (p.2.choose + q.2.choose)) = 0 := by
                  rw [map_sub, map_add, (p + q).2.choose_spec, p.2.choose_spec, q.2.choose_spec, Submodule.coe_add, sub_self]
                exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
              have h0 := hker hd; change QuadraticMap.polarBilin Q w.1 _ = 0 at h0; rw [map_sub, map_add, sub_eq_zero] at h0; exact h0
            map_smul' := fun c p => by
              have hd : (c • p).2.choose - c • p.2.choose ∈ UVp := by
                have h0 : ev ((c • p).2.choose - c • p.2.choose) = 0 := by
                  rw [map_sub, map_smul, (c • p).2.choose_spec, p.2.choose_spec, Submodule.coe_smul, sub_self]
                exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
              have h0 := hker hd; change QuadraticMap.polarBilin Q w.1 _ = 0 at h0; rw [map_sub, map_smul, sub_eq_zero] at h0; exact h0 }
        let φ := gR.comp proj
        have hweq : w.1 = φ (1, 0) • u₁ + φ (0, 1) • v₁ := sub_eq_zero.1 (hQ.1 _ fun z => by
          have heq : φ (ev z) = QuadraticMap.polarBilin Q w.1 z := by
            have hm : ev z ∈ LinearMap.range ev := ⟨z, rfl⟩
            change gR (proj (ev z)) = _; rw [Submodule.projectionOnto_apply_left hRc ⟨ev z, hm⟩]
            have hd : (⟨ev z, hm⟩ : LinearMap.range ev).2.choose - z ∈ UVp := by
              have h0 : ev ((⟨ev z, hm⟩ : LinearMap.range ev).2.choose - z) = 0 := by
                rw [map_sub, hm.choose_spec, sub_self]
              exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
            have h0 := hker hd; change QuadraticMap.polarBilin Q w.1 _ = 0 at h0; rw [map_sub, sub_eq_zero] at h0; exact h0
          have hsp : ev z = QuadraticMap.polarBilin Q u₁ z • (1, 0) + QuadraticMap.polarBilin Q v₁ z • (0, 1) := by ext <;> simp [ev]
          rw [map_sub, map_add, map_smul, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← heq, hsp, map_add, map_smul, map_smul]
          simp only [smul_eq_mul]; ring)
        change w.1 ∈ U
        rw [hweq]; exact U.add_mem (U.smul_mem _ (Submodule.subset_span (by simp))) (U.smul_mem _ (Submodule.subset_span (by simp)))
      have hdimU : Module.finrank K U = 2 := by rw [Module.finrank_eq_card_basis b1, Fintype.card_fin]
      have hmap_fr : Module.finrank K (radUV.map UVp.subtype) = Module.finrank K radUV :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective UVp.subtype Subtype.val_injective radUV)).symm
      have := hmap_fr.symm.trans_le ((Submodule.finrank_mono hle).trans hdimU.le)
      exact this
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl radUV
    have hdimW' : 3 ≤ Module.finrank K W' := by have := Submodule.finrank_add_eq_of_isCompl hW'; omega
    let W'V : Submodule K V := W'.map UVp.subtype
    have hdimW'V : 3 ≤ Module.finrank K W'V := by
      have hW'V_eq : Module.finrank K W'V = Module.finrank K W' :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective UVp.subtype Subtype.val_injective W')).symm
      omega
    have hW'V_le : ∀ z ∈ W'V, z ∈ UVp := by rintro _ ⟨a, -, rfl⟩; exact a.2
    have hW'nd : (QuadraticMap.polarBilin (Q.comp W'V.subtype)).Nondegenerate := by
      have hsep : ∀ a : W'V, (∀ b : W'V, QuadraticMap.polarBilin Q a.1 b.1 = 0) → a = 0 := fun a ha => by
        obtain ⟨a', ha', haeq⟩ := a.2
        have hrad : a' ∈ radUV := fun z => by
          obtain ⟨r, hr, b, hb, rfl⟩ := Submodule.mem_sup.1 (by rw [hW'.codisjoint.eq_top]; trivial : z ∈ radUV ⊔ W')
          rw [Submodule.coe_add, map_add, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
            ← QuadraticMap.polarBilin_apply_apply, hr a', zero_add]
          have := ha ⟨b.1, ⟨b, hb, rfl⟩⟩; rwa [← haeq] at this
        exact Subtype.ext (haeq.symm.trans (congrArg Subtype.val (Submodule.disjoint_def.1 hW'.disjoint a' hrad ha')))
      exact ⟨hsep, fun a ha => hsep a fun b => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact ha b⟩
    have hex_om : ∃ g ∈ OmegaV K V Q, g u₁ = u₂ ∧ g v₁ = v₂ := by
      by_cases hp2 : p = 2
      · by_cases hmem : gL.toEquiv ∈ OmegaV K V Q
        · exact ⟨gL.toEquiv, hmem, hgu, hgv⟩
        · have hidx2 := (htrans.2.2.2.2.1 hp2).1
          have hcard1 := PhaseC_HA.card_quad_eq_c_ge (Q.comp W'V.subtype) hW'nd hdimW'V (1 : K)
          have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W'V - 2) := by
            have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
          obtain ⟨⟨w, -, hQw⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hcard1)
          obtain ⟨t, htGOV, htOm, htv⟩ := (htrans.2.2.2.2.1 hp2).2 w.1 (by change (Q.comp W'V.subtype) w ≠ 0; rw [hQw]; exact one_ne_zero)
          have htu : t u₁ = u₁ := by rw [htv u₁, (hW'V_le w.1 w.2).1, zero_div, zero_smul, add_zero]
          have htv1 : t v₁ = v₁ := by rw [htv v₁, (hW'V_le w.1 w.2).2, zero_div, zero_smul, add_zero]
          exact ⟨gL.toEquiv * t, mul_mem_of_index_two hidx2 (a := ⟨gL.toEquiv, hgGOV⟩) (b := ⟨t, htGOV⟩) hmem htOm,
            by simp [Perm.mul_apply, htu, hgu], by simp [Perm.mul_apply, htv1, hgv]⟩
      · have h2ne : (2 : K) ≠ 0 := by
          intro h20; rcases (Nat.dvd_prime Nat.prime_two).1 ((CharP.cast_eq_zero_iff K p 2).1 (by simpa using h20)) with h1' | h2'
          · exact (Fact.out : p.Prime).ne_one h1'
          · exact hp2 h2'
        have hrc : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp2
        obtain ⟨η, hηnsq⟩ := FiniteField.exists_nonsquare (F := K) hrc
        have hη0 : η ≠ 0 := fun h0 => hηnsq (h0 ▸ ⟨0, by simp⟩)
        have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W'V - 2) := by
          have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
        obtain ⟨⟨w₁V, -, hQw1⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos (PhaseC_HA.card_quad_eq_c_ge (Q.comp W'V.subtype) hW'nd hdimW'V 1))
        obtain ⟨⟨w₂V, -, hQw2⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos (PhaseC_HA.card_quad_eq_c_ge (Q.comp W'V.subtype) hW'nd hdimW'V η))
        obtain ⟨w₁', hw₁', hw₁eq⟩ := w₁V.2
        obtain ⟨w₂', hw₂', hw₂eq⟩ := w₂V.2
        let w₁ : W' := ⟨w₁', hw₁'⟩; let w₂ : W' := ⟨w₂', hw₂'⟩
        have hQ1 : Q w₁.1.1 = 1 := by change Q (UVp.subtype w₁') = 1; rw [hw₁eq]; exact hQw1
        have hQ2 : Q w₂.1.1 = η := by change Q (UVp.subtype w₂') = η; rw [hw₂eq]; exact hQw2
        -- Reflection `r₁` in `w₁` (`∈ GOV \ SOV`) fixing `u₁, v₁`.
        let r₁L : V ≃ₗ[K] V :=
          { toFun := fun x => x - (QuadraticMap.polarBilin Q x w₁.1.1 / Q w₁.1.1) • w₁.1.1
            invFun := fun x => x - (QuadraticMap.polarBilin Q x w₁.1.1 / Q w₁.1.1) • w₁.1.1
            map_add' := fun x y => by simp [map_add, add_div, add_smul]; abel
            map_smul' := fun c x => by simp [map_smul, mul_div_assoc, smul_smul, smul_sub]
            left_inv := fun x => by
              dsimp only; have hB1 : QuadraticMap.polarBilin Q w₁.1.1 w₁.1.1 = 2 * Q w₁.1.1 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
              have h1ne : Q w₁.1.1 ≠ 0 := by rw [hQ1]; exact one_ne_zero
              rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hB1]
              have hsc : (QuadraticMap.polarBilin Q x w₁.1.1 - QuadraticMap.polarBilin Q x w₁.1.1 / Q w₁.1.1 * (2 * Q w₁.1.1)) / Q w₁.1.1 =
                  -(QuadraticMap.polarBilin Q x w₁.1.1 / Q w₁.1.1) := by field_simp [h1ne]; ring
              rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]
            right_inv := fun x => by
              dsimp only; have hB1 : QuadraticMap.polarBilin Q w₁.1.1 w₁.1.1 = 2 * Q w₁.1.1 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
              have h1ne : Q w₁.1.1 ≠ 0 := by rw [hQ1]; exact one_ne_zero
              rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hB1]
              have hsc : (QuadraticMap.polarBilin Q x w₁.1.1 - QuadraticMap.polarBilin Q x w₁.1.1 / Q w₁.1.1 * (2 * Q w₁.1.1)) / Q w₁.1.1 =
                  -(QuadraticMap.polarBilin Q x w₁.1.1 / Q w₁.1.1) := by field_simp [h1ne]; ring
              rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel] }
        have hr1_GOV : r₁L.toEquiv ∈ GOV K V Q := ⟨r₁L, rfl, fun x => by
          have h1ne : Q w₁.1.1 ≠ 0 := by rw [hQ1]; exact one_ne_zero
          change Q (x - (QuadraticMap.polarBilin Q x w₁.1.1 / Q w₁.1.1) • w₁.1.1) = Q x
          rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul Q,
            ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, smul_eq_mul]; field_simp [h1ne]; ring⟩
        have hr1_nSOV : r₁L.toEquiv ∉ SOV K V Q := by
          intro hSOV
          obtain ⟨L, hLdet, hL⟩ := hSOV.2
          have hLr : L = r₁L := linearToPerm_injective K V hL
          have hdet1 : LinearMap.det (r₁L : V →ₗ[K] V) = 1 := by
            rw [← hLr, ← LinearEquiv.coe_det]; exact congrArg Units.val hLdet
          have hw1ne : w₁.1.1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hQ1, h0, map_zero])
          let w1P := LinearMap.ker (QuadraticMap.polarBilin Q w₁.1.1)
          have hBw1 : QuadraticMap.polarBilin Q w₁.1.1 w₁.1.1 ≠ 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, hQ1, mul_one]; exact h2ne
          have hcompl : IsCompl (K ∙ w₁.1.1) w1P := ⟨by
            rw [Submodule.disjoint_def]; intro x hx1 hx2; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx1
            have h0 : c * QuadraticMap.polarBilin Q w₁.1.1 w₁.1.1 = 0 := by
              have := hx2; change QuadraticMap.polarBilin Q w₁.1.1 (c • w₁.1.1) = 0 at this; rwa [map_smul, smul_eq_mul] at this
            rw [(mul_eq_zero.1 h0).resolve_right hBw1, zero_smul], by
            rw [codisjoint_iff, eq_top_iff]; intro x _
            let a := QuadraticMap.polarBilin Q w₁.1.1 x / QuadraticMap.polarBilin Q w₁.1.1 w₁.1.1
            rw [show x = a • w₁.1.1 + (x - a • w₁.1.1) by abel]
            exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
              (by change QuadraticMap.polarBilin Q w₁.1.1 _ = 0; rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hBw1, sub_self])⟩
          let eSplit : (K × w1P) ≃ₗ[K] V :=
            ((LinearEquiv.toSpanNonzeroSingleton K V w₁.1.1 hw1ne).prodCongr (LinearEquiv.refl K w1P)).trans
              (Submodule.prodEquivOfIsCompl (K ∙ w₁.1.1) w1P hcompl)
          have hr1_conj : eSplit.symm.toLinearMap.comp ((r₁L : V →ₗ[K] V).comp eSplit.toLinearMap) =
              LinearMap.prodMap ((-1 : K) • (LinearMap.id : K →ₗ[K] K)) (LinearMap.id : w1P →ₗ[K] w1P) := by
            apply LinearMap.ext; rintro ⟨c, w'⟩; apply eSplit.injective
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
              LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
            have hw1' : QuadraticMap.polarBilin Q w'.1 w₁.1.1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w'.2
            have hB1 : QuadraticMap.polarBilin Q w₁.1.1 w₁.1.1 = 2 * Q w₁.1.1 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
            have h1ne : Q w₁.1.1 ≠ 0 := by rw [hQ1]; exact one_ne_zero
            change (c • w₁.1.1 + w'.1) - (QuadraticMap.polarBilin Q (c • w₁.1.1 + w'.1) w₁.1.1 / Q w₁.1.1) • w₁.1.1 = ((-1 : K) • c) • w₁.1.1 + w'.1
            rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw1', add_zero, hB1]
            have hsc : c * (2 * Q w₁.1.1) / Q w₁.1.1 = 2 * c := by field_simp [h1ne]
            rw [hsc, two_mul, add_smul, smul_eq_mul, neg_one_mul, neg_smul]; abel
          have hdet_eq : LinearMap.det (r₁L : V →ₗ[K] V) = -1 := by
            have h1' := LinearMap.det_conj (r₁L : V →ₗ[K] V) eSplit.symm
            rw [← h1', LinearEquiv.symm_symm, hr1_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
              Module.finrank_self, pow_one, mul_one, LinearMap.det_id, mul_one]
          rw [hdet_eq] at hdet1; exact h2ne (by linear_combination -hdet1)
        have hr1_u : r₁L u₁ = u₁ := by change u₁ - (QuadraticMap.polarBilin Q u₁ w₁.1.1 / Q w₁.1.1) • w₁.1.1 = u₁; rw [w₁.1.2.1, zero_div, zero_smul, sub_zero]
        have hr1_v : r₁L v₁ = v₁ := by change v₁ - (QuadraticMap.polarBilin Q v₁ w₁.1.1 / Q w₁.1.1) • w₁.1.1 = v₁; rw [w₁.1.2.2, zero_div, zero_smul, sub_zero]
        have hSO_idx2 := (htrans.2.2.2.2.2 hp2).1; have hOm_idx2 := (htrans.2.2.2.2.2 hp2).2.1
        have hex_so : ∃ g1 ∈ SOV K V Q, g1 u₁ = u₂ ∧ g1 v₁ = v₂ := by
          by_cases hgSO : gL.toEquiv ∈ SOV K V Q
          · exact ⟨gL.toEquiv, hgSO, hgu, hgv⟩
          · exact ⟨gL.toEquiv * r₁L.toEquiv,
              mul_mem_of_index_two hSO_idx2 (a := ⟨gL.toEquiv, hgGOV⟩) (b := ⟨r₁L.toEquiv, hr1_GOV⟩) hgSO hr1_nSOV,
              by simp [Perm.mul_apply, hr1_u, hgu], by simp [Perm.mul_apply, hr1_v, hgv]⟩
        obtain ⟨g1, hg1SOV, hg1u, hg1v⟩ := hex_so
        by_cases hg1Om : g1 ∈ OmegaV K V Q
        · exact ⟨g1, hg1Om, hg1u, hg1v⟩
        · obtain ⟨r12, hr12SOV, hr12_eq, hr12_om⟩ :=
            (htrans.2.2.2.2.2 hp2).2.2 w₁.1.1 w₂.1.1 (by rw [hQ1]; exact one_ne_zero) (by rw [hQ2]; exact hη0)
          have hr12_nOm : r12 ∉ OmegaV K V Q := by
            rw [hr12_om, hQ1, hQ2]; rintro ⟨a, ha⟩; apply hηnsq; refine ⟨a⁻¹, ?_⟩
            have ha0 : a ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha; exact (div_ne_zero one_ne_zero hη0) ha
            field_simp [hη0, ha0] at ha ⊢; linear_combination -ha
          have hr12_u : r12 u₁ = u₁ := by rw [hr12_eq u₁, w₂.1.2.1, zero_div, zero_smul, sub_zero, w₁.1.2.1, zero_div, zero_smul, sub_zero]
          have hr12_v : r12 v₁ = v₁ := by rw [hr12_eq v₁, w₂.1.2.2, zero_div, zero_smul, sub_zero, w₁.1.2.2, zero_div, zero_smul, sub_zero]
          exact ⟨g1 * r12, mul_mem_of_index_two hOm_idx2 (a := ⟨g1, hg1SOV⟩) (b := ⟨r12, hr12SOV⟩) hg1Om hr12_nOm,
            by simp [Perm.mul_apply, hr12_u, hg1u], by simp [Perm.mul_apply, hr12_v, hg1v]⟩
    obtain ⟨g, hgOm, hgu', hgv'⟩ := hex_om
    obtain ⟨h, hh, hheq⟩ := hlift g hgOm
    obtain ⟨cx, hcx⟩ := hheq x₁; obtain ⟨cy, hcy⟩ := hheq y₁
    refine ⟨h, hh, ιS.injective (Subtype.ext ?_), ιS.injective (Subtype.ext ?_)⟩
    · rw [← Projectivization.mk_rep (ιS (h x₁)).1, ← Projectivization.mk_rep (ιS x₂).1]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨cx, by change cx • u₂ = (ιS (h x₁)).1.rep; rw [← hgu']; exact hcx.symm⟩
    · rw [← Projectivization.mk_rep (ιS (h y₁)).1, ← Projectivization.mk_rep (ιS y₂).1]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨cy, by change cy • v₂ = (ιS (h y₁)).1.rep; rw [← hgv']; exact hcy.symm⟩
  · -- Transitivity on ordered non-collinear pairs directly via `htrans.2.1` (hyperbolic pair transitivity).
    intro x₁ y₁ x₂ y₂ _ h1 _ h2
    have hB1 := (hB_perp_iff x₁ y₁).1 h1; have hB2 := (hB_perp_iff x₂ y₂).1 h2
    let v₁ := (QuadraticMap.polarBilin Q (ιS x₁).1.rep (ιS y₁).1.rep)⁻¹ • (ιS y₁).1.rep
    let v₂ := (QuadraticMap.polarBilin Q (ιS x₂).1.rep (ιS y₂).1.rep)⁻¹ • (ιS y₂).1.rep
    obtain ⟨g, hgOm, hgu, hgv⟩ := htrans.2.1 (ιS x₁).1.rep v₁ (ιS x₂).1.rep v₂
      (ιS x₁).2 (by dsimp only [v₁]; rw [QuadraticMap.map_smul, (ιS y₁).2, smul_zero])
      (by dsimp only [v₁]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hB1])
      (ιS x₂).2 (by dsimp only [v₂]; rw [QuadraticMap.map_smul, (ιS y₂).2, smul_zero])
      (by dsimp only [v₂]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hB2])
    obtain ⟨h, hh, hheq⟩ := hlift g hgOm
    obtain ⟨cx, hcx⟩ := hheq x₁; obtain ⟨cy, hcy⟩ := hheq y₁
    have hgL : ∀ (a : K) x, g (a • x) = a • g x := by
      obtain ⟨L, hL⟩ := OmegaV_le_GLV K V Q hgOm; intro a x; rw [← hL]; exact L.map_smul a x
    have hgy : g (ιS y₁).1.rep = (QuadraticMap.polarBilin Q (ιS x₁).1.rep (ιS y₁).1.rep *
        (QuadraticMap.polarBilin Q (ιS x₂).1.rep (ιS y₂).1.rep)⁻¹) • (ιS y₂).1.rep := by
      have h1' := congrArg (QuadraticMap.polarBilin Q (ιS x₁).1.rep (ιS y₁).1.rep • ·) hgv
      rw [← hgL] at h1'
      have hlv : QuadraticMap.polarBilin Q (ιS x₁).1.rep (ιS y₁).1.rep • v₁ = (ιS y₁).1.rep := by
        dsimp only [v₁]; rw [smul_smul, mul_inv_cancel₀ hB1, one_smul]
      rw [hlv] at h1'; dsimp only [v₂] at h1'; rw [smul_smul] at h1'; exact h1'
    refine ⟨h, hh, ιS.injective (Subtype.ext ?_), ιS.injective (Subtype.ext ?_)⟩
    · rw [← Projectivization.mk_rep (ιS (h x₁)).1, ← Projectivization.mk_rep (ιS x₂).1]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨cx, by rw [← hgu]; exact hcx.symm⟩
    · rw [← Projectivization.mk_rep (ιS (h y₁)).1, ← Projectivization.mk_rep (ιS y₂).1]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2
        ⟨cy * Units.mk0 (QuadraticMap.polarBilin Q (ιS x₁).1.rep (ιS y₁).1.rep *
          (QuadraticMap.polarBilin Q (ιS x₂).1.rep (ιS y₂).1.rep)⁻¹) (mul_ne_zero hB1 (inv_ne_zero hB2)),
        by rw [hcy, hgy]; simp [Units.smul_def, smul_smul]⟩
  · -- Diameter 2 for non-collinear graph: given `x ≠ y`, `x ⊥ y`, find singular `z` non-orthogonal to both.
    intro x y hxy hcol
    set ux := (ιS x).1.rep; set uy := (ιS y).1.rep
    have hBxy : QuadraticMap.polarBilin Q ux uy = 0 := (hperp x y).1 hcol
    obtain ⟨u0, hu0⟩ : ∃ u0 : V, QuadraticMap.polarBilin Q ux u0 ≠ 0 := by
      by_contra h; push Not at h; exact (ιS x).1.rep_ne_zero (hQ.1 ux h)
    let u0' := (QuadraticMap.polarBilin Q ux u0)⁻¹ • u0
    have hBu0' : QuadraticMap.polarBilin Q ux u0' = 1 := by
      dsimp only [u0']; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu0]
    let x' := u0' - Q u0' • ux
    have hQux : Q ux = 0 := (ιS x).2
    have hQx' : Q x' = 0 := by
      change Q (u0' - Q u0' • ux) = 0; generalize hu0'_eq : u0' = z0; rw [hu0'_eq] at hBu0'
      rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQux, smul_zero, add_zero,
        ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBu0']; ring
    have hBxx' : QuadraticMap.polarBilin Q ux x' = 1 := by
      change QuadraticMap.polarBilin Q ux (u0' - Q u0' • ux) = 1
      rw [map_sub, hBu0', map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
        hQux, smul_zero, mul_zero, sub_zero]
    by_cases hyx' : QuadraticMap.polarBilin Q uy x' ≠ 0
    · obtain ⟨z, cz, hcz⟩ := hidxOf x' (fun h0 => one_ne_zero (by rw [← hBxx', h0, map_zero])) hQx'
      have hxz : QuadraticMap.polarBilin Q ux (ιS z).1.rep ≠ 0 := by rw [hcz, map_smul, smul_eq_mul, hBxx', mul_one]; exact cz.ne_zero
      have hzy : QuadraticMap.polarBilin Q (ιS z).1.rep uy ≠ 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply,
          hcz, map_smul, smul_eq_mul]; exact mul_ne_zero cz.ne_zero hyx'
      exact ⟨z, fun h => hxz (by rw [h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, (ιS x).2, smul_zero]),
        fun h => hzy (by rw [h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, (ιS y).2, smul_zero]),
        (hB_perp_iff x z).2 hxz, (hB_perp_iff z y).2 hzy⟩
    · push Not at hyx'
      let W : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q ux) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q x')
      have huyW : uy ∈ W := ⟨hBxy, by
        change QuadraticMap.polarBilin Q x' uy = 0
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact hyx'⟩
      have hW_nd : (QuadraticMap.polarBilin (Q.comp W.subtype)).Nondegenerate := by
        have hsep : ∀ u : W, (∀ v : W, QuadraticMap.polarBilin Q u.1 v.1 = 0) → u = 0 := fun u hu => by
          apply Subtype.ext; apply hQ.1 u.1; intro v
          let a := QuadraticMap.polarBilin Q ux v; let b := QuadraticMap.polarBilin Q x' v
          have hx'x : QuadraticMap.polarBilin Q x' ux = 1 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBxx']
          have hxx : QuadraticMap.polarBilin Q ux ux = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, (ιS x).2, smul_zero]
          have hx'x' : QuadraticMap.polarBilin Q x' x' = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQx', smul_zero]
          let v0 : W := ⟨v - b • ux - a • x', ⟨by
            change QuadraticMap.polarBilin Q ux _ = 0; simp only [map_sub, map_smul, smul_eq_mul, hxx, hBxx']; ring, by
            change QuadraticMap.polarBilin Q x' _ = 0; simp only [map_sub, map_smul, smul_eq_mul, hx'x, hx'x']; ring⟩⟩
          have hv : v = v0.1 + b • ux + a • x' := by dsimp only [v0]; abel
          have hux' : QuadraticMap.polarBilin Q u.1 ux = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact u.2.1
          have hux'' : QuadraticMap.polarBilin Q u.1 x' = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact u.2.2
          rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hux', hux'', mul_zero, mul_zero, add_zero, add_zero]
          exact hu v0
        exact ⟨hsep, fun u hu => hsep u fun v => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hu v⟩
      obtain ⟨v0, hv0⟩ : ∃ v0 : W, QuadraticMap.polarBilin Q uy v0.1 ≠ 0 := by
        by_contra h; push Not at h; exact (ιS y).1.rep_ne_zero (congrArg Subtype.val (hW_nd.1 ⟨uy, huyW⟩ h))
      let v0' : W := (QuadraticMap.polarBilin Q uy v0.1)⁻¹ • v0
      have hBv0' : QuadraticMap.polarBilin Q uy v0'.1 = 1 := by
        change QuadraticMap.polarBilin Q uy ((QuadraticMap.polarBilin Q uy v0.1)⁻¹ • v0.1) = 1; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv0]
      let y' : W := v0' - Q v0'.1 • ⟨uy, huyW⟩
      have hQy' : Q y'.1 = 0 := by
        change Q (v0'.1 - Q v0'.1 • uy) = 0
        rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, (ιS y).2, smul_zero, add_zero,
          ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
          QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBv0']; ring
      have hByy' : QuadraticMap.polarBilin Q uy y'.1 = 1 := by
        change QuadraticMap.polarBilin Q uy (v0'.1 - Q v0'.1 • uy) = 1
        rw [map_sub, map_smul, smul_eq_mul, hBv0', QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
          (ιS y).2, smul_zero, mul_zero, sub_zero]
      let w := x' + y'.1
      have hQw : Q w = 0 := by
        rw [QuadraticMap.map_add Q, hQx', hQy', ← QuadraticMap.polarBilin_apply_apply, y'.2.2]; ring
      have hBxw : QuadraticMap.polarBilin Q ux w = 1 := by rw [map_add, hBxx', y'.2.1, add_zero]
      have hByw : QuadraticMap.polarBilin Q uy w = 1 := by rw [map_add, hyx', hByy', zero_add]
      obtain ⟨z, cz, hcz⟩ := hidxOf w (fun h0 => one_ne_zero (by rw [← hBxw, h0, map_zero])) hQw
      have hxz : QuadraticMap.polarBilin Q ux (ιS z).1.rep ≠ 0 := by rw [hcz, map_smul, smul_eq_mul, hBxw, mul_one]; exact cz.ne_zero
      have hzy : QuadraticMap.polarBilin Q (ιS z).1.rep uy ≠ 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply,
          hcz, map_smul, smul_eq_mul, hByw, mul_one]; exact cz.ne_zero
      exact ⟨z, fun h => hxz (by rw [h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, (ιS x).2, smul_zero]),
        fun h => hzy (by rw [h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, (ιS y).2, smul_zero]),
        (hB_perp_iff x z).2 hxz, (hB_perp_iff z y).2 hzy⟩

/-- For `PSU ≤ H ≤ PΓU` (`d ≥ 10`), the isotropic-point action is `Rank3PolarAction`. -/
theorem polar_rank3_su (hPrimLit : PrimitiveLiterature) {p f d M : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd10 : 10 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)) (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    {H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))))}
    (hSU : PSU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ≤ H)
    (hH_le : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
    (hinvS : ∀ π ∈ H, ∀ P, P ∈ SingPtsU B ↔ π P ∈ SingPtsU B)
    {H_M : Subgroup (Perm (Fin M))}
    (ιS : Fin M ≃ {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // P ∈ SingPtsU B})
    (hconj : H_M.map (Equiv.permCongrHom ιS).toMonoidHom = (restrictPermSub (H := H) (SingPtsU B) hinvS).range)
    {perpS : Fin M → Fin M → Bool}
    (hperp : ∀ x y : Fin M, perpS x y = true ↔ B (ιS x).1.rep (ιS y).1.rep = 0) :
    Rank3PolarAction H_M perpS := by
  classical
  let K := GaloisField p (2 * f); let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hσ_nz : ∀ c : Kˣ, σ c ≠ 0 := fun c h => c.ne_zero (σ.injective (h.trans (map_zero σ).symm))
  have hB_perp_iff : ∀ x y : Fin M, perpS x y = false ↔ B (ιS x).1.rep (ιS y).1.rep ≠ 0 :=
    fun x y => by rw [Bool.eq_false_iff, ne_eq, hperp]
  have hidxOf : ∀ v : V, v ≠ 0 → B v v = 0 → ∃ (idx : Fin M) (c : Kˣ), (ιS idx).1.rep = (c : K) • v := by
    intro v hv0 hBv
    let P : ℙ K V := Projectivization.mk K v hv0
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P)
    have hPs : P ∈ SingPtsU B := by
      change B P.rep P.rep = 0
      rw [← hc, Units.smul_def, hermitian_smul_left hB, hB.2.1, hBv, mul_zero, mul_zero]
    let idx := ιS.symm ⟨P, hPs⟩
    have heq : (ιS idx).1 = P := congrArg Subtype.val (ιS.apply_symm_apply ⟨P, hPs⟩)
    exact ⟨idx, c, by rw [heq, ← hc]; rfl⟩
  have hlift : ∀ g ∈ SUV K V B, ∃ h ∈ H_M, ∀ x : Fin M, ∃ c : Kˣ, (ιS (h x)).1.rep = (c : K) • g (ιS x).1.rep := by
    intro g hgSU
    have hgGL : g ∈ GammaL K V := GLV_le_GammaL K V (SLV_le_GLV K V hgSU.2)
    let gG : GammaL K V := ⟨g, hgGL⟩
    have hπH : projHom K V gG ∈ H := hSU ⟨g, hgSU, fun v hv =>
      ⟨GammaL_apply_ne_zero gG hv, projPerm_mk gG v hv (GammaL_apply_ne_zero gG hv)⟩⟩
    have hmem : restrictPermSub (H := H) (SingPtsU B) hinvS ⟨projHom K V gG, hπH⟩ ∈
        H_M.map (Equiv.permCongrHom ιS).toMonoidHom := hconj ▸ ⟨⟨projHom K V gG, hπH⟩, rfl⟩
    obtain ⟨h, hh, hheq⟩ := hmem
    refine ⟨h, hh, fun x => ?_⟩
    have h1 : (ιS (h (ιS.symm (ιS x)))).1 = projHom K V gG (ιS x).1 :=
      congrArg Subtype.val (Equiv.congr_fun hheq (ιS x))
    rw [Equiv.symm_apply_apply] at h1
    have hmk : Projectivization.mk K (ιS (h x)).1.rep (ιS (h x)).1.rep_ne_zero =
        Projectivization.mk K (g (ιS x).1.rep) (GammaL_apply_ne_zero gG (ιS x).1.rep_ne_zero) := by
      conv_lhs => rw [Projectivization.mk_rep, h1, ← Projectivization.mk_rep (ιS x).1]
      rw [show projHom K V gG = projPerm gG from rfl,
        projPerm_mk gG (ιS x).1.rep (ιS x).1.rep_ne_zero (GammaL_apply_ne_zero gG (ιS x).1.rep_ne_zero)]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hmk; exact ⟨c, hc.symm⟩
  have hinv : ∀ h ∈ H_M, ∀ x y, perpS (h x) (h y) = perpS x y := fun h hh x y => by
    apply Bool.eq_iff_iff.2; rw [hperp, hperp]
    have hmem : Equiv.permCongr ιS h ∈ (restrictPermSub (H := H) (SingPtsU B) hinvS).range :=
      hconj ▸ Subgroup.mem_map_of_mem _ hh
    obtain ⟨⟨π, hπH⟩, hπeq⟩ := hmem
    obtain ⟨g, ⟨_, τ, c, hc0, _, hgB⟩, hproj⟩ := hH_le hπH
    have hmk : ∀ z : Fin M, ∃ t : Kˣ, (ιS (h z)).1.rep = (t : K) • g (ιS z).1.rep := fun z => by
      have h1 := congrArg Subtype.val (Equiv.congr_fun hπeq (ιS z))
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, restrictPermSub_apply] at h1
      obtain ⟨hne, h2⟩ := hproj (ιS z).1.rep (ιS z).1.rep_ne_zero
      have h3 : Projectivization.mk K (ιS (h z)).1.rep (ιS (h z)).1.rep_ne_zero = Projectivization.mk K (g (ιS z).1.rep) hne := by
        rw [Projectivization.mk_rep, ← h1, ← h2, Projectivization.mk_rep]
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h3; exact ⟨t, ht.symm⟩
    obtain ⟨tx, htx⟩ := hmk x; obtain ⟨ty, hty⟩ := hmk y
    rw [htx, hty, hermitian_smul_left hB, hB.2.1, hgB]
    simp only [mul_eq_zero, hσ_nz tx, ty.ne_zero, hc0, false_or]
    exact ⟨fun h0 => τ.injective (h0.trans (map_zero τ).symm), fun h0 => by rw [h0, map_zero]⟩
  have hind_of_ne : ∀ x y : Fin M, x ≠ y → ∀ a : K, (ιS y).1.rep ≠ a • (ιS x).1.rep := fun x y hxy a h => by
    have ha : a ≠ 0 := fun h0 => (ιS y).1.rep_ne_zero (by rw [h, h0, zero_smul])
    apply hxy; apply ιS.injective; apply Subtype.ext
    rw [← Projectivization.mk_rep (ιS x).1, ← Projectivization.mk_rep (ιS y).1]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨(Units.mk0 a ha)⁻¹, by
      change a⁻¹ • (ιS y).1.rep = (ιS x).1.rep; rw [h, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩
  -- Shared `SU` Witt-extension + determinant-1 adjustment on `⟨u₁, v₁⟩^⊥` for any linearly independent isotropic pair.
  have htrans_pair : ∀ (c : K) (u₁ v₁ u₂ v₂ : V), u₁ ≠ 0 → v₁ ≠ 0 → u₂ ≠ 0 → v₂ ≠ 0 →
      B u₁ u₁ = 0 → B v₁ v₁ = 0 → B u₂ u₂ = 0 → B v₂ v₂ = 0 →
      (∀ a : K, v₁ ≠ a • u₁) → (∀ a : K, v₂ ≠ a • u₂) → B u₁ v₁ = c → B u₂ v₂ = c →
      ∃ g ∈ SUV K V B, g u₁ = u₂ ∧ g v₁ = v₂ := by
    intro c u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2 hBu1 hBv1 hBu2 hBv2 hind1 hind2 hB1 hB2
    have hli1 : LinearIndependent K (![u₁, v₁] : Fin 2 → V) := by
      rw [Fintype.linearIndependent_iff]; intro a ha i
      have hsum : a 0 • u₁ + a 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using ha
      have ha1 : a 1 = 0 := by
        by_contra h1'; exact hind1 (-(a 0) / a 1) (by
          have h2' : a 1 • v₁ = (-(a 0)) • u₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
          rw [div_eq_inv_mul, mul_smul, ← h2', smul_smul, inv_mul_cancel₀ h1', one_smul])
      have ha0 : a 0 = 0 := (smul_eq_zero.1 (by simpa [ha1] using hsum)).resolve_right hu1
      fin_cases i <;> assumption
    have hli2 : LinearIndependent K (![u₂, v₂] : Fin 2 → V) := by
      rw [Fintype.linearIndependent_iff]; intro a ha i
      have hsum : a 0 • u₂ + a 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using ha
      have ha1 : a 1 = 0 := by
        by_contra h1'; exact hind2 (-(a 0) / a 1) (by
          have h2' : a 1 • v₂ = (-(a 0)) • u₂ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
          rw [div_eq_inv_mul, mul_smul, ← h2', smul_smul, inv_mul_cancel₀ h1', one_smul])
      have ha0 : a 0 = 0 := (smul_eq_zero.1 (by simpa [ha1] using hsum)).resolve_right hu2
      fin_cases i <;> assumption
    let U := Submodule.span K ({u₁, v₁} : Set V); let W := Submodule.span K ({u₂, v₂} : Set V)
    let b1 : Module.Basis (Fin 2) K U := (Module.Basis.span hli1).map (LinearEquiv.ofEq _ _ (by simp [U, Matrix.range_cons, Set.pair_comm]))
    let b2 : Module.Basis (Fin 2) K W := (Module.Basis.span hli2).map (LinearEquiv.ofEq _ _ (by simp [W, Matrix.range_cons, Set.pair_comm]))
    let ψ : U ≃ₗ[K] W := b1.equiv b2 (Equiv.refl (Fin 2))
    have hb1_0 : (b1 0).1 = u₁ := by simp [b1, Module.Basis.span_apply]
    have hb1_1 : (b1 1).1 = v₁ := by simp [b1, Module.Basis.span_apply]
    have hb2_0 : (b2 0).1 = u₂ := by simp [b2, Module.Basis.span_apply]
    have hb2_1 : (b2 1).1 = v₂ := by simp [b2, Module.Basis.span_apply]
    have hψB : ∀ x y : U, B (ψ x).1 (ψ y).1 = B x.1 y.1 := fun x y => by
      have hx : x = b1.repr x 0 • b1 0 + b1.repr x 1 • b1 1 := by
        rw [← Fin.sum_univ_two (fun i => b1.repr x i • b1 i)]; exact (b1.sum_repr x).symm
      have hy : y = b1.repr y 0 • b1 0 + b1.repr y 1 • b1 1 := by
        rw [← Fin.sum_univ_two (fun i => b1.repr y i • b1 i)]; exact (b1.sum_repr y).symm
      rw [hx, hy, map_add, map_add, map_smul, map_smul, map_smul, map_smul, b1.equiv_apply, b1.equiv_apply,
        Equiv.refl_apply, Equiv.refl_apply]
      have hB1' : B v₁ u₁ = σ c := by rw [hB.2.2.1, hB1]
      have hB2' : B v₂ u₂ = σ c := by rw [hB.2.2.1, hB2]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, hb1_0, hb1_1, hb2_0, hb2_1,
        hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, hBu1, hBv1, hBu2, hBv2, hB1, hB2, hB1', hB2']
    obtain ⟨gL, hgB, hgU⟩ := hPrimLit.wittGeneral.1 K σ d B hσ hne hB U W ψ hψB
    have hgu : gL u₁ = u₂ := by have := hgU (b1 0); rw [hb1_0, b1.equiv_apply, Equiv.refl_apply, hb2_0] at this; exact this
    have hgv : gL v₁ = v₂ := by have := hgU (b1 1); rw [hb1_1, b1.equiv_apply, Equiv.refl_apply, hb2_1] at this; exact this
    -- Pick anisotropic `a ∈ ⟨u₁, v₁⟩^⊥` to adjust `det gL` to `1`.
    let UVp : Submodule K V :=
      { carrier := {w | B u₁ w = 0 ∧ B v₁ w = 0}
        add_mem' := fun ha hb => ⟨by change B u₁ (_ + _) = 0; rw [hB.1, ha.1, hb.1, add_zero],
          by change B v₁ (_ + _) = 0; rw [hB.1, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨hermitian_zero_right hB u₁, hermitian_zero_right hB v₁⟩
        smul_mem' := fun r _ ha => ⟨by change B u₁ (r • _) = 0; rw [hB.2.1, ha.1, mul_zero],
          by change B v₁ (r • _) = 0; rw [hB.2.1, ha.2, mul_zero]⟩ }
    have hdimUVp : d - 2 ≤ Module.finrank K UVp := by
      let ev : V →ₗ[K] (K × K) := LinearMap.prod
        { toFun := B u₁, map_add' := hB.1 u₁, map_smul' := fun r x => hB.2.1 r u₁ x }
        { toFun := B v₁, map_add' := hB.1 v₁, map_smul' := fun r x => hB.2.1 r v₁ x }
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      have hrg : Module.finrank K (LinearMap.range ev) ≤ 2 := by
        simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ev)
      have hker : LinearMap.ker ev = UVp := by ext w; exact Prod.ext_iff
      rw [hker, Module.finrank_fin_fun] at h1; omega
    let radUV : Submodule K UVp :=
      { carrier := {w | ∀ z : UVp, B w.1 z.1 = 0}
        add_mem' := fun ha hb z => by change B (_ + _) _ = 0; rw [hermitian_add_left hB, ha z, hb z, add_zero]
        zero_mem' := fun z => hermitian_zero_left hB z.1
        smul_mem' := fun r _ ha z => by change B (r • _) _ = 0; rw [hermitian_smul_left hB, ha z, mul_zero] }
    have hrad_dim : Module.finrank K radUV ≤ 2 := by
      have hle : radUV.map UVp.subtype ≤ U := by
        rintro _ ⟨w, hw, rfl⟩
        let ev : V →ₗ[K] (K × K) := LinearMap.prod
          { toFun := B u₁, map_add' := hB.1 u₁, map_smul' := fun r x => hB.2.1 r u₁ x }
          { toFun := B v₁, map_add' := hB.1 v₁, map_smul' := fun r x => hB.2.1 r v₁ x }
        obtain ⟨Rc, hRc⟩ := Submodule.exists_isCompl (LinearMap.range ev)
        let proj := Submodule.projectionOnto _ _ hRc
        let gR : LinearMap.range ev →ₗ[K] K :=
          { toFun := fun p => B w.1 p.2.choose
            map_add' := fun p q => by
              have hd : (p + q).2.choose - (p.2.choose + q.2.choose) ∈ UVp := by
                have h0 : ev ((p + q).2.choose - (p.2.choose + q.2.choose)) = 0 := by
                  rw [map_sub, map_add, (p + q).2.choose_spec, p.2.choose_spec, q.2.choose_spec, Submodule.coe_add, sub_self]
                exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
              have h0 := hw ⟨_, hd⟩; rw [hermitian_sub_right hB, hB.1, sub_eq_zero] at h0; exact h0
            map_smul' := fun r p => by
              have hd : (r • p).2.choose - r • p.2.choose ∈ UVp := by
                have h0 : ev ((r • p).2.choose - r • p.2.choose) = 0 := by
                  rw [map_sub, map_smul, (r • p).2.choose_spec, p.2.choose_spec, Submodule.coe_smul, sub_self]
                exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
              have h0 := hw ⟨_, hd⟩; rw [hermitian_sub_right hB, hB.2.1, sub_eq_zero] at h0; exact h0 }
        let φ := gR.comp proj
        have hweq : w.1 = σ.symm (φ (1, 0)) • u₁ + σ.symm (φ (0, 1)) • v₁ := sub_eq_zero.1 (hB.2.2.2 _ fun z => by
          have heq : φ (ev z) = B w.1 z := by
            have hm : ev z ∈ LinearMap.range ev := ⟨z, rfl⟩
            change gR (proj (ev z)) = _; rw [Submodule.projectionOnto_apply_left hRc ⟨ev z, hm⟩]
            have hd : (⟨ev z, hm⟩ : LinearMap.range ev).2.choose - z ∈ UVp := by
              have h0 : ev ((⟨ev z, hm⟩ : LinearMap.range ev).2.choose - z) = 0 := by
                rw [map_sub, hm.choose_spec, sub_self]
              exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
            have h0 := hw ⟨_, hd⟩; rw [hermitian_sub_right hB, sub_eq_zero] at h0; exact h0
          have hsp : ev z = B u₁ z • (1, 0) + B v₁ z • (0, 1) := by ext <;> simp [ev]
          rw [hermitian_sub_left hB, hermitian_add_left hB, hermitian_smul_left hB, hermitian_smul_left hB,
            RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← heq, hsp, map_add, map_smul, map_smul]
          simp only [smul_eq_mul]; ring)
        change w.1 ∈ U
        rw [hweq]; exact U.add_mem (U.smul_mem _ (Submodule.subset_span (by simp))) (U.smul_mem _ (Submodule.subset_span (by simp)))
      have hdimU : Module.finrank K U = 2 := by rw [Module.finrank_eq_card_basis b1, Fintype.card_fin]
      have hmap_fr : Module.finrank K (radUV.map UVp.subtype) = Module.finrank K radUV :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective UVp.subtype Subtype.val_injective radUV)).symm
      exact hmap_fr.symm.trans_le ((Submodule.finrank_mono hle).trans hdimU.le)
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl radUV
    have hdimW' : 3 ≤ Module.finrank K W' := by have := Submodule.finrank_add_eq_of_isCompl hW'; omega
    have hBW' : IsHermitianForm σ (fun x y : W' => B x.1.1 y.1.1) :=
      ⟨fun a b c => hB.1 a.1.1 b.1.1 c.1.1, fun r a b => hB.2.1 r a.1.1 b.1.1, fun a b => hB.2.2.1 a.1.1 b.1.1,
       fun a ha => Subtype.ext (Submodule.disjoint_def.1 hW'.disjoint a.1 (fun z => by
         obtain ⟨r, hr, b, hb, rfl⟩ := Submodule.mem_sup.1 (by rw [hW'.codisjoint.eq_top]; trivial : z ∈ radUV ⊔ W')
         change B a.1.1 (r.1 + b.1) = 0
         rw [hB.1, hB.2.2.1 a.1.1 r.1, hr a.1, map_zero, zero_add]; exact ha ⟨b, hb⟩) a.2)⟩
    have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W' - 2) := by
      have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
    obtain ⟨⟨a, -, hBa⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos (PhaseC_HA.card_herm_eq_c_ge hσ hne hBW' (by change 2 ≤ Module.finrank K W'; omega) (map_one σ)))
    have hBa1 : B a.1.1 a.1.1 = 1 := hBa
    have ha0 : a.1.1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hBa1, h0, hermitian_zero_left hB])
    have hdet_norm := herm_det_norm_one hB gL hgB
    have hgL_det_ne : LinearMap.det (gL : V →ₗ[K] V) ≠ 0 := by
      have h := LinearMap.det_comp (gL.symm : V →ₗ[K] V) (gL : V →ₗ[K] V)
      simp only [LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.det_id] at h
      exact right_ne_zero_of_mul_eq_one h.symm
    let ζ : K := (LinearMap.det (gL : V →ₗ[K] V))⁻¹
    have hζ0 : ζ ≠ 0 := inv_ne_zero hgL_det_ne
    have hζnorm : σ ζ * ζ = 1 := by simp only [ζ, map_inv₀, ← mul_inv, hdet_norm, inv_one]
    let aP : Submodule K V :=
      { carrier := {x | B a.1.1 x = 0}
        add_mem' := fun hx hy => by change B a.1.1 (_ + _) = 0; rw [hB.1, hx, hy, add_zero]
        zero_mem' := hermitian_zero_right hB a.1.1
        smul_mem' := fun r _ hx => by change B a.1.1 (r • _) = 0; rw [hB.2.1, hx, mul_zero] }
    have hcompl : IsCompl (K ∙ a.1.1) aP := ⟨by
      rw [Submodule.disjoint_def]; intro x hx1 hx2; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx1
      have h0 : r * B a.1.1 a.1.1 = 0 := by have := hx2; change B a.1.1 (r • a.1.1) = 0 at this; rwa [hB.2.1] at this
      rw [(mul_eq_zero.1 h0).resolve_right (by rw [hBa1]; exact one_ne_zero), zero_smul], by
      rw [codisjoint_iff, eq_top_iff]; intro x _
      let t := B a.1.1 x / B a.1.1 a.1.1
      rw [show x = t • a.1.1 + (x - t • a.1.1) by abel]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (by change B a.1.1 _ = 0; rw [hermitian_sub_right hB, hB.2.1, div_mul_cancel₀ _ (by rw [hBa1]; exact one_ne_zero), sub_self])⟩
    let eSplit : (K × aP) ≃ₗ[K] V :=
      ((LinearEquiv.toSpanNonzeroSingleton K V a.1.1 ha0).prodCongr (LinearEquiv.refl K aP)).trans
        (Submodule.prodEquivOfIsCompl (K ∙ a.1.1) aP hcompl)
    let diagL : (K × aP) ≃ₗ[K] (K × aP) :=
      { toFun := fun p => (ζ * p.1, p.2), invFun := fun p => (ζ⁻¹ * p.1, p.2)
        map_add' := fun p q => by ext <;> simp [mul_add]
        map_smul' := fun r p => by ext <;> simp [mul_left_comm]
        left_inv := fun ⟨r, w'⟩ => by simp [← mul_assoc, inv_mul_cancel₀ hζ0]
        right_inv := fun ⟨r, w'⟩ => by simp [← mul_assoc, mul_inv_cancel₀ hζ0] }
    let hL : V ≃ₗ[K] V := eSplit.symm.trans (diagL.trans eSplit)
    have hhL_apply : ∀ (r : K) (w' : aP), hL (r • a.1.1 + w'.1) = (ζ * r) • a.1.1 + w'.1 := fun r w' => by
      have h1 : eSplit (r, w') = r • a.1.1 + w'.1 := rfl
      rw [← h1]; change eSplit (diagL (eSplit.symm (eSplit (r, w')))) = _; rw [LinearEquiv.symm_apply_apply]; rfl
    have hhL_B : ∀ x y : V, B (hL x) (hL y) = B x y := fun x y => by
      obtain ⟨⟨cx, wx⟩, rfl⟩ := eSplit.surjective x; obtain ⟨⟨cy, wy⟩, rfl⟩ := eSplit.surjective y
      change B (hL (cx • a.1.1 + wx.1)) (hL (cy • a.1.1 + wy.1)) = B (cx • a.1.1 + wx.1) (cy • a.1.1 + wy.1)
      rw [hhL_apply, hhL_apply]
      have h1 : B wx.1 a.1.1 = 0 := by rw [hB.2.2.1, wx.2, map_zero]
      have h4 : B a.1.1 wy.1 = 0 := wy.2
      simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, h1, h4, mul_zero, add_zero, map_mul]
      linear_combination (σ cx * cy * B a.1.1 a.1.1) * hζnorm
    have hhL_det : LinearMap.det (hL : V →ₗ[K] V) = ζ := by
      have h1 : (hL : V →ₗ[K] V) = eSplit.toLinearMap.comp ((diagL : (K × aP) →ₗ[K] (K × aP)).comp eSplit.symm.toLinearMap) := rfl
      rw [h1, LinearMap.det_conj]
      have hdm : (diagL : (K × aP) →ₗ[K] (K × aP)) = LinearMap.prodMap (ζ • (LinearMap.id : K →ₗ[K] K)) (LinearMap.id : aP →ₗ[K] aP) := by
        apply LinearMap.ext; rintro ⟨r, w'⟩; rfl
      rw [hdm, LinearMap.det_prodMap, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, LinearMap.det_id, mul_one, mul_one]
    let kL : V ≃ₗ[K] V := hL.trans gL
    have hk_det : LinearMap.det (kL : V →ₗ[K] V) = 1 := by
      have hc : (kL : V →ₗ[K] V) = (gL : V →ₗ[K] V).comp (hL : V →ₗ[K] V) := rfl
      rw [hc, LinearMap.det_comp, hhL_det]; exact mul_inv_cancel₀ hgL_det_ne
    have hhL_u1 : hL u₁ = u₁ := by simpa using hhL_apply 0 ⟨u₁, by change B a.1.1 u₁ = 0; rw [hB.2.2.1, a.1.2.1, map_zero]⟩
    have hhL_v1 : hL v₁ = v₁ := by simpa using hhL_apply 0 ⟨v₁, by change B a.1.1 v₁ = 0; rw [hB.2.2.1, a.1.2.2, map_zero]⟩
    exact ⟨kL.toEquiv, ⟨⟨kL, rfl, fun x y => by simp [kL, hgB, hhL_B]⟩,
      ⟨kL, Units.ext (by rw [LinearEquiv.coe_det]; exact hk_det), rfl⟩⟩,
      by simp [kL, hhL_u1, hgu], by simp [kL, hhL_v1, hgv]⟩
  -- Hyperbolic pair existence & diameter-2 connectivity.
  have hex_non : ∃ x y : Fin M, x ≠ y ∧ perpS x y = false := by
    have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2) := by
      have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
    obtain ⟨⟨u, hu0, hBu⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos (PhaseC_HA.card_herm_eq_c_ge hσ hne hB (by rw [Module.finrank_fin_fun]; omega) (map_zero σ)))
    obtain ⟨z, hz⟩ : ∃ z : V, B u z ≠ 0 := by by_contra h; push Not at h; exact hu0 (hB.2.2.2 u h)
    let z' := (B u z)⁻¹ • z
    have hBz' : B u z' = 1 := by simp [z', hB.2.1, inv_mul_cancel₀ hz]
    obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B z' z') (by rw [map_neg, hermitian_self_fixed hB])
    let v := z' + c • u
    have hBv : B v v = 0 := by
      change B (z' + c • u) (z' + c • u) = 0
      rw [hermitian_add_left hB, hB.1, hB.1, hermitian_smul_left hB c u z', hermitian_smul_left hB c u (c • u),
        hB.2.1 c z' u, hB.2.1 c u u, hBu, hBz', show B z' u = 1 from by rw [hB.2.2.1, hBz', map_one]]
      linear_combination hc
    have hBuv : B u v = 1 := by change B u (z' + c • u) = 1; rw [hB.1, hBz', hB.2.1, hBu, mul_zero, add_zero]
    obtain ⟨x, cx, hcx⟩ := hidxOf u hu0 hBu
    obtain ⟨y, cy, hcy⟩ := hidxOf v (fun h0 => one_ne_zero (by rw [← hBuv, h0, hermitian_zero_right hB])) hBv
    have hBxy : B (ιS x).1.rep (ιS y).1.rep ≠ 0 := by
      rw [hcx, hcy, hermitian_smul_left hB, hB.2.1, hBuv, mul_one]; exact mul_ne_zero (hσ_nz cx) cy.ne_zero
    exact ⟨x, y, fun h => hBxy (by rw [h]; exact (ιS y).2), (hB_perp_iff x y).2 hBxy⟩
  have hconn_col : ∀ x y : Fin M, x ≠ y → perpS x y = false →
      ∃ z : Fin M, z ≠ x ∧ z ≠ y ∧ perpS x z = true ∧ perpS z y = true := by
    intro x y hxy hnon
    have hBxy := (hB_perp_iff x y).1 hnon
    have hByx : B (ιS y).1.rep (ιS x).1.rep ≠ 0 := fun h => hBxy (by rw [hB.2.2.1, h, map_zero])
    let W : Submodule K V :=
      { carrier := {w | B (ιS x).1.rep w = 0 ∧ B (ιS y).1.rep w = 0}
        add_mem' := fun ha hb => ⟨by change B _ (_ + _) = 0; rw [hB.1, ha.1, hb.1, add_zero],
          by change B _ (_ + _) = 0; rw [hB.1, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨hermitian_zero_right hB _, hermitian_zero_right hB _⟩
        smul_mem' := fun r _ ha => ⟨by change B _ (r • _) = 0; rw [hB.2.1, ha.1, mul_zero],
          by change B _ (r • _) = 0; rw [hB.2.1, ha.2, mul_zero]⟩ }
    have hdimW : d - 2 ≤ Module.finrank K W := by
      let ev : V →ₗ[K] (K × K) := LinearMap.prod
        { toFun := B (ιS x).1.rep, map_add' := hB.1 _, map_smul' := fun r v => hB.2.1 r _ v }
        { toFun := B (ιS y).1.rep, map_add' := hB.1 _, map_smul' := fun r v => hB.2.1 r _ v }
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      have hrg : Module.finrank K (LinearMap.range ev) ≤ 2 := by
        simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ev)
      have hker : LinearMap.ker ev = W := by ext v; exact Prod.ext_iff
      rw [hker] at h1
      have hdV : Module.finrank K V = d := Module.finrank_fin_fun K
      change Module.finrank K (LinearMap.range ev) + Module.finrank K W = Module.finrank K V at h1
      omega
    have hBW : IsHermitianForm σ (fun u v : W => B u.1 v.1) :=
      ⟨fun a b c => hB.1 a.1 b.1 c.1, fun r a b => hB.2.1 r a.1 b.1, fun a b => hB.2.2.1 a.1 b.1,
       fun u hu => Subtype.ext (hB.2.2.2 u.1 fun v => by
         let a := B (ιS x).1.rep v / B (ιS x).1.rep (ιS y).1.rep
         let b := B (ιS y).1.rep v / B (ιS y).1.rep (ιS x).1.rep
         have hxx : B (ιS x).1.rep (ιS x).1.rep = 0 := (ιS x).2; have hyy : B (ιS y).1.rep (ιS y).1.rep = 0 := (ιS y).2
         let v0 : W := ⟨v - b • (ιS x).1.rep - a • (ιS y).1.rep, ⟨by
           rw [hermitian_sub_right hB, hermitian_sub_right hB, hB.2.1, hB.2.1, hxx, mul_zero, sub_zero]; dsimp only [a]; rw [div_mul_cancel₀ _ hBxy, sub_self], by
           rw [hermitian_sub_right hB, hermitian_sub_right hB, hB.2.1, hB.2.1, hyy, mul_zero, sub_zero]; dsimp only [b]; rw [div_mul_cancel₀ _ hByx, sub_self]⟩⟩
         have hv : v = v0.1 + b • (ιS x).1.rep + a • (ιS y).1.rep := by dsimp only [v0]; abel
         have hux : B u.1 (ιS x).1.rep = 0 := by rw [hB.2.2.1, u.2.1, map_zero]
         have huy : B u.1 (ιS y).1.rep = 0 := by rw [hB.2.2.1, u.2.2, map_zero]
         rw [hv, hB.1, hB.1, hB.2.1, hB.2.1, hux, huy, mul_zero, mul_zero, add_zero, add_zero]; exact hu v0)⟩
    have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W - 2) := by
      have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
    obtain ⟨⟨w, hw0, hBw⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos (PhaseC_HA.card_herm_eq_c_ge hσ hne hBW (by change 2 ≤ Module.finrank K W; omega) (map_zero σ)))
    obtain ⟨z, cz, hcz⟩ := hidxOf w.1 (fun h => hw0 (Subtype.ext h)) hBw
    have hxz : B (ιS x).1.rep (ιS z).1.rep = 0 := by rw [hcz, hB.2.1, w.2.1, mul_zero]
    have hzy : B (ιS z).1.rep (ιS y).1.rep = 0 := by rw [hB.2.2.1, hcz, hB.2.1, w.2.2, mul_zero, map_zero]
    exact ⟨z, fun h => hBxy (by rw [← h]; exact hzy), fun h => hBxy (by rw [← h]; exact hxz),
      (hperp x z).2 hxz, (hperp z y).2 hzy⟩
  refine ⟨fun x => (hperp x x).2 (ιS x).2,
    fun x y => Bool.eq_iff_iff.2 (by
      rw [hperp, hperp, hB.2.2.1]
      exact ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h, map_zero]⟩),
    hinv, ⟨fun x y => ?_⟩, ?_, hex_non, ?_, ?_, hconn_col, ?_⟩
  · -- Transitivity on points via `hPrimLit.classicalPolarTrans.1`.
    obtain ⟨g, hgSU, hgeq⟩ := (hPrimLit.classicalPolarTrans.1 p f d σ B hf (by omega) hσ hne hB).1
      (ιS x).1.rep (ιS y).1.rep (ιS x).1.rep_ne_zero (ιS y).1.rep_ne_zero (ιS x).2 (ιS y).2
    obtain ⟨h, hh, hheq⟩ := hlift g hgSU
    obtain ⟨c, hc⟩ := hheq x
    refine ⟨⟨h, hh⟩, ιS.injective (Subtype.ext ?_)⟩
    change (ιS (h x)).1 = (ιS y).1
    rw [← Projectivization.mk_rep (ιS (h x)).1, ← Projectivization.mk_rep (ιS y).1]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, by rw [← hgeq]; exact hc.symm⟩
  · obtain ⟨x, y, hxy, hnon⟩ := hex_non
    obtain ⟨z, hzx, -, hxz, -⟩ := hconn_col x y hxy hnon
    exact ⟨x, z, hzx.symm, hxz⟩
  · intro x₁ y₁ x₂ y₂ hne1 h1 hne2 h2
    obtain ⟨g, hgSU, hgu, hgv⟩ := htrans_pair 0 (ιS x₁).1.rep (ιS y₁).1.rep (ιS x₂).1.rep (ιS y₂).1.rep
      (ιS x₁).1.rep_ne_zero (ιS y₁).1.rep_ne_zero (ιS x₂).1.rep_ne_zero (ιS y₂).1.rep_ne_zero
      (ιS x₁).2 (ιS y₁).2 (ιS x₂).2 (ιS y₂).2
      (hind_of_ne x₁ y₁ hne1) (hind_of_ne x₂ y₂ hne2) ((hperp x₁ y₁).1 h1) ((hperp x₂ y₂).1 h2)
    obtain ⟨h, hh, hheq⟩ := hlift g hgSU
    obtain ⟨cx, hcx⟩ := hheq x₁; obtain ⟨cy, hcy⟩ := hheq y₁
    refine ⟨h, hh, ιS.injective (Subtype.ext ?_), ιS.injective (Subtype.ext ?_)⟩
    · rw [← Projectivization.mk_rep (ιS (h x₁)).1, ← Projectivization.mk_rep (ιS x₂).1]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨cx, by rw [← hgu]; exact hcx.symm⟩
    · rw [← Projectivization.mk_rep (ιS (h y₁)).1, ← Projectivization.mk_rep (ιS y₂).1]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨cy, by rw [← hgv]; exact hcy.symm⟩
  · intro x₁ y₁ x₂ y₂ hne1 h1 hne2 h2
    have hB1 := (hB_perp_iff x₁ y₁).1 h1; have hB2 := (hB_perp_iff x₂ y₂).1 h2
    let v₁ := (B (ιS x₁).1.rep (ιS y₁).1.rep)⁻¹ • (ιS y₁).1.rep
    let v₂ := (B (ιS x₂).1.rep (ιS y₂).1.rep)⁻¹ • (ιS y₂).1.rep
    obtain ⟨g, hgSU, hgu, hgv⟩ := htrans_pair 1 (ιS x₁).1.rep v₁ (ιS x₂).1.rep v₂
      (ιS x₁).1.rep_ne_zero (smul_ne_zero (inv_ne_zero hB1) (ιS y₁).1.rep_ne_zero)
      (ιS x₂).1.rep_ne_zero (smul_ne_zero (inv_ne_zero hB2) (ιS y₂).1.rep_ne_zero)
      (ιS x₁).2 (by rw [hermitian_smul_left hB, hB.2.1, (ιS y₁).2, mul_zero, mul_zero])
      (ιS x₂).2 (by rw [hermitian_smul_left hB, hB.2.1, (ιS y₂).2, mul_zero, mul_zero])
      (fun a h => hind_of_ne x₁ y₁ hne1 (B (ιS x₁).1.rep (ιS y₁).1.rep * a) (by
        have := congrArg (B (ιS x₁).1.rep (ιS y₁).1.rep • ·) h; simpa [v₁, smul_smul, mul_inv_cancel₀ hB1] using this))
      (fun a h => hind_of_ne x₂ y₂ hne2 (B (ιS x₂).1.rep (ιS y₂).1.rep * a) (by
        have := congrArg (B (ιS x₂).1.rep (ιS y₂).1.rep • ·) h; simpa [v₂, smul_smul, mul_inv_cancel₀ hB2] using this))
      (by simp [v₁, hB.2.1, inv_mul_cancel₀ hB1]) (by simp [v₂, hB.2.1, inv_mul_cancel₀ hB2])
    obtain ⟨h, hh, hheq⟩ := hlift g hgSU
    obtain ⟨cx, hcx⟩ := hheq x₁; obtain ⟨cy, hcy⟩ := hheq y₁
    have hgL : ∀ (a : K) x, g (a • x) = a • g x := by
      obtain ⟨L, hL⟩ := SLV_le_GLV K V hgSU.2; intro a x; rw [← hL]; exact L.map_smul a x
    have hgy : g (ιS y₁).1.rep = (B (ιS x₁).1.rep (ιS y₁).1.rep * (B (ιS x₂).1.rep (ιS y₂).1.rep)⁻¹) • (ιS y₂).1.rep := by
      have := congrArg (B (ιS x₁).1.rep (ιS y₁).1.rep • ·) hgv
      rw [← hgL] at this; simpa [v₁, v₂, smul_smul, mul_inv_cancel₀ hB1] using this
    refine ⟨h, hh, ιS.injective (Subtype.ext ?_), ιS.injective (Subtype.ext ?_)⟩
    · rw [← Projectivization.mk_rep (ιS (h x₁)).1, ← Projectivization.mk_rep (ιS x₂).1]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨cx, by rw [← hgu]; exact hcx.symm⟩
    · rw [← Projectivization.mk_rep (ιS (h y₁)).1, ← Projectivization.mk_rep (ιS y₂).1]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2
        ⟨cy * Units.mk0 (B (ιS x₁).1.rep (ιS y₁).1.rep * (B (ιS x₂).1.rep (ιS y₂).1.rep)⁻¹)
          (mul_ne_zero hB1 (inv_ne_zero hB2)), by rw [hcy, hgy]; simp [Units.smul_def, smul_smul]⟩
  · -- Diameter 2 for non-collinear graph.
    intro x y hxy hcol
    set ux := (ιS x).1.rep; set uy := (ιS y).1.rep
    have hBxy : B ux uy = 0 := (hperp x y).1 hcol
    obtain ⟨u0, hu0⟩ : ∃ u0 : V, B ux u0 ≠ 0 := by by_contra h; push Not at h; exact (ιS x).1.rep_ne_zero (hB.2.2.2 ux h)
    let u0' := (B ux u0)⁻¹ • u0
    have hBu0' : B ux u0' = 1 := by simp [u0', hB.2.1, inv_mul_cancel₀ hu0]
    obtain ⟨cx, hcx_tr⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B u0' u0') (by rw [map_neg, hermitian_self_fixed hB])
    let x' := u0' + cx • ux
    have hBux : B ux ux = 0 := (ιS x).2
    have hBx' : B x' x' = 0 := by
      change B (u0' + cx • ux) (u0' + cx • ux) = 0
      rw [hermitian_add_left hB, hB.1, hB.1, hermitian_smul_left hB cx ux u0', hermitian_smul_left hB cx ux (cx • ux),
        hB.2.1 cx u0' ux, hB.2.1 cx ux ux, hBux, hBu0', show B u0' ux = 1 from by rw [hB.2.2.1, hBu0', map_one]]
      linear_combination hcx_tr
    have hBxx' : B ux x' = 1 := by change B ux (u0' + cx • ux) = 1; rw [hB.1, hBu0', hB.2.1, hBux, mul_zero, add_zero]
    by_cases hyx' : B uy x' ≠ 0
    · obtain ⟨z, cz, hcz⟩ := hidxOf x' (fun h0 => one_ne_zero (by rw [← hBxx', h0, hermitian_zero_right hB])) hBx'
      have hxz : B ux (ιS z).1.rep ≠ 0 := by rw [hcz, hB.2.1, hBxx', mul_one]; exact cz.ne_zero
      have hzy : B (ιS z).1.rep uy ≠ 0 := by
        rw [hB.2.2.1, hcz, hB.2.1]; exact fun h0 => mul_ne_zero cz.ne_zero hyx' (σ.injective (h0.trans (map_zero σ).symm))
      exact ⟨z, fun h => hxz (by rw [h]; exact (ιS x).2), fun h => hzy (by rw [h]; exact (ιS y).2),
        (hB_perp_iff x z).2 hxz, (hB_perp_iff z y).2 hzy⟩
    · push Not at hyx'
      let W : Submodule K V :=
        { carrier := {w | B ux w = 0 ∧ B x' w = 0}
          add_mem' := fun ha hb => ⟨by change B ux (_ + _) = 0; rw [hB.1, ha.1, hb.1, add_zero],
            by change B x' (_ + _) = 0; rw [hB.1, ha.2, hb.2, add_zero]⟩
          zero_mem' := ⟨hermitian_zero_right hB _, hermitian_zero_right hB _⟩
          smul_mem' := fun r _ ha => ⟨by change B ux (r • _) = 0; rw [hB.2.1, ha.1, mul_zero],
            by change B x' (r • _) = 0; rw [hB.2.1, ha.2, mul_zero]⟩ }
      have huyW : uy ∈ W := ⟨hBxy, by rw [hB.2.2.1, hyx', map_zero]⟩
      have hBW : IsHermitianForm σ (fun u v : W => B u.1 v.1) :=
        ⟨fun a b c => hB.1 a.1 b.1 c.1, fun r a b => hB.2.1 r a.1 b.1, fun a b => hB.2.2.1 a.1 b.1,
         fun u hu => Subtype.ext (hB.2.2.2 u.1 fun v => by
           let a := B ux v; let b := B x' v
           have hx'x : B x' ux = 1 := by rw [hB.2.2.1, hBxx', map_one]
           let v0 : W := ⟨v - b • ux - a • x', ⟨by
             rw [hermitian_sub_right hB, hermitian_sub_right hB, hB.2.1, hB.2.1, hBux, hBxx']; dsimp only [a]; ring, by
             rw [hermitian_sub_right hB, hermitian_sub_right hB, hB.2.1, hB.2.1, hx'x, hBx']; dsimp only [b]; ring⟩⟩
           have hv : v = v0.1 + b • ux + a • x' := by dsimp only [v0]; abel
           have hux' : B u.1 ux = 0 := by rw [hB.2.2.1, u.2.1, map_zero]
           have hux'' : B u.1 x' = 0 := by rw [hB.2.2.1, u.2.2, map_zero]
           rw [hv, hB.1, hB.1, hB.2.1, hB.2.1, hux', hux'', mul_zero, mul_zero, add_zero, add_zero]; exact hu v0)⟩
      obtain ⟨v0, hv0⟩ : ∃ v0 : W, B uy v0.1 ≠ 0 := by
        by_contra h; push Not at h; exact (ιS y).1.rep_ne_zero (congrArg Subtype.val (hBW.2.2.2 ⟨uy, huyW⟩ h))
      let v0' : W := (B uy v0.1)⁻¹ • v0
      have hBv0' : B uy v0'.1 = 1 := by change B uy ((B uy v0.1)⁻¹ • v0.1) = 1; rw [hB.2.1, inv_mul_cancel₀ hv0]
      obtain ⟨cy, hcy_tr⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B v0'.1 v0'.1) (by rw [map_neg, hermitian_self_fixed hB])
      let y' : W := v0' + cy • ⟨uy, huyW⟩
      have hBuy : B uy uy = 0 := (ιS y).2
      have hBy' : B y'.1 y'.1 = 0 := by
        change B (v0'.1 + cy • uy) (v0'.1 + cy • uy) = 0
        rw [hermitian_add_left hB, hB.1, hB.1, hermitian_smul_left hB cy uy v0'.1, hermitian_smul_left hB cy uy (cy • uy),
          hB.2.1 cy v0'.1 uy, hB.2.1 cy uy uy, hBuy, hBv0', show B v0'.1 uy = 1 from by rw [hB.2.2.1, hBv0', map_one]]
        linear_combination hcy_tr
      have hByy' : B uy y'.1 = 1 := by change B uy (v0'.1 + cy • uy) = 1; rw [hB.1, hBv0', hB.2.1, hBuy, mul_zero, add_zero]
      let w := x' + y'.1
      have hBw : B w w = 0 := by
        change B (x' + y'.1) (x' + y'.1) = 0
        rw [hermitian_add_left hB, hB.1 x' x' y'.1, hB.1 y'.1 x' y'.1, hBx', hBy', y'.2.2, hB.2.2.1 y'.1 x', y'.2.2, map_zero]; ring
      have hBxw : B ux w = 1 := by rw [hB.1, hBxx', y'.2.1, add_zero]
      have hByw : B uy w = 1 := by rw [hB.1, hyx', hByy', zero_add]
      obtain ⟨z, cz, hcz⟩ := hidxOf w (fun h0 => one_ne_zero (by rw [← hBxw, h0, hermitian_zero_right hB])) hBw
      have hxz : B ux (ιS z).1.rep ≠ 0 := by rw [hcz, hB.2.1, hBxw, mul_one]; exact cz.ne_zero
      have hzy : B (ιS z).1.rep uy ≠ 0 := by
        rw [hB.2.2.1, hcz, hB.2.1, hByw, mul_one]; exact fun h0 => cz.ne_zero (σ.injective (h0.trans (map_zero σ).symm))
      exact ⟨z, fun h => hxz (by rw [h]; exact (ιS x).2), fun h => hzy (by rw [h]; exact (ιS y).2),
        (hB_perp_iff x z).2 hxz, (hB_perp_iff z y).2 hzy⟩

end G4SingComplete

end GaloisGroups.E2E.Primitive

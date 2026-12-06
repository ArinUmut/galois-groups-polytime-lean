import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Sound
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ActionCompleteTS
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ActionCompleteNK

/-!
# Top-Level Completeness of `g4RecogCandsP` and `g4RecogP`
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Complete`)

Combines:
- Path 1 (`g4RecogCandsP_complete_sing`): direct singular-point action `S` via `verifySingSpaceP`,
- Path 2 (`g4RecogCandsP_complete_ts`): totally singular `k`-subspace action `TS_k` via `polarGrassDescent`,
- Path 3 (`g4RecogCandsP_complete_nondeg`): non-degenerate `k`-subspace action `N_k` via `nKBlockCands`,

to prove `g4RecogCandsP_complete`, `g4RecogP_complete`, `g4RecogP_complete_qrhFree`, and
`g4RecogP_complete_complexPoly`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4Complete

/-- Path 1 completeness: `g4RecogCandsP` recognizes direct singular-point actions `S` (`Sp`, `SU`, `O`). -/
theorem g4RecogCandsP_complete_sing (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ))
    {kind : G4Kind} {p e d k : ℕ} [Fact p.Prime]
    (hinst : IsG4Instance kind .sing p e d k f.natDegree (GalLab f ℓ)) :
    ∃ mdl ∈ (g4RecogCandsP f a).run O,
      mdl.data.kind = kind ∧ mdl.data.p = p ∧ mdl.data.e = e ∧ mdl.data.d = d := by
  classical
  set n := f.natDegree
  have hn4 := four_le_deg_of_g4Cutoff_lt hg hbig
  have hinc_id : isIncInjectiveB (fun i : Fin n => [i]) = true := by
    simp only [isIncInjectiveB, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    intro r₁ r₂; by_cases hr : r₁ = r₂
    · exact Or.inl hr
    · right; intro hEq
      have h1 := congrArg (r₁ ∈ ·) ((canonFinList_eq_iff _ _).1 hEq)
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, List.mem_singleton] at h1
      have h2 : r₂ = r₁ := by rw [← h1]; trivial
      exact hr h2.symm
  have hGal_id : ∀ σ : Perm (Fin n),
      σ ∈ GalLab f ℓ ↔ ∃ h ∈ GalLab f ℓ, σ = Equiv.permCongr (finCongr (rfl : n = n).symm) h := fun σ =>
    ⟨fun hσ => ⟨σ, hσ, by ext i; simp⟩, fun ⟨h, hh, hσ⟩ => by
      have e : Equiv.permCongr (finCongr (rfl : n = n).symm) h = h := by ext i; simp
      rw [hσ, e]; exact hh⟩
  rcases hinst with ⟨hprim, he, hd4, hbody⟩
  cases kind with
  | sp =>
    let K := GaloisField p e; let V := Fin d → K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    rcases hbody with ⟨hEven, B, hAlt, hNd, H, hPSp, hH_le, rfl, ι, hGmap⟩
    have hcard_PG : Nat.card (ℙ K V) = n := by
      rw [← Nat.card_congr ι, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hbigPG : g4Cutoff n < Nat.card (PGammaSp K V B) := by
      have h1 : Nat.card (GalLab f ℓ) = Nat.card H := by
        rw [← hGmap]
        exact Nat.card_congr (Equiv.ofBijective
          (fun g : GalLab f ℓ => ⟨Equiv.permCongr ι g.1, Subgroup.mem_map_of_mem _ g.2⟩)
          ⟨fun _ _ h => Subtype.ext ((Equiv.permCongrHom ι).injective (Subtype.ext_iff.1 h)),
           fun ⟨_, g, hg, rfl⟩ => ⟨⟨g, hg⟩, rfl⟩⟩)
      rw [h1] at hbig
      exact hbig.trans_le (Nat.card_le_card_of_injective (Subgroup.inclusion hH_le) (Subgroup.inclusion_injective hH_le))
    have hd24 : 24 ≤ d := dim_ge_24_of_large_sp he (by omega) B hAlt hNd (by rw [hcard_PG]; omega) hbigPG
    let perpS : Fin n → Fin n → Bool := fun x y => decide (B (ι x).rep (ι y).rep = 0)
    have hperp : ∀ x y : Fin n, perpS x y = true ↔ B (ι x).rep (ι y).rep = 0 := fun _ _ => decide_eq_true_iff
    have hR3 := polar_rank3_sp hLit he (by omega) B hAlt hNd hPSp hH_le ι hGmap hperp
    obtain ⟨D, hD_mem, hD_ver, hk', hp', he', hd'⟩ :=
      buildProjPolarData?_complete_sp (n := n) he (by omega) hEven hn4 (by omega) B hAlt hNd ι hperp
    obtain ⟨mdl, hmdl, -, hk'', hp'', he'', hd''⟩ :=
      verifySingSpaceP_complete_of_rank3 hO hg rfl hn4 (by omega) hinc_id hGal_id hR3 hD_mem hD_ver
    exact ⟨mdl, g4RecogCandsP_mem_of_candsS hO hg hbig hmdl,
      hk''.trans hk', hp''.trans hp', he''.trans he', hd''.trans hd'⟩
  | su =>
    let K := GaloisField p e; let V := Fin d → K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    rcases hbody with ⟨f0, rfl, hf0, σ, B, hσ, hne, hB, H, hPSU, hH_le, rfl, hinvS, ι, hGmap, hinjS⟩
    have hcard_S : Nat.card {P : ℙ K V // B P.rep P.rep = 0} = n := by
      change Nat.card {P : ℙ K V // P ∈ SingPtsU B} = n
      rw [← Nat.card_congr ι, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hbigPG : g4Cutoff n < Nat.card (PGammaU K V B) := by
      have h1 : Nat.card (GalLab f ℓ) = Nat.card H := by
        have hA : Nat.card (GalLab f ℓ) = Nat.card ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) :=
          Nat.card_congr (Equiv.ofBijective
            (fun g : GalLab f ℓ => ⟨Equiv.permCongr ι g.1, Subgroup.mem_map_of_mem _ g.2⟩)
            ⟨fun _ _ h => Subtype.ext ((Equiv.permCongrHom ι).injective (Subtype.ext_iff.1 h)),
             fun ⟨_, g, hg, rfl⟩ => ⟨⟨g, hg⟩, rfl⟩⟩)
        rw [hA, hGmap]
        exact (Nat.card_congr (Equiv.ofBijective
          (fun π : H => (⟨restrictPermSub (H := H) (SingPtsU B) hinvS π, ⟨π, rfl⟩⟩ :
            (restrictPermSub (H := H) (SingPtsU B) hinvS).range))
          ⟨fun _ _ h => hinjS (Subtype.ext_iff.1 h), fun ⟨_, π, hπ⟩ => ⟨π, Subtype.ext hπ⟩⟩)).symm
      rw [h1] at hbig
      exact hbig.trans_le (Nat.card_le_card_of_injective (Subgroup.inclusion hH_le) (Subgroup.inclusion_injective hH_le))
    have hd24 : 24 ≤ d := dim_ge_24_of_large_su hf0 (by omega) σ hσ hne B hB (by rw [hcard_S]; omega) hbigPG
    let perpS : Fin n → Fin n → Bool := fun x y => decide (B (ι x).1.rep (ι y).1.rep = 0)
    have hperp : ∀ x y : Fin n, perpS x y = true ↔ B (ι x).1.rep (ι y).1.rep = 0 := fun _ _ => decide_eq_true_iff
    have hR3 := polar_rank3_su hPrimLit hf0 (by omega) σ hσ hne B hB hPSU hH_le hinvS ι hGmap hperp
    obtain ⟨D, hD_mem, hD_ver, hk', hp', he', hd'⟩ :=
      buildProjPolarData?_complete_su (n := n) hf0 (by omega) hn4 (by omega) σ hσ hne B hB ι hperp
    obtain ⟨mdl, hmdl, -, hk'', hp'', he'', hd''⟩ :=
      verifySingSpaceP_complete_of_rank3 hO hg rfl hn4 (by omega) hinc_id hGal_id hR3 hD_mem hD_ver
    exact ⟨mdl, g4RecogCandsP_mem_of_candsS hO hg hbig hmdl,
      hk''.trans hk', hp''.trans hp', he''.trans he', hd''.trans hd'⟩
  | orth =>
    let K := GaloisField p e; let V := Fin d → K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    rcases hbody with ⟨hd5, Q, hQ, H, hPOm, hH_le, rfl, hinvS, ι, hGmap, hinjS⟩
    have hcard_S : Nat.card {P : ℙ K V // Q P.rep = 0} = n := by
      change Nat.card {P : ℙ K V // P ∈ SingPtsO Q} = n
      rw [← Nat.card_congr ι, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hbigPG : g4Cutoff n < Nat.card (PGammaO K V Q) := by
      have h1 : Nat.card (GalLab f ℓ) = Nat.card H := by
        have hA : Nat.card (GalLab f ℓ) = Nat.card ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) :=
          Nat.card_congr (Equiv.ofBijective
            (fun g : GalLab f ℓ => ⟨Equiv.permCongr ι g.1, Subgroup.mem_map_of_mem _ g.2⟩)
            ⟨fun _ _ h => Subtype.ext ((Equiv.permCongrHom ι).injective (Subtype.ext_iff.1 h)),
             fun ⟨_, g, hg, rfl⟩ => ⟨⟨g, hg⟩, rfl⟩⟩)
        rw [hA, hGmap]
        exact (Nat.card_congr (Equiv.ofBijective
          (fun π : H => (⟨restrictPermSub (H := H) (SingPtsO Q) hinvS π, ⟨π, rfl⟩⟩ :
            (restrictPermSub (H := H) (SingPtsO Q) hinvS).range))
          ⟨fun _ _ h => hinjS (Subtype.ext_iff.1 h), fun ⟨_, π, hπ⟩ => ⟨π, Subtype.ext hπ⟩⟩)).symm
      rw [h1] at hbig
      exact hbig.trans_le (Nat.card_le_card_of_injective (Subgroup.inclusion hH_le) (Subgroup.inclusion_injective hH_le))
    have hd24 : 24 ≤ d := dim_ge_24_of_large_orth he (by omega) Q hQ (by rw [hcard_S]; omega) hbigPG
    let perpS : Fin n → Fin n → Bool := fun x y => decide (QuadraticMap.polarBilin Q (ι x).1.rep (ι y).1.rep = 0)
    have hperp : ∀ x y : Fin n, perpS x y = true ↔ QuadraticMap.polarBilin Q (ι x).1.rep (ι y).1.rep = 0 :=
      fun _ _ => decide_eq_true_iff
    have hR3 := polar_rank3_orth hPrimLit he (by omega) Q hQ hPOm hH_le hinvS ι hGmap hperp
    obtain ⟨D, hD_mem, hD_ver, hk', hp', he', hd'⟩ :=
      buildProjPolarData?_complete_orth (n := n) he (by omega) hn4 (by omega) Q hQ ι hperp
    obtain ⟨mdl, hmdl, -, hk'', hp'', he'', hd''⟩ :=
      verifySingSpaceP_complete_of_rank3 hO hg rfl hn4 (by omega) hinc_id hGal_id hR3 hD_mem hD_ver
    exact ⟨mdl, g4RecogCandsP_mem_of_candsS hO hg hbig hmdl,
      hk''.trans hk', hp''.trans hp', he''.trans he', hd''.trans hd'⟩

/-- **Full Completeness of `g4RecogCandsP`**: every large `G4` instance (`S`, `TS_k`, or `N_k` for
`PSp`, `PSU`, or `PΩ`) produces a matching verified `G4Model` in `(g4RecogCandsP f a).run O`. -/
theorem g4RecogCandsP_complete (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ))
    {kind : G4Kind} {act : G4ActionKind} {p e d k : ℕ} [Fact p.Prime]
    (hinst : IsG4Instance kind act p e d k f.natDegree (GalLab f ℓ)) :
    ∃ mdl ∈ (g4RecogCandsP f a).run O,
      mdl.data.kind = kind ∧ mdl.data.p = p ∧ mdl.data.e = e ∧ mdl.data.d = d := by
  cases act with
  | sing => exact g4RecogCandsP_complete_sing hLit hPrimLit hO hg hbig hinst
  | ts => exact g4RecogCandsP_complete_ts hLit hPrimLit hO hg hbig hinst
  | nondeg => exact g4RecogCandsP_complete_nondeg hLit hPrimLit hO hg hbig hinst

/-- **Full Completeness of `g4RecogP`** on any `IsF2P_G4` Galois group above `g4Cutoff n`. -/
theorem g4RecogP_complete (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hG4 : IsF2P_G4 f.natDegree (GalLab f ℓ))
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ)) :
    ∃ mdl : G4Model f.natDegree,
      (g4RecogP f a).run O = some mdl ∧ G4ModelValid f a ℓ mdl := by
  rcases hG4 with ⟨kind, act, p, hp, e, d, k, hinst⟩
  obtain ⟨mdl₀, hmem₀, -, -, -, -⟩ := g4RecogCandsP_complete hLit hPrimLit hO hg hbig hinst
  cases hcs : (g4RecogCandsP f a).run O with
  | nil => rw [hcs] at hmem₀; cases hmem₀
  | cons mdl rest =>
    have hrun : (g4RecogP f a).run O = some mdl := by
      unfold g4RecogP; simp only [Prog.run_bind, Prog.run_pure', hcs, List.head?_cons]
    exact ⟨mdl, hrun, g4RecogP_sound hLit hPrimLit hO hg hrun⟩

/-- Completeness of `g4RecogP` specialized to `IsF2P_G4_QRHFree`. -/
theorem g4RecogP_complete_qrhFree (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hG4 : IsF2P_G4_QRHFree f.natDegree (GalLab f ℓ))
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ)) :
    ∃ mdl : G4Model f.natDegree,
      (g4RecogP f a).run O = some mdl ∧ G4ModelValid f a ℓ mdl :=
  g4RecogP_complete hLit hPrimLit hO hg (isF2P_G4_of_qrhFree hG4) hbig

/-- Completeness of `g4RecogP` specialized to `IsF2P_G4_ComplexPoly`. -/
theorem g4RecogP_complete_complexPoly (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hG4 : IsF2P_G4_ComplexPoly f.natDegree (GalLab f ℓ))
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ)) :
    ∃ mdl : G4Model f.natDegree,
      (g4RecogP f a).run O = some mdl ∧ G4ModelValid f a ℓ mdl :=
  g4RecogP_complete hLit hPrimLit hO hg (isF2P_G4_of_complexPoly hG4) hbig

end G4Complete

end GaloisGroups.E2E.Primitive

import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenBase
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSCtx
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NondegBoundsSpU
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.AltFormComplete

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-- Even case: pairing `Pi.single r c` against the odd partner `Pi.single (2*a+1) 1`
in the alternating sum over pairs `(2*t, 2*t+1)`. -/
private lemma pair_single_even {K : Type*} [Field K] {m : ℕ} (r : Fin (2 * m)) (a : Fin m) (c : K) :
    (∑ t : Fin m,
      ((Pi.single r c : Fin (2 * m) → K) ⟨2 * t.val, by omega⟩ *
        (Pi.single (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)) (1 : K) :
          Fin (2 * m) → K) ⟨2 * t.val + 1, by omega⟩ -
      (Pi.single r c : Fin (2 * m) → K) ⟨2 * t.val + 1, by omega⟩ *
        (Pi.single (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)) (1 : K) :
          Fin (2 * m) → K) ⟨2 * t.val, by omega⟩)) =
      if r = (⟨2 * a.val, by omega⟩ : Fin (2 * m)) then c else 0 := by
  have hsame : (Pi.single (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)) (1 : K) :
      Fin (2 * m) → K) ⟨2 * a.val + 1, by omega⟩ = 1 :=
    Pi.single_eq_same (M := fun _ : Fin (2 * m) => K)
      (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)) (1 : K)
  have hzero : (Pi.single (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)) (1 : K) :
      Fin (2 * m) → K) ⟨2 * a.val, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin (2 * m) => K)
      (i := (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)))
      (i' := (⟨2 * a.val, by omega⟩ : Fin (2 * m))) (by
        intro h
        have hv : 2 * a.val = 2 * a.val + 1 := by simpa using congrArg Fin.val h
        omega) (1 : K)
  rw [Finset.sum_eq_single a]
  · rw [hsame, hzero, mul_one, mul_zero, sub_zero]
    by_cases hr : r = (⟨2 * a.val, by omega⟩ : Fin (2 * m))
    · rw [ite_eq_left hr, hr]
      exact Pi.single_eq_same (M := fun _ : Fin (2 * m) => K)
        (⟨2 * a.val, by omega⟩ : Fin (2 * m)) c
    · rw [ite_eq_right hr]
      exact Pi.single_eq_of_ne (M := fun _ : Fin (2 * m) => K) (i := r)
        (i' := (⟨2 * a.val, by omega⟩ : Fin (2 * m))) (Ne.symm hr) c
  · intro b _ hb
    have hb1 : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * m)) ≠
        (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)) := by
      intro h
      apply hb
      apply Fin.ext
      have hv : 2 * b.val + 1 = 2 * a.val + 1 := by simpa using congrArg Fin.val h
      omega
    have hb0 : (⟨2 * b.val, by omega⟩ : Fin (2 * m)) ≠
        (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)) := by
      intro h
      have hv : 2 * b.val = 2 * a.val + 1 := by simpa using congrArg Fin.val h
      omega
    rw [Pi.single_eq_of_ne (M := fun _ : Fin (2 * m) => K)
        (i := (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)))
        (i' := (⟨2 * b.val + 1, by omega⟩ : Fin (2 * m))) hb1 (1 : K),
      Pi.single_eq_of_ne (M := fun _ : Fin (2 * m) => K)
        (i := (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)))
        (i' := (⟨2 * b.val, by omega⟩ : Fin (2 * m))) hb0 (1 : K),
      mul_zero, mul_zero, sub_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Odd case (dual): pairing `Pi.single r c` against the even partner `Pi.single (2*a) 1`
in the alternating sum over pairs `(2*t, 2*t+1)`. -/
private lemma pair_single_odd {K : Type*} [Field K] {m : ℕ} (r : Fin (2 * m)) (a : Fin m) (c : K) :
    (∑ t : Fin m,
      ((Pi.single r c : Fin (2 * m) → K) ⟨2 * t.val, by omega⟩ *
        (Pi.single (⟨2 * a.val, by omega⟩ : Fin (2 * m)) (1 : K) :
          Fin (2 * m) → K) ⟨2 * t.val + 1, by omega⟩ -
      (Pi.single r c : Fin (2 * m) → K) ⟨2 * t.val + 1, by omega⟩ *
        (Pi.single (⟨2 * a.val, by omega⟩ : Fin (2 * m)) (1 : K) :
          Fin (2 * m) → K) ⟨2 * t.val, by omega⟩)) =
      if r = (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)) then -c else 0 := by
  have hzero : (Pi.single (⟨2 * a.val, by omega⟩ : Fin (2 * m)) (1 : K) :
      Fin (2 * m) → K) ⟨2 * a.val + 1, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin (2 * m) => K)
      (i := (⟨2 * a.val, by omega⟩ : Fin (2 * m)))
      (i' := (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m))) (by
        intro h
        have hv : 2 * a.val + 1 = 2 * a.val := by simpa using congrArg Fin.val h
        omega) (1 : K)
  have hsame : (Pi.single (⟨2 * a.val, by omega⟩ : Fin (2 * m)) (1 : K) :
      Fin (2 * m) → K) ⟨2 * a.val, by omega⟩ = 1 :=
    Pi.single_eq_same (M := fun _ : Fin (2 * m) => K)
      (⟨2 * a.val, by omega⟩ : Fin (2 * m)) (1 : K)
  rw [Finset.sum_eq_single a]
  · rw [hzero, hsame, mul_zero, mul_one, zero_sub]
    by_cases hr : r = (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m))
    · rw [ite_eq_left hr, hr]
      rw [Pi.single_eq_same]
    · rw [ite_eq_right hr]
      rw [Pi.single_eq_of_ne (M := fun _ : Fin (2 * m) => K) (i := r)
        (i' := (⟨2 * a.val + 1, by omega⟩ : Fin (2 * m))) (Ne.symm hr) c, neg_zero]
  · intro b _ hb
    have hb1 : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * m)) ≠
        (⟨2 * a.val, by omega⟩ : Fin (2 * m)) := by
      intro h
      have hv : 2 * b.val + 1 = 2 * a.val := by simpa using congrArg Fin.val h
      omega
    have hb0 : (⟨2 * b.val, by omega⟩ : Fin (2 * m)) ≠
        (⟨2 * a.val, by omega⟩ : Fin (2 * m)) := by
      intro h
      apply hb
      apply Fin.ext
      have hv : 2 * b.val = 2 * a.val := by simpa using congrArg Fin.val h
      omega
    rw [Pi.single_eq_of_ne (M := fun _ : Fin (2 * m) => K)
        (i := (⟨2 * a.val, by omega⟩ : Fin (2 * m)))
        (i' := (⟨2 * b.val + 1, by omega⟩ : Fin (2 * m))) hb1 (1 : K),
      Pi.single_eq_of_ne (M := fun _ : Fin (2 * m) => K)
        (i := (⟨2 * a.val, by omega⟩ : Fin (2 * m)))
        (i' := (⟨2 * b.val, by omega⟩ : Fin (2 * m))) hb0 (1 : K),
      mul_zero, mul_zero, sub_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h


namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4NKGenSp

attribute [local simp] LinearEquiv.ofBijective_apply

/-! ## 2. Partner Pair, Incidence, and `≤ 5` Generator Bound for `Sp` (`N_k`) -/

/-- Block separation for the `Sp` orbit: two orbit blocks with the same perpendicular points are equal. -/
lemma nk_sp_block_sep {p e d k : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    {Ω_sub : Set (SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k)}
    (hΩ_sub : Ω_sub ⊆ NondegAlt B k) :
    let K := GaloisField p e
    let V := Fin d → K
    ∀ U₁ U₂ : {W : SubspaceK K V k // W ∈ Ω_sub},
      (∀ P : ℙ K V, (∀ u ∈ U₁.1.1, B P.rep u = 0) ↔ (∀ u ∈ U₂.1.1, B P.rep u = 0)) → U₁ = U₂ := by
  classical
  intro K V
  haveI : Fintype K := Fintype.ofFinite K
  have hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt x y, neg_eq_zero]
  intro U₁ U₂ hEq
  have hperp_eq : ∀ v : V, (∀ u ∈ U₁.1.1, B v u = 0) ↔ (∀ u ∈ U₂.1.1, B v u = 0) := fun v => by
    by_cases hv : v = 0
    · subst hv; simp
    · let P := Projectivization.mk K v hv
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P)
      have hrep : P.rep = c.1 • v := hc.symm
      have h1 := hEq P
      simp only [hrep, LinearMap.BilinForm.smul_left, mul_eq_zero, c.ne_zero, false_or] at h1
      exact h1
  apply Subtype.ext; apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_eq _ (by rw [U₁.1.2, U₂.1.2])
  intro x hx1
  obtain ⟨U2p, -, -, -, -⟩ := exists_nondeg_compl_bilin B hNd hSym U₂.1.1
  -- `U₂ = (U₂^⊥)^⊥`: since `U₂` is nondegenerate, `V = U₂ ⊕ U₂^⊥`!
  let Wp : Submodule K V :=
    { carrier := {v | ∀ u ∈ U₂.1.1, B v u = 0}
      add_mem' := fun ha hb u hu => by change B (_ + _) u = 0; simp [ha u hu, hb u hu]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun r _ ha u hu => by change B (r • _) u = 0; simp [ha u hu] }
  have hdisj2 : Disjoint U₂.1.1 Wp := by
    rw [Submodule.disjoint_def]; intro z hz2 hzP; exact (hΩ_sub U₂.2) z hz2 fun y hy => hzP y hy
  have hsup2 : U₂.1.1 ⊔ Wp = ⊤ := by
    have hdimWp : Module.finrank K V - Module.finrank K U₂.1.1 ≤ Module.finrank K Wp := by
      let b2 := Module.finBasis K U₂.1.1
      let ev : V →ₗ[K] (Fin (Module.finrank K U₂.1.1) → K) :=
        { toFun := fun v i => B v (b2 i).1, map_add' := fun _ _ => funext fun _ => by simp,
          map_smul' := fun _ _ => funext fun _ => by simp }
      have hker : LinearMap.ker ev ≤ Wp := fun v hv u hu => by
        have hu_eq : u = ∑ i, (b2.repr ⟨u, hu⟩ i) • (b2 i).1 := by
          have h1 := congrArg U₂.1.1.subtype (b2.sum_repr ⟨u, hu⟩); rw [map_sum] at h1; simpa [map_smul] using h1.symm
        have h0 : ∀ i, B v (b2 i).1 = 0 := fun i => congrFun hv i
        rw [hu_eq, map_sum]
        simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero,
          Finset.sum_const_zero]
      have hrk := LinearMap.finrank_range_add_finrank_ker ev
      have hrg : Module.finrank K (LinearMap.range ev) ≤ Module.finrank K U₂.1.1 := by
        simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range ev)
      have := Submodule.finrank_mono hker; omega
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U₂.1.1 Wp
    rw [hdisj2.eq_bot, finrank_bot, add_zero] at h1
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  obtain ⟨u2, hu2, w, hwP, hx_eq⟩ := Submodule.mem_sup.1 (show x ∈ U₂.1.1 ⊔ Wp by rw [hsup2]; trivial)
  have hw0 : w = 0 := hNd.1 w fun z => by
    obtain ⟨a, ha2, b, hbP, rfl⟩ := Submodule.mem_sup.1 (show z ∈ U₂.1.1 ⊔ Wp by rw [hsup2]; trivial)
    rw [map_add, hwP a ha2, zero_add]
    have hbx : B b x = 0 := ((hperp_eq b).2 hbP) x hx1
    have hbu2 : B b u2 = 0 := hbP u2 hu2
    have hbw : B b w = 0 := by
      have h1 : w = x - u2 := by rw [← hx_eq]; abel
      rw [h1, map_sub, hbx, hbu2, sub_self]
    exact (hSym b w).1 hbw
  rw [← hx_eq, hw0, add_zero]; exact hu2

/-- Point separation for the `Sp` orbit: two projective points with the same incident orbit blocks
are equal. -/
lemma nk_sp_pt_sep (hLit : Literature) {p e d k : ℕ} [Fact p.Prime]
    (hd24 : 24 ≤ d) (hk2 : 2 ≤ k) (h4k10 : 4 * k + 10 ≤ d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hPSp : PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H)
    (hH_le : H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)
    {Ω_sub : Set (SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k)}
    (hΩ_sub : Ω_sub ⊆ NondegAlt B k)
    (h2 : 2 ≤ Module.finrank (GaloisField p e) (Fin d → GaloisField p e))
    [Nontrivial (Fin d → GaloisField p e)]
    (hinv : ∀ σ ∈ (H.subgroupOf (PGammaL (GaloisField p e) (Fin d → GaloisField p e))).map
      (subspaceActHom (GaloisField p e) (Fin d → GaloisField p e) h2 k), ∀ W, W ∈ Ω_sub ↔ σ W ∈ Ω_sub)
    (W₀ : {W : SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k // W ∈ Ω_sub}) :
    let K := GaloisField p e
    let V := Fin d → K
    ∀ P₁ P₂ : ℙ K V,
      (∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
        (∀ u ∈ W.1.1, B P₁.rep u = 0) ↔ (∀ u ∈ W.1.1, B P₂.rep u = 0)) → P₁ = P₂ := by
  classical
  intro K V
  haveI : Fintype K := Fintype.ofFinite K
  let actH : H →* Perm (SubspaceK K V k) :=
    (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaSp_le_PGammaL B)))
  have hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt x y, neg_eq_zero]
  have hW0_nd := hΩ_sub W₀.2
  let mkH (gL : V ≃ₗ[K] V) (hgB : ∀ x y, B (gL x) (gL y) = B x y) : H :=
    have hgSp : gL.toEquiv ∈ Sp K V B := ⟨gL, hgB, (rfl : linearToPerm K V gL = gL.toEquiv)⟩
    have hgGL : gL.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨gL, rfl⟩
    ⟨projHom K V ⟨gL.toEquiv, hgGL⟩, hPSp ⟨gL.toEquiv, hgSp, fun v hv =>
      ⟨GammaL_apply_ne_zero ⟨gL.toEquiv, hgGL⟩ hv, projPerm_mk ⟨gL.toEquiv, hgGL⟩ v hv _⟩⟩⟩
  intro P₁ P₂ hEq; by_contra hne
  -- First show `Ω_sub = NondegAlt B k` (since `PSp` acts transitively on `NondegAlt B k` by Witt)!
  have hΩ_all : ∀ W : SubspaceK K V k, W ∈ NondegAlt B k → W ∈ Ω_sub := fun W hW => by
    have hk_even : Even k := even_finrank_of_alt_nondegenerate W₀.1.2
      (B.comp W₀.1.1.subtype W₀.1.1.subtype) (fun x => hAlt x.1)
      ⟨fun x hx => Subtype.ext (hW0_nd x.1 x.2 fun y hy => hx ⟨y, hy⟩),
       fun x hx => Subtype.ext (hW0_nd x.1 x.2 fun y hy => (hSym y x.1).1 (hx ⟨y, hy⟩))⟩
    obtain ⟨mK, hmK⟩ := hk_even
    let eW0 : W₀.1.1 ≃ₗ[K] (Fin (2 * mK) → K) := (Module.finBasis K W₀.1.1).equivFun.trans
      (LinearEquiv.funCongrLeft K K (finCongr (by rw [W₀.1.2]; omega)))
    let eW : W.1 ≃ₗ[K] (Fin (2 * mK) → K) := (Module.finBasis K W.1).equivFun.trans
      (LinearEquiv.funCongrLeft K K (finCongr (by rw [W.2]; omega)))
    let B0 := B.comp (W₀.1.1.subtype.comp eW0.symm.toLinearMap) (W₀.1.1.subtype.comp eW0.symm.toLinearMap)
    let BW := B.comp (W.1.subtype.comp eW.symm.toLinearMap) (W.1.subtype.comp eW.symm.toLinearMap)
    have hW0nd : ∀ u ∈ W₀.1.1, (∀ v ∈ W₀.1.1, B u v = 0) → u = 0 :=
      fun u hu hv => hW0_nd u hu hv
    have hWnd : ∀ u ∈ W.1, (∀ v ∈ W.1, B u v = 0) → u = 0 :=
      fun u hu hv => hW u hu hv
    have hB0_nd : B0.Nondegenerate :=
      ⟨fun x hx => eW0.symm.injective (Subtype.ext (by simpa using hW0nd (eW0.symm x).1 (eW0.symm x).2 fun y hy => by simpa [B0] using hx (eW0 ⟨y, hy⟩))),
       fun x hx => eW0.symm.injective (Subtype.ext (by simpa using hW0nd (eW0.symm x).1 (eW0.symm x).2 fun y hy => (hSym _ _).1 (by simpa [B0] using hx (eW0 ⟨y, hy⟩))))⟩
    have hBW_nd : BW.Nondegenerate :=
      ⟨fun x hx => eW.symm.injective (Subtype.ext (by simpa using hWnd (eW.symm x).1 (eW.symm x).2 fun y hy => by simpa [BW] using hx (eW ⟨y, hy⟩))),
       fun x hx => eW.symm.injective (Subtype.ext (by simpa using hWnd (eW.symm x).1 (eW.symm x).2 fun y hy => (hSym _ _).1 (by simpa [BW] using hx (eW ⟨y, hy⟩))))⟩
    obtain ⟨iso0, hiso0⟩ := exists_symp_basis (K := K) mK B0 (fun x => hAlt (eW0.symm x).1) hB0_nd
    obtain ⟨isoW, hisoW⟩ := exists_symp_basis (K := K) mK BW (fun x => hAlt (eW.symm x).1) hBW_nd
    let φW : W₀.1.1 ≃ₗ[K] W.1 := eW0.trans (iso0.trans (isoW.symm.trans eW.symm))
    have hφW_B : ∀ x y : W₀.1.1, B (φW x).1 (φW y).1 = B x.1 y.1 := fun x y => by
      have h1 := hisoW (isoW.symm (iso0 (eW0 x))) (isoW.symm (iso0 (eW0 y)))
      have h2' := hiso0 (eW0 x) (eW0 y); simp only [LinearEquiv.apply_symm_apply] at h1
      simpa [φW, B0, BW] using h1.symm.trans h2'
    obtain ⟨g, hgB, hgeq⟩ := hLit.wittSymplectic K d B hAlt hNd W₀.1.1 W.1 φW hφW_B
    have hact : actH (mkH g hgB) W₀.1 = W := Subtype.ext (by
      rw [show (actH (mkH g hgB) W₀.1).1 = gammaMapSubspace _ W₀.1.1 from subspaceActHom_apply h2 k _ W₀.1]
      apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace, W₀.1.2, W.2])
      intro z hz; rw [mem_gammaMapSubspace] at hz
      have h1 := hgeq ⟨g.symm z, hz⟩; rw [g.apply_symm_apply] at h1; rw [h1]; exact (φW ⟨g.symm z, hz⟩).2)
    exact hact ▸ (hinv (actH (mkH g hgB)) (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 (mkH g hgB).2)) W₀.1).1 W₀.2
  -- Pick a nondegenerate `k`-subspace `W ≤ P₁.rep^⊥` NOT contained in `P₂.rep^⊥`!
  let A12 : Submodule K V := K ∙ P₁.rep ⊔ K ∙ P₂.rep
  obtain ⟨C12, hAC12, hdisj12, hC12_dim, hndC12⟩ := exists_nondeg_compl_bilin B hNd hSym A12
  have hdimA12 : Module.finrank K A12 ≤ 2 := by
    show Module.finrank K (K ∙ P₁.rep ⊔ K ∙ P₂.rep : Submodule K V) ≤ 2
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (K ∙ P₁.rep) (K ∙ P₂.rep)
    have h2' : Module.finrank K (K ∙ P₁.rep) ≤ 1 := finrank_span_singleton P₁.rep_ne_zero |>.le
    have h3 : Module.finrank K (K ∙ P₂.rep) ≤ 1 := finrank_span_singleton P₂.rep_ne_zero |>.le
    omega
  have hC12_ge : d - 4 ≤ Module.finrank K C12 := by
    have h2m : 2 * Module.finrank K A12 ≤ 4 := by omega
    have hle : d - 4 ≤ d - 2 * Module.finrank K A12 := by omega
    rw [Module.finrank_fin_fun] at hC12_dim
    exact hle.trans hC12_dim
  -- Find `v_diff ∈ P₁^⊥ \ P₂^⊥` (exists because `P₁ ≠ P₂` ⇒ `P₁^⊥ ≠ P₂^⊥`):
  have hex_diff : ∃ v : V, B P₁.rep v = 0 ∧ B P₂.rep v ≠ 0 := by
    by_contra hall; push Not at hall
    have hle : LinearMap.ker (B P₁.rep) ≤ LinearMap.ker (B P₂.rep) := fun v hv => hall v hv
    have hker1 : Module.finrank K (LinearMap.ker (B P₁.rep)) = d - 1 := by
      show Module.finrank K (LinearMap.ker (B P₁.rep)) = d - 1
      have hne1 : B P₁.rep ≠ 0 := fun h0 => P₁.rep_ne_zero (hNd.1 P₁.rep fun y => LinearMap.congr_fun h0 y)
      have hsurj : LinearMap.range (B P₁.rep) = ⊤ := by
        obtain ⟨y, hy⟩ : ∃ y, B P₁.rep y ≠ 0 := by by_contra h; push Not at h; exact hne1 (LinearMap.ext h)
        rw [eq_top_iff]; intro c _; exact ⟨(c / B P₁.rep y) • y, by simp [div_mul_cancel₀ _ hy]⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker (B P₁.rep)
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
      have hf : Module.finrank K (LinearMap.ker (B P₁.rep)) + 1 = d := by
        simpa [add_comm] using hrk
      omega
    have hker2 : Module.finrank K (LinearMap.ker (B P₂.rep)) = d - 1 := by
      show Module.finrank K (LinearMap.ker (B P₂.rep)) = d - 1
      have hne2 : B P₂.rep ≠ 0 := fun h0 => P₂.rep_ne_zero (hNd.1 P₂.rep fun y => LinearMap.congr_fun h0 y)
      have hsurj : LinearMap.range (B P₂.rep) = ⊤ := by
        obtain ⟨y, hy⟩ : ∃ y, B P₂.rep y ≠ 0 := by by_contra h; push Not at h; exact hne2 (LinearMap.ext h)
        rw [eq_top_iff]; intro c _; exact ⟨(c / B P₂.rep y) • y, by simp [div_mul_cancel₀ _ hy]⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker (B P₂.rep)
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
      have hf : Module.finrank K (LinearMap.ker (B P₂.rep)) + 1 = d := by
        simpa [add_comm] using hrk
      omega
    have hkeq : LinearMap.ker (B P₁.rep) = LinearMap.ker (B P₂.rep) := by
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      show Module.finrank K (LinearMap.ker (B P₁.rep)) = Module.finrank K (LinearMap.ker (B P₂.rep))
      omega
    obtain ⟨y, hy⟩ : ∃ y, B P₁.rep y ≠ 0 := by by_contra h; push Not at h; exact P₁.rep_ne_zero (hNd.1 P₁.rep h)
    let c := B P₂.rep y / B P₁.rep y
    have hc0 : c ≠ 0 := div_ne_zero (fun h0 => hy (by rw [← LinearMap.mem_ker, hkeq]; exact h0)) hy
    have hzero : P₂.rep - c • P₁.rep = 0 := hNd.1 _ fun z => by
      have hsub : z - (B P₁.rep z / B P₁.rep y) • y ∈ LinearMap.ker (B P₁.rep) := by
        change B P₁.rep _ = 0; simp [div_mul_cancel₀ _ hy]
      have h2z : B P₂.rep (z - (B P₁.rep z / B P₁.rep y) • y) = 0 := by
        rw [← LinearMap.mem_ker, ← hkeq]
        exact hsub
      simp only [map_sub, map_smul, smul_eq_mul] at h2z
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c]
      have : B P₂.rep z = B P₁.rep z / B P₁.rep y * B P₂.rep y := sub_eq_zero.1 h2z
      rw [this]; field_simp [hy]; ring
    exact hne (by
      rw [← Projectivization.mk_rep P₁, ← Projectivization.mk_rep P₂]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), by
        change c⁻¹ • P₂.rep = P₁.rep; rw [sub_eq_zero.1 hzero, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)
  obtain ⟨vd, hvd1, hvd2⟩ := hex_diff
  -- Pick a nondegenerate `k`-subspace `W_c ≤ C12` (dim `k ≤ d - 4`), pick `u_c ∈ W_c`, replace `u_c` by `u_c + vd`?
  -- Better: pick `(a, b)` hyperbolic pair in `C12` + nondegenerate `(k - 2)`-space `W'` in `C12 ∩ ⟨a, b⟩^⊥`!
  -- Wait: if `B vd a = 0` and `B vd b = 0` we can replace `a` by `a + vd`! What if `B vd a ≠ 0`? Just subtract `B vd ...` inside `C12`!
  -- Even simpler: pick `u_c ∈ C12` with `B (vd) x`? Just restrict `C12` to `C12' := C12 ∩ vd^⊥` (codim ≤ 1 in `C12`),
  -- pick a nondegenerate `k`-subspace `U_c ≤ C12'` (dim `C12' ≥ d - 5`), take a basis `u₁, u₂, ..., u_k` of `U_c`
  -- (symplectic pairs `(u₁, u₂), ...`), and replace `u₁` by `u₁ + vd`!
  -- Check: `B (u₁ + vd) u₂ = B u₁ u₂ + 0 = 1`, `B (u₁ + vd) u_j = 0`, `B P₁ (u₁ + vd) = 0 + 0 = 0`, `B P₂ (u₁ + vd) = 0 + B P₂ vd ≠ 0`!!
  obtain ⟨Cvd, hCvd_p, hCvd_disj, hCvd_dim, hndCvd⟩ := exists_nondeg_compl_bilin B hNd hSym (A12 ⊔ K ∙ vd)
  have hdimA12vd : Module.finrank K (A12 ⊔ K ∙ vd : Submodule K V) ≤ 3 := by
    have := Submodule.finrank_add_le_finrank_add_finrank A12 (K ∙ vd)
    have h1 : Module.finrank K (K ∙ vd) ≤ 1 := by
      by_cases h0 : vd = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]; omega
      · exact (finrank_span_singleton h0).le
    omega
  have hCvd_ge : d - 6 ≤ Module.finrank K Cvd := by
    have h2m : 2 * Module.finrank K (A12 ⊔ K ∙ vd : Submodule K V) ≤ 6 := by omega
    have hle : d - 6 ≤ d - 2 * Module.finrank K (A12 ⊔ K ∙ vd : Submodule K V) := by omega
    rw [Module.finrank_fin_fun] at hCvd_dim
    exact hle.trans hCvd_dim
  have hk_even : Even k := even_finrank_of_alt_nondegenerate W₀.1.2
    (B.comp W₀.1.1.subtype W₀.1.1.subtype) (fun x => hAlt x.1)
    ⟨fun x hx => Subtype.ext (hW0_nd x.1 x.2 fun y hy => hx ⟨y, hy⟩),
     fun x hx => Subtype.ext (hW0_nd x.1 x.2 fun y hy => (hSym y x.1).1 (hx ⟨y, hy⟩))⟩
  have hCvd_even : Even (Module.finrank K Cvd) := even_finrank_of_alt_nondegenerate rfl
    (B.comp Cvd.subtype Cvd.subtype) (fun x => hAlt x.1)
    ⟨fun x hx => Subtype.ext (hndCvd x.1 x.2 fun y hy => hx ⟨y, hy⟩),
     fun x hx => Subtype.ext (hndCvd x.1 x.2 fun y hy => (hSym y x.1).1 (hx ⟨y, hy⟩))⟩
  obtain ⟨mC, hmC⟩ := hCvd_even; obtain ⟨mK, hmK⟩ := hk_even
  have hk_bound : k ≤ 2 * mC := by
    have h1 : d - 6 ≤ mC + mC := by rw [← hmC]; exact hCvd_ge
    omega
  let eC : Cvd ≃ₗ[K] (Fin (2 * mC) → K) := (Module.finBasis K Cvd).equivFun.trans
    (LinearEquiv.funCongrLeft K K (finCongr (by omega)))
  let BC := B.comp (Cvd.subtype.comp eC.symm.toLinearMap) (Cvd.subtype.comp eC.symm.toLinearMap)
  have hBC_nd : BC.Nondegenerate :=
    ⟨fun x hx => eC.symm.injective (Subtype.ext (by simpa using hndCvd _ (eC.symm x).2 fun y hy => by simpa [BC] using hx (eC ⟨y, hy⟩))),
     fun x hx => eC.symm.injective (Subtype.ext (by simpa using hndCvd _ (eC.symm x).2 fun y hy => (hSym _ _).1 (by simpa [BC] using hx (eC ⟨y, hy⟩))))⟩
  obtain ⟨isoC, hisoC⟩ := exists_symp_basis (K := K) mC BC (fun x => hAlt (eC.symm x).1) hBC_nd
  have h2m : ∀ i : Fin k, i.1 < 2 * mC := fun i => lt_of_lt_of_le i.2 hk_bound
  have h2mC : ∀ t : Fin mC, 2 * t.1 < 2 * mC := fun t => by omega
  have h2mC1 : ∀ t : Fin mC, 2 * t.1 + 1 < 2 * mC := fun t => by omega
  have stdVec_exists : ∀ i : Fin k, ∃ v : V, v =
      (if i.1 = 0 then (eC.symm (isoC.symm (Pi.single ⟨i.1, h2m i⟩ (1 : K)))).1 + vd
       else (eC.symm (isoC.symm (Pi.single ⟨i.1, h2m i⟩ (1 : K)))).1) :=
    fun i => ⟨_, rfl⟩
  let stdVec : Fin k → V := fun i => Classical.choose (stdVec_exists i)
  have stdVec_apply : ∀ i : Fin k, stdVec i =
      (if i.1 = 0 then (eC.symm (isoC.symm (Pi.single ⟨i.1, h2m i⟩ (1 : K)))).1 + vd
       else (eC.symm (isoC.symm (Pi.single ⟨i.1, h2m i⟩ (1 : K)))).1) :=
    fun i => Classical.choose_spec (stdVec_exists i)
  have hB_stdVec : ∀ i j : Fin k, B (stdVec i) (stdVec j) =
      stdSympEven K mC (Pi.single ⟨i.1, h2m i⟩ 1) (Pi.single ⟨j.1, h2m j⟩ 1) := fun i j => by
    have hraw_vd : ∀ r : Fin k, B (eC.symm (isoC.symm (Pi.single ⟨r.1, h2m r⟩ (1 : K)))).1 vd = 0 := fun r =>
      (hSym vd _).1 (hCvd_p vd (Submodule.mem_sup_right (Submodule.mem_span_singleton_self vd)) _ (eC.symm _).2)
    have hraw_B : ∀ r t : Fin k,
        B (eC.symm (isoC.symm (Pi.single ⟨r.1, h2m r⟩ (1 : K)))).1
          (eC.symm (isoC.symm (Pi.single ⟨t.1, h2m t⟩ (1 : K)))).1 =
        stdSympEven K mC (Pi.single ⟨r.1, h2m r⟩ 1) (Pi.single ⟨t.1, h2m t⟩ 1) := fun r t => by
      have := hisoC (isoC.symm (Pi.single ⟨r.1, h2m r⟩ 1)) (isoC.symm (Pi.single ⟨t.1, h2m t⟩ 1))
      simp only [LinearEquiv.apply_symm_apply] at this; exact this.symm
    simp only [stdVec_apply]; split_ifs
    · simp [hAlt vd, hraw_vd, (hSym _ vd).1 (hraw_vd _), hraw_B]
    · simp [(hSym _ vd).1 (hraw_vd _), hraw_B]
    · simp [hraw_vd, hraw_B]
    · exact hraw_B i j
  have jOf_exists : ∀ i : Fin k, ∃ j : Fin k,
      (j : ℕ) = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := by
    intro i
    have hk2 : ∃ b, k = 2 * b := ⟨mK, by omega⟩
    split_ifs with h
    · obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero h
      obtain ⟨b, hb⟩ := hk2
      exact ⟨⟨i.1 + 1, by omega⟩, rfl⟩
    · exact ⟨⟨i.1 - 1, by omega⟩, rfl⟩
  let jOf : Fin k → Fin k := fun i => Classical.choose (jOf_exists i)
  have jOf_apply : ∀ i : Fin k, (jOf i).1 = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 :=
    fun i => Classical.choose_spec (jOf_exists i)
  have wOf_exists : ∀ i : Fin k, ∃ w : V, w = stdVec (jOf i) := fun i => ⟨_, rfl⟩
  let wOf : Fin k → V := fun i => Classical.choose (wOf_exists i)
  have wOf_apply : ∀ i : Fin k, wOf i = stdVec (jOf i) :=
    fun i => Classical.choose_spec (wOf_exists i)
  have hpair_std : ∀ (i r : Fin k), B (stdVec r) (wOf i) =
      if r = i then (if i.1 % 2 = 0 then (1 : K) else -1) else 0 := by
    intro i r
    rw [wOf_apply]
    rcases Nat.even_or_odd i.1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hi : i.1 % 2 = 0 := by omega
      have hi2 : i.1 = 2 * a := by omega
      have hai : a < mC := by omega
      have hj : (jOf i).1 = 2 * a + 1 := by rw [jOf_apply]; simp [hi]; omega
      have hjfin : (⟨(jOf i).1, h2m (jOf i)⟩ : Fin (2 * mC)) = (⟨2 * a + 1, by omega⟩ : Fin (2 * mC)) :=
        Fin.ext hj
      rw [hB_stdVec r (jOf i), hjfin]
      change (∑ t : Fin mC,
        ((Pi.single ⟨r.1, h2m r⟩ (1 : K) : Fin (2 * mC) → K) ⟨2 * t.val, h2mC t⟩ *
          (Pi.single (⟨2 * a + 1, by omega⟩ : Fin (2 * mC)) (1 : K) : Fin (2 * mC) → K) ⟨2 * t.val + 1, h2mC1 t⟩ -
        (Pi.single ⟨r.1, h2m r⟩ (1 : K) : Fin (2 * mC) → K) ⟨2 * t.val + 1, h2mC1 t⟩ *
          (Pi.single (⟨2 * a + 1, by omega⟩ : Fin (2 * mC)) (1 : K) : Fin (2 * mC) → K) ⟨2 * t.val, h2mC t⟩)) = _
      rw [pair_single_even (r := (⟨r.1, h2m r⟩ : Fin (2 * mC))) (a := ⟨a, hai⟩) (c := 1)]
      by_cases hr : r = i
      · have hA : (⟨r.1, h2m r⟩ : Fin (2 * mC)) = (⟨2 * a, by omega⟩ : Fin (2 * mC)) := by
          apply Fin.ext
          rw [hr, hi2]
        rw [if_pos hA, if_pos hr, if_pos hi]
      · have hA : ¬ (⟨r.1, h2m r⟩ : Fin (2 * mC)) = (⟨2 * a, by omega⟩ : Fin (2 * mC)) := by
          intro h
          apply hr
          apply Fin.ext
          have := congrArg Fin.val h
          rw [hi2]
          exact this
        rw [if_neg hA, if_neg hr]
    · have hne : ¬ i.1 % 2 = 0 := by omega
      have hi2 : i.1 = 2 * a + 1 := by omega
      have hai : a < mC := by omega
      have hj : (jOf i).1 = 2 * a := by rw [jOf_apply]; simp [hne]; omega
      have hjfin : (⟨(jOf i).1, h2m (jOf i)⟩ : Fin (2 * mC)) = (⟨2 * a, by omega⟩ : Fin (2 * mC)) :=
        Fin.ext hj
      rw [hB_stdVec r (jOf i), hjfin]
      change (∑ t : Fin mC,
        ((Pi.single ⟨r.1, h2m r⟩ (1 : K) : Fin (2 * mC) → K) ⟨2 * t.val, h2mC t⟩ *
          (Pi.single (⟨2 * a, by omega⟩ : Fin (2 * mC)) (1 : K) : Fin (2 * mC) → K) ⟨2 * t.val + 1, h2mC1 t⟩ -
        (Pi.single ⟨r.1, h2m r⟩ (1 : K) : Fin (2 * mC) → K) ⟨2 * t.val + 1, h2mC1 t⟩ *
          (Pi.single (⟨2 * a, by omega⟩ : Fin (2 * mC)) (1 : K) : Fin (2 * mC) → K) ⟨2 * t.val, h2mC t⟩)) = _
      rw [pair_single_odd (r := (⟨r.1, h2m r⟩ : Fin (2 * mC))) (a := ⟨a, hai⟩) (c := 1)]
      by_cases hr : r = i
      · have hA : (⟨r.1, h2m r⟩ : Fin (2 * mC)) = (⟨2 * a + 1, by omega⟩ : Fin (2 * mC)) := by
          apply Fin.ext
          rw [hr, hi2]
        rw [if_pos hA, if_pos hr, if_neg hne]
      · have hA : ¬ (⟨r.1, h2m r⟩ : Fin (2 * mC)) = (⟨2 * a + 1, by omega⟩ : Fin (2 * mC)) := by
          intro h
          apply hr
          apply Fin.ext
          have := congrArg Fin.val h
          rw [hi2]
          exact this
        rw [if_neg hA, if_neg hr]
  have hli_std : LinearIndependent K stdVec := Fintype.linearIndependent_iff.2 fun c hc i => by
    let j : Fin k := jOf i
    have h1 := congrArg (fun z => B z (stdVec j)) hc
    rw [map_sum, map_zero] at h1
    have hpair : ∀ r : Fin k, B (stdVec r) (stdVec j) =
        if r = i then (if i.1 % 2 = 0 then (1 : K) else -1) else 0 := by
      intro r
      change B (stdVec r) (stdVec (jOf i)) =
        if r = i then (if i.1 % 2 = 0 then (1 : K) else -1) else 0
      rw [← wOf_apply i]
      exact hpair_std i r
    simp only [LinearMap.sum_apply, LinearMap.BilinForm.smul_left, hpair, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    split_ifs at h1 <;> simpa using h1
  have hfin_std : Module.finrank K (Submodule.span K (Set.range stdVec)) = k := by
    rw [finrank_span_eq_card hli_std, Fintype.card_fin]
  have W_t_exists : ∃ W : SubspaceK K V k, W.1 = Submodule.span K (Set.range stdVec) :=
    ⟨⟨Submodule.span K (Set.range stdVec), hfin_std⟩, rfl⟩
  let W_t : SubspaceK K V k := Classical.choose W_t_exists
  have W_t_apply : W_t.1 = Submodule.span K (Set.range stdVec) := Classical.choose_spec W_t_exists
  have hWt_nd : W_t ∈ NondegAlt B k := fun x hx hx0 => by
    rw [W_t_apply] at hx
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx; obtain ⟨c, rfl⟩ := hx
    suffices hc0 : ∀ i : Fin k, c i = 0 by simp [Finsupp.sum, hc0]
    intro i
    let j : Fin k := jOf i
    have h1 := hx0 (stdVec j) (by rw [W_t_apply]; exact Submodule.subset_span (Set.mem_range_self j))
    have hsum_eq : (c.sum fun a r => r • stdVec a) = ∑ a : Fin k, c a • stdVec a :=
      Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _)
    rw [hsum_eq, map_sum] at h1
    have hpair : ∀ r : Fin k, B (stdVec r) (stdVec j) =
        if r = i then (if i.1 % 2 = 0 then (1 : K) else -1) else 0 := by
      intro r
      change B (stdVec r) (stdVec (jOf i)) =
        if r = i then (if i.1 % 2 = 0 then (1 : K) else -1) else 0
      rw [← wOf_apply i]
      exact hpair_std i r
    simp only [LinearMap.sum_apply, LinearMap.BilinForm.smul_left, hpair, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    split_ifs at h1 <;> simpa using h1
  have hP1_Wt : ∀ u ∈ W_t.1, B P₁.rep u = 0 := fun u hu => by
    rw [W_t_apply] at hu
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hx => by rw [map_smul, hx, smul_zero]) hu
    rintro _ ⟨i, rfl⟩
    have hraw1 : B P₁.rep (eC.symm (isoC.symm (Pi.single ⟨i.1, by omega⟩ (1 : K)))).1 = 0 :=
      hCvd_p P₁.rep (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))) _ (eC.symm _).2
    simp only [stdVec_apply]; split_ifs
    · rw [map_add, hraw1, hvd1, add_zero]
    · exact hraw1
  have hP2_Wt := (hEq ⟨W_t, hΩ_all W_t hWt_nd⟩).1 hP1_Wt (stdVec ⟨0, by omega⟩)
    (by rw [W_t_apply]; exact Submodule.subset_span (Set.mem_range_self (⟨0, by omega⟩ : Fin k)))
  have hraw2 : B P₂.rep (eC.symm (isoC.symm (Pi.single ⟨0, by omega⟩ (1 : K)))).1 = 0 :=
    hCvd_p P₂.rep (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))) _ (eC.symm _).2
  have hP2_Wt' : B P₂.rep vd = 0 := by
    have h := hP2_Wt
    rw [stdVec_apply] at h
    rw [if_pos (by simp)] at h
    simp only [map_add, hraw2, zero_add] at h
    exact h
  exact hvd2 hP2_Wt'

set_option maxHeartbeats 600000 in
/-- `GenOverLE A_sub L_sub 3` inside the `PSp` Levi subgroup (simple `PSp(V₀)` `+2`, cyclic torus `+1`). -/
private lemma nk_sp_levi_gen3 (hPrimLit : PrimitiveLiterature)
    {p e d : ℕ} [Fact p.Prime] (hd24 : 24 ≤ d) (hEven : Even d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hPSp : PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H)
    (h2 : 2 ≤ Module.finrank (GaloisField p e) (Fin d → GaloisField p e))
    [Nontrivial (Fin d → GaloisField p e)]
    (s s' : Fin d → GaloisField p e)
    (H₂ V₀ : Submodule (GaloisField p e) (Fin d → GaloisField p e))
    (hV₀_dim : Module.finrank (GaloisField p e) V₀ = d - 2)
    (hV₀_nd : ∀ v ∈ V₀, (∀ w ∈ V₀, B v w = 0) → v = 0)
    (hSym : ∀ x y : Fin d → GaloisField p e, B x y = 0 ↔ B y x = 0)
    (u0V e0V : V₀) (hBu0e0 : B u0V.1 e0V.1 = 1)
    (A_sub : Subgroup H)
    (mkH : ∀ gL : (Fin d → GaloisField p e) ≃ₗ[GaloisField p e] (Fin d → GaloisField p e),
      (∀ x y, B (gL x) (gL y) = B x y) → H)
    (hmkH_coe : ∀ gL hgB, (mkH gL hgB : H).1 =
      projHom (GaloisField p e) (Fin d → GaloisField p e)
        ⟨gL.toEquiv, GLV_le_GammaL (GaloisField p e) (Fin d → GaloisField p e) ⟨gL, rfl⟩⟩)
    (eH₂ : (GaloisField p e × GaloisField p e) ≃ₗ[GaloisField p e] H₂)
    (eHV : (H₂ × V₀) ≃ₗ[GaloisField p e] (Fin d → GaloisField p e))
    (mkLevi : (GaloisField p e)ˣ → (V₀ ≃ₗ[GaloisField p e] V₀) →
      ((Fin d → GaloisField p e) ≃ₗ[GaloisField p e] (Fin d → GaloisField p e)))
    (mkLevi_apply : ∀ (lam : (GaloisField p e)ˣ) (m₀ : V₀ ≃ₗ[GaloisField p e] V₀)
      (a b : GaloisField p e) (v : V₀),
      mkLevi lam m₀ (eHV (eH₂ (a, b), v)) =
        (lam.1 * a) • s + (lam.1⁻¹ * b) • s' + (m₀ v).1)
    (eHV_eH₂_apply : ∀ (a b : GaloisField p e) (v : V₀),
      eHV (eH₂ (a, b), v) = a • s + b • s' + v.1)
    (mkLevi_comp : ∀ (lam₁ lam₂ : (GaloisField p e)ˣ) (m₁ m₂ : V₀ ≃ₗ[GaloisField p e] V₀),
      mkLevi (lam₁ * lam₂) (m₂.trans m₁) = (mkLevi lam₂ m₂).trans (mkLevi lam₁ m₁))
    (mkLevi_one : mkLevi 1 (LinearEquiv.refl (GaloisField p e) V₀) =
      LinearEquiv.refl (GaloisField p e) (Fin d → GaloisField p e))
    (hmkLevi_B : ∀ (lam : (GaloisField p e)ˣ) (m₀ : V₀ ≃ₗ[GaloisField p e] V₀),
      (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) →
      ∀ x y, B (mkLevi lam m₀ x) (mkLevi lam m₀ y) = B x y)
    (L_sub : Subgroup H)
    (hL_mem : ∀ π : H, π ∈ L_sub ↔ ∃ (lam : (GaloisField p e)ˣ) (m₀ : V₀ ≃ₗ[GaloisField p e] V₀)
      (hm₀ : ∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1),
      π = mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀)) :
    GenOverLE A_sub L_sub 3 := by
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  have projPerm_mk' : ∀ (g : V ≃ₗ[K] V) (hgGL : g.toEquiv ∈ GammaL K V) (v : V) (hv : v ≠ 0),
      projPerm (K := K) (V := V) ⟨g.toEquiv, hgGL⟩ (Projectivization.mk K v hv) =
        Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv) := fun g hgGL v hv =>
    projPerm_mk ⟨g.toEquiv, hgGL⟩ v hv (g.map_ne_zero_iff.2 hv)
  let eV₀ : V₀ ≃ₗ[K] (Fin (d - 2) → K) :=
    (Module.finBasis K V₀).equivFun.trans (LinearEquiv.funCongrLeft K K (finCongr hV₀_dim.symm))
  let BV₀ : LinearMap.BilinForm K (Fin (d - 2) → K) :=
    B.comp (V₀.subtype.comp eV₀.symm.toLinearMap) (V₀.subtype.comp eV₀.symm.toLinearMap)
  have hBV₀_alt : BV₀.IsAlt := fun x => hAlt (eV₀.symm x).1
  have hBV₀_nd : BV₀.Nondegenerate :=
    ⟨fun x hx => eV₀.symm.injective (Subtype.ext (by simpa using hV₀_nd _ (eV₀.symm x).2 fun z hz => by simpa [BV₀] using hx (eV₀ ⟨z, hz⟩))),
     fun x hx => eV₀.symm.injective (Subtype.ext (by simpa using hV₀_nd _ (eV₀.symm x).2 fun z hz => (hSym _ _).1 (by simpa [BV₀] using hx (eV₀ ⟨z, hz⟩))))⟩
  haveI : Nontrivial (Fin (d - 2) → K) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let gOf (π : L_sub) : (Fin (d - 2) → K) ≃ₗ[K] (Fin (d - 2) → K) :=
    eV₀.symm.trans ((Classical.choose (Classical.choose_spec ((hL_mem π.1).1 π.2))).trans eV₀)
  have gOf_apply : ∀ (π : L_sub) (v : Fin (d - 2) → K),
      gOf π v = eV₀ ((Classical.choose (Classical.choose_spec ((hL_mem π.1).1 π.2))) (eV₀.symm v)) := fun π v => by
    simp only [gOf, LinearEquiv.trans_apply]
  have gOf_sp : ∀ (π : L_sub), (gOf π).toEquiv ∈ Sp K (Fin (d - 2) → K) BV₀ := fun π => by
    let hπ2 := (hL_mem π.1).1 π.2
    let m₀ := Classical.choose (Classical.choose_spec hπ2)
    let hm₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hπ2))
    exact ⟨gOf π, fun x y => by
      have := hm₀ (eV₀.symm x) (eV₀.symm y)
      simpa [BV₀, gOf, m₀, LinearEquiv.trans_apply] using this, rfl⟩
  have gOf_GL : ∀ (π : L_sub), (gOf π).toEquiv ∈ GammaL K (Fin (d - 2) → K) := fun π =>
    GLV_le_GammaL K _ (Sp_le_GLV K _ BV₀ (gOf_sp π))
  let GOf (π : L_sub) : GammaL K (Fin (d - 2) → K) := ⟨(gOf π).toEquiv, gOf_GL π⟩
  let projV₀_val (π : L_sub) : PSp K (Fin (d - 2) → K) BV₀ :=
    ⟨projHom K (Fin (d - 2) → K) (GOf π),
      ⟨(gOf π).toEquiv, gOf_sp π, fun v hv =>
        ⟨GammaL_apply_ne_zero (GOf π) hv,
         projPerm_mk (GOf π) v hv (GammaL_apply_ne_zero (GOf π) hv)⟩⟩⟩
  have hprojV₀_val_perm : ∀ (π : L_sub), (projV₀_val π).1 = projPerm (GOf π) := fun π => rfl
  have hprojV₀_eq : ∀ (π : L_sub) (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) (hm₀ : ∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1),
      π.1 = mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀) →
      ∀ v (hv : v ≠ 0), (projV₀_val π).1 (Projectivization.mk K v hv) =
        Projectivization.mk K (eV₀ (m₀ (eV₀.symm v)))
          (by
            intro h0
            apply hv
            have h1 : eV₀.symm (eV₀ (m₀ (eV₀.symm v))) = eV₀.symm 0 := congrArg eV₀.symm h0
            simp only [LinearEquiv.symm_apply_apply, map_zero] at h1
            have h2' : m₀.symm (m₀ (eV₀.symm v)) = m₀.symm 0 := congrArg m₀.symm h1
            simp only [LinearEquiv.symm_apply_apply, map_zero] at h2'
            have h3 : eV₀ (eV₀.symm v) = eV₀ 0 := congrArg eV₀ h2'
            simpa only [LinearEquiv.apply_symm_apply, map_zero] using h3) := by
    intro π lam m₀ hm₀ hπ v hv
    have hπ2 := (hL_mem π.1).1 π.2
    set lam' := Classical.choose hπ2
    set m₀' := Classical.choose (Classical.choose_spec hπ2)
    set hm₀' := Classical.choose (Classical.choose_spec (Classical.choose_spec hπ2))
    have hπ' : π.1 = mkH (mkLevi lam' m₀') (hmkLevi_B lam' m₀' hm₀') :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hπ2))
    have hsame : projHom K V ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩ =
        projHom K V ⟨(mkLevi lam' m₀').toEquiv, GLV_le_GammaL K V ⟨mkLevi lam' m₀', rfl⟩⟩ := by
      rw [← hmkH_coe (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀), ← hmkH_coe (mkLevi lam' m₀') (hmkLevi_B lam' m₀' hm₀')]
      exact congrArg Subtype.val (hπ.symm.trans hπ')
    have hk : ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩⁻¹ *
        ⟨(mkLevi lam' m₀').toEquiv, GLV_le_GammaL K V ⟨mkLevi lam' m₀', rfl⟩⟩ ∈ (projHom K V).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hsame, inv_mul_cancel]
    rw [gammaL_ker_projHom_eq_scalars h2] at hk
    obtain ⟨t, ht⟩ := hk
    have hLv : ∀ x, mkLevi lam' m₀' x = t.1 • mkLevi lam m₀ x := fun x => by
      have h1 : ⟨(mkLevi lam' m₀').toEquiv, GLV_le_GammaL K V ⟨mkLevi lam' m₀', rfl⟩⟩ =
          ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩ * scalarHom K V t := by rw [ht]; group
      have h2' := Equiv.congr_fun (congrArg Subtype.val h1) x
      change mkLevi lam' m₀' x = mkLevi lam m₀ (t.1 • x) at h2'; rw [h2', (mkLevi lam m₀).map_smul]
    have hm_eq : m₀' (eV₀.symm v) = t.1 • m₀ (eV₀.symm v) := by
      apply Subtype.ext
      have h1 := hLv (eHV (eH₂ (0, 0), eV₀.symm v))
      rw [mkLevi_apply, mkLevi_apply] at h1
      simpa [smul_add, smul_smul, smul_zero, zero_smul, add_zero, zero_add] using h1
    rw [hprojV₀_val_perm, projPerm_mk (hv' := GammaL_apply_ne_zero (GOf π) hv)]
    have hGOf_apply : (GOf π : Perm (Fin (d - 2) → K)) v = eV₀ (m₀' (eV₀.symm v)) := by
      simpa [GOf, m₀'] using gOf_apply π v
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t, ?_⟩
    rw [hGOf_apply, hm_eq, map_smul, Units.smul_def]
  let φ_psp : L_sub →* PSp K (Fin (d - 2) → K) BV₀ :=
    { toFun := projV₀_val
      map_one' := Subtype.ext (Equiv.ext fun P => by
        induction P using Projectivization.ind with
        | h v hv =>
          have hone1 : (↑(1 : L_sub) : H) = mkH (mkLevi 1 (LinearEquiv.refl K V₀)) (hmkLevi_B 1 (LinearEquiv.refl K V₀) fun _ _ => rfl) := by
            apply Subtype.ext
            rw [hmkH_coe]
            apply Equiv.ext
            intro Q
            change Q = projPerm (K := K) (V := V) ⟨(mkLevi 1 (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨mkLevi 1 (LinearEquiv.refl K V₀), rfl⟩⟩ Q
            induction Q using Projectivization.ind with
            | h u hu =>
              rw [projPerm_mk']
              exact mk_congr _ _ (congrArg (fun (f : V ≃ₗ[K] V) => f u) mkLevi_one).symm
          rw [hprojV₀_eq 1 1 (LinearEquiv.refl K V₀) (fun _ _ => rfl) hone1 v hv]
          change Projectivization.mk K (eV₀ ((LinearEquiv.refl K V₀) (eV₀.symm v))) _ = Projectivization.mk K v hv
          simp only [LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply])
      map_mul' := fun π₁ π₂ => Subtype.ext (Equiv.ext fun P => by
        obtain ⟨lam₁, m₁, hm₁, hπ₁⟩ := (hL_mem π₁.1).1 π₁.2
        obtain ⟨lam₂, m₂, hm₂, hπ₂⟩ := (hL_mem π₂.1).1 π₂.2
        have hπ₁₂ : (π₁ * π₂).1 = mkH (mkLevi (lam₁ * lam₂) (m₂.trans m₁)) (hmkLevi_B (lam₁ * lam₂) (m₂.trans m₁) (fun x y => by
          simpa only [LinearEquiv.trans_apply] using (hm₁ (m₂ x) (m₂ y)).trans (hm₂ x y))) := by
          rw [Subgroup.coe_mul, hπ₁, hπ₂]; apply Subtype.ext
          rw [Subgroup.coe_mul,
            hmkH_coe (mkLevi lam₁ m₁) (hmkLevi_B lam₁ m₁ hm₁),
            hmkH_coe (mkLevi lam₂ m₂) (hmkLevi_B lam₂ m₂ hm₂),
            hmkH_coe (mkLevi (lam₁ * lam₂) (m₂.trans m₁)) _]
          apply Equiv.ext; intro Q
          have hcomp : mkLevi (lam₁ * lam₂) (m₂.trans m₁) = (mkLevi lam₂ m₂).trans (mkLevi lam₁ m₁) :=
            mkLevi_comp lam₁ lam₂ m₁ m₂
          induction Q using Projectivization.ind with
          | h u hu =>
            change projPerm (K := K) (V := V) ⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam₁ m₁, rfl⟩⟩
              (projPerm (K := K) (V := V) ⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam₂ m₂, rfl⟩⟩ (Projectivization.mk K u hu)) =
              projPerm (K := K) (V := V) ⟨(mkLevi (lam₁ * lam₂) (m₂.trans m₁)).toEquiv, GLV_le_GammaL K V ⟨mkLevi (lam₁ * lam₂) (m₂.trans m₁), rfl⟩⟩ (Projectivization.mk K u hu)
            rw [projPerm_mk', projPerm_mk', projPerm_mk']
            exact mk_congr _ _ (LinearEquiv.congr_fun hcomp u).symm
        induction P using Projectivization.ind with
        | h v hv =>
          rw [hprojV₀_eq (π₁ * π₂) (lam₁ * lam₂) (m₂.trans m₁)
            (fun x y => by simpa only [LinearEquiv.trans_apply] using (hm₁ (m₂ x) (m₂ y)).trans (hm₂ x y))
            hπ₁₂ v hv]
          simp only [Subgroup.coe_mul, Perm.mul_apply]
          rw [hprojV₀_eq π₂ lam₂ m₂ hm₂ hπ₂ v hv]
          rw [hprojV₀_eq π₁ lam₁ m₁ hm₁ hπ₁ _ _]
          simp) }
  have hφ_surj : Function.Surjective φ_psp := fun ⟨π₀, g₀, hg₀Sp, hproj₀⟩ => by
    obtain ⟨L₀, hL₀B, hL₀eq⟩ := hg₀Sp
    let m₀ : V₀ ≃ₗ[K] V₀ := eV₀.trans (L₀.trans eV₀.symm)
    have hm₀B : ∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1 := fun x y => by
      have h1 : B (eV₀.symm (L₀ (eV₀ x))).1 (eV₀.symm (L₀ (eV₀ y))).1 =
          B (eV₀.symm (eV₀ x)).1 (eV₀.symm (eV₀ y)).1 := by
        simpa [BV₀, LinearEquiv.trans_apply] using hL₀B (eV₀ x) (eV₀ y)
      rw [show m₀ x = eV₀.symm (L₀ (eV₀ x)) from rfl, show m₀ y = eV₀.symm (L₀ (eV₀ y)) from rfl]
      rw [h1]
      simp only [LinearEquiv.symm_apply_apply]
    refine ⟨⟨mkH (mkLevi 1 m₀) (hmkLevi_B 1 m₀ hm₀B), (hL_mem _).2 ⟨1, m₀, hm₀B, rfl⟩⟩, Subtype.ext (Equiv.ext fun P => ?_)⟩
    induction P using Projectivization.ind with
    | h v hv =>
      change (projV₀_val ⟨mkH (mkLevi 1 m₀) (hmkLevi_B 1 m₀ hm₀B), (hL_mem _).2 ⟨1, m₀, hm₀B, rfl⟩⟩).1 (Projectivization.mk K v hv) =
        π₀ (Projectivization.mk K v hv)
      rw [hprojV₀_eq ⟨mkH (mkLevi 1 m₀) (hmkLevi_B 1 m₀ hm₀B), (hL_mem _).2 ⟨1, m₀, hm₀B, rfl⟩⟩ 1 m₀ hm₀B (by rfl) v hv]
      obtain ⟨hne, hmk⟩ := hproj₀ v hv
      rw [hmk]; congr 1
      have hgv : g₀ v = L₀ v := (congrArg (fun p : Perm _ => p v) hL₀eq).symm
      simpa [m₀, hgv] using rfl
  have hPSp_simple : IsSimpleGroup (PSp K (Fin (d - 2) → K) BV₀) := by
    have hd2_even : Even (d - 2) := by obtain ⟨t, ht⟩ := hEven; exact ⟨t - 1, by omega⟩
    exact PSp_isSimpleGroup (K := K) (d := d - 2) (B := BV₀) (by omega) hBV₀_alt hBV₀_nd
  refine genOverLE_of_hom_simple hPrimLit hPSp_simple φ_psp hφ_surj ?_
  have hreflB : ∀ x y : V₀, B ((LinearEquiv.refl K V₀) x).1 ((LinearEquiv.refl K V₀) y).1 = B x.1 y.1 :=
    fun _ _ => rfl
  have hmkLevi_refl : ∀ (lam : Kˣ), ∀ x y : V,
      B (mkLevi lam (LinearEquiv.refl K V₀) x) (mkLevi lam (LinearEquiv.refl K V₀) y) = B x y :=
    fun lam => hmkLevi_B lam (LinearEquiv.refl K V₀) hreflB
  let f : Kˣ → H := fun lam => (mkH (mkLevi lam (LinearEquiv.refl K V₀)) (hmkLevi_refl lam) : H)
  let torusHom : Kˣ →* H :=
    { toFun := f
      map_one' := by
        have happ : ∀ x : V, mkLevi (1 : Kˣ) (LinearEquiv.refl K V₀) x = x := by
          intro x
          obtain ⟨⟨⟨a, b⟩, v⟩, rfl⟩ := (eH₂.prodCongr (LinearEquiv.refl K V₀) |>.trans eHV).surjective x
          simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
          rw [mkLevi_apply, eHV_eH₂_apply]
          simp
        have hgB : ∀ x y : V,
            B (mkLevi 1 (LinearEquiv.refl K V₀) x) (mkLevi 1 (LinearEquiv.refl K V₀) y) = B x y :=
          fun x y => by rw [happ x, happ y]
        show (mkH (mkLevi 1 (LinearEquiv.refl K V₀)) hgB : H) = 1
        apply Subtype.ext
        rw [hmkH_coe]
        apply Equiv.ext
        intro P
        induction P using Projectivization.ind with
        | h u hu =>
          change projPerm (K := K) (V := V) ⟨(mkLevi 1 (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨mkLevi 1 (LinearEquiv.refl K V₀), rfl⟩⟩ (Projectivization.mk K u hu) =
            Projectivization.mk K u hu
          rw [projPerm_mk']
          exact mk_congr _ _ (congrArg (fun (f : V ≃ₗ[K] V) => f u) mkLevi_one)
      map_mul' := fun lam₁ lam₂ => Subtype.ext (by
        rw [Subgroup.coe_mul,
          hmkH_coe (mkLevi (lam₁ * lam₂) (LinearEquiv.refl K V₀)) (hmkLevi_refl (lam₁ * lam₂)),
          hmkH_coe (mkLevi lam₁ (LinearEquiv.refl K V₀)) (hmkLevi_refl lam₁),
          hmkH_coe (mkLevi lam₂ (LinearEquiv.refl K V₀)) (hmkLevi_refl lam₂)]
        apply Equiv.ext; intro P
        have hcomp : mkLevi (lam₁ * lam₂) (LinearEquiv.refl K V₀) =
            (mkLevi lam₂ (LinearEquiv.refl K V₀)).trans (mkLevi lam₁ (LinearEquiv.refl K V₀)) :=
          mkLevi_comp lam₁ lam₂ (LinearEquiv.refl K V₀) (LinearEquiv.refl K V₀)
        induction P using Projectivization.ind with
        | h u hu =>
          change projPerm (K := K) (V := V) ⟨(mkLevi (lam₁ * lam₂) (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨mkLevi (lam₁ * lam₂) (LinearEquiv.refl K V₀), rfl⟩⟩ (Projectivization.mk K u hu) =
            projPerm (K := K) (V := V) ⟨(mkLevi lam₁ (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam₁ (LinearEquiv.refl K V₀), rfl⟩⟩
              (projPerm (K := K) (V := V) ⟨(mkLevi lam₂ (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam₂ (LinearEquiv.refl K V₀), rfl⟩⟩ (Projectivization.mk K u hu))
          rw [projPerm_mk', projPerm_mk', projPerm_mk']
          exact mk_congr _ _ (LinearEquiv.congr_fun hcomp u)) }
  have hker_le_torus : φ_psp.ker.map L_sub.subtype ≤ torusHom.range := by
    rintro _ ⟨πL, hker_p, rfl⟩
    obtain ⟨lam, m₀, hm₀, hπ⟩ := (hL_mem πL.1).1 πL.2
    have hm₀_sc : ∃ c : Kˣ, ∀ v : V₀, m₀ v = c.1 • v := by
      let g₀ : (Fin (d - 2) → K) ≃ₗ[K] (Fin (d - 2) → K) := eV₀.symm.trans (m₀.trans eV₀)
      have hg₀GL : g₀.toEquiv ∈ GammaL K (Fin (d - 2) → K) := GLV_le_GammaL K _ ⟨g₀, rfl⟩
      have hproj1 : projHom K (Fin (d - 2) → K) ⟨g₀.toEquiv, hg₀GL⟩ = 1 := Equiv.ext fun P => by
        induction P using Projectivization.ind with
        | h v hv =>
          have h1 := congrArg (fun q : PSp K (Fin (d - 2) → K) BV₀ => q.1 (Projectivization.mk K v hv)) hker_p
          change (projV₀_val πL).1 (Projectivization.mk K v hv) =
            (1 : PSp K (Fin (d - 2) → K) BV₀).1 (Projectivization.mk K v hv) at h1
          rw [hprojV₀_eq πL lam m₀ hm₀ hπ v hv] at h1
          change Projectivization.mk K (g₀ v) (g₀.map_ne_zero_iff.2 hv) = Projectivization.mk K v hv
          exact h1
      have hk : ⟨g₀.toEquiv, hg₀GL⟩ ∈ (projHom K (Fin (d - 2) → K)).ker := hproj1
      rw [gammaL_ker_projHom_eq_scalars (by rw [Module.finrank_fin_fun]; omega)] at hk
      obtain ⟨c, hc⟩ := hk
      refine ⟨c, fun v => eV₀.injective ?_⟩
      have h1 := Equiv.congr_fun (congrArg Subtype.val hc.symm) (eV₀ v)
      rw [scalarHom_apply c (eV₀ v)] at h1
      simpa [g₀, Units.smul_def] using h1
    obtain ⟨c, hc⟩ := hm₀_sc
    have hc2 : c ^ 2 = 1 := Units.ext (by
      have h1 := hm₀ u0V e0V
      rw [hc, hc] at h1
      change B (c.1 • u0V.1) (c.1 • e0V.1) = B u0V.1 e0V.1 at h1
      rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hBu0e0, mul_one] at h1
      change c.1 ^ 2 = 1; rw [sq]; exact h1)
    have hc_inv : c⁻¹ = c := by rw [inv_eq_iff_mul_eq_one, ← sq, hc2]
    have hc2' : c.1 ^ 2 = 1 := by simpa using congrArg Units.val hc2
    have hc2'' : c.1 * c.1 = 1 := by rw [← pow_two]; exact hc2'
    have hcval : (c.1)⁻¹ = c.1 := by
      rw [← Units.val_inv_eq_inv_val]
      exact congrArg Units.val hc_inv
    refine ⟨c⁻¹ * lam, Subtype.ext ?_⟩
    change (↑(torusHom (c⁻¹ * lam)) : Perm (ℙ K V)) = (↑πL.1 : Perm (ℙ K V))
    rw [hπ]
    change (mkH (mkLevi (c⁻¹ * lam) (LinearEquiv.refl K V₀)) (hmkLevi_refl (c⁻¹ * lam))).1 =
      (mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀)).1
    have hperm_eq : (mkH (mkLevi (c⁻¹ * lam) (LinearEquiv.refl K V₀)) (hmkLevi_refl (c⁻¹ * lam))).1 =
        (mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀)).1 := by
      rw [hmkH_coe (mkLevi (c⁻¹ * lam) (LinearEquiv.refl K V₀)) (hmkLevi_refl (c⁻¹ * lam)),
        hmkH_coe (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀)]
      apply Equiv.ext; intro P
      have hsc_eq : ∀ v : V, mkLevi (c⁻¹ * lam) (LinearEquiv.refl K V₀) v = c.1⁻¹ • mkLevi lam m₀ v := fun v => by
        obtain ⟨⟨⟨a, b⟩, w⟩, rfl⟩ := (eH₂.prodCongr (LinearEquiv.refl K V₀) |>.trans eHV).surjective v
        have h1 : mkLevi (c⁻¹ * lam) (LinearEquiv.refl K V₀) (eHV (eH₂ (a, b), w)) =
            (c.1⁻¹ * lam.1 * a) • s + (c.1 * lam.1⁻¹ * b) • s' + w.1 := by
          rw [mkLevi_apply]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv, hcval, LinearEquiv.refl_apply, mul_assoc, mul_comm, mul_left_comm]
        have h2' : mkLevi lam m₀ (eHV (eH₂ (a, b), w)) = (lam.1 * a) • s + (lam.1⁻¹ * b) • s' + c.1 • w.1 := by
          rw [mkLevi_apply]
          rw [show (m₀ w).1 = c.1 • w.1 from congrArg Subtype.val (hc w)]
        change mkLevi (c⁻¹ * lam) (LinearEquiv.refl K V₀) (eHV (eH₂ (a, b), w)) =
          c.1⁻¹ • mkLevi lam m₀ (eHV (eH₂ (a, b), w))
        rw [h1, h2', smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        simp only [mul_assoc, mul_comm, mul_left_comm, smul_smul, inv_inv, hcval, hc2', hc2'',
          inv_mul_cancel₀ c.ne_zero, one_smul, pow_two]
      induction P using Projectivization.ind with
      | h v hv =>
        change projPerm (K := K) (V := V) ⟨(mkLevi (c⁻¹ * lam) (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨mkLevi (c⁻¹ * lam) (LinearEquiv.refl K V₀), rfl⟩⟩ (Projectivization.mk K v hv) =
          projPerm (K := K) (V := V) ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩ (Projectivization.mk K v hv)
        rw [projPerm_mk', projPerm_mk']
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c⁻¹, by simpa [Units.smul_def, Units.val_inv_eq_inv_val] using (hsc_eq v).symm⟩
    exact hperm_eq
  haveI : IsCyclic torusHom.range := isCyclic_of_surjective torusHom.rangeRestrict torusHom.rangeRestrict_surjective
  haveI : IsCyclic (φ_psp.ker.map L_sub.subtype) := by
    let emb : (φ_psp.ker.map L_sub.subtype) →* torusHom.range :=
      { toFun := fun x => ⟨x.1, hker_le_torus x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (congrArg (fun x => x.1) h)
    exact isCyclic_of_injective emb hemb_inj
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := φ_psp.ker.map L_sub.subtype)
  refine ⟨[g0.1], by simp, fun g hg => by rw [List.mem_singleton.1 hg]; exact g0.2, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hg0 ⟨x, hx⟩
  have hxm : x = g0.1 ^ m := (congrArg Subtype.val hm).symm
  rw [hxm]; exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr (by simp))) m

/-- Incidence equivalence for `PSp ≤ H ≤ PΓSp` acting on a non-degenerate `k`-subspace orbit. -/
private lemma nk_sp_inc_iff (hLit : Literature)
    {p e d k : ℕ} [Fact p.Prime] (hk2 : 2 ≤ k)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hPSp : PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H)
    (hH_le : H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)
    (Ω_sub : Set (SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k))
    (hΩ_sub : Ω_sub ⊆ NondegAlt B k)
    (h2 : 2 ≤ Module.finrank (GaloisField p e) (Fin d → GaloisField p e))
    [Nontrivial (Fin d → GaloisField p e)]
    (W₀ : {W : SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k // W ∈ Ω_sub})
    (hW0_nd : ∀ u ∈ W₀.1.1, (∀ v ∈ W₀.1.1, B u v = 0) → u = 0)
    (s s' : Fin d → GaloisField p e) (hs0 : s ≠ 0) (hBss' : B s s' = 1)
    (s₀ : ℙ (GaloisField p e) (Fin d → GaloisField p e))
    (hs₀_eq : s₀ = Projectivization.mk (GaloisField p e) s hs0)
    (H₂ V₀ : Submodule (GaloisField p e) (Fin d → GaloisField p e))
    (hcompl_HV : IsCompl H₂ V₀)
    (hW0_le_V₀ : W₀.1.1 ≤ V₀)
    (hW0_s : ∀ u ∈ W₀.1.1, B u s = 0) (hW0_s' : ∀ u ∈ W₀.1.1, B u s' = 0)
    (eH₂ : (GaloisField p e × GaloisField p e) ≃ₗ[GaloisField p e] H₂)
    (eH₂_apply : ∀ a b : GaloisField p e, (eH₂ (a, b) : H₂).1 = a • s + b • s') :
    let K := GaloisField p e
    let V := Fin d → K
    let actH : H →* Perm (SubspaceK K V k) :=
      (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaSp_le_PGammaL B)))
    ∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
      (∀ u ∈ W.1.1, B s₀.rep u = 0) ↔ ∃ π : H, π.1 s₀ = s₀ ∧ actH π W₀.1 = W.1 := by
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  let actH : H →* Perm (SubspaceK K V k) :=
    (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaSp_le_PGammaL B)))
  have hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt x y, neg_eq_zero]
  let mkH (gL : V ≃ₗ[K] V) (hgB : ∀ x y, B (gL x) (gL y) = B x y) : H :=
    have hgSp : gL.toEquiv ∈ Sp K V B := ⟨gL, hgB, (rfl : linearToPerm K V gL = gL.toEquiv)⟩
    have hgGL : gL.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨gL, rfl⟩
    ⟨projHom K V ⟨gL.toEquiv, hgGL⟩, hPSp ⟨gL.toEquiv, hgSp, fun v hv =>
      ⟨GammaL_apply_ne_zero ⟨gL.toEquiv, hgGL⟩ hv, projPerm_mk ⟨gL.toEquiv, hgGL⟩ v hv _⟩⟩⟩
  dsimp only
  intro W
  have hs_mk : Projectivization.mk K s₀.rep s₀.rep_ne_zero = Projectivization.mk K s hs0 :=
    (Projectivization.mk_rep s₀).trans hs₀_eq
  obtain ⟨cs, hcs⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hs_mk
  have hsrep : s₀.rep = cs.1 • s := hcs.symm
  constructor
  · intro hW_perp
    have hWs : ∀ u ∈ W.1.1, B s u = 0 := fun u hu => by
      have h1 := hW_perp u hu; rw [hsrep, LinearMap.BilinForm.smul_left] at h1
      exact (mul_eq_zero.1 h1).resolve_left cs.ne_zero
    obtain ⟨Cw', hWC', -, -, hndCw'⟩ := exists_nondeg_compl_bilin B hNd hSym W.1.1
    let Wp : Submodule K V :=
      { carrier := {v | ∀ u ∈ W.1.1, B u v = 0}
        add_mem' := fun ha hb u hu => by change B u (_ + _) = 0; simp [ha u hu, hb u hu]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun r _ ha u hu => by change B u (r • _) = 0; simp [ha u hu] }
    have hW_nd' := hΩ_sub W.2
    have hWp_disj : Disjoint W.1.1 Wp := by
      rw [Submodule.disjoint_def]; intro x hxW hxP; exact hW_nd' x hxW fun y hy => (hSym y x).1 (hxP y hy)
    have hWp_sup : W.1.1 ⊔ Wp = ⊤ := by
      have hdimWp : Module.finrank K V - Module.finrank K W.1.1 ≤ Module.finrank K Wp := by
        let bW := Module.finBasis K W.1.1
        let ev : V →ₗ[K] (Fin (Module.finrank K W.1.1) → K) :=
          { toFun := fun v i => B (bW i).1 v, map_add' := fun _ _ => funext fun _ => by simp,
            map_smul' := fun _ _ => funext fun _ => by simp }
        have hker : LinearMap.ker ev ≤ Wp := fun v hv u hu => by
          have hu_eq : u = ∑ i, (bW.repr ⟨u, hu⟩ i) • (bW i).1 := by
            have h1 := congrArg W.1.1.subtype (bW.sum_repr ⟨u, hu⟩); rw [map_sum] at h1; simpa [map_smul] using h1.symm
          have h0 : ∀ i, B (bW i).1 v = 0 := fun i => congrFun hv i
          rw [hu_eq, map_sum]
          simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero,
            Finset.sum_const_zero]
        have hrk := LinearMap.finrank_range_add_finrank_ker ev
        have hrg : Module.finrank K (LinearMap.range ev) ≤ Module.finrank K W.1.1 := by
          simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range ev)
        have := Submodule.finrank_mono hker; omega
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W.1.1 Wp
      rw [hWp_disj.eq_bot, finrank_bot, add_zero] at h1
      dsimp only [K, V] at hdimWp h1 ⊢
      have hleW : Module.finrank (GaloisField p e) W.1.1 ≤ Module.finrank (GaloisField p e) (Fin d → GaloisField p e) :=
        Submodule.finrank_le _
      exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
    obtain ⟨s''0, hs''0W, hBss''0⟩ : ∃ y ∈ Wp, B s y ≠ 0 := by
      by_contra hall; push Not at hall
      exact hs0 (hNd.1 s fun z => by
        obtain ⟨u, huW, y, hyP, rfl⟩ := Submodule.mem_sup.1 (show z ∈ W.1.1 ⊔ Wp by rw [hWp_sup]; trivial)
        rw [map_add, hWs u huW, hall y hyP, add_zero])
    let s'' : V := (B s s''0)⁻¹ • s''0
    have hs''P : s'' ∈ Wp := Wp.smul_mem _ hs''0W
    have hBss'' : B s s'' = 1 := by simp [s'', inv_mul_cancel₀ hBss''0]
    have hk_even : Even k := even_finrank_of_alt_nondegenerate W₀.1.2
      (B.comp W₀.1.1.subtype W₀.1.1.subtype) (fun x => hAlt x.1)
      ⟨fun x hx => Subtype.ext (hW0_nd x.1 x.2 fun y hy => hx ⟨y, hy⟩),
       fun x hx => Subtype.ext (hW0_nd x.1 x.2 fun y hy => (hSym y x.1).1 (hx ⟨y, hy⟩))⟩
    obtain ⟨mK, hmK⟩ := hk_even
    let eW0 : W₀.1.1 ≃ₗ[K] (Fin (2 * mK) → K) := (Module.finBasis K W₀.1.1).equivFun.trans
      (LinearEquiv.funCongrLeft K K (finCongr (by rw [W₀.1.2]; omega)))
    let eW : W.1.1 ≃ₗ[K] (Fin (2 * mK) → K) := (Module.finBasis K W.1.1).equivFun.trans
      (LinearEquiv.funCongrLeft K K (finCongr (by rw [W.1.2]; omega)))
    let B0 := B.comp (W₀.1.1.subtype.comp eW0.symm.toLinearMap) (W₀.1.1.subtype.comp eW0.symm.toLinearMap)
    let BW := B.comp (W.1.1.subtype.comp eW.symm.toLinearMap) (W.1.1.subtype.comp eW.symm.toLinearMap)
    have hB0_nd : B0.Nondegenerate :=
      ⟨fun x hx => eW0.symm.injective (Subtype.ext (by simpa using hW0_nd _ (eW0.symm x).2 fun y hy => by simpa [B0] using hx (eW0 ⟨y, hy⟩))),
       fun x hx => eW0.symm.injective (Subtype.ext (by simpa using hW0_nd _ (eW0.symm x).2 fun y hy => (hSym _ _).1 (by simpa [B0] using hx (eW0 ⟨y, hy⟩))))⟩
    have hBW_nd : BW.Nondegenerate :=
      ⟨fun x hx => eW.symm.injective (Subtype.ext (by simpa using hW_nd' _ (eW.symm x).2 fun y hy => by simpa [BW] using hx (eW ⟨y, hy⟩))),
       fun x hx => eW.symm.injective (Subtype.ext (by simpa using hW_nd' _ (eW.symm x).2 fun y hy => (hSym _ _).1 (by simpa [BW] using hx (eW ⟨y, hy⟩))))⟩
    obtain ⟨iso0, hiso0⟩ := exists_symp_basis (K := K) mK B0 (fun x => hAlt (eW0.symm x).1) hB0_nd
    obtain ⟨isoW, hisoW⟩ := exists_symp_basis (K := K) mK BW (fun x => hAlt (eW.symm x).1) hBW_nd
    let φW : W₀.1.1 ≃ₗ[K] W.1.1 := eW0.trans (iso0.trans (isoW.symm.trans eW.symm))
    have hφW_B : ∀ x y : W₀.1.1, B (φW x).1 (φW y).1 = B x.1 y.1 := fun x y => by
      have h1 := hisoW (isoW.symm (iso0 (eW0 x))) (isoW.symm (iso0 (eW0 y)))
      have h2' := hiso0 (eW0 x) (eW0 y)
      simp only [LinearEquiv.apply_symm_apply] at h1
      simpa [φW, B0, BW] using h1.symm.trans h2'
    let H₂' : Submodule K V := K ∙ s ⊔ K ∙ s''
    have hdisj_HW : Disjoint H₂ W₀.1.1 := hcompl_HV.disjoint.mono_right hW0_le_V₀
    have hdisj_H'W : Disjoint H₂' W.1.1 := by
      rw [Submodule.disjoint_def]; intro z hzH hzW
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hzH
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have h1 : b = 0 := by have := hWs _ hzW; simp [hAlt s, hBss', hBss''] at this; exact this
      have h2' : a = 0 := by
        have := (hSym _ _).1 (hs''P _ hzW); have hss : B s'' s = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt s s'', hBss'']
        simp [hAlt s'', hss] at this; exact this
      simp [h1, h2']
    let eH₂' : (K × K) ≃ₗ[K] H₂' :=
      LinearEquiv.ofBijective
        { toFun := fun p => ⟨p.1 • s + p.2 • s'', Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨p.1, rfl⟩))
            (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨p.2, rfl⟩))⟩
          map_add' := fun a b => Subtype.ext (by simp [add_smul]; abel)
          map_smul' := fun r a => Subtype.ext (by simp [smul_add, smul_smul]) }
        ⟨fun a b hab => by
          have h0 := congrArg Subtype.val hab
          have h2' : (a.1 - b.1) • s + (a.2 - b.2) • s'' = 0 := by
            have h := sub_eq_zero.2 h0
            change (a.1 • s + a.2 • s'') - (b.1 • s + b.2 • s'') = 0 at h
            rw [sub_smul, sub_smul, ← h]
            abel
          have hB1 := congrArg (B s) h2'; simp [hAlt s, hBss''] at hB1
          have hB2 := congrArg (B s'') h2'; have hss : B s'' s = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt s s'', hBss'']
          simp [hAlt s'', hss] at hB2
          exact Prod.ext (sub_eq_zero.1 hB2).symm (sub_eq_zero.1 hB1),
         fun z => by
          obtain ⟨x, hx, y, hy, hEq⟩ := Submodule.mem_sup.1 z.2
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
          exact ⟨(a, b), Subtype.ext hEq⟩⟩
    let mkSumEquiv : ∀ (A C : Submodule K V), Disjoint A C → (A × C) ≃ₗ[K] (A ⊔ C : Submodule K V) :=
      fun A C hD => LinearEquiv.ofBijective
        { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
          map_add' := fun a b => Subtype.ext (by simp; abel)
          map_smul' := fun r a => Subtype.ext (by simp [smul_add]) }
        ⟨fun a b hab => by
          have h0 : a.1.1 - b.1.1 = b.2.1 - a.2.1 := by
            rw [sub_eq_sub_iff_add_eq_add]
            have h := congrArg Subtype.val hab
            simpa [add_comm, add_left_comm, add_assoc] using h
          have hA0 : a.1.1 - b.1.1 = 0 := (Submodule.disjoint_def.1 hD) _ (A.sub_mem a.1.2 b.1.2)
            (h0 ▸ C.sub_mem b.2.2 a.2.2)
          exact Prod.ext (Subtype.ext (sub_eq_zero.1 hA0)) (Subtype.ext (sub_eq_zero.1 (h0.symm.trans hA0)).symm),
         fun z => by obtain ⟨a, ha, c, hc, hEq⟩ := Submodule.mem_sup.1 z.2; exact ⟨(⟨a, ha⟩, ⟨c, hc⟩), Subtype.ext hEq⟩⟩
    have mkSumEquiv_apply : ∀ (A C : Submodule K V) (hD : Disjoint A C) (a : A) (c : C),
        (mkSumEquiv A C hD (a, c)).1 = a.1 + c.1 := fun A C hD a c => rfl
    have eH₂'_apply : ∀ a b : K, (eH₂' (a, b) : H₂').1 = a • s + b • s'' := fun a b => rfl
    let φFull : (H₂ ⊔ W₀.1.1 : Submodule K V) ≃ₗ[K] (H₂' ⊔ W.1.1 : Submodule K V) :=
      (mkSumEquiv H₂ W₀.1.1 hdisj_HW).symm.trans (((eH₂.symm.trans eH₂').prodCongr φW).trans (mkSumEquiv H₂' W.1.1 hdisj_H'W))
    have hL : ∀ a b (w : W₀.1.1), (φFull (mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (a, b), w))).1 =
        a • s + b • s'' + (φW w).1 := fun a b w => by
      simp only [φFull, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply, Prod.map_apply]
      rw [mkSumEquiv_apply (hD := hdisj_H'W), eH₂'_apply]
    have hR : ∀ a b (w : W₀.1.1), (mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (a, b), w)).1 =
        a • s + b • s' + w.1 := fun a b w => by
      rw [mkSumEquiv_apply (hD := hdisj_HW), eH₂_apply]
    have hφFull_B : ∀ x y : (H₂ ⊔ W₀.1.1 : Submodule K V), B (φFull x).1 (φFull y).1 = B x.1 y.1 := fun x y => by
      obtain ⟨⟨h1, w1⟩, rfl⟩ := (mkSumEquiv H₂ W₀.1.1 hdisj_HW).surjective x
      obtain ⟨⟨h2', w2⟩, rfl⟩ := (mkSumEquiv H₂ W₀.1.1 hdisj_HW).surjective y
      obtain ⟨⟨a1, b1⟩, rfl⟩ := eH₂.surjective h1; obtain ⟨⟨a2, b2⟩, rfl⟩ := eH₂.surjective h2'
      rw [hL, hL, hR, hR]
      have hs's : B s' s = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt s s', hBss']
      have hs''s : B s'' s = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt s s'', hBss'']
      simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
        hAlt s, hAlt s', hAlt s'', hBss', hBss'', hs's, hs''s,
        (hSym _ s).1 (hW0_s _ w1.2), (hSym _ s').1 (hW0_s' _ w1.2),
        (hSym _ s).1 (hW0_s _ w2.2), (hSym _ s').1 (hW0_s' _ w2.2),
        hW0_s w1.1 w1.2, hW0_s w2.1 w2.2, hW0_s' w1.1 w1.2, hW0_s' w2.1 w2.2,
        hWs (φW w1).1 (φW w1).2, hWs (φW w2).1 (φW w2).2,
        (hSym s _).1 (hWs (φW w1).1 (φW w1).2), (hSym s _).1 (hWs (φW w2).1 (φW w2).2),
        hs''P (φW w1).1 (φW w1).2, hs''P (φW w2).1 (φW w2).2,
        (hSym _ s'').1 (hs''P (φW w1).1 (φW w1).2), (hSym _ s'').1 (hs''P (φW w2).1 (φW w2).2),
        hφW_B w1 w2, mul_zero, zero_mul, add_zero, zero_add]
    obtain ⟨g, hgB, hgeq⟩ := hLit.wittSymplectic K d B hAlt hNd (H₂ ⊔ W₀.1.1) (H₂' ⊔ W.1.1) φFull hφFull_B
    have hgs : g s = s := by
      have h1 := hgeq (mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (1, 0), (0 : W₀.1.1)))
      change g ((mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (1, 0), (0 : W₀.1.1))).1) =
        (φFull (mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (1, 0), (0 : W₀.1.1)))).1 at h1
      have harg : (mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (1, 0), (0 : W₀.1.1))).1 = s := by
        rw [hR 1 0 0]; simp only [one_smul, zero_smul, add_zero, zero_add, Submodule.coe_zero]
      have harg2 : (φFull (mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (1, 0), (0 : W₀.1.1)))).1 = s := by
        rw [hL 1 0 0]; simp only [one_smul, zero_smul, add_zero, zero_add, map_zero, Submodule.coe_zero]
      rw [harg, harg2] at h1
      exact h1
    have hgW0 : ∀ u ∈ W₀.1.1, g u ∈ W.1.1 := fun u hu => by
      have h1 := hgeq (mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (0, 0), (⟨u, hu⟩ : W₀.1.1)))
      change g ((mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (0, 0), (⟨u, hu⟩ : W₀.1.1))).1) =
        (φFull (mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (0, 0), (⟨u, hu⟩ : W₀.1.1)))).1 at h1
      have harg : (mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (0, 0), (⟨u, hu⟩ : W₀.1.1))).1 = u := by
        rw [hR 0 0 ⟨u, hu⟩]; simp only [zero_smul, add_zero, zero_add]
      have harg2 : (φFull (mkSumEquiv H₂ W₀.1.1 hdisj_HW (eH₂ (0, 0), (⟨u, hu⟩ : W₀.1.1)))).1 = (φW ⟨u, hu⟩).1 := by
        rw [hL 0 0 ⟨u, hu⟩]; simp only [zero_smul, add_zero, zero_add]
      rw [harg, harg2] at h1
      rw [h1]
      exact (φW ⟨u, hu⟩).2
    refine ⟨mkH g hgB, ?_, Subtype.ext ?_⟩
    · change projPerm _ s₀ = s₀
      rw [show s₀ = Projectivization.mk K s hs0 from hs₀_eq, projPerm_mk]
      · exact mk_congr _ _ hgs
      · simpa [hgs] using hs0
    · rw [show (actH (mkH g hgB) W₀.1).1 = gammaMapSubspace _ W₀.1.1 from subspaceActHom_apply h2 k _ W₀.1]
      apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace, W₀.1.2, W.1.2])
      intro z hz; rw [mem_gammaMapSubspace] at hz
      have h1 := hgW0 (g.symm z) hz; rwa [g.apply_symm_apply] at h1
  · rintro ⟨π, hπs, hπW⟩ u hu
    obtain ⟨g, ⟨τ, c, hc0, hadd, hsmul, hgB⟩, hproj⟩ := hH_le π.2
    have hgGL : g ∈ GammaL K V := ⟨τ, hadd, hsmul⟩
    have hπ_eq : π.1 = projHom K V ⟨g, hgGL⟩ := Equiv.ext fun P => by
      induction P using Projectivization.ind with
      | h v hv => obtain ⟨hne, hmk⟩ := hproj v hv; rw [hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne).symm
    have hmap : gammaMapSubspace ⟨g, hgGL⟩ W₀.1.1 = W.1.1 := by
      have := congrArg Subtype.val hπW
      change (subspaceActHom K V h2 k ⟨π.1, _⟩ W₀.1).1 = W.1.1 at this
      rwa [subspaceActHom_apply_of_eq h2 k hπ_eq W₀.1] at this
    have hgs : ∃ a : Kˣ, g s = a.1 • s := by
      obtain ⟨hne, hmk⟩ := hproj s hs0
      have h1 : Projectivization.mk K (g s) hne = Projectivization.mk K s hs0 := hs₀_eq ▸ (hmk.symm.trans (hs₀_eq ▸ hπs))
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h1
      exact ⟨a, ha.symm⟩
    obtain ⟨a, ha⟩ := hgs
    have hu0 : g⁻¹ u ∈ W₀.1.1 := by rwa [← hmap, mem_gammaMapSubspace] at hu
    have h0 := hgB s (g⁻¹ u)
    rw [ha, perm_apply_inv_self g, LinearMap.BilinForm.smul_left, (hSym _ s).1 (hW0_s _ hu0), map_zero, mul_zero] at h0
    rw [hsrep, LinearMap.BilinForm.smul_left, (mul_eq_zero.1 h0).resolve_left a.ne_zero, mul_zero]

set_option maxHeartbeats 750000 in
/-- Complete partner-pair, incidence, and `≤ 5` Levi-generator theorem for `PSp ≤ H ≤ PΓSp` acting
on a non-degenerate `k`-subspace orbit `Ω_sub ⊆ NondegAlt B k` (`24 ≤ d`, `4 * k + 10 ≤ d`). -/
theorem nk_partner_and_gens_sp (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {p e d k : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd24 : 24 ≤ d) (hEven : Even d)
    (hk2 : 2 ≤ k) (h4k10 : 4 * k + 10 ≤ d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hPSp : PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H)
    (hH_le : H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)
    (Ω_sub : Set (SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k))
    (hΩ_sub : Ω_sub ⊆ NondegAlt B k)
    (h2 : 2 ≤ Module.finrank (GaloisField p e) (Fin d → GaloisField p e))
    [Nontrivial (Fin d → GaloisField p e)]
    (hinv : ∀ σ ∈ (H.subgroupOf (PGammaL (GaloisField p e) (Fin d → GaloisField p e))).map
      (subspaceActHom (GaloisField p e) (Fin d → GaloisField p e) h2 k), ∀ W, W ∈ Ω_sub ↔ σ W ∈ Ω_sub)
    (htransΩ : ∀ W₁ W₂ : {W : SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k // W ∈ Ω_sub},
      ∃ π : H, subspaceActHom (GaloisField p e) (Fin d → GaloisField p e) h2 k
        ⟨π.1, (hH_le.trans (PGammaSp_le_PGammaL B)) π.2⟩ W₁.1 = W₂.1)
    (W₀ : {W : SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k // W ∈ Ω_sub}) :
    let K := GaloisField p e
    let V := Fin d → K
    haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    let actH : H →* Perm (SubspaceK K V k) :=
      (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaSp_le_PGammaL B)))
    ∃ (s₀ : ℙ K V) (W₁ : {W : SubspaceK K V k // W ∈ Ω_sub}),
      W₁ ≠ W₀ ∧
      (∀ π : H, actH π W₀.1 = W₀.1 → actH π W₁.1 = W₁.1 → π.1 s₀ = s₀) ∧
      GenOverLE
        (Subgroup.comap (Subgroup.inclusion (le_refl H))
          { carrier := {π : H | actH π W₀.1 = W₀.1 ∧ actH π W₁.1 = W₁.1}
            one_mem' := by simp
            mul_mem' := fun {a b} ha hb => by simp [map_mul, ha.1, hb.1, ha.2, hb.2]
            inv_mem' := fun {a} ha => by
              refine ⟨?_, ?_⟩
              · have := congrArg (fun W => (actH a)⁻¹ W) ha.1; simpa [map_inv] using this.symm
              · have := congrArg (fun W => (actH a)⁻¹ W) ha.2; simpa [map_inv] using this.symm })
        ({ carrier := {π : H | π.1 s₀ = s₀}
           one_mem' := rfl
           mul_mem' := fun {a b} ha hb => by change a.1 (b.1 s₀) = s₀; rw [hb, ha]
           inv_mem' := fun {a} ha => by
             change a.1⁻¹ s₀ = s₀; have := (congrArg (fun P => a.1⁻¹ P) ha).symm; rwa [perm_inv_apply_self a.1] at this } : Subgroup H)
        5 ∧
      (∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
        (∀ u ∈ W.1.1, B s₀.rep u = 0) ↔ ∃ π : H, π.1 s₀ = s₀ ∧ actH π W₀.1 = W.1) ∧
      (∀ P₁ P₂ : ℙ K V,
        (∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
          (∀ u ∈ W.1.1, B P₁.rep u = 0) ↔ (∀ u ∈ W.1.1, B P₂.rep u = 0)) → P₁ = P₂) ∧
      (∀ W₁ W₂ : {W : SubspaceK K V k // W ∈ Ω_sub},
        (∀ P : ℙ K V, (∀ u ∈ W₁.1.1, B P.rep u = 0) ↔ (∀ u ∈ W₂.1.1, B P.rep u = 0)) → W₁ = W₂) := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  have projPerm_mk' : ∀ (g : V ≃ₗ[K] V) (hgGL : g.toEquiv ∈ GammaL K V) (v : V) (hv : v ≠ 0),
      projPerm (K := K) (V := V) ⟨g.toEquiv, hgGL⟩ (Projectivization.mk K v hv) =
        Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv) := fun g hgGL v hv =>
    projPerm_mk ⟨g.toEquiv, hgGL⟩ v hv (g.map_ne_zero_iff.2 hv)
  letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let actH : H →* Perm (SubspaceK K V k) :=
    (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaSp_le_PGammaL B)))
  have hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt x y, neg_eq_zero]
  -- Step 1: Pick a hyperbolic pair `(s, s')` in `W₀^⊥`, define `V₀ = ⟨s, s'⟩^⊥` (`W₀ ≤ V₀`, `dim V₀ = d - 2`),
  -- and pick `e0 ∈ W₀`? Wait: `W₀` is nondegenerate, so pick `u0 ∈ W₀` and `e0 ∈ W₀` with `B u0 e0 = 1`!
  -- WAIT A SECOND: `e0` CAN BE CHOSEN RIGHT INSIDE `W₀` (`B u0 e0 = 1` exists since `W₀` is nondegenerate of dim `k ≥ 2`)!!
  obtain ⟨Cw, hW0C, hdisjW0, hCw_dim, hndCw⟩ := exists_nondeg_compl_bilin B hNd hSym W₀.1.1
  have hCw_pos : 0 < Module.finrank K Cw := by
    change 0 < Module.finrank (GaloisField p e) Cw
    rw [Module.finrank_fin_fun, W₀.1.2] at hCw_dim; omega
  let bCw := Module.finBasis K Cw
  let s : V := (bCw ⟨0, hCw_pos⟩).1
  have hs0 : s ≠ 0 := fun h0 => bCw.ne_zero ⟨0, hCw_pos⟩ (Subtype.ext h0)
  obtain ⟨s'0, hs'0C, hBss'0⟩ : ∃ y ∈ Cw, B s y ≠ 0 := by
    by_contra hall; push Not at hall; exact hs0 (hndCw s (bCw ⟨0, hCw_pos⟩).2 hall)
  let s' : V := (B s s'0)⁻¹ • s'0
  have hs'C : s' ∈ Cw := Cw.smul_mem _ hs'0C
  have hBss' : B s s' = 1 := by simp [s', inv_mul_cancel₀ hBss'0]
  have hs'0 : s' ≠ 0 := fun h0 => one_ne_zero (by rw [← hBss', h0, map_zero])
  have hW0_s : ∀ u ∈ W₀.1.1, B u s = 0 := fun u hu => hW0C u hu s (bCw ⟨0, hCw_pos⟩).2
  have hW0_s' : ∀ u ∈ W₀.1.1, B u s' = 0 := fun u hu => hW0C u hu s' hs'C
  let s₀ : ℙ K V := Projectivization.mk K s hs0
  -- Hyperbolic plane `H₂ = K∙s ⊔ K∙s'` and orthogonal complement `V₀ = H₂^⊥` (`W₀ ≤ V₀`, `dim V₀ = d - 2`):
  let H₂ : Submodule K V := K ∙ s ⊔ K ∙ s'
  let V₀ : Submodule K V :=
    { carrier := {v | B s v = 0 ∧ B s' v = 0}
      add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun r _ ha => ⟨by simp [ha.1], by simp [ha.2]⟩ }
  have hW0_le_V₀ : W₀.1.1 ≤ V₀ := fun u hu => ⟨(hSym u s).1 (hW0_s u hu), (hSym u s').1 (hW0_s' u hu)⟩
  have hcompl_HV : IsCompl H₂ V₀ := ⟨by
    rw [Submodule.disjoint_def]; intro z hz1 hz2
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h1 : b = 0 := by have := hz2.1; simp [hAlt s, hBss'] at this; exact this
    have h2 : a = 0 := by
      have := hz2.2; have hs's : B s' s = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt s s', hBss']
      simp [hAlt s', hs's] at this; exact this
    simp [h1, h2], by
    rw [codisjoint_iff, eq_top_iff]; intro z _
    let a := -(B s' z); let b := B s z
    have hv0 : z - (a • s + b • s') ∈ V₀ := ⟨by
      change B s _ = 0; simp [a, b, hAlt s, hBss'], by
      change B s' _ = 0; have hs's : B s' s = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt s s', hBss']
      simp [a, b, hAlt s', hs's]⟩
    rw [show z = (a • s + b • s') + (z - (a • s + b • s')) by abel]
    exact Submodule.add_mem_sup (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨a, rfl⟩))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨b, rfl⟩))) hv0⟩
  have hH₂_dim : Module.finrank K H₂ = 2 := by
    have hs'_not : s' ∉ K ∙ s := fun hm => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
      have := hBss'; rw [← hc, map_smul, hAlt s, smul_zero] at this; exact one_ne_zero this.symm
    rw [ts_finrank_sup_span_singleton hs'_not, finrank_span_singleton hs0]
  have hV₀_dim : Module.finrank K V₀ = d - 2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq H₂ V₀
    rw [hcompl_HV.sup_eq_top, hcompl_HV.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun, hH₂_dim] at h1; omega
  have hV₀_nd : ∀ v ∈ V₀, (∀ w ∈ V₀, B v w = 0) → v = 0 := fun v hv hv0 =>
    hNd.1 v fun z => by
      obtain ⟨h, hhH, w, hwV, hEq⟩ := Submodule.mem_sup.1 (show z ∈ H₂ ⊔ V₀ by rw [hcompl_HV.sup_eq_top]; trivial)
      rw [← hEq, map_add, hv0 w hwV, add_zero]
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hhH
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
      simp [(hSym s v).1 hv.1, (hSym s' v).1 hv.2]
  -- Pick `u0, e0 ∈ W₀` with `B u0 e0 = 1` (since `W₀` is nondegenerate of dim `k ≥ 2`)!
  have hW0_nd := hΩ_sub W₀.2
  have hW0_pos : 0 < Module.finrank K W₀.1.1 := by rw [W₀.1.2]; omega
  let bW0 := Module.finBasis K W₀.1.1
  let u0 : V := (bW0 ⟨0, hW0_pos⟩).1
  have hu0_ne : u0 ≠ 0 := fun h0 => bW0.ne_zero ⟨0, hW0_pos⟩ (Subtype.ext h0)
  obtain ⟨e0', he0'W, hBu0e0'⟩ : ∃ y ∈ W₀.1.1, B u0 y ≠ 0 := by
    by_contra hall; push Not at hall; exact hu0_ne (hW0_nd u0 (bW0 ⟨0, hW0_pos⟩).2 hall)
  let e0 : V := (B u0 e0')⁻¹ • e0'
  have he0W : e0 ∈ W₀.1.1 := W₀.1.1.smul_mem _ he0'W
  have hBu0e0 : B u0 e0 = 1 := by simp [e0, inv_mul_cancel₀ hBu0e0']
  have he0_V₀ : e0 ∈ V₀ := hW0_le_V₀ he0W
  -- Helper: lift any `g ∈ Sp K V B` to `H`!
  have hliftSp : ∀ g ∈ Sp K V B, ∃ π : H, ∀ v (hv : v ≠ 0),
      ∃ hne : g v ≠ 0, π.1 (Projectivization.mk K v hv) = Projectivization.mk K (g v) hne := fun g hg => by
    have hgGL : g ∈ GammaL K V := GLV_le_GammaL K V (Sp_le_GLV K V B hg)
    let π := projHom K V ⟨g, hgGL⟩
    have hπH : π ∈ H := hPSp ⟨g, hg, fun v hv => ⟨GammaL_apply_ne_zero ⟨g, hgGL⟩ hv, projPerm_mk ⟨g, hgGL⟩ v hv _⟩⟩
    exact ⟨⟨π, hπH⟩, fun v hv => ⟨GammaL_apply_ne_zero ⟨g, hgGL⟩ hv, projPerm_mk ⟨g, hgGL⟩ v hv _⟩⟩
  -- Define `W₁ := E_{s, e0}(W₀)` via `spEichler` (`Eichler.lean`)!
  let E_e0 : V ≃ₗ[K] V := spEichler B hAlt s e0 he0_V₀.1
  have hE_e0_Sp : E_e0.toEquiv ∈ Sp K V B := spEichler_mem_Sp B hAlt s e0 he0_V₀.1
  have hE_e0_GL : E_e0.toEquiv ∈ GammaL K V := GLV_le_GammaL K V (Sp_le_GLV K V B hE_e0_Sp)
  let π_e0 : H := ⟨projHom K V ⟨E_e0.toEquiv, hE_e0_GL⟩,
    hPSp ⟨E_e0.toEquiv, hE_e0_Sp, fun v hv => ⟨GammaL_apply_ne_zero ⟨E_e0.toEquiv, hE_e0_GL⟩ hv,
      projPerm_mk ⟨E_e0.toEquiv, hE_e0_GL⟩ v hv _⟩⟩⟩
  let W₁_sub : SubspaceK K V k := actH π_e0 W₀.1
  have hW₁_mem : W₁_sub ∈ Ω_sub := (hinv (actH π_e0) (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 π_e0.2)) W₀.1).1 W₀.2
  let W₁ : {W : SubspaceK K V k // W ∈ Ω_sub} := ⟨W₁_sub, hW₁_mem⟩
  have hW₁_eq : W₁.1.1 = gammaMapSubspace ⟨E_e0.toEquiv, hE_e0_GL⟩ W₀.1.1 :=
    subspaceActHom_apply h2 k ⟨E_e0.toEquiv, hE_e0_GL⟩ W₀.1
  have hE_on_W0 : ∀ x ∈ W₀.1.1, E_e0 x = x + B x e0 • s := fun x hx =>
    spEichler_apply_perp B hAlt s e0 he0_V₀.1 ((hSym s x).1 (hW0_le_V₀ hx).1)
  have hsup_eq : W₀.1.1 ⊔ W₁.1.1 = W₀.1.1 ⊔ K ∙ s := by
    refine le_antisymm (sup_le le_sup_left fun y hy => ?_) (sup_le le_sup_left ?_)
    · rw [hW₁_eq, mem_gammaMapSubspace] at hy
      have h1 : y = E_e0 (E_e0.symm y) := (E_e0.apply_symm_apply y).symm
      rw [h1, hE_on_W0 (E_e0.symm y) hy]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hy)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨B (E_e0.symm y) e0, rfl⟩))
    · rw [Submodule.span_singleton_le_iff_mem]
      have hu1 : u0 + s ∈ W₁.1.1 := by
        rw [hW₁_eq, mem_gammaMapSubspace]
        have h1 : E_e0 u0 = u0 + s := by rw [hE_on_W0 u0 (bW0 ⟨0, hW0_pos⟩).2, hBu0e0, one_smul]
        rw [← h1]; change E_e0.symm (E_e0 u0) ∈ W₀.1.1; rw [E_e0.symm_apply_apply]; exact (bW0 ⟨0, hW0_pos⟩).2
      rw [show s = (u0 + s) - u0 by abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hu1) (Submodule.mem_sup_left (bW0 ⟨0, hW0_pos⟩).2)
  have hW₁_ne : W₁ ≠ W₀ := fun h => by
    have h1 : W₁.1.1 = W₀.1.1 := congrArg (fun z => z.1.1) h
    have hsW0 : s ∈ W₀.1.1 := by
      have : s ∈ W₀.1.1 ⊔ W₁.1.1 := hsup_eq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self s)
      rwa [h1, sup_idem] at this
    exact hs0 ((Submodule.disjoint_def.1 hdisjW0) s hsW0 (bCw ⟨0, hCw_pos⟩).2)
  -- Radical of `W₀ ⊔ W₁ = W₀ ⊔ K∙s` is `K∙s`!
  have hrad_eq : ∀ z : V, (z ∈ W₀.1.1 ⊔ W₁.1.1 ∧ ∀ w ∈ W₀.1.1 ⊔ W₁.1.1, B z w = 0) ↔ z ∈ K ∙ s := by
    intro z; rw [hsup_eq]; constructor
    · rintro ⟨hz, hz0⟩
      obtain ⟨w, hwW, y, hyS, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hyS
      have hw0 : w = 0 := hW0_nd w hwW fun u hu => by
        have h1 := hz0 u (Submodule.mem_sup_left hu)
        simp [(hSym u s).1 (hW0_s u hu)] at h1; exact h1
      rw [hw0, zero_add]; exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
    · intro hz; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      refine ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨c, rfl⟩), fun w hw => ?_⟩
      obtain ⟨u, huW, y, hyS, rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hyS
      simp [(hSym u s).1 (hW0_s u huW), hAlt s]
  -- Hence `Stab_H(W₀, W₁) ≤ Stab_H(s₀)`!
  have hstab_s0 : ∀ π : H, actH π W₀.1 = W₀.1 → actH π W₁.1 = W₁.1 → π.1 s₀ = s₀ := by
    intro π h0 h1
    obtain ⟨g, ⟨τ, c, hc0, hadd, hsmul, hgB⟩, hproj⟩ := hH_le π.2
    have hgGL : g ∈ GammaL K V := ⟨τ, hadd, hsmul⟩
    have hπ_eq : π.1 = projHom K V ⟨g, hgGL⟩ := Equiv.ext fun P => by
      induction P using Projectivization.ind with
      | h v hv => obtain ⟨hne, hmk⟩ := hproj v hv; rw [hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne).symm
    have hmap0 : gammaMapSubspace ⟨g, hgGL⟩ W₀.1.1 = W₀.1.1 := by
      have := congrArg Subtype.val h0
      change (subspaceActHom K V h2 k ⟨π.1, _⟩ W₀.1).1 = W₀.1.1 at this
      rwa [subspaceActHom_apply_of_eq h2 k hπ_eq W₀.1] at this
    have hmap1 : gammaMapSubspace ⟨g, hgGL⟩ W₁.1.1 = W₁.1.1 := by
      have := congrArg Subtype.val h1
      change (subspaceActHom K V h2 k ⟨π.1, _⟩ W₁.1).1 = W₁.1.1 at this
      rwa [subspaceActHom_apply_of_eq h2 k hπ_eq W₁.1] at this
    have hgs_rad : g s ∈ W₀.1.1 ⊔ W₁.1.1 ∧ ∀ w ∈ W₀.1.1 ⊔ W₁.1.1, B (g s) w = 0 := by
      have hg_sup : ∀ z ∈ W₀.1.1 ⊔ W₁.1.1, g z ∈ W₀.1.1 ⊔ W₁.1.1 ∧ g⁻¹ z ∈ W₀.1.1 ⊔ W₁.1.1 := fun z hz => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
        have ha' : g a ∈ W₀.1.1 := by rw [← hmap0, mem_gammaMapSubspace, perm_inv_apply_self g]; exact ha
        have hb' : g b ∈ W₁.1.1 := by rw [← hmap1, mem_gammaMapSubspace, perm_inv_apply_self g]; exact hb
        have ha2 : g⁻¹ a ∈ W₀.1.1 := by rwa [← hmap0, mem_gammaMapSubspace] at ha
        have hb2 : g⁻¹ b ∈ W₁.1.1 := by rwa [← hmap1, mem_gammaMapSubspace] at hb
        have hinv_add : g⁻¹ (a + b) = g⁻¹ a + g⁻¹ b := by
          apply g.injective; rw [hadd, perm_apply_inv_self g, perm_apply_inv_self g, perm_apply_inv_self g]
        exact ⟨hadd a b ▸ Submodule.add_mem _ (Submodule.mem_sup_left ha') (Submodule.mem_sup_right hb'),
          hinv_add ▸ Submodule.add_mem _ (Submodule.mem_sup_left ha2) (Submodule.mem_sup_right hb2)⟩
      refine ⟨(hg_sup s (hsup_eq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self s))).1, fun w hw => ?_⟩
      have h0' : B s (g⁻¹ w) = 0 := ((hrad_eq s).2 (Submodule.mem_span_singleton_self s)).2 (g⁻¹ w) (hg_sup w hw).2
      have := hgB s (g⁻¹ w); rw [perm_apply_inv_self g, h0', map_zero, mul_zero] at this; exact this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((hrad_eq (g s)).1 hgs_rad)
    have ha0 : a ≠ 0 := fun h0' => GammaL_apply_ne_zero ⟨g, hgGL⟩ hs0 (by rw [← ha, h0', zero_smul])
    obtain ⟨hne, hmk⟩ := hproj s hs0
    rw [show π.1 s₀ = Projectivization.mk K (g s) hne from hmk]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 a ha0, by simpa using ha⟩
  -- Define `Stab_H(W₀, W₁)` and `Stab_H(s₀)` as subgroups of `H`:
  let A_sub : Subgroup H :=
    { carrier := {π : H | actH π W₀.1 = W₀.1 ∧ actH π W₁.1 = W₁.1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by simp [map_mul, ha.1, hb.1, ha.2, hb.2]
      inv_mem' := fun {a} ha => ⟨by have := congrArg (fun W => (actH a)⁻¹ W) ha.1; simpa [map_inv] using this.symm,
        by have := congrArg (fun W => (actH a)⁻¹ W) ha.2; simpa [map_inv] using this.symm⟩ }
  let B_sub : Subgroup H :=
    { carrier := {π : H | π.1 s₀ = s₀}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by change a.1 (b.1 s₀) = s₀; rw [hb, ha]
      inv_mem' := fun {a} ha => by
        change a.1⁻¹ s₀ = s₀; have := (congrArg (fun P => a.1⁻¹ P) ha).symm; rwa [perm_inv_apply_self a.1] at this }
  -- Shared lift `Sp(V) → H` and hyperbolic-plane equivalence, used by the later incidence steps too.
  let mkH (gL : V ≃ₗ[K] V) (hgB : ∀ x y, B (gL x) (gL y) = B x y) : H :=
    have hgSp : gL.toEquiv ∈ Sp K V B := ⟨gL, hgB, (rfl : linearToPerm K V gL = gL.toEquiv)⟩
    have hgGL : gL.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨gL, rfl⟩
    ⟨projHom K V ⟨gL.toEquiv, hgGL⟩, hPSp ⟨gL.toEquiv, hgSp, fun v hv =>
      ⟨GammaL_apply_ne_zero ⟨gL.toEquiv, hgGL⟩ hv, projPerm_mk ⟨gL.toEquiv, hgGL⟩ v hv _⟩⟩⟩
  let eH₂ : (K × K) ≃ₗ[K] H₂ :=
    LinearEquiv.ofBijective
      { toFun := fun p => ⟨p.1 • s + p.2 • s', Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨p.1, rfl⟩))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨p.2, rfl⟩))⟩
        map_add' := fun a b => Subtype.ext (by simp [add_smul]; abel)
        map_smul' := fun r a => Subtype.ext (by simp [smul_add, smul_smul]) }
      ⟨fun a b hab => by
        have h0 := congrArg Subtype.val hab
        have h2' : (a.1 - b.1) • s + (a.2 - b.2) • s' = 0 := by
          have h : a.1 • s + a.2 • s' = b.1 • s + b.2 • s' := h0
          rw [sub_smul, sub_smul]
          linear_combination h
        have hB1 := congrArg (B s) h2'; simp [hAlt s, hBss'] at hB1
        have hB2 := congrArg (B s') h2'; have hs's : B s' s = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt s s', hBss']
        simp [hAlt s', hs's] at hB2
        exact Prod.ext (sub_eq_zero.1 hB2).symm (sub_eq_zero.1 hB1),
       fun z => by
        obtain ⟨x, hx, y, hy, hEq⟩ := Submodule.mem_sup.1 z.2
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
        exact ⟨(a, b), Subtype.ext hEq⟩⟩
  have eH₂_apply : ∀ a b : K, (eH₂ (a, b) : H₂).1 = a • s + b • s' := fun a b => rfl
  -- Step 2: Prove `GenOverLE A_sub B_sub 5`!
  have hgen5 : GenOverLE A_sub B_sub 5 := by
    -- Layer 1 (`+1`): `B_sub → RingAut K` via `pgammaL_autHom`!
    let φ_aut : B_sub →* RingAut K :=
      (pgammaL_autHom h2).comp ((Subgroup.inclusion (hH_le.trans (PGammaSp_le_PGammaL B))).comp B_sub.subtype)
    haveI : IsCyclic (RingAut K) := isCyclic_ringAut_galoisField p e he
    suffices hker1 : GenOverLE A_sub (φ_aut.ker.map B_sub.subtype) 4 by
      exact genOverLE_of_hom_cyclic φ_aut hker1
    -- Layer 2 (`+1`): `K1 := φ_aut.ker.map B_sub.subtype → Kˣ ⧸ (Kˣ)^2` (similarity multiplier mod squares, order ≤ 2)!
    set K1 := φ_aut.ker.map B_sub.subtype
    let sqSub : Subgroup Kˣ := (MonoidHom.mk' (fun c : Kˣ => c ^ 2) (fun a b => mul_pow a b 2)).range
    have hcard_sq : Nat.card (Kˣ ⧸ sqSub) ≤ 2 := by
      have hsq_le : ∀ x y : Kˣ, x ∉ sqSub → y ∉ sqSub → x * y⁻¹ ∈ sqSub := fun x y hx hy => by
        obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Kˣ)
        obtain ⟨rx, hrx⟩ := hα x; obtain ⟨ry, hry⟩ := hα y
        have hodd : ∀ r : ℤ, α ^ r ∉ sqSub → ¬ Even r := fun r hr ⟨t, ht⟩ =>
          hr ⟨α ^ t, by change (α ^ t) ^ 2 = α ^ r; rw [← zpow_natCast, ← zpow_mul, ht]; congr 1; ring⟩
        have h1 : ¬ Even rx := hodd rx (by rwa [← hrx] at hx)
        have h2' : ¬ Even ry := hodd ry (by rwa [← hry] at hy)
        obtain ⟨t, ht⟩ : Even (rx - ry) := by
          rcases Int.even_or_odd rx with h | ⟨a, rfl⟩
          · exact absurd h h1
          · rcases Int.even_or_odd ry with h' | ⟨b, rfl⟩
            · exact absurd h' h2'
            · exact ⟨a - b, by ring⟩
        refine ⟨α ^ t, by change (α ^ t) ^ 2 = x * y⁻¹; rw [← hrx, ← hry, ← zpow_sub, ← zpow_natCast, ← zpow_mul]; congr 1; omega⟩
      let _ : Fintype (Kˣ ⧸ sqSub) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      by_contra hgt; push Not at hgt
      have hex1 : ∃ a : Kˣ ⧸ sqSub, a ≠ 1 := by
        by_contra hall; push Not at hall
        haveI : Subsingleton (Kˣ ⧸ sqSub) := ⟨fun x y => (hall x).trans (hall y).symm⟩
        have hle1 : Fintype.card (Kˣ ⧸ sqSub) ≤ 1 :=
          Fintype.card_le_one_iff_subsingleton.2 (inferInstance : Subsingleton (Kˣ ⧸ sqSub))
        omega
      obtain ⟨a, ha1⟩ := hex1
      have hex2 : ∃ b : Kˣ ⧸ sqSub, b ≠ 1 ∧ b ≠ a := by
        by_contra hall; push Not at hall
        have hle2 : Fintype.card (Kˣ ⧸ sqSub) ≤ ({1, a} : Finset (Kˣ ⧸ sqSub)).card := by
          apply Finset.card_le_card
          intro z _
          by_cases h1 : z = 1
          · simp [h1]
          · have h2 : z = a := hall z h1
            rw [h2]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
        have h2' := Finset.card_insert_le (1 : Kˣ ⧸ sqSub) {a}; simp at h2'; omega
      obtain ⟨b, hb1, hba⟩ := hex2
      obtain ⟨xa, rfl⟩ := QuotientGroup.mk_surjective a; obtain ⟨xb, rfl⟩ := QuotientGroup.mk_surjective b
      have hxa : xa ∉ sqSub := fun h => ha1 ((QuotientGroup.eq_one_iff xa).2 h)
      have hxb : xb ∉ sqSub := fun h => hb1 ((QuotientGroup.eq_one_iff xb).2 h)
      have hsame : QuotientGroup.mk (s := sqSub) xb = QuotientGroup.mk (s := sqSub) xa := by
        rw [QuotientGroup.eq]; have := hsq_le xa xb hxa hxb
        simpa [mul_comm] using this
      exact hba hsame
    have hex_sim : ∀ π : K1, ∃ (L : V ≃ₗ[K] V) (c : Kˣ),
        (∀ x y, B (L x) (L y) = (c : K) * B x y) ∧
        projHom K V ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ = π.1.1 := fun π => by
      obtain ⟨⟨π', hπ'B⟩, hker, hEq⟩ := π.2
      have hker' : pgammaL_autHom h2 ⟨π.1.1, (hH_le.trans (PGammaSp_le_PGammaL B)) π.1.2⟩ = 1 := by
        have h := hker
        change (pgammaL_autHom h2) ((Subgroup.inclusion (hH_le.trans (PGammaSp_le_PGammaL B))) (B_sub.subtype ⟨π', hπ'B⟩)) = 1 at h
        rw [hEq] at h
        exact h
      obtain ⟨L, hL⟩ := exists_linear_of_pgammaL_autHom_eq_one h2 hker'
      obtain ⟨g, ⟨τ, c0, hc0, hadd, hsmul, hgB⟩, hproj⟩ := hH_le π.1.2
      have hgGL : g ∈ GammaL K V := ⟨τ, hadd, hsmul⟩
      have hπg : projHom K V ⟨g, hgGL⟩ = projHom K V ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ := by
        rw [hL]; ext P; induction P using Projectivization.ind with
        | h v hv => obtain ⟨hne, hmk⟩ := hproj v hv; change projPerm ⟨g, hgGL⟩ _ = _; rw [projPerm_mk ⟨g, hgGL⟩ v hv hne, hmk]
      have hk : ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩⁻¹ * ⟨g, hgGL⟩ ∈ (projHom K V).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hπg, inv_mul_cancel]
      rw [gammaL_ker_projHom_eq_scalars h2] at hk
      obtain ⟨t, ht⟩ := hk
      have hg_eq : ∀ v, g v = t.1 • L v := fun v => by
        have h1 : ⟨g, hgGL⟩ = ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ * scalarHom K V t := by rw [ht]; group
        have h2' := Equiv.congr_fun (congrArg Subtype.val h1) v
        change g v = L (t.1 • v) at h2'; rw [h2', L.map_smul]
      have hτ1 : τ = RingEquiv.refl K := by
        ext a; have h1 := hsmul a s; rw [hg_eq, hg_eq, L.map_smul, smul_comm t.1 a] at h1
        exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, RingEquiv.refl_apply, h1, sub_self])).resolve_right
          (smul_ne_zero t.ne_zero (L.map_ne_zero_iff.2 hs0)))
      let c : Kˣ := Units.mk0 (c0 * (t.1 ^ 2)⁻¹) (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero 2 t.ne_zero)))
      refine ⟨L, c, fun x y => ?_, hL⟩
      have h1 := hgB x y; rw [hg_eq, hg_eq, hτ1] at h1
      simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, RingEquiv.refl_apply] at h1
      change B (L x) (L y) = c0 * (t.1 ^ 2)⁻¹ * B x y
      have ht2 : t.1 ^ 2 ≠ 0 := pow_ne_zero 2 t.ne_zero
      have h1' : t.1 * (t.1 * B (L x) (L y)) = c0 * B x y := by
        rw [show (RingEquiv.refl K) (B x y) = B x y from rfl] at h1
        exact h1
      have h2' : t.1 ^ 2 * B (L x) (L y) = c0 * B x y := by
        rw [sq]
        linear_combination h1'
      have := congrArg ((t.1 ^ 2)⁻¹ * ·) h2'; simp only [← mul_assoc, inv_mul_cancel₀ ht2, one_mul] at this
      rw [this]; ring
    -- Multiplier mod squares is a well-defined group homomorphism `φ_sim : K1 →* Kˣ ⧸ sqSub`!
    let φ_sim : K1 →* Kˣ ⧸ sqSub :=
      { toFun := fun π => QuotientGroup.mk (Classical.choose (Classical.choose_spec (hex_sim π)))
        map_one' := by
          set L := Classical.choose (hex_sim 1)
          set c := Classical.choose (Classical.choose_spec (hex_sim 1))
          obtain ⟨hLB, hLp⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim 1))
          have hk : ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ ∈ (projHom K V).ker := hLp
          rw [gammaL_ker_projHom_eq_scalars h2] at hk
          obtain ⟨t, ht⟩ := hk
          have hLv : ∀ v, L v = t.1 • v := fun v => Equiv.congr_fun (congrArg Subtype.val ht.symm) v
          have hc : c = t ^ 2 := Units.ext (by
            have h1 := hLB s s'; rw [hLv s, hLv s', LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hBss', mul_one, mul_one] at h1
            change c.1 = t.1 ^ 2; rw [sq]; exact h1.symm)
          exact (QuotientGroup.eq_one_iff c).2 ⟨t, hc.symm⟩
        map_mul' := fun π₁ π₂ => by
          set L₁ := Classical.choose (hex_sim π₁); set c₁ := Classical.choose (Classical.choose_spec (hex_sim π₁))
          obtain ⟨hL1B, hL1p⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim π₁))
          set L₂ := Classical.choose (hex_sim π₂); set c₂ := Classical.choose (Classical.choose_spec (hex_sim π₂))
          obtain ⟨hL2B, hL2p⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim π₂))
          set L₁₂ := Classical.choose (hex_sim (π₁ * π₂)); set c₁₂ := Classical.choose (Classical.choose_spec (hex_sim (π₁ * π₂)))
          obtain ⟨hL12B, hL12p⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim (π₁ * π₂)))
          have hk : (⟨L₁.toEquiv, GLV_le_GammaL K V ⟨L₁, rfl⟩⟩ * ⟨L₂.toEquiv, GLV_le_GammaL K V ⟨L₂, rfl⟩⟩)⁻¹ *
              ⟨L₁₂.toEquiv, GLV_le_GammaL K V ⟨L₁₂, rfl⟩⟩ ∈ (projHom K V).ker := by
            rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hL1p, hL2p, hL12p]
            have hmul : (π₁ * π₂).1 = π₁.1 * π₂.1 := rfl
            rw [hmul]
            simp only [Subgroup.coe_mul]
            group
          rw [gammaL_ker_projHom_eq_scalars h2] at hk
          obtain ⟨t, ht⟩ := hk
          have hLv : ∀ v, L₁₂ v = t.1 • L₁ (L₂ v) := fun v => by
            have h1 : ⟨L₁₂.toEquiv, GLV_le_GammaL K V ⟨L₁₂, rfl⟩⟩ =
                ⟨L₁.toEquiv, GLV_le_GammaL K V ⟨L₁, rfl⟩⟩ * ⟨L₂.toEquiv, GLV_le_GammaL K V ⟨L₂, rfl⟩⟩ * scalarHom K V t := by
              rw [ht]; group
            have h2' := Equiv.congr_fun (congrArg Subtype.val h1) v
            change L₁₂ v = L₁ (L₂ (t.1 • v)) at h2'; rw [h2', L₂.map_smul, L₁.map_smul]
          have hc : (c₁ * c₂)⁻¹ * c₁₂ = t ^ 2 := Units.ext (by
            have h1 := hL12B s s'
            rw [hLv s, hLv s', LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hL1B, hL2B, hBss', mul_one, mul_one] at h1
            simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
            change (c₁.1 * c₂.1)⁻¹ * c₁₂.1 = t.1 ^ 2
            have hc12 : c₁.1 * c₂.1 ≠ 0 := mul_ne_zero c₁.ne_zero c₂.ne_zero
            rw [sq]; field_simp [hc12]; linear_combination -h1)
          change QuotientGroup.mk (s := sqSub) c₁₂ = QuotientGroup.mk (s := sqSub) (c₁ * c₂)
          rw [QuotientGroup.eq]
          exact sqSub.inv_mem (hc.symm ▸ (⟨t, rfl⟩ : t ^ 2 ∈ sqSub)) }
    suffices hker2 : GenOverLE A_sub (φ_sim.ker.map K1.subtype) 3 by
      exact genOverLE_of_hom_card_le_two φ_sim hcard_sq hker2
    -- Every element of `K2 := φ_sim.ker.map K1.subtype` lies in `Stab_{PSp}(s₀)`!
    set K2 := φ_sim.ker.map K1.subtype
    have hK2_sp : ∀ π ∈ K2, ∃ gL : V ≃ₗ[K] V, (∀ x y, B (gL x) (gL y) = B x y) ∧
        gL s ∈ K ∙ s ∧
        projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ = π.1 := by
      rintro π ⟨⟨π1, hπ1⟩, hker_s, rfl⟩
      set L := Classical.choose (hex_sim ⟨π1, hπ1⟩)
      set c := Classical.choose (Classical.choose_spec (hex_sim ⟨π1, hπ1⟩))
      obtain ⟨hLB, hLp⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim ⟨π1, hπ1⟩))
      obtain ⟨t, ht⟩ := (QuotientGroup.eq_one_iff c).1 hker_s
      let gL : V ≃ₗ[K] V := L.trans (LinearEquiv.smulOfNeZero K V (t.1⁻¹) (inv_ne_zero t.ne_zero))
      have hgB : ∀ x y, B (gL x) (gL y) = B x y := fun x y => by
        change B (t.1⁻¹ • L x) (t.1⁻¹ • L y) = B x y
        rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hLB]
        have hc : c.1 = t.1 ^ 2 := by have := congrArg Units.val ht.symm; simpa using this
        rw [hc, sq]; field_simp [t.ne_zero]
      have hgp : projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ = π1.1 := by
        rw [← hLp]; ext P; induction P using Projectivization.ind with
        | h v hv =>
          rw [show projHom K V ⟨gL.toEquiv, _⟩ (Projectivization.mk K v hv) = Projectivization.mk K (gL v) (gL.map_ne_zero_iff.2 hv) from projPerm_mk _ v hv _,
            show projHom K V ⟨L.toEquiv, _⟩ (Projectivization.mk K v hv) = Projectivization.mk K (L v) (L.map_ne_zero_iff.2 hv) from projPerm_mk _ v hv _]
          refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t⁻¹, ?_⟩
          change (↑t⁻¹ : K) • L v = gL v
          simp [gL, LinearEquiv.trans_apply, Units.val_inv_eq_inv_val]
      have hπ1B : π1 ∈ B_sub := by obtain ⟨x, -, hx⟩ := hπ1; rw [← hx]; exact x.2
      have hgs : gL s ∈ K ∙ s := by
        have h1 : projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ s₀ = s₀ := by
          rw [hgp]; exact hπ1B
        rw [show projHom K V ⟨gL.toEquiv, _⟩ s₀ = Projectivization.mk K (gL s) (gL.map_ne_zero_iff.2 hs0) from projPerm_mk _ s hs0 _] at h1
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h1
        exact Submodule.mem_span_singleton.2 ⟨a, by simpa [Units.smul_def] using ha⟩
      exact ⟨gL, hgB, hgs, hgp⟩
    -- Define the Levi subgroup `L_sub ≤ K2` of `proj(g)` where `g ∈ Sp(V)` fixes `⟨s⟩` and `⟨s'⟩`!
    have hactH_mkH : ∀ (gL : V ≃ₗ[K] V) (hgB : ∀ x y, B (gL x) (gL y) = B x y) (U : SubspaceK K V k),
        (actH (mkH gL hgB) U).1 = gammaMapSubspace ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ U.1 := by
      intro gL hgB U
      exact subspaceActHom_apply h2 k ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ U
    have mkH_coe : ∀ (gL : V ≃ₗ[K] V) (hgB : ∀ x y, B (gL x) (gL y) = B x y),
        (↑(mkH gL hgB : H) : Perm (ℙ K V)) = projPerm ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ := by
      intro gL hgB
      rfl
    have projPerm_mk' : ∀ (g : V ≃ₗ[K] V) (hgGL : g.toEquiv ∈ GammaL K V) (v : V) (hv : v ≠ 0),
        projPerm (K := K) (V := V) ⟨g.toEquiv, hgGL⟩ (Projectivization.mk K v hv) =
          Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv) := fun g hgGL v hv => projPerm_mk _ v hv _
    -- Unipotent transvections `spTransvection B hAlt s c` fix `W₀` and `W₁` pointwise, hence lie in `A_sub`!
    have htrans_A : ∀ c : K, mkH (spTransvection B hAlt s c) (fun x y => by
        obtain ⟨L, hLB, hLeq⟩ := spTransvection_mem_Sp B hAlt s c
        have hEq : L = spTransvection B hAlt s c := linearToPerm_injective K V hLeq
        exact hEq ▸ hLB x y) ∈ A_sub := fun c => by
      have htr_sp : ∀ x y : V, B (spTransvection B hAlt s c x) (spTransvection B hAlt s c y) = B x y := fun x y => by
        obtain ⟨L, hLB, hLeq⟩ := spTransvection_mem_Sp B hAlt s c
        have hEq : L = spTransvection B hAlt s c := linearToPerm_injective K V hLeq
        exact hEq ▸ hLB x y
      have hfix : ∀ v ∈ W₀.1.1 ⊔ W₁.1.1, spTransvection B hAlt s c v = v := fun v hv => by
        rw [hsup_eq] at hv
        obtain ⟨u, huW, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
        change (u + a • s) + (c * B (u + a • s) s) • s = u + a • s
        simp [hW0_s u huW, hAlt s]
      have hsub_fix : ∀ U : SubspaceK K V k, U.1 ≤ W₀.1.1 ⊔ W₁.1.1 →
          actH (mkH (spTransvection B hAlt s c) htr_sp) U = U := fun U hU => Subtype.ext (by
        rw [hactH_mkH (spTransvection B hAlt s c) htr_sp U]
        apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace])
        intro z hz
        rw [mem_gammaMapSubspace] at hz
        have hz' : (spTransvection B hAlt s c).symm z ∈ U.1 := hz
        have h1 : spTransvection B hAlt s c ((spTransvection B hAlt s c).symm z) =
            (spTransvection B hAlt s c).symm z := hfix _ (hU hz')
        rw [(spTransvection B hAlt s c).apply_symm_apply] at h1
        rwa [← h1] at hz')
      exact ⟨hsub_fix W₀.1 le_sup_left, hsub_fix W₁.1 le_sup_right⟩
    -- Pick nonzero `v₀ ∈ (W₀ ⊔ K∙e0)^⊥ ∩ V₀` = `W₀^⊥ ∩ V₀` (since `e0 ∈ W₀`!!); then `E_{s, v₀} ∈ A_sub`!!
    have hV₀_W0 : ∃ v₀ ∈ V₀, v₀ ≠ 0 ∧ ∀ u ∈ W₀.1.1, B u v₀ = 0 := by
      let ev : V₀ →ₗ[K] (Fin (Module.finrank K W₀.1.1) → K) :=
        { toFun := fun v i => B (bW0 i).1 v.1
          map_add' := fun _ _ => funext fun _ => by simp
          map_smul' := fun _ _ => funext fun _ => by simp }
      have hker_pos : 0 < Module.finrank K (LinearMap.ker ev) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker ev
        have hrg : Module.finrank K (LinearMap.range ev) ≤ Module.finrank K W₀.1.1 := by
          simpa using Submodule.finrank_le (LinearMap.range ev)
        have hV₀d : Module.finrank K V₀ = d - 2 := hV₀_dim
        have hW₀k : Module.finrank K W₀.1.1 = k := W₀.1.2
        omega
      haveI : Nontrivial (LinearMap.ker ev) := Module.nontrivial_of_finrank_pos hker_pos
      obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : LinearMap.ker ev)
      refine ⟨v₀.1.1, v₀.1.2, fun h0 => hv₀_ne (Subtype.ext (Subtype.ext h0)), fun u hu => ?_⟩
      have hu_eq : u = ∑ i, (bW0.repr ⟨u, hu⟩ i) • (bW0 i).1 := by
        have h1 := congrArg W₀.1.1.subtype (bW0.sum_repr ⟨u, hu⟩)
        rw [map_sum] at h1
        simpa using h1.symm
      rw [hu_eq, map_sum]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hvi := congrFun v₀.2 i
      change B (bW0 i).1 v₀.1.1 = 0 at hvi
      rw [LinearMap.BilinForm.smul_left, hvi, mul_zero]
    obtain ⟨v₀, hv₀V₀, hv₀_ne, hv₀W0⟩ := hV₀_W0
    have hE_v0_sp : ∀ x y, B (spEichler B hAlt s v₀ hv₀V₀.1 x) (spEichler B hAlt s v₀ hv₀V₀.1 y) = B x y := fun x y => by
      obtain ⟨L, hLB, hLeq⟩ := spEichler_mem_Sp B hAlt s v₀ hv₀V₀.1
      exact (linearToPerm_injective K V hLeq) ▸ hLB x y
    have hE_v0_A : mkH (spEichler B hAlt s v₀ hv₀V₀.1) hE_v0_sp ∈ A_sub := by
      have hfix : ∀ v ∈ W₀.1.1 ⊔ W₁.1.1, spEichler B hAlt s v₀ hv₀V₀.1 v = v := fun v hv => by
        rw [hsup_eq] at hv
        obtain ⟨u, huW, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
        have hperp_s : B (u + a • s) s = 0 := by simp [hW0_s u huW, hAlt s]
        rw [spEichler_apply_perp B hAlt s v₀ hv₀V₀.1 hperp_s]
        have hperp_v0 : B (u + a • s) v₀ = 0 := by simp [hv₀W0 u huW, hv₀V₀.1]
        rw [hperp_v0, zero_smul, add_zero]
      have hsub_fix : ∀ U : SubspaceK K V k, U.1 ≤ W₀.1.1 ⊔ W₁.1.1 →
          actH (mkH (spEichler B hAlt s v₀ hv₀V₀.1) hE_v0_sp) U = U := fun U hU => Subtype.ext (by
        rw [hactH_mkH (spEichler B hAlt s v₀ hv₀V₀.1) hE_v0_sp U]
        apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace])
        intro z hz
        rw [mem_gammaMapSubspace] at hz
        have hz' : (spEichler B hAlt s v₀ hv₀V₀.1).symm z ∈ U.1 := hz
        have h1 : spEichler B hAlt s v₀ hv₀V₀.1 ((spEichler B hAlt s v₀ hv₀V₀.1).symm z) =
            (spEichler B hAlt s v₀ hv₀V₀.1).symm z := hfix _ (hU hz')
        rw [(spEichler B hAlt s v₀ hv₀V₀.1).apply_symm_apply] at h1
        rwa [← h1] at hz')
      exact ⟨hsub_fix W₀.1 le_sup_left, hsub_fix W₁.1 le_sup_right⟩
    -- Define the Levi subgroup `L_sub` inside `K2`: elements `mkH (diag(lam, lam⁻¹) ⊕ m₀)` (`lam ∈ Kˣ`, `m₀ ∈ Sp(V₀)`)!
    let eHV : (H₂ × V₀) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl H₂ V₀ hcompl_HV
    -- `eH₂` is defined above, at the main proof level, so the later incidence steps can use it too.
    have eH₂_apply : ∀ a b : K, (eH₂ (a, b) : H₂).1 = a • s + b • s' := fun a b => rfl
    have eHV_apply : ∀ (x : H₂) (v : V₀), eHV (x, v) = x.1 + v.1 := fun x v =>
      Submodule.coe_prodEquivOfIsCompl' H₂ V₀ hcompl_HV (x, v)
    let mkLevi (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) : V ≃ₗ[K] V :=
      (eHV.symm.trans (((eH₂.symm.trans ((LinearEquiv.smulOfNeZero K K (lam : K) lam.ne_zero).prodCongr
        (LinearEquiv.smulOfNeZero K K ((lam : K)⁻¹) (inv_ne_zero lam.ne_zero)))).trans eH₂).prodCongr m₀)).trans eHV
    have mkLevi_apply : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) (a b : K) (v : V₀),
        mkLevi lam m₀ (eHV (eH₂ (a, b), v)) = (lam.1 * a) • s + (lam.1⁻¹ * b) • s' + (m₀ v).1 :=
      fun lam m₀ a b v => by
        simp only [mkLevi, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply,
          Prod.map_apply, LinearEquiv.refl_apply, LinearEquiv.smulOfNeZero_apply, smul_eq_mul]
        rw [eHV_apply, eH₂_apply]
    have eHV_eH₂_apply : ∀ (a b : K) (v : V₀), eHV (eH₂ (a, b), v) = a • s + b • s' + v.1 := fun a b v => by
      rw [eHV_apply, eH₂_apply]
    have mkLevi_comp : ∀ (lam₁ lam₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
        mkLevi (lam₁ * lam₂) (m₂.trans m₁) = (mkLevi lam₂ m₂).trans (mkLevi lam₁ m₁) := by
      intro lam₁ lam₂ m₁ m₂
      apply LinearEquiv.ext
      intro v
      obtain ⟨⟨⟨a, b⟩, w⟩, rfl⟩ := (eH₂.prodCongr (LinearEquiv.refl K V₀) |>.trans eHV).surjective v
      change mkLevi (lam₁ * lam₂) (m₂.trans m₁) (eHV (eH₂ (a, b), w)) =
        mkLevi lam₁ m₁ (mkLevi lam₂ m₂ (eHV (eH₂ (a, b), w)))
      rw [mkLevi_apply]
      rw [mkLevi_apply]
      rw [show (lam₂.1 * a) • s + (lam₂.1⁻¹ * b) • s' + (m₂ w).1 = eHV (eH₂ (lam₂.1 * a, lam₂.1⁻¹ * b), m₂ w) from (eHV_eH₂_apply _ _ _).symm]
      rw [mkLevi_apply]
      simp only [LinearEquiv.trans_apply, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
    have mkLevi_one : mkLevi 1 (LinearEquiv.refl K V₀) = LinearEquiv.refl K V := by
      apply LinearEquiv.ext
      intro v
      obtain ⟨⟨⟨a, b⟩, w⟩, rfl⟩ := (eH₂.prodCongr (LinearEquiv.refl K V₀) |>.trans eHV).surjective v
      change mkLevi 1 (LinearEquiv.refl K V₀) (eHV (eH₂ (a, b), w)) =
        LinearEquiv.refl K V (eHV (eH₂ (a, b), w))
      rw [mkLevi_apply, eHV_eH₂_apply]
      simp
    have hmkLevi_B : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀), (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) →
        ∀ x y : V, B (mkLevi lam m₀ x) (mkLevi lam m₀ y) = B x y := fun lam m₀ hm₀ x y => by
      obtain ⟨⟨⟨ax, bx⟩, vx⟩, rfl⟩ := (eH₂.prodCongr (LinearEquiv.refl K V₀) |>.trans eHV).surjective x
      obtain ⟨⟨⟨ay, by'⟩, vy⟩, rfl⟩ := (eH₂.prodCongr (LinearEquiv.refl K V₀) |>.trans eHV).surjective y
      have hL : ∀ (a b : K) (v : V₀), mkLevi lam m₀ (eHV (eH₂ (a, b), v)) = (lam.1 * a) • s + (lam.1⁻¹ * b) • s' + (m₀ v).1 :=
        mkLevi_apply lam m₀
      have hE : ∀ (a b : K) (v : V₀), eHV (eH₂ (a, b), v) = a • s + b • s' + v.1 := eHV_eH₂_apply
      change B (mkLevi lam m₀ (eHV (eH₂ (ax, bx), vx))) (mkLevi lam m₀ (eHV (eH₂ (ay, by'), vy))) =
        B (eHV (eH₂ (ax, bx), vx)) (eHV (eH₂ (ay, by'), vy))
      rw [hL, hL, hE, hE]
      have hs's : B s' s = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt s s', hBss']
      have hvs : ∀ v : V₀, B v.1 s = 0 := fun v => (hSym s v.1).1 v.2.1
      have hvs' : ∀ v : V₀, B v.1 s' = 0 := fun v => (hSym s' v.1).1 v.2.2
      simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
        hAlt s, hAlt s', hBss', hs's, vx.2.1, vx.2.2, vy.2.1, vy.2.2, (m₀ vx).2.1, (m₀ vx).2.2, (m₀ vy).2.1, (m₀ vy).2.2,
        hvs vx, hvs vy, hvs (m₀ vx), hvs (m₀ vy), hvs' vx, hvs' vy, hvs' (m₀ vx), hvs' (m₀ vy),
        hm₀ vx vy, mul_zero, zero_mul, add_zero, zero_add]
      field_simp [lam.ne_zero]
    let L_sub : Subgroup H :=
      { carrier := {π : H | ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) (hm₀ : ∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1),
          π = mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀)}
        one_mem' := ⟨1, LinearEquiv.refl K V₀, fun _ _ => rfl, Subtype.ext (Equiv.ext fun P => by
          have hid : mkLevi 1 (LinearEquiv.refl K V₀) = LinearEquiv.refl K V := by
            apply LinearEquiv.ext
            intro v
            obtain ⟨⟨⟨a, b⟩, w⟩, rfl⟩ := (eH₂.prodCongr (LinearEquiv.refl K V₀) |>.trans eHV).surjective v
            simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply, LinearEquiv.refl_apply]
            rw [mkLevi_apply]
            simp
            rw [eHV_apply, eH₂_apply]
          induction P using Projectivization.ind with
          | h v hv =>
            change Projectivization.mk K v hv =
              projPerm (K := K) (V := V) ⟨(mkLevi 1 (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨mkLevi 1 (LinearEquiv.refl K V₀), rfl⟩⟩ (Projectivization.mk K v hv)
            rw [projPerm_mk']
            simp only [hid]
            exact mk_congr _ _ rfl)⟩
        mul_mem' := by
          rintro _ _ ⟨lam₁, m₁, hm₁, rfl⟩ ⟨lam₂, m₂, hm₂, rfl⟩
          refine ⟨lam₁ * lam₂, m₂.trans m₁, fun x y => ?_, Subtype.ext (Equiv.ext fun P => ?_)⟩
          · exact (hm₁ (m₂ x) (m₂ y)).trans (hm₂ x y)
          have hcomp : mkLevi (lam₁ * lam₂) (m₂.trans m₁) = (mkLevi lam₂ m₂).trans (mkLevi lam₁ m₁) :=
            mkLevi_comp lam₁ lam₂ m₁ m₂
          induction P using Projectivization.ind with
          | h v hv =>
            change projPerm (K := K) (V := V) ⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam₁ m₁, rfl⟩⟩
              (projPerm (K := K) (V := V) ⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam₂ m₂, rfl⟩⟩ (Projectivization.mk K v hv)) =
              projPerm (K := K) (V := V) ⟨(mkLevi (lam₁ * lam₂) (m₂.trans m₁)).toEquiv, GLV_le_GammaL K V ⟨mkLevi (lam₁ * lam₂) (m₂.trans m₁), rfl⟩⟩ (Projectivization.mk K v hv)
            rw [projPerm_mk', projPerm_mk', projPerm_mk']
            exact mk_congr _ _ (LinearEquiv.congr_fun hcomp v).symm
        inv_mem' := by
          rintro _ ⟨lam, m₀, hm₀, rfl⟩
          refine ⟨lam⁻¹, m₀.symm, fun x y => by
            have h := (hm₀ (m₀.symm x) (m₀.symm y)).symm
            rwa [m₀.apply_symm_apply, m₀.apply_symm_apply] at h,
            Subtype.ext (Equiv.ext fun P => ?_)⟩
          have hinvL : mkLevi lam⁻¹ m₀.symm = (mkLevi lam m₀).symm := by
            apply LinearEquiv.ext
            intro v
            apply (mkLevi lam m₀).injective
            rw [(mkLevi lam m₀).apply_symm_apply]
            obtain ⟨⟨⟨a, b⟩, w⟩, rfl⟩ := (eH₂.prodCongr (LinearEquiv.refl K V₀) |>.trans eHV).surjective v
            simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply, LinearEquiv.refl_apply]
            rw [mkLevi_apply]
            rw [show ((lam⁻¹).1 * a) • s + ((lam⁻¹).1⁻¹ * b) • s' + (m₀.symm w).1 = eHV (eH₂ ((lam⁻¹).1 * a, ((lam⁻¹).1)⁻¹ * b), m₀.symm w) from (eHV_eH₂_apply _ _ _).symm]
            rw [mkLevi_apply]
            rw [eHV_eH₂_apply]
            simp only [Units.val_inv_eq_inv_val, inv_inv, LinearEquiv.apply_symm_apply,
              mul_inv_cancel₀ lam.ne_zero, inv_mul_cancel₀ lam.ne_zero, mul_one, one_mul,
              mul_assoc, mul_comm, mul_left_comm]
          induction P using Projectivization.ind with
          | h v hv =>
            have h1 := projPerm_mk (K := K) (V := V) ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩
              ((mkLevi lam m₀).symm v) ((mkLevi lam m₀).symm.map_ne_zero_iff.2 hv) (by simpa using hv)
            simp only [LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply] at h1
            have h2' := congrArg (fun P : ℙ K V =>
              (projPerm (K := K) (V := V) ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩).symm P) h1
            rw [Equiv.symm_apply_apply] at h2'
            change (projPerm (K := K) (V := V) ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩).symm (Projectivization.mk K v hv) =
              projPerm (K := K) (V := V) ⟨(mkLevi lam⁻¹ m₀.symm).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam⁻¹ m₀.symm, rfl⟩⟩ (Projectivization.mk K v hv)
            rw [← h2', projPerm_mk']
            exact mk_congr _ _ (LinearEquiv.congr_fun hinvL v).symm }
    -- Prove `L_sub ≤ K2` and `K2 ≤ closure (A_sub ∪ L_sub)`!
    have hL_le_K2 : L_sub ≤ K2 := by
      rintro _ ⟨lam, m₀, hm₀, rfl⟩
      have hB_mem : mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀) ∈ B_sub := by
        change projPerm (K := K) (V := V) ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩ s₀ = s₀
        rw [show s₀ = Projectivization.mk K s hs0 from rfl, projPerm_mk']
        have hs_eq : mkLevi lam m₀ s = lam.1 • s := by
          have h : s = eHV (eH₂ (1, 0), (0 : V₀)) := by
            rw [eHV_eH₂_apply 1 0 (0 : V₀)]
            simp
          conv_lhs => rw [h]
          rw [mkLevi_apply]
          simp
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨lam, hs_eq.symm⟩
      have hK1_mem : mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀) ∈ K1 :=
        ⟨⟨mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀), hB_mem⟩, by
          change pgammaL_autHom h2 ⟨projHom K V ⟨(mkLevi lam m₀).toEquiv, _⟩, _⟩ = 1
          rw [pgammaL_autHom_projHom]
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          have hspec := Classical.choose_spec (GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩)
          ext a
          have h1 := hspec.2 a v
          change (mkLevi lam m₀) (a • v) = (Classical.choose (GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩)) a • (mkLevi lam m₀) v at h1
          rw [(mkLevi lam m₀).map_smul] at h1
          change (Classical.choose (GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩)) a = a
          exact (smul_left_injective K ((mkLevi lam m₀).map_ne_zero_iff.2 hv)) h1.symm, rfl⟩
      refine ⟨⟨mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀), hK1_mem⟩, ?_, rfl⟩
      -- `φ_sim` is 1 because `mkLevi lam m₀` preserves `B` with multiplier `1`!
      set L := Classical.choose (hex_sim ⟨mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀), hK1_mem⟩)
      set c := Classical.choose (Classical.choose_spec (hex_sim ⟨mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀), hK1_mem⟩))
      obtain ⟨hLB, hLp⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim ⟨mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀), hK1_mem⟩))
      have hk : ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩⁻¹ *
          ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ ∈ (projHom K V).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hLp]; exact inv_mul_cancel _
      rw [gammaL_ker_projHom_eq_scalars h2] at hk
      obtain ⟨t, ht⟩ := hk
      have hLv : ∀ v, L v = t.1 • mkLevi lam m₀ v := fun v => by
        have h1 : ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ =
            ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩ * scalarHom K V t := by rw [ht]; group
        have h2' := Equiv.congr_fun (congrArg Subtype.val h1) v
        change L v = mkLevi lam m₀ (t.1 • v) at h2'; rw [h2', (mkLevi lam m₀).map_smul]
      have hc : c = t ^ 2 := Units.ext (by
        have h1 := hLB s s'; rw [hLv s, hLv s', LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hmkLevi_B lam m₀ hm₀, hBss', mul_one, mul_one] at h1
        change c.1 = t.1 ^ 2; rw [sq]; exact h1.symm)
      exact (QuotientGroup.eq_one_iff c).2 ⟨t, hc.symm⟩
    -- Prove `K2 ≤ closure (A_sub ∪ L_sub)` (Eichler conjugation + Levi decomposition)!
    have hK2_cl : K2 ≤ Subgroup.closure ((A_sub : Set H) ∪ (L_sub : Set H)) := by
      set M_cl := Subgroup.closure ((A_sub : Set H) ∪ (L_sub : Set H))
      -- Every `spEichler B hAlt s w hw.1` (`w ∈ V₀`) lies in `M_cl`!
      have hE_in_M : ∀ w (hw : w ∈ V₀), mkH (spEichler B hAlt s w hw.1) (fun x y => by
          obtain ⟨L, hLB, hLeq⟩ := spEichler_mem_Sp B hAlt s w hw.1
          have hLE : L = spEichler B hAlt s w hw.1 := linearToPerm_injective K V hLeq
          rw [← hLE]
          exact hLB x y) ∈ M_cl := fun w hw => by
        by_cases hw0 : w = 0
        · subst hw0
          have hid : spEichler B hAlt s 0 hw.1 = LinearEquiv.refl K V := by
            apply LinearEquiv.ext; intro x
            change x + B x 0 • s + B x s • 0 = x
            simp
          have h1 : mkH (spEichler B hAlt s 0 hw.1) (fun x y => by
              obtain ⟨L, hLB, hLeq⟩ := spEichler_mem_Sp B hAlt s 0 hw.1
              have hLE : L = spEichler B hAlt s 0 hw.1 := linearToPerm_injective K V hLeq
              rw [← hLE]
              exact hLB x y) = 1 := Subtype.ext (Equiv.ext fun P => by
            induction P using Projectivization.ind with
            | h v hv =>
              change projPerm (K := K) (V := V) ⟨(spEichler B hAlt s 0 hw.1).toEquiv, GLV_le_GammaL K V ⟨spEichler B hAlt s 0 hw.1, rfl⟩⟩ (Projectivization.mk K v hv) = Projectivization.mk K v hv
              rw [projPerm_mk']
              simp only [hid]
              exact mk_congr _ _ rfl)
          rw [h1]; exact M_cl.one_mem
        · -- By Witt on `V₀`, pick `m₀ ∈ Sp(V₀)` sending `v₀ ↦ w`; then `mkLevi 1 m₀ * E_{s,v₀} * (mkLevi 1 m₀)⁻¹ = E_{s,w}`!
          let eV₀ : V₀ ≃ₗ[K] (Fin (d - 2) → K) := (Module.finBasis K V₀).equivFun.trans (LinearEquiv.funCongrLeft K K (finCongr hV₀_dim.symm))
          let BV₀ : LinearMap.BilinForm K (Fin (d - 2) → K) := B.comp (V₀.subtype.comp eV₀.symm.toLinearMap) (V₀.subtype.comp eV₀.symm.toLinearMap)
          have hBV₀_alt : BV₀.IsAlt := fun x => hAlt (eV₀.symm x).1
          have hBV₀_nd : BV₀.Nondegenerate :=
            ⟨fun x hx => eV₀.symm.injective (Subtype.ext (by simpa using hV₀_nd _ (eV₀.symm x).2 fun z hz => by simpa [BV₀] using hx (eV₀ ⟨z, hz⟩))),
             fun x hx => eV₀.symm.injective (Subtype.ext (by simpa using hV₀_nd _ (eV₀.symm x).2 fun z hz => (hSym _ _).1 (by simpa [BV₀] using hx (eV₀ ⟨z, hz⟩))))⟩
          let x1 := eV₀ ⟨v₀, hv₀V₀⟩; let x2 := eV₀ ⟨w, hw⟩
          have hx1_ne : x1 ≠ 0 := fun h => hv₀_ne (congrArg Subtype.val (eV₀.injective (h.trans (map_zero eV₀).symm)))
          have hx2_ne : x2 ≠ 0 := fun h => hw0 (congrArg Subtype.val (eV₀.injective (h.trans (map_zero eV₀).symm)))
          let φ1 : (K ∙ x1) ≃ₗ[K] (K ∙ x2) :=
            (LinearEquiv.toSpanNonzeroSingleton K _ x1 hx1_ne).symm.trans (LinearEquiv.toSpanNonzeroSingleton K _ x2 hx2_ne)
          obtain ⟨g0, hg0B, hg0_eq⟩ := hLit.wittSymplectic K (d - 2) BV₀ hBV₀_alt hBV₀_nd (K ∙ x1) (K ∙ x2) φ1
            (fun a b => by
              obtain ⟨ca, hca⟩ := Submodule.mem_span_singleton.1 a.2; obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.1 b.2
              have ha' : (φ1 a).1 = ca • x2 := by
                have h1 : a = LinearEquiv.toSpanNonzeroSingleton K _ x1 hx1_ne ca := Subtype.ext hca.symm
                rw [h1]
                dsimp only [φ1]
                rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
                rw [LinearEquiv.toSpanNonzeroSingleton_apply]
              have hb' : (φ1 b).1 = cb • x2 := by
                have h1 : b = LinearEquiv.toSpanNonzeroSingleton K _ x1 hx1_ne cb := Subtype.ext hcb.symm
                rw [h1]
                dsimp only [φ1]
                rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
                rw [LinearEquiv.toSpanNonzeroSingleton_apply]
              rw [ha', hb', ← hca, ← hcb, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
                LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hBV₀_alt x1, hBV₀_alt x2, mul_zero, mul_zero])
          let m₀ : V₀ ≃ₗ[K] V₀ := eV₀.trans g0 |>.trans eV₀.symm
          have hm₀B : ∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1 := fun x y => by
            have := hg0B (eV₀ x) (eV₀ y); simpa [BV₀, m₀] using this
          have hm₀_v0 : (m₀ ⟨v₀, hv₀V₀⟩).1 = w := by
            have h1 := hg0_eq ⟨x1, Submodule.mem_span_singleton_self x1⟩
            have h2' : (φ1 ⟨x1, Submodule.mem_span_singleton_self x1⟩).1 = x2 := by
              have : (⟨x1, Submodule.mem_span_singleton_self x1⟩ : K ∙ x1) = LinearEquiv.toSpanNonzeroSingleton K _ x1 hx1_ne 1 := by
                ext; simp [LinearEquiv.toSpanNonzeroSingleton]
              rw [this]
              dsimp only [φ1]
              rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
                LinearEquiv.toSpanNonzeroSingleton_apply]
              simp
            rw [h2'] at h1; change (eV₀.symm (g0 x1)).1 = w; rw [h1]; simp [x2]
          have hconj_E : mkH (spEichler B hAlt s w hw.1) (fun x y => by
              obtain ⟨L, hLB, hLeq⟩ := spEichler_mem_Sp B hAlt s w hw.1
              have hLE : L = spEichler B hAlt s w hw.1 := linearToPerm_injective K V hLeq
              rw [← hLE]
              exact hLB x y) =
              mkH (mkLevi 1 m₀) (hmkLevi_B 1 m₀ hm₀B) * mkH (spEichler B hAlt s v₀ hv₀V₀.1) hE_v0_sp * (mkH (mkLevi 1 m₀) (hmkLevi_B 1 m₀ hm₀B))⁻¹ := by
            apply Subtype.ext; apply Equiv.ext; intro P
            have hL_eq : (mkLevi 1 m₀).symm.trans ((spEichler B hAlt s v₀ hv₀V₀.1).trans (mkLevi 1 m₀)) = spEichler B hAlt s w hw.1 := by
              apply LinearEquiv.ext; intro z
              have hms : mkLevi 1 m₀ s = s := by
                have h : s = eHV (eH₂ (1, 0), 0) := by simp [eHV_apply, eH₂_apply]
                conv_lhs => rw [h]
                rw [mkLevi_apply]
                simp
              have hmv0 : mkLevi 1 m₀ v₀ = w := by
                have h : v₀ = eHV (eH₂ (0, 0), ⟨v₀, hv₀V₀⟩) := by simp [eHV_apply, eH₂_apply]
                conv_lhs => rw [h]
                rw [mkLevi_apply]
                simp [hm₀_v0]
              change mkLevi 1 m₀ (spEichler B hAlt s v₀ hv₀V₀.1 ((mkLevi 1 m₀).symm z)) = spEichler B hAlt s w hw.1 z
              simp only [spEichler, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
                map_add, map_smul, hms, hmv0, (mkLevi 1 m₀).apply_symm_apply]
              have hB1 : B ((mkLevi 1 m₀).symm z) v₀ = B z w := by
                rw [← hmkLevi_B 1 m₀ hm₀B, (mkLevi 1 m₀).apply_symm_apply, hmv0]
              have hB2 : B ((mkLevi 1 m₀).symm z) s = B z s := by
                rw [← hmkLevi_B 1 m₀ hm₀B, (mkLevi 1 m₀).apply_symm_apply, hms]
              rw [hB1, hB2]
            induction P using Projectivization.ind with
            | h v hv =>
              change projHom K V _ (Projectivization.mk K v hv) =
                (projHom K V _ * projHom K V _ * (projHom K V _)⁻¹) (Projectivization.mk K v hv)
              rw [← map_inv, ← map_mul, ← map_mul]
              congr 1
              apply congrArg (projHom K V)
              apply Subtype.ext
              apply Equiv.ext
              intro y
              exact (LinearEquiv.congr_fun hL_eq y).symm
          rw [hconj_E]
          exact M_cl.mul_mem (M_cl.mul_mem (Subgroup.subset_closure (Or.inr ⟨1, m₀, hm₀B, rfl⟩))
            (Subgroup.subset_closure (Or.inl hE_v0_A)))
            (M_cl.inv_mem (Subgroup.subset_closure (Or.inr ⟨1, m₀, hm₀B, rfl⟩)))
      intro π hπK2
      obtain ⟨gL, hgB, hgs, hgp⟩ := hK2_sp π hπK2
      obtain ⟨lam0, hlam0⟩ := Submodule.mem_span_singleton.1 hgs
      have hlam0_ne : lam0 ≠ 0 := fun h0 => gL.map_ne_zero_iff.2 hs0 (by rw [← hlam0, h0, zero_smul])
      let lam : Kˣ := Units.mk0 lam0 hlam0_ne
      -- Write `gL s' = μ • s' + w + α • s` (`w ∈ V₀`):
      obtain ⟨⟨⟨α, μ⟩, w⟩, hgs'⟩ := (eH₂.prodCongr (LinearEquiv.refl K V₀) |>.trans eHV).surjective (gL s')
      have hgs'_eq : gL s' = α • s + μ • s' + w.1 := by rw [← hgs']; simp [eHV_apply, eH₂_apply]
      have hμ_eq : μ = lam.1⁻¹ := by
        have h1 := hgB s s'; rw [← hlam0, hgs'_eq, hBss'] at h1
        simp [hAlt s, hBss', w.2.1] at h1
        exact mul_left_cancel₀ lam.ne_zero (by rw [mul_inv_cancel₀ lam.ne_zero]; exact h1)
      -- Cancel `w` by `E_{s, lam • w}` and then cancel `s`-component by `spTransvection`!
      let w1 : V := lam.1 • w.1
      have hw1V₀ : w1 ∈ V₀ := V₀.smul_mem lam.1 w.2
      let E1 := spEichler B hAlt s w1 hw1V₀.1
      have hE1_Sp : ∀ x y, B (E1 x) (E1 y) = B x y := fun x y => by
        obtain ⟨L, hLB, hLeq⟩ := spEichler_mem_Sp B hAlt s w1 hw1V₀.1
        have hLE : L = E1 := linearToPerm_injective K V hLeq
        rw [← hLE]
        exact hLB x y
      have hE1s : E1 s = s := by simp [E1, spEichler, hAlt s, hw1V₀.1]
      have hE1s' : E1 (gL s') = (α + B w.1 w1) • s + lam.1⁻¹ • s' := by
        rw [hgs'_eq, hμ_eq]
        change spEichler B hAlt s w1 hw1V₀.1 (α • s + lam.1⁻¹ • s' + w.1) =
          (α + B w.1 w1) • s + lam.1⁻¹ • s'
        have hs's : B s' s = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt s s', hBss']
        have hw1s : B w.1 s = 0 := (hSym s w.1).1 w.2.1
        have hw1s' : B s' w1 = 0 := hw1V₀.2
        have hsw1 : B s w1 = 0 := hw1V₀.1
        have hsw : B s w.1 = 0 := (hSym s w.1).2 hw1s
        have hs'w : B s' w.1 = 0 := by
          have h := hw1s'
          rw [show w1 = lam.1 • w.1 from rfl, LinearMap.BilinForm.smul_right] at h
          exact (mul_eq_zero.1 h).resolve_left lam.ne_zero
        have hww1 : B w.1 w1 = 0 := by
          rw [show w1 = lam.1 • w.1 from rfl, LinearMap.BilinForm.smul_right, hAlt w.1, mul_zero]
        simp only [spEichler, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hAlt s, hAlt w, hBss', hs's, hsw1, hw1s', hw1s, hsw, hs'w, hww1, w1, smul_smul,
          neg_mul, neg_smul,
          mul_inv_cancel₀ lam.ne_zero, inv_mul_cancel₀ lam.ne_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm,
          mul_zero, add_zero, zero_add]
        simp only [zero_mul, zero_smul, smul_add, smul_neg, neg_smul, smul_smul,
          inv_mul_cancel₀ lam.ne_zero, mul_inv_cancel₀ lam.ne_zero,
          mul_inv_cancel_right₀ lam.ne_zero, mul_inv_cancel_left₀ lam.ne_zero, one_smul]
        module <;> simp [mul_inv_cancel₀ lam.ne_zero, sub_self]
      let c_tr : K := lam.1 * (α + B w.1 w1)
      let T1 := spTransvection B hAlt s c_tr
      have hT1_Sp : ∀ x y, B (T1 x) (T1 y) = B x y := fun x y => by
        obtain ⟨L, hLB, hLeq⟩ := spTransvection_mem_Sp B hAlt s c_tr
        have hLE : L = T1 := linearToPerm_injective K V hLeq
        rw [← hLE]
        exact hLB x y
      let lL : V ≃ₗ[K] V := gL.trans (E1.trans T1)
      have hlL_B : ∀ x y, B (lL x) (lL y) = B x y := fun x y => by simp [lL, hT1_Sp, hE1_Sp, hgB]
      have hlL_s : lL s = lam.1 • s := by
        change T1 (E1 (gL s)) = lam.1 • s; rw [← hlam0, map_smul, hE1s, map_smul]
        simpa [T1, spTransvection, hAlt s, lam]
      have hlL_s' : lL s' = lam.1⁻¹ • s' := by
        change T1 (E1 (gL s')) = lam.1⁻¹ • s'
        rw [hE1s']
        change spTransvection B hAlt s c_tr ((α + B w.1 w1) • s + lam.1⁻¹ • s') = lam.1⁻¹ • s'
        have hs's : B s' s = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hAlt s s', hBss']
        have hww1 : B w.1 w1 = 0 := by
          rw [show w1 = lam.1 • w.1 from rfl, LinearMap.BilinForm.smul_right, hAlt w.1, mul_zero]
        simp only [spTransvection, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hAlt s, hs's, hww1, c_tr, smul_smul, neg_mul, neg_smul, inv_mul_cancel₀ lam.ne_zero, mul_inv_cancel₀ lam.ne_zero,
          one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm, mul_zero, add_zero, zero_add]
        simp only [zero_mul, zero_smul, smul_add, smul_neg, neg_smul, smul_smul,
          mul_assoc, mul_comm, mul_left_comm, mul_neg,
          inv_mul_cancel₀ lam.ne_zero, mul_inv_cancel₀ lam.ne_zero,
          mul_inv_cancel_right₀ lam.ne_zero, mul_inv_cancel_left₀ lam.ne_zero, one_mul, mul_one, one_smul]
        module <;> simp [mul_inv_cancel₀ lam.ne_zero, sub_self]
      have hlL_V₀ : ∀ v ∈ V₀, lL v ∈ V₀ := fun v hv => ⟨by
        have h1 := hlL_B s v; rw [hlL_s, LinearMap.BilinForm.smul_left, hv.1] at h1
        exact (mul_eq_zero.1 h1).resolve_left lam.ne_zero, by
        have h1 := hlL_B s' v; rw [hlL_s', LinearMap.BilinForm.smul_left, hv.2] at h1
        exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero lam.ne_zero)⟩
      have hlL_inv_V₀ : ∀ v ∈ V₀, lL.symm v ∈ V₀ := fun v hv => ⟨by
        have h1 := hlL_B s (lL.symm v); rw [hlL_s, lL.apply_symm_apply, LinearMap.BilinForm.smul_left, hv.1] at h1
        exact h1.symm.trans (mul_zero _), by
        have h1 := hlL_B s' (lL.symm v); rw [hlL_s', lL.apply_symm_apply, LinearMap.BilinForm.smul_left, hv.2] at h1
        exact h1.symm.trans (mul_zero _)⟩
      let m₀ : V₀ ≃ₗ[K] V₀ :=
        { toFun := fun v => ⟨lL v.1, hlL_V₀ v.1 v.2⟩
          invFun := fun v => ⟨lL.symm v.1, hlL_inv_V₀ v.1 v.2⟩
          left_inv := fun v => Subtype.ext (lL.symm_apply_apply v.1)
          right_inv := fun v => Subtype.ext (lL.apply_symm_apply v.1)
          map_add' := fun a b => Subtype.ext (lL.map_add a.1 b.1)
          map_smul' := fun r a => Subtype.ext (lL.map_smul r a.1) }
      have hm₀B : ∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1 := fun x y => hlL_B x.1 y.1
      have hlL_eq : lL = mkLevi lam m₀ := by
        apply LinearEquiv.ext; intro z
        obtain ⟨⟨⟨a, b⟩, v⟩, rfl⟩ := (eH₂.prodCongr (LinearEquiv.refl K V₀) |>.trans eHV).surjective z
        have heq1 : eHV (eH₂ (a, b), v) = a • s + b • s' + v.1 := by simp [eHV_apply, eH₂_apply]
        have heq2 : mkLevi lam m₀ (eHV (eH₂ (a, b), v)) = (lam.1 * a) • s + (lam.1⁻¹ * b) • s' + (m₀ v).1 := by
          rw [mkLevi_apply]
        change lL (eHV (eH₂ (a, b), v)) = mkLevi lam m₀ (eHV (eH₂ (a, b), v))
        rw [heq2, heq1, map_add, map_add, map_smul, map_smul, hlL_s, hlL_s', smul_smul, smul_smul,
          mul_comm a lam.1, mul_comm b lam.1⁻¹]; rfl
      have hπ_eq : π = (mkH E1 hE1_Sp)⁻¹ * (mkH T1 hT1_Sp)⁻¹ * mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀B) := by
        have hmk : mkH (mkLevi lam m₀) (hmkLevi_B lam m₀ hm₀B) = mkH T1 hT1_Sp * (mkH E1 hE1_Sp * π) := by
          apply Subtype.ext; apply Equiv.ext; intro P
          have hπP : π.1 P = projPerm (K := K) (V := V) ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ P :=
            (congrArg (fun q : Perm (ℙ K V) => q P) hgp).symm
          induction P using Projectivization.ind with
          | h v hv =>
            change projPerm (K := K) (V := V) ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩ (Projectivization.mk K v hv) =
              projPerm (K := K) (V := V) ⟨T1.toEquiv, GLV_le_GammaL K V ⟨T1, rfl⟩⟩
                (projPerm (K := K) (V := V) ⟨E1.toEquiv, GLV_le_GammaL K V ⟨E1, rfl⟩⟩ (π.1 (Projectivization.mk K v hv)))
            rw [hπP, projPerm_mk', projPerm_mk', projPerm_mk', projPerm_mk']; congr 1
            rw [← hlL_eq]; rfl
        rw [hmk]; group
      rw [hπ_eq]
      exact M_cl.mul_mem (M_cl.mul_mem (M_cl.inv_mem (hE_in_M w1 hw1V₀))
        (M_cl.inv_mem (Subgroup.subset_closure (Or.inl (htrans_A c_tr)))))
        (Subgroup.subset_closure (Or.inr ⟨lam, m₀, hm₀B, rfl⟩))
    refine genOverLE_of_le_closure_union hL_le_K2 hK2_cl ?_
    exact nk_sp_levi_gen3 hPrimLit hd24 hEven B hAlt H hPSp h2 s s' H₂ V₀ hV₀_dim hV₀_nd hSym
      ⟨u0, hW0_le_V₀ (bW0 ⟨0, hW0_pos⟩).2⟩ ⟨e0, he0_V₀⟩ hBu0e0 A_sub mkH
      (fun _ _ => rfl) eH₂ eHV mkLevi mkLevi_apply eHV_eH₂_apply mkLevi_comp mkLevi_one hmkLevi_B
      L_sub (fun _ => Iff.rfl)
  -- Step 3: Orbit/incidence characterization, point separation, and block separation!
  have hinc_iff := nk_sp_inc_iff hLit hk2 B hAlt hNd H hPSp hH_le Ω_sub hΩ_sub h2 W₀ hW0_nd
    s s' hs0 hBss' s₀ rfl H₂ V₀ hcompl_HV hW0_le_V₀ hW0_s hW0_s' eH₂ eH₂_apply
  -- Point separation: `P₁ ≠ P₂ ⇒ ∃ W ∈ Ω_sub, (P₁ ⊥ W) ≠ (P₂ ⊥ W)`!
  have hpt_sep : ∀ P₁ P₂ : ℙ K V,
      (∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
        (∀ u ∈ W.1.1, B P₁.rep u = 0) ↔ (∀ u ∈ W.1.1, B P₂.rep u = 0)) → P₁ = P₂ :=
    nk_sp_pt_sep hLit hd24 hk2 h4k10 B hAlt hNd H hPSp hH_le hΩ_sub h2 hinv W₀
  -- Block separation: `W₁^⊥ = W₂^⊥ ⇒ W₁ = W₂`!
  have hblk_sep : ∀ U₁ U₂ : {W : SubspaceK K V k // W ∈ Ω_sub},
      (∀ P : ℙ K V, (∀ u ∈ U₁.1.1, B P.rep u = 0) ↔ (∀ u ∈ U₂.1.1, B P.rep u = 0)) → U₁ = U₂ :=
    nk_sp_block_sep B hAlt hNd hΩ_sub
  exact ⟨s₀, W₁, hW₁_ne, hstab_s0, hgen5, hinc_iff, hpt_sep, hblk_sep⟩

end G4NKGenSp

end GaloisGroups.E2E.Primitive

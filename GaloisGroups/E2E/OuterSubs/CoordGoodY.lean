import GaloisGroups.E2E.OuterSubs.CoordYDiag
import GaloisGroups.E2E.OuterSubs.YUpgrade
import GaloisGroups.E2E.OuterSubs.CoordYLine
import GaloisGroups.E2E.OuterSubs.AffineA
import GaloisGroups.E2E.OuterSubs.AffineTwist
import GaloisGroups.E2E.Geometry.DispatchLine
import GaloisGroups.E2E.Geometry.DispatchCorrect1

/-!
# Family (Y): the corrected affine coordinate change is in `AΓSp`

`coordFastY` corrects the affine reconstruction by the ratio of the two reconstructed block scalars
(`yScale`), which is a similitude between the complex and the residue reconstructed forms. This file
proves that at a good prime the program succeeds and its output times `relab ℓ ℓ'` lies in
`genGroup gA = tr ι⁻¹ AΓSp(B)`.

The dimension `affK O3 + 2 = m` is not assumed: it follows from the line size (`|K|`), the label
count (`|K|^m`) and `Nat.log_pow`. The complex line structure and the coordinate identification are
derived from the family hypotheses (`LR_lineB`, `isLineIso_aff`, `cstar_iff_Y`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry GaloisGroups.E2E.NumberTheoryProg

set_option maxHeartbeats 1600000

/-- **`(Y)`: the coordinatization at a good prime.** -/
theorem coordFastY_exists_good {f : ℤ[X]} [NeZero f.natDegree] {ℓ ℓ' : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))}
    {p e m : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hm : 4 ≤ m)
    (hK : 3 ≤ Nat.card (GaloisField p e))
    {B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    {ι : Fin f.natDegree ≃ (Fin m → GaloisField p e)}
    (hS : ASp (GaloisField p e) B ≤ tr ι (GalLab f ℓ))
    (hA : tr ι (GalLab f ℓ) ≤ AGammaSp (GaloisField p e) B)
    (hgenA : genGroup gA = tr ι.symm (AGammaSp (GaloisField p e) B))
    (lit : Literature)
    {O3 R3 : List (List (Finset (Fin f.natDegree)))}
    (hO3 : OrbitOK (GalLab f ℓ) O3) (hR3 : OrbitOK (GalLab f ℓ') R3) :
    ∃ ιp : Perm (Fin f.natDegree),
      coordFastY O3 R3 = some ιp ∧ ιp * relab ℓ ℓ' ∈ genGroup gA := by
  classical
  haveI : Finite (GaloisField p e) := inferInstance
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hSp : SpTransPairs := spTransPairs_of_witt lit.wittSymplectic
  -- the complex line structure, its identification with the affine model, and the dimension
  have hLc : LR (lineB O3) = lineRel (GalLab f ℓ) := LR_lineB hO3
  have hιc : IsLineIso (LR (lineB O3)) (AffOnLine (K := GaloisField p e)) ι := by
    rw [LR_lineB hO3]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_Y hSp hm hBa hBn ι hS hA hxy hxz hyz
  have hcard := card_fin_arrow (GaloisField p e) m ι
  have h2n : 2 ≤ f.natDegree := by
    rw [hcard]
    calc 2 ≤ Nat.card (GaloisField p e) := by omega
      _ = Nat.card (GaloisField p e) ^ 1 := (pow_one _).symm
      _ ≤ Nat.card (GaloisField p e) ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have h01 : (⟨0, by omega⟩ : Fin f.natDegree) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hline : Nat.card {c : Fin m → GaloisField p e //
      AffOnLine (K := GaloisField p e) (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) c} =
      Nat.card (GaloisField p e) :=
    card_affLine (K := GaloisField p e) (V := Fin m → GaloisField p e) (ι.injective.ne h01)
  have hsize : lineSizeB O3 = Nat.card (GaloisField p e) := by
    rw [lineSizeB_eq h2n ι hιc, hline]
  have hk : affK O3 + 2 = m := by
    unfold affK
    rw [hsize, hcard, Nat.log_pow (by omega)]
    omega
  -- from here on, `k := affK O3` and `m = k + 2`
  set k := affK O3 with hkdef
  obtain rfl : m = k + 2 := by rw [hkdef]; exact hk.symm
  have hk2 : 2 ≤ k := by omega
  have h3 : ∃ μ : GaloisField p e, μ ≠ 0 ∧ μ ≠ 1 := exists_three_of_card hK
  have h3f : 3 ≤ Fintype.card (GaloisField p e) := by rwa [Fintype.card_eq_nat_card]
  -- the residue structure is the conjugate of the complex one
  have hρ : IsLineIso (LR (lineB R3)) (LR (lineB O3)) (relab ℓ' ℓ) := by
    rw [LR_lineB hR3, LR_lineB hO3]
    exact isLineIso_relab ℓ ℓ'
  have hιr : IsLineIso (LR (lineB R3)) (AffOnLine (K := GaloisField p e))
      ((relab ℓ' ℓ).trans ι) := hρ.trans hιc
  have htr : tr ((relab ℓ' ℓ).trans ι) (GalLab f ℓ') = tr ι (GalLab f ℓ) := tr_relab ℓ ℓ' ι
  have hSr : ASp (GaloisField p e) B ≤ tr ((relab ℓ' ℓ).trans ι) (GalLab f ℓ') := by
    rw [htr]; exact hS
  have hAr : tr ((relab ℓ' ℓ).trans ι) (GalLab f ℓ') ≤ AGammaSp (GaloisField p e) B := by
    rw [htr]; exact hA
  set oc : Fin f.natDegree := affO (gseq (lineB O3)) with hocdef
  set or : Fin f.natDegree := affO (gseq (lineB R3)) with hordef
  -- the perpendicular candidates
  have hfound_c : ∃ T, foundT O3 k oc = some T := by
    obtain ⟨T₁, hT₁mem, -, hind₁, hchk₁⟩ := compY_complete hSp hO3 hk2 h3 hBa hBn ι hS hA oc
    unfold foundT
    rcases hf : (O3.filterMap List.head?).find? (passY O3 k oc) with _ | T
    · exfalso
      have h := List.find?_eq_none.1 hf T₁ hT₁mem
      simp [passY, hind₁, hchk₁] at h
    · exact ⟨T, rfl⟩
  obtain ⟨Tc, hTc⟩ := hfound_c
  have hTcmem : Tc ∈ O3.filterMap List.head? := by
    unfold foundT at hTc; exact List.mem_of_find?_eq_some hTc
  have hpassc : passY O3 k oc Tc = true := by
    unfold foundT at hTc; exact List.find?_some hTc
  have hTccard : Tc.card = 3 := heads_card hO3 hTcmem
  have hpassc' : indepB (lineB O3) (sseq (zrB O3 Tc oc) oc) (k + 2) = true ∧
      checkG (lineB O3) (sseq (zrB O3 Tc oc) oc) (k := k) O3 Tc = true :=
    Eq.mp (Bool.and_eq_true_eq_eq_true_and_eq_true _ _) hpassc
  obtain ⟨hindc, hchkc⟩ := hpassc'
  have hfound_r : ∃ T, foundT R3 k or = some T := by
    obtain ⟨T₁, hT₁mem, -, hind₁, hchk₁⟩ :=
      compY_complete hSp hR3 hk2 h3 hBa hBn ((relab ℓ' ℓ).trans ι) hSr hAr or
    unfold foundT
    rcases hf : (R3.filterMap List.head?).find? (passY R3 k or) with _ | T
    · exfalso
      have h := List.find?_eq_none.1 hf T₁ hT₁mem
      simp [passY, hind₁, hchk₁] at h
    · exact ⟨T, rfl⟩
  obtain ⟨Tr, hTr⟩ := hfound_r
  have hTrmem : Tr ∈ R3.filterMap List.head? := by
    unfold foundT at hTr; exact List.mem_of_find?_eq_some hTr
  have hpassr : passY R3 k or Tr = true := by
    unfold foundT at hTr; exact List.find?_some hTr
  have hTrcard : Tr.card = 3 := heads_card hR3 hTrmem
  have hpassr' : indepB (lineB R3) (sseq (zrB R3 Tr or) or) (k + 2) = true ∧
      checkG (lineB R3) (sseq (zrB R3 Tr or) or) (k := k) R3 Tr = true :=
    Eq.mp (Bool.and_eq_true_eq_eq_true_and_eq_true _ _) hpassr
  obtain ⟨hindr, hchkr⟩ := hpassr'
  -- the frames
  set bsc : ℕ → Fin f.natDegree := sseq (zrB O3 Tc oc) oc with hbscdef
  set bsr : ℕ → Fin f.natDegree := sseq (zrB R3 Tr or) or with hbsrdef
  have hindc' : indepB (lineB O3) bsc (k + 2) = true := hindc
  have hindr' : indepB (lineB R3) bsr (k + 2) = true := hindr
  have hchkc' : checkG (lineB O3) bsc (k := k) O3 Tc = true := hchkc
  have hchkr' : checkG (lineB R3) bsr (k := k) R3 Tr = true := hchkr
  have hwc : LinearIndependent (GaloisField p e)
      (fun i : Fin (k + 2) => ι (bsc (i.1 + 1)) - ι (bsc 0)) :=
    seq_aff_indep (lineB O3) h3 hιc bsc ((indepB_iff _ _ _).1 hindc') (k + 2) le_rfl
  have hwr : LinearIndependent (GaloisField p e)
      (fun i : Fin (k + 2) =>
        ((relab ℓ' ℓ).trans ι) (bsr (i.1 + 1)) - ((relab ℓ' ℓ).trans ι) (bsr 0)) :=
    seq_aff_indep (lineB R3) h3 hιr bsr ((indepB_iff _ _ _).1 hindr') (k + 2) le_rfl
  obtain ⟨Pc⟩ := exists_coordPack (Lb := lineB O3) (bs := bsc) (k := k) (ι := ι) h3 hιc hwc
  obtain ⟨Pr⟩ := exists_coordPack (Lb := lineB R3) (bs := bsr) (k := k)
    (ι := (relab ℓ' ℓ).trans ι) h3 hιr hwr
  obtain ⟨φ, hfind, hφiso⟩ := findTableIso2_exists_of_pdata Pc.D Pr.D
  refine ⟨permA (lineB O3) bsc (opDiagY (k := k)
      (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ))
      * coordCompAff (k := k) (lineB O3) (lineB R3) bsc bsr φ, ?_, ?_⟩
  · -- the run of the program
    unfold coordFastY
    dsimp only
    rw [← hkdef, ← hocdef, ← hordef, hTc, hTr]
    dsimp only
    rw [← hbscdef, ← hbsrdef]
    rw [hfind]
    rfl
  · -- membership
    set κc : Fin f.natDegree ≃ (Fin (k + 2) → GaloisField p e) := kvE Pc with hκcdef
    set κr : Fin f.natDegree ≃ (Fin (k + 2) → GaloisField p e) := kvE Pr with hκrdef
    set τ : GaloisField p e ≃+* GaloisField p e := twistEquiv Pc.D Pr.D hφiso with hτdef
    have hκc : ∀ x, κc x = sva Pc.σ (acoord (k := k) (lineB O3) bsc x) := fun x => kvE_apply Pc x
    have hκr : ∀ x, κr x = sva Pr.σ (acoord (k := k) (lineB R3) bsr x) := fun x => kvE_apply Pr x
    set γc : ℕ → GaloisField p e := fun a => Pc.σ (gramB (lineB O3) bsc (k := k) O3 Tc a)
      with hγcdef
    set γr : ℕ → GaloisField p e := fun a => Pr.σ (gramB (lineB R3) bsr (k := k) R3 Tr a)
      with hγrdef
    set d : ℕ → GaloisField p e :=
      fun a => Pc.σ (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ a) with hddef
    obtain ⟨cc, hcc, hBgc⟩ := Bg_gramB_eq_smul_Btr Pc hBa hBn hSp hO3 hTccard hιc hS hA hchkc'
    obtain ⟨cr, hcr, hBgr⟩ := Bg_gramB_eq_smul_Btr Pr hBa hBn hSp hR3 hTrcard hιr hSr hAr hchkr'
    have hφbase : ∀ y, y ∈ baseList (LHatB (lineB R3) (affO bsr)) (affFrame (lineB R3) bsr k) →
        Bse (Lb := lineB O3) (bs := bsc) (k := k) (φ y) := fun y hy =>
      (mem_baseList (LHatB (lineB O3) (affO bsc)) (affFrame (lineB O3) bsc k)).1
        ((hφiso.2.2 y hy y hy).1.1.1)
    have hβrmem : ∀ a, gramB (lineB R3) bsr (k := k) R3 Tr a ∈
        baseList (LHatB (lineB R3) (affO bsr)) (affFrame (lineB R3) bsr k) :=
      fun a => (mem_baseList (LHatB (lineB R3) (affO bsr)) (affFrame (lineB R3) bsr k)).2
        (gramB_base0 Pr.D R3 Tr a)
    have hβc0 : ∀ a, a < (k + 2) / 2 → γc a ≠ 0 := by
      have hnz := (checkG_unpack hchkc').2.1
      intro a ha h0
      refine hnz a ha (Pc.D.inj _ _ (gramB_base0 Pc.D O3 Tc a) (zP_base Pc.D) ?_)
      rw [show Pc.σ (gramB (lineB O3) bsc (k := k) O3 Tc a) = 0 from h0, σ_zP Pc.D]
    have hβr0 : ∀ a, a < (k + 2) / 2 → γr a ≠ 0 := by
      have hnz := (checkG_unpack hchkr').2.1
      intro a ha h0
      refine hnz a ha (Pr.D.inj _ _ (gramB_base0 Pr.D R3 Tr a) (zP_base Pr.D) ?_)
      rw [show Pr.σ (gramB (lineB R3) bsr (k := k) R3 Tr a) = 0 from h0, σ_zP Pr.D]
    have hφtw : ∀ y, y ∈ baseList (LHatB (lineB R3) (affO bsr)) (affFrame (lineB R3) bsr k) →
        Pc.σ (φ y) = τ (Pr.σ y) := by
      intro y hy
      have h := twistFun_apply_base Pc.D Pr.D hφiso hy
      rw [hτdef]
      exact h.symm
    have hsc_σ : ∀ a, a < (k + 2) / 2 →
        d a = τ (γr a) / γc a := by
      intro a ha
      have hinv : Bse (Lb := lineB O3) (bs := bsc) (k := k)
          (invP (lineB O3) bsc (k := k) (gramB (lineB O3) bsc (k := k) O3 Tc a)) :=
        invP_base Pc.D _
      have hstep : yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ a =
          mP (lineB O3) bsc (k := k) (φ (gramB (lineB R3) bsr (k := k) R3 Tr a))
            (invP (lineB O3) bsc (k := k) (gramB (lineB O3) bsc (k := k) O3 Tc a)) := by
        unfold yScale
        exact if_pos ha
      show Pc.σ (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ a) = τ (γr a) / γc a
      rw [hstep, σ_mP Pc.D (hφbase _ (hβrmem a)) hinv,
        hφtw _ (hβrmem a), (invP_spec Pc.D (gramB_base0 Pc.D O3 Tc a) (hβc0 a ha)).2,
        div_eq_mul_inv]
    have hd_ne : ∀ a, d a ≠ 0 := by
      intro a
      by_cases ha : a < (k + 2) / 2
      · rw [hsc_σ a ha]
        exact div_ne_zero (fun h => hβr0 a ha (τ.injective (by rw [h, map_zero]))) (hβc0 a ha)
      · have hstep : yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ a =
            oP (lineB O3) bsc (k := k) := by
          unfold yScale; exact if_neg ha
        show Pc.σ (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ a) ≠ 0
        rw [hstep, σ_oP Pc.D]
        exact one_ne_zero
    have hsc_base : ∀ a, Bse (Lb := lineB O3) (bs := bsc) (k := k)
        (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ a) := by
      intro a
      by_cases ha : a < (k + 2) / 2
      · have hstep : yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ a =
            mP (lineB O3) bsc (k := k) (φ (gramB (lineB R3) bsr (k := k) R3 Tr a))
              (invP (lineB O3) bsc (k := k) (gramB (lineB O3) bsc (k := k) O3 Tc a)) := by
          unfold yScale; exact if_pos ha
        rw [hstep]
        exact mP_base Pc.D (hφbase _ (hβrmem a)) (invP_base Pc.D _)
      · have hstep : yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ a =
            oP (lineB O3) bsc (k := k) := by
          unfold yScale; exact if_neg ha
        rw [hstep]; exact oP_base Pc.D
    have hdiag : ∀ y, κc (permA (lineB O3) bsc
        (opDiagY (k := k) (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ)) y) =
        dgv d (κc y) :=
      fun y => permA_opDiagY (κ := κc) Pc.D hκc hsc_base hd_ne y
    have hcomp : ∀ x, κc (coordCompAff (k := k) (lineB O3) (lineB R3) bsc bsr φ x) =
        vmap τ (k + 2) (κr x) := fun x => coordCompAff_eq_twist Pc.D Pr.D hφiso hκc hκr x
    -- the diagonal map and its action
    set T : Perm (Fin (k + 2) → GaloisField p e) :=
      (vmap τ (k + 2)).trans (dgPermS d hd_ne) with hTdef
    have hT_apply : ∀ u, T u = dgv d (vmap τ (k + 2) u) := by
      intro u
      show dgv d (vmap τ (k + 2) u) = dgv d (vmap τ (k + 2) u)
      rfl
    have hTsub : ∀ x y, T (x - y) = T x - T y := by
      intro x y
      rw [hT_apply, hT_apply, hT_apply, vmap_sub, dgv_sub]
    have hDT : ∀ x y, Bg γc (T x) (T y) = τ (Bg γr x y) := by
      intro x y
      have hd_eq : ∀ a, a < (k + 2) / 2 → γc a * d a = τ (γr a) := by
        intro a ha
        rw [hsc_σ a ha]
        have h0 := hβc0 a ha
        field_simp
      have hfun : Bg (m := k + 2) (fun a => γc a * d a) = Bg (fun a => τ (γr a)) := by
        refine LinearMap.ext₂ fun p q => ?_
        rw [Bg_apply, Bg_apply]
        exact Finset.sum_congr rfl fun a ha => by
          rw [Finset.mem_range] at ha
          rw [hd_eq a ha]
      rw [hT_apply, hT_apply, Bg_dgv, hfun]
      exact Bg_vmap τ γr x y
    have hBgc' : ∀ X Y, Btr Pc B X Y = cc⁻¹ * Bg γc X Y := by
      intro X Y
      rw [hBgc]
      simp only [LinearMap.smul_apply, smul_eq_mul]
      field_simp
    have hBgr' : ∀ X Y, Bg γr X Y = cr * Btr Pr B X Y := by
      intro X Y
      rw [hBgr]
      simp only [LinearMap.smul_apply, smul_eq_mul]
    -- the program's output and its conjugate
    set π : Perm (Fin f.natDegree) := (permA (lineB O3) bsc
      (opDiagY (k := k) (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ))
      * coordCompAff (k := k) (lineB O3) (lineB R3) bsc bsr φ) * relab ℓ ℓ' with hπdef
    set γ : Perm (Fin (k + 2) → GaloisField p e) := ι.permCongr π with hγdef
    have hγι : ∀ z, γ (ι z) = ι (π z) := by
      intro z
      rw [hγdef]; simp [Equiv.permCongr_apply]
    have hκπ : ∀ z, κc (π z) = dgv d (vmap τ (k + 2) (κr (relab ℓ ℓ' z))) := by
      intro z
      rw [hπdef, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hdiag, hcomp]
    -- the value of the form on differences
    have hval : ∀ u v : Fin (k + 2) → GaloisField p e,
        B (γ u - γ 0) (γ v - γ 0) = Pc.ρ.symm (cc⁻¹ * τ (cr * Pr.ρ (B u v))) := by
      intro u v
      set x := ι.symm u with hxdef
      set y := ι.symm v with hydef
      set z₀ : Fin f.natDegree := ι.symm 0 with hz₀def
      have hxu : ι x = u := ι.apply_symm_apply u
      have hyv : ι y = v := ι.apply_symm_apply v
      have hz0 : ι z₀ = 0 := ι.apply_symm_apply 0
      have e1 : γ u = ι (π x) := by rw [← hxu]; exact hγι x
      have e2 : γ v = ι (π y) := by rw [← hyv]; exact hγι y
      have e3 : γ 0 = ι (π z₀) := by rw [← hz0]; exact hγι z₀
      rw [e1, e2, e3]
      have hkv : ∀ z : Fin f.natDegree, kv Pc z = κc z := fun z => (kvE_apply Pc z).symm
      have hkvPr : ∀ z : Fin f.natDegree, kv Pr z = κr z := fun z => (kvE_apply Pr z).symm
      have d1 : kv Pc (π x) - kv Pc (π z₀) = T (κr (relab ℓ ℓ' x) - κr (relab ℓ ℓ' z₀)) := by
        rw [hkv, hkv, hκπ x, hκπ z₀, hT_apply, vmap_sub, dgv_sub]
      have d2 : kv Pc (π y) - kv Pc (π z₀) = T (κr (relab ℓ ℓ' y) - κr (relab ℓ ℓ' z₀)) := by
        rw [hkv, hkv, hκπ y, hκπ z₀, hT_apply, vmap_sub, dgv_sub]
      rw [form_apply_diff Pc B (π x) (π z₀) (π y) (π z₀), d1, d2, hBgc', hDT, hBgr']
      simp only [hκrdef, kvE_apply]
      rw [form_kappa_diff Pr B (relab ℓ ℓ' x) (relab ℓ ℓ' z₀) (relab ℓ ℓ' y) (relab ℓ ℓ' z₀)]
      have hιr1 : ((relab ℓ' ℓ).trans ι) (relab ℓ ℓ' x) = ι x := by
        show ι ((relab ℓ' ℓ) (relab ℓ ℓ' x)) = ι x
        rw [show (relab ℓ' ℓ) = (relab ℓ ℓ').symm from rfl, Equiv.symm_apply_apply]
      have hιr2 : ((relab ℓ' ℓ).trans ι) (relab ℓ ℓ' y) = ι y := by
        show ι ((relab ℓ' ℓ) (relab ℓ ℓ' y)) = ι y
        rw [show (relab ℓ' ℓ) = (relab ℓ ℓ').symm from rfl, Equiv.symm_apply_apply]
      have hιr3 : ((relab ℓ' ℓ).trans ι) (relab ℓ ℓ' z₀) = ι z₀ := by
        show ι ((relab ℓ' ℓ) (relab ℓ ℓ' z₀)) = ι z₀
        rw [show (relab ℓ' ℓ) = (relab ℓ ℓ').symm from rfl, Equiv.symm_apply_apply]
      rw [hιr1, hιr2, hιr3, hxu, hyv, hz0]
      ring
    -- the zero set
    have hγzero : ∀ u v, B (γ u - γ 0) (γ v - γ 0) = 0 ↔ B u v = 0 := by
      intro u v
      rw [hval]
      have hzero_ρ : ∀ X : GaloisField p e, Pc.ρ.symm X = 0 ↔ X = 0 := by
        intro X
        constructor
        · intro h
          have := congrArg Pc.ρ h
          simpa using this
        · intro h; rw [h, map_zero]
      rw [hzero_ρ]
      constructor
      · intro h
        rcases mul_eq_zero.1 h with h1 | h1
        · exact absurd h1 (inv_ne_zero hcc)
        · have h2 : cr * Pr.ρ (B u v) = 0 := τ.injective (by rw [h1, map_zero])
          rcases mul_eq_zero.1 h2 with h3 | h3
          · exact absurd h3 hcr
          · exact Pr.ρ.injective (by rw [h3, map_zero])
      · intro h
        rw [h, map_zero, mul_zero, map_zero, mul_zero]
    -- the line isomorphisms
    have hκc_iso : IsLineIso (LR (lineB O3)) (AffOnLine (K := GaloisField p e)) κc := by
      have hαcAGL : alphaP Pc ∈ AGL (GaloisField p e) (Fin (k + 2) → GaloisField p e) := by
        unfold alphaP
        exact (AGL (GaloisField p e) (Fin (k + 2) → GaloisField p e)).mul_mem
          (addRight_mem_affineImage _ _ _) (mem_affineImage_of_mem _ _ ⟨Pc.M, rfl⟩)
      have h1 : IsLineIso (LR (lineB O3)) (AffOnLine (K := GaloisField p e))
          ((ι.trans (alphaP Pc)).trans (vmap Pc.ρ (k + 2))) :=
        hιc.trans ((AGL_isLineIso hαcAGL).trans (isLineIso_vmap Pc.ρ))
      rw [hκcdef, kvE_eq Pc]
      exact h1
    have hκr_iso' : IsLineIso (LR (lineB R3)) (AffOnLine (K := GaloisField p e)) (kvE Pr) := by
      have hαrAGL : alphaP Pr ∈ AGL (GaloisField p e) (Fin (k + 2) → GaloisField p e) := by
        unfold alphaP
        exact (AGL (GaloisField p e) (Fin (k + 2) → GaloisField p e)).mul_mem
          (addRight_mem_affineImage _ _ _) (mem_affineImage_of_mem _ _ ⟨Pr.M, rfl⟩)
      rw [kvE_eq Pr]
      exact hιr.trans ((AGL_isLineIso hαrAGL).trans (isLineIso_vmap Pr.ρ))
    have hκr_iso : IsLineIso (LR (lineB R3)) (AffOnLine (K := GaloisField p e)) κr := by
      have := hκr_iso'
      simpa only [hκrdef] using this
    -- the diagonal map preserves lines
    have hpermA_iso : IsLineIso (LR (lineB O3)) (LR (lineB O3))
        (permA (lineB O3) bsc
          (opDiagY (k := k) (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ))) := by
      intro a b z hne
      have hne1 : permA (lineB O3) bsc
          (opDiagY (k := k) (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ)) a ≠
          permA (lineB O3) bsc
          (opDiagY (k := k) (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ)) b :=
        (permA (lineB O3) bsc
          (opDiagY (k := k) (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ))).injective.ne hne
      rw [hκc_iso a b z hne,
        hκc_iso _ _ _ hne1]
      rw [hdiag a, hdiag b, hdiag z]
      exact (isLineIso_dgPermS d hd_ne) (κc a) (κc b) (κc z) (κc.injective.ne hne)
    have hcc_iso : IsLineIso (LR (lineB R3)) (LR (lineB O3))
        (coordCompAff (k := k) (lineB O3) (lineB R3) bsc bsr φ) := by
      intro a b z hne
      have hne1 : coordCompAff (k := k) (lineB O3) (lineB R3) bsc bsr φ a ≠
          coordCompAff (k := k) (lineB O3) (lineB R3) bsc bsr φ b :=
        (coordCompAff (k := k) (lineB O3) (lineB R3) bsc bsr φ).injective.ne hne
      rw [hκr_iso a b z hne, hκc_iso _ _ _ hne1]
      rw [hcomp a, hcomp b, hcomp z]
      exact (isLineIso_vmap τ) (κr a) (κr b) (κr z) (κr.injective.ne hne)
    have hπ_eq : π = (relab ℓ' ℓ).symm.trans
        ((coordCompAff (k := k) (lineB O3) (lineB R3) bsc bsr φ).trans
          (permA (lineB O3) bsc
            (opDiagY (k := k) (yScale (lineB O3) (lineB R3) bsc bsr O3 R3 Tc Tr k φ)))) := by
      ext x
      rw [hπdef]
      rfl
    have hπ_iso : IsLineIso (LR (lineB O3)) (LR (lineB O3)) π := by
      rw [hπ_eq]
      exact hρ.symm.trans (hcc_iso.trans hpermA_iso)
    have hγ_eq : γ = ι.symm.trans (π.trans ι) := by
      ext x
      rw [hγdef]
      rfl
    have hγ_iso : IsLineIso (AffOnLine (K := GaloisField p e))
        (AffOnLine (K := GaloisField p e)) γ := by
      rw [hγ_eq]
      exact hιc.symm.trans (hπ_iso.trans hιc)
    have hγ_mem : γ ∈ AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e) :=
      lineAut_mem_agammaL (by omega) h3f lit γ (fun x y z h => hγ_iso x y z h)
    -- conclusion
    rw [hgenA, mem_tr]
    simp only [Equiv.symm_symm]
    rw [← hγdef]
    exact mem_AGammaSp_of_affine_zero (m := k + 2) (by omega) hBa hBn hγ_mem hγzero

end GaloisGroups.E2E.OuterSubs

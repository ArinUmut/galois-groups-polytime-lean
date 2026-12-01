import GaloisGroups.E2E.Geometry.DispatchCorrect1
import GaloisGroups.E2E.Geometry.DispatchCorrect2
import GaloisGroups.E2E.Geometry.DispatchCorrect3

/-!
# Exact output groups of the recognition (families (Y), (Y2), (Q))
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **Family (Y): the affine recognition lists generate `ASp(B)` and `AΓSp(B)` exactly.** -/
theorem compY_correct_exact {K : Type} [Field K] [Finite K]
    (hSp : SpTransPairs) (hSG : SymplecticTransvectionsGenerate)
    {n : ℕ} [NeZero n] {G : Subgroup (Perm (Fin n))}
    {out : List (List (Finset (Fin n)))} (hout : OrbitOK G out)
    {k : ℕ} (hk : 2 ≤ k) (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1)
    {B : LinearMap.BilinForm K (Fin (k + 2) → K)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Fin n ≃ (Fin (k + 2) → K))
    (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B)
    (p : ℕ) [Fact p.Prime] [CharP K p] (o : Fin n) :
    genGroup (affGens out k o).1 = tr ι.symm (ASp K B) ∧
      genGroup (affGens out k o).2 = tr ι.symm (AGammaSp K B) ∧
      tr ι.symm (ASp K B) ≤ G ∧ G ≤ tr ι.symm (AGammaSp K B) ∧
      ((tr ι.symm (ASp K B)).subgroupOf G).Normal ∧
      GoodPair (tr ι.symm (ASp K B)) (tr ι.symm (AGammaSp K B)) n := by
  obtain ⟨T₀, hT₀, hc1, hi1, hck1⟩ := compY_complete hSp hout hk h3 hBa hBn ι hS hA o
  have hpass : passY out k o T₀ = true := by unfold passY; simp [hi1, hck1]
  have hfound : ∃ T, foundT out k o = some T := by
    unfold foundT
    rcases hf : (out.filterMap List.head?).find? (passY out k o) with _ | T
    · exfalso
      have := List.find?_eq_none.1 hf T₀ hT₀
      simp [hpass] at this
    · exact ⟨T, rfl⟩
  obtain ⟨T, hT⟩ := hfound
  have hmem : T ∈ out.filterMap List.head? := by
    unfold foundT at hT
    exact List.mem_of_find?_eq_some hT
  have hp0 : passY out k o T = true := by
    unfold foundT at hT
    exact List.find?_some hT
  unfold passY at hp0
  rw [Bool.and_eq_true] at hp0
  obtain ⟨hind, hchk⟩ := hp0
  obtain ⟨hgS, hgA⟩ := compY_sound hSp hSG hout hk h3 hBa hBn ι hS hA p
    (heads_card hout hmem) hind hchk
  have hSG' : tr ι.symm (ASp K B) ≤ G := tr_le_iff.2 (by rw [Equiv.symm_symm]; exact hS)
  have hGA : G ≤ tr ι.symm (AGammaSp K B) := le_tr_iff.2 (by rw [Equiv.symm_symm]; exact hA)
  have hg := goodPair_tr ι.symm (goodPair_ASp (by omega : 2 ≤ k + 2) B)
  rw [← Nat.card_congr ι, Nat.card_eq_fintype_card, Fintype.card_fin] at hg
  refine ⟨?_, ?_, hSG', hGA, normal_of_le hg.1 hSG' hGA, hg⟩
  · unfold affGens
    rw [hT]
    exact hgS
  · unfold affGens
    rw [hT]
    exact hgA

/-- **Family (Y): the recognition run is exactly the affine `ASp`/`AΓSp` branch.** -/
theorem recogLocal_Y3_exact (hSp : SpTransPairs) (hSG : SymplecticTransvectionsGenerate)
    {n : ℕ} [NeZero n] {G : Subgroup (Perm (Fin n))}
    {out3 : List (List (Finset (Fin n)))} {outT3 : List (List (Fin 3 ↪ Fin n))}
    {outT4 : List (List (Fin 4 ↪ Fin n))} (hout : OrbitOK G out3)
    (p : ℕ) [Fact p.Prime] {e : ℕ} {m : ℕ} (hm : 4 ≤ m)
    (hK : 3 ≤ Nat.card (GaloisField p e))
    {B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Fin n ≃ (Fin m → GaloisField p e))
    (hS : ASp (GaloisField p e) B ≤ tr ι G)
    (hA : tr ι G ≤ AGammaSp (GaloisField p e) B) :
    ∃ (k : ℕ) (_ : m = k + 2),
      recogLocal n out3 outT3 outT4 = some (affGens out3 k (dflt : Fin n)) ∧
      genGroup (affGens out3 k (dflt : Fin n)).1 =
        tr ι.symm (ASp (GaloisField p e) B) ∧
      genGroup (affGens out3 k (dflt : Fin n)).2 =
        tr ι.symm (AGammaSp (GaloisField p e) B) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have : Finite (GaloisField p e) := inferInstance
  have hn := card_fin_arrow (GaloisField p e) (k + 2) ι
  have h2n : 2 ≤ n := by
    rw [hn]
    calc 2 ≤ 3 := by norm_num
      _ ≤ Nat.card (GaloisField p e) := hK
      _ = Nat.card (GaloisField p e) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hι : IsLineIso (LR (lineB out3)) (AffOnLine (K := GaloisField p e)) ι := by
    rw [LR_lineB hout]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_Y hSp (by omega) hBa hBn ι hS hA hxy hxz hyz
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hline : Nat.card {c : Fin (k + 2) → GaloisField p e //
      AffOnLine (K := GaloisField p e) (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) c} =
      Nat.card (GaloisField p e) :=
    card_affLine (ι.injective.ne h01)
  have hNE : cstarNEB out3 = true := three_le_of_collinear h2n ι hι (by rw [hline]; exact hK)
  have hvy : vyB (lineB out3) = false := by
    by_contra hne
    have hv := (vyB_iff _).1 (by simpa using hne)
    exact not_vy_aff (exists_three_of_card hK) (by omega) ((hι.vy_iff).1 hv)
  have hsize : lineSizeB out3 = Nat.card (GaloisField p e) := by
    rw [lineSizeB_eq h2n ι hι, hline]
  have hk : affK out3 = k := by
    unfold affK
    rw [hsize, hn, Nat.log_pow (by omega)]
    omega
  obtain ⟨h1, h2, -⟩ := compY_correct_exact hSp hSG hout (k := k) (by omega)
    (exists_three_of_card hK) hBa hBn ι hS hA p (dflt : Fin n)
  refine ⟨k, rfl, ?_, h1, h2⟩
  unfold recogLocal
  rw [dif_neg (NeZero.ne n)]
  simp [hNE, hvy, hk]

/-- **Family (Y2): the recognition run is the `y2Gens` branch, and the lists generate `G`.** -/
theorem recogLocal_Y2_exact (hSp : SpTransPairs) (hSG : SymplecticTransvectionsGenerate)
    {n : ℕ} [NeZero n] {G : Subgroup (Perm (Fin n))}
    {out3 : List (List (Finset (Fin n)))} {outT3 : List (List (Fin 3 ↪ Fin n))}
    {outT4 : List (List (Fin 4 ↪ Fin n))} (hout : OrbitOK G out3)
    (h3 : TupOK G 3 outT3) (h4 : TupOK G 4 outT4)
    (p : ℕ) [Fact p.Prime] {e : ℕ} {m : ℕ} (hm : 4 ≤ m)
    (hK : Nat.card (GaloisField p e) = 2)
    {B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Fin n ≃ (Fin m → GaloisField p e))
    (hS : ASp (GaloisField p e) B ≤ tr ι G)
    (hA : tr ι G ≤ AGammaSp (GaloisField p e) B) :
    recogLocal n out3 outT3 outT4 =
        y2Gens out3 outT3 outT4 (Nat.log 2 n) (dflt : Fin n) ∧
      ∃ L : List (Perm (Fin n)),
        y2Gens out3 outT3 outT4 (Nat.log 2 n) (dflt : Fin n) = some (L, L) ∧
          genGroup L = G := by
  classical
  have : Finite (GaloisField p e) := inferInstance
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p e) = Fintype.card (ZMod 2) := by
    rw [← Nat.card_eq_fintype_card, hK]
    simp
  let ρ : GaloisField p e ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq hcard
  set ι₂ : Fin n ≃ (Fin m → ZMod 2) := ι.trans (vmap ρ m) with hι₂
  set B₂ := formMap ρ B with hB₂
  have hB2a : B₂.IsAlt := formMap_isAlt ρ hBa
  have hB2n : B₂.Nondegenerate := formMap_nondegenerate ρ hBn
  have hS₂ : ASp (ZMod 2) B₂ ≤ tr ι₂ G := by
    rw [hι₂, ← tr_trans, ← tr_vmap_ASp ρ B]
    exact tr_mono hS
  have hA₂ : tr ι₂ G ≤ AGammaSp (ZMod 2) B₂ := by
    rw [hι₂, ← tr_trans, ← tr_vmap_AGammaSp ρ B]
    exact tr_mono hA
  have hn := card_fin_arrow (GaloisField p e) m ι
  rw [hK] at hn
  have hNE : cstarNEB out3 = false :=
    cstar_empty_to_false hout fun s => cstar_empty_Y2 hSp hm hK hBa hBn ι hS hA s
  have hpow : isPow2 n = true := by
    unfold isPow2
    rw [hn, Nat.log_pow (by norm_num)]
    simp
  have hlog : Nat.log 2 n = m := by rw [hn, Nat.log_pow (by norm_num)]
  obtain ⟨T₀, hT₀, hc1, hck1⟩ := comp2_complete hSp hout h3 h4 hm hB2a hB2n hS₂ hA₂
    (dflt : Fin n)
  have hfound : ∃ T, y2Found out3 outT3 outT4 m (dflt : Fin n) = some T := by
    unfold y2Found
    rcases hf : (out3.filterMap List.head?).find? (check2 (complB outT3 outT4) (dflt : Fin n) m out3) with _ | T
    · exfalso
      have := List.find?_eq_none.1 hf T₀ hT₀
      simp [hck1] at this
    · exact ⟨T, rfl⟩
  obtain ⟨T, hT⟩ := hfound
  have hmem : T ∈ out3.filterMap List.head? := by
    unfold y2Found at hT
    exact List.mem_of_find?_eq_some hT
  have hck : check2 (complB outT3 outT4) (dflt : Fin n) m out3 T = true := by
    unfold y2Found at hT
    exact List.find?_some hT
  have hgen := comp2_sound hSp hSG hout h3 h4 hm hB2a hB2n hS₂ hA₂ (dflt : Fin n)
    (heads_card hout hmem) hck
  have hG₂ : tr ι₂ G = ASp (ZMod 2) B₂ :=
    le_antisymm (hA₂.trans (AGammaSp_eq_ASp_two card_zmod2 B₂).le) hS₂
  have hGeq : genGroup (gens2 (complB outT3 outT4) (dflt : Fin n) m out3 T) = G := by
    rw [hgen]
    exact (tr_eq_iff.1 hG₂).symm
  refine ⟨?_, ?_⟩
  · unfold recogLocal
    rw [dif_neg (NeZero.ne n)]
    simp only [hNE, hpow, hlog]
    rw [if_neg (by simp), if_pos trivial]
  · refine ⟨gens2 (complB outT3 outT4) (dflt : Fin n) m out3 T, ?_, hGeq⟩
    unfold y2Gens
    rw [hlog, hT]

/-- **Family (Q): the recognition run is the `qGens` branch, and the list generates `G`.** -/
theorem recogLocal_Q_exact (hW : WittQuadraticChar2) (hQF : QuadFormFacts)
    (hSG : SymplecticTransvectionsGenerate) {n : ℕ} [NeZero n]
    {G : Subgroup (Perm (Fin n))}
    {out3 : List (List (Finset (Fin n)))} {outT3 : List (List (Fin 3 ↪ Fin n))}
    {outT4 : List (List (Fin 4 ↪ Fin n))} (hn : 3481 < n)
    (hout : OrbitOK G out3) (h3 : TupOK G 3 outT3) (h4 : TupOK G 4 outT4)
    {d : ℕ} {ε : ℤ} (hd : 3 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε)
    (hG : tr ι G = Sp2dOmega d ε) :
    recogLocal n out3 outT3 outT4 = some (qGens outT3 outT4, qGens outT3 outT4) ∧
      genGroup (qGens outT3 outT4) = G := by
  have hNE : cstarNEB out3 = false :=
    cstar_empty_to_false hout fun s => cstar_empty_Q hW hd hε ι hG s
  have hcardn : n = Nat.card (OmegaEps (stdSympF2 d) d ε) := by
    rw [← Nat.card_congr ι]
    simp
  have hpow : isPow2 n = false := by
    unfold isPow2
    simp only [decide_eq_false_iff_not]
    intro hp
    obtain ⟨hp1, hp2, -⟩ := hQF d (by omega)
    have h2d : 8 ≤ 2 ^ d := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    have hev : 2 ^ d % 2 = 0 := by
      have : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      omega
    rcases hε with rfl | rfl
    · rw [hp1] at hcardn
      exact not_pow2_of_odd_factor (a := 2 ^ (d - 1)) (b := 2 ^ d + 1) (j := Nat.log 2 n)
        (by positivity) (by omega) (by omega) (by rw [hp, hcardn])
    · rw [hp2] at hcardn
      exact not_pow2_of_odd_factor (a := 2 ^ (d - 1)) (b := 2 ^ d - 1) (j := Nat.log 2 n)
        (by positivity) (by omega) (by omega) (by rw [hp, hcardn])
  have hd4 : 4 ≤ d := by
    by_contra hlt
    obtain rfl : d = 3 := by omega
    obtain ⟨hp1, hp2, -⟩ := hQF 3 (by omega)
    rcases hε with rfl | rfl
    · rw [hp1] at hcardn; norm_num at hcardn; omega
    · rw [hp2] at hcardn; norm_num at hcardn; omega
  have hgen := qGens_generate hd4 hε ι hG h3 h4 hSG
  refine ⟨?_, ?_⟩
  · unfold recogLocal
    rw [dif_neg (NeZero.ne n)]
    simp [hNE, hpow]
  · rw [hgen]

end GaloisGroups.E2E.OuterSubs

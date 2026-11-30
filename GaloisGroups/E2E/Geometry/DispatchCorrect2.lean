import GaloisGroups.E2E.Geometry.DispatchCorrect1

/-!
# The dispatcher is correct on family (Y) (step 3)

`recogLocal_Y3` (`q ≥ 3`) and `recogLocal_Y2` (`q = 2`, `S = A = G`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {G : Subgroup (Perm (Fin n))}
  {out3 : List (List (Finset (Fin n)))} {outT3 : List (List (Fin 3 ↪ Fin n))}
  {outT4 : List (List (Fin 4 ↪ Fin n))}

theorem cstar_empty_to_false {n : ℕ} {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))}
    (hout : OrbitOK G out) (h : ∀ s : Finset (Fin n), s ∉ Cstar G) : cstarNEB out = false :=
  cstarNEB_false hout h

theorem goodPair_self {X : Type*} (S : Subgroup (Perm X)) {n : ℕ} (hn : 1 ≤ n) : GoodPair S S n := by
  unfold GoodPair
  rw [Subgroup.subgroupOf_self]
  refine ⟨inferInstance, ⟨0, ?_⟩, ?_⟩
  · intro x hx; exact Subgroup.mem_top _
  · simpa using hn

theorem recogLocal_Y3 (hSp : SpTransPairs) (hSG : SymplecticTransvectionsGenerate)
    (hout : OrbitOK G out3) (p : ℕ) [Fact p.Prime] {e : ℕ} {m : ℕ} (hm : 4 ≤ m)
    (hK : 3 ≤ Nat.card (GaloisField p e)) {B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate) (ι : Fin n ≃ (Fin m → GaloisField p e))
    (hS : ASp (GaloisField p e) B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp (GaloisField p e) B) :
    GoodOut G (recogLocal n out3 outT3 outT4) := by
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
      AffOnLine (K := GaloisField p e) (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) c} = Nat.card (GaloisField p e) :=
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
  obtain ⟨S, A, h1, h2, hSG', hGA, hnorm, hgood⟩ := compY_correct hSp hSG hout (k := k) (by omega)
    (exists_three_of_card hK) hBa hBn ι hS hA p (dflt : Fin n)
  refine ⟨(affGens out3 k dflt).1, (affGens out3 k dflt).2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold recogLocal
    rw [dif_neg (NeZero.ne n)]
    simp only [hNE, if_true, hvy, hk]
    rfl
  · rw [h1]; exact hSG'
  · rw [h1]; exact hnorm
  · rw [h2]; exact hGA
  · rw [h1, h2]; exact hgood

theorem recogLocal_Y2 (hSp : SpTransPairs) (hSG : SymplecticTransvectionsGenerate)
    (hout : OrbitOK G out3) (h3 : TupOK G 3 outT3) (h4 : TupOK G 4 outT4)
    (p : ℕ) [Fact p.Prime] {e : ℕ} {m : ℕ} (hm : 4 ≤ m)
    (hK : Nat.card (GaloisField p e) = 2)
    {B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate) (ι : Fin n ≃ (Fin m → GaloisField p e))
    (hS : ASp (GaloisField p e) B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp (GaloisField p e) B) :
    GoodOut G (recogLocal n out3 outT3 outT4) := by
  classical
  have : Finite (GaloisField p e) := inferInstance
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p e) = Fintype.card (ZMod 2) := by
    rw [← Nat.card_eq_fintype_card, hK]; simp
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
  obtain ⟨T₁, hT₁, hc1, hck1⟩ := comp2_complete hSp hout h3 h4 hm hB2a hB2n hS₂ hA₂ (dflt : Fin n)
  have hfound : ∃ T₀, y2Found out3 outT3 outT4 m dflt = some T₀ := by
    unfold y2Found
    rcases hf : (out3.filterMap List.head?).find? (check2 (complB outT3 outT4) dflt m out3) with _ | T
    · exfalso
      have := List.find?_eq_none.1 hf T₁ hT₁
      simp [hck1] at this
    · exact ⟨T, rfl⟩
  obtain ⟨T₀, hT₀⟩ := hfound
  have hmem : T₀ ∈ out3.filterMap List.head? := by
    unfold y2Found at hT₀; exact List.mem_of_find?_eq_some hT₀
  have hck : check2 (complB outT3 outT4) dflt m out3 T₀ = true := by
    unfold y2Found at hT₀; exact List.find?_some hT₀
  have hgen := comp2_sound hSp hSG hout h3 h4 hm hB2a hB2n hS₂ hA₂ dflt (heads_card hout hmem) hck
  have hG2 : tr ι₂ G = ASp (ZMod 2) B₂ :=
    le_antisymm (hA₂.trans (AGammaSp_eq_ASp_two card_zmod2 B₂).le) hS₂
  have hGeq : genGroup (gens2 (complB outT3 outT4) dflt m out3 T₀) = G := by
    rw [hgen]
    exact (tr_eq_iff.1 hG2).symm
  refine ⟨gens2 (complB outT3 outT4) dflt m out3 T₀, gens2 (complB outT3 outT4) dflt m out3 T₀,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold recogLocal
    rw [dif_neg (NeZero.ne n)]
    simp only [hNE, hpow, hlog]
    rw [if_neg (by simp), if_pos trivial]
    unfold y2Gens
    rw [hT₀]
  · rw [hGeq]
  · rw [hGeq, Subgroup.subgroupOf_self]; exact inferInstance
  · rw [hGeq]
  · rw [hGeq]; exact goodPair_self G (NeZero.one_le)

end GaloisGroups.E2E.Geometry
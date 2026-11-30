import GaloisGroups.E2E.Geometry.Y2Sound
import GaloisGroups.E2E.Geometry.YAffine

/-!
# Family (Y), q = 2: soundness and completeness of the candidate search (step 4)

`comp2_sound`: a block head `T₀` with `check2 = true` gives `genGroup gens2 = tr ι⁻¹ (ASp B)`.
`comp2_complete`: some block head passes `check2`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n m : ℕ} [NeZero n] {G : Subgroup (Perm (Fin n))}
  {outS : List (List (Finset (Fin n)))} {outT3 : List (List (Fin 3 ↪ Fin n))}
  {outT4 : List (List (Fin 4 ↪ Fin n))}
  {B : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2)} {ι : Fin n ≃ (Fin m → ZMod 2)}

theorem hcp2 (h3 : TupOK G 3 outT3) (h4 : TupOK G 4 outT4) (hBa : B.IsAlt)
    (hBn : B.Nondegenerate) (hG : tr ι G = ASp (ZMod 2) B) :
    ∀ x y z w, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (complB outT3 outT4 x y z w = true ↔ ι w = ι x + ι y + ι z) := by
  intro x y z w hxy hxz hxw hyz hyw hzw
  rw [complB_iff h3 h4 hxy hxz hxw hyz hyw hzw]
  exact isComplG_iff card_zmod2 hBa hBn ι hG (Ne.symm hxw) (Ne.symm hyw) (Ne.symm hzw)

theorem check2_unpack {cp : Fin n → Fin n → Fin n → Fin n → Bool} {o : Fin n}
    {T₀ : Finset (Fin n)} (h : check2 cp o m outS T₀ = true) :
    (∀ x, x = o ∨ ∃ y, bformD (gramM cp o m outS T₀) (cc cp o m x) (cc cp o m y) = 1) ∧
    ∀ x y, zrB outS T₀ o x y = true ↔
      bformD (gramM cp o m outS T₀) (cc cp o m x) (cc cp o m y) = 0 := by
  unfold check2 at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · have := h1 x (List.mem_finRange x)
    simpa using this
  · have := h2 x (List.mem_finRange x)
    rw [List.all_eq_true] at this
    exact of_decide_eq_true (this y (List.mem_finRange y))

theorem comp2_sound (hSp : SpTransPairs) (hSG : SymplecticTransvectionsGenerate)
    (houtS : OrbitOK G outS) (h3 : TupOK G 3 outT3) (h4 : TupOK G 4 outT4) (hm : 4 ≤ m)
    (hBa : B.IsAlt) (hBn : B.Nondegenerate) (hS : ASp (ZMod 2) B ≤ tr ι G)
    (hA : tr ι G ≤ AGammaSp (ZMod 2) B) (o : Fin n) {T₀ : Finset (Fin n)} (hT : T₀.card = 3)
    (hchk : check2 (complB outT3 outT4) o m outS T₀ = true) :
    genGroup (gens2 (complB outT3 outT4) o m outS T₀) = tr ι.symm (ASp (ZMod 2) B) := by
  have hG : tr ι G = ASp (ZMod 2) B :=
    le_antisymm (hA.trans (AGammaSp_eq_ASp_two card_zmod2 B).le) hS
  obtain ⟨P⟩ := exists_coordPack2 (cp := complB outT3 outT4) (o := o) (hcp2 h3 h4 hBa hBn hG)
  obtain ⟨hnz, hzr⟩ := check2_unpack (outS := outS) hchk
  set Gm := gramM (complB outT3 outT4) o m outS T₀ with hGm
  have hnd : (BD Gm).Nondegenerate := by
    apply BD_nondegenerate_of
    intro u hu
    obtain ⟨x, rfl⟩ := cc_surjective P u
    have hxo : x ≠ o := fun e => hu (by rw [e]; exact cc_origin P)
    obtain ⟨y, hy⟩ := (hnz x).resolve_left hxo
    exact ⟨cc _ o m y, by rw [BD_apply, hy]; exact one_ne_zero⟩
  have hA' : tr ι G ≤ AGammaL (ZMod 2) (Fin m → ZMod 2) :=
    hA.trans (affineImage_mono _ _ (GammaSp_le_GammaL _ B))
  have hι : IsLineIso (LR (lineB outS)) (AffOnLine (K := ZMod 2)) ι := by
    rw [LR_lineB houtS]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_Y hSp (by omega) hBa hBn ι hS hA hxy hxz hyz
  have hB''a : (formComp B P.M).IsAlt := formComp_isAlt hBa P.M
  have hB''n : (formComp B P.M).Nondegenerate := formComp_nondegenerate hBn P.M
  have hinv : ∀ h ∈ Sp (ZMod 2) (Fin m → ZMod 2) (formComp B P.M), ∀ u w,
      BD Gm u w = 0 → BD Gm (h u) (h w) = 0 := by
    intro h hh u w huw
    have hhA : h ∈ ASp (ZMod 2) (formComp B P.M) := mem_affineImage_of_mem _ _ hh
    obtain ⟨g, hg, hgh⟩ := exists_of_mem_tr (ASp_le_tr2 P B hS hhA)
    have h0 : h 0 = 0 := GammaL_map_zero (ZMod 2) _ (GLV_le_GammaL _ _ (Sp_le_GLV _ _ _ hh))
    have ho : kvE2 P o = 0 := cc_origin P
    have hgo : g o = o := by
      apply (kvE2 P).injective
      rw [← hgh, ho, h0]
    obtain ⟨x, rfl⟩ := (kvE2 P).surjective u
    obtain ⟨y, rfl⟩ := (kvE2 P).surjective w
    have hxy : zrB outS T₀ o x y = true := (hzr x y).2 huw
    have hxy' := zrB_inv houtS hT ι hι hA' hg o x y hxy
    rw [hgo] at hxy'
    rw [hgh x, hgh y]
    exact (hzr _ _).1 hxy'
  obtain ⟨c, hc, hcB⟩ := prop_of_inv hSp (BD_isAlt Gm) hnd hB''a hB''n hinv
  rw [genGroup_gens2 hSG P outS T₀ hnd, hcB, ASp_smul _ hc]
  exact tr2_ASp P B

theorem comp2_complete (hSp : SpTransPairs) (houtS : OrbitOK G outS) (h3 : TupOK G 3 outT3)
    (h4 : TupOK G 4 outT4) (hm : 4 ≤ m) (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (hS : ASp (ZMod 2) B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp (ZMod 2) B) (o : Fin n) :
    ∃ T₀ ∈ outS.filterMap List.head?, T₀.card = 3 ∧
      check2 (complB outT3 outT4) o m outS T₀ = true := by
  obtain ⟨T₀, hT₀, hzr⟩ := zr_spec hSp hm hBa hBn ι hS hA houtS o
  refine ⟨T₀, hT₀, heads_card houtS hT₀, ?_⟩
  have hG : tr ι G = ASp (ZMod 2) B :=
    le_antisymm (hA.trans (AGammaSp_eq_ASp_two card_zmod2 B).le) hS
  obtain ⟨P⟩ := exists_coordPack2 (cp := complB outT3 outT4) (o := o) (hcp2 h3 h4 hBa hBn hG)
  set Gm := gramM (complB outT3 outT4) o m outS T₀ with hGm
  have h2 : ∀ a : ZMod 2, -a = a := fun a => by fin_cases a <;> rfl
  have hMs : ∀ i : Fin m, P.M.symm (Pi.single i 1) =
      ι (frameQ (complB outT3 outT4) o m i.1) - ι o := fun i => by
    rw [LinearEquiv.symm_apply_eq]
    exact (P.hD i).symm
  have hgram : ∀ i j : Fin m, Gm i j =
      B (ι (frameQ (complB outT3 outT4) o m i.1) - ι o) (ι (frameQ (complB outT3 outT4) o m j.1) - ι o) := by
    intro i j
    simp only [hGm, gramM]
    have := hzr (frameQ (complB outT3 outT4) o m i.1) (frameQ (complB outT3 outT4) o m j.1)
    unfold PO at this
    by_cases hz : zrB outS T₀ o (frameQ (complB outT3 outT4) o m i.1)
        (frameQ (complB outT3 outT4) o m j.1) = true
    · rw [if_pos hz]; exact (this.1 hz).symm
    · rw [if_neg hz]
      have hne : B (ι (frameQ (complB outT3 outT4) o m i.1) - ι o)
          (ι (frameQ (complB outT3 outT4) o m j.1) - ι o) ≠ 0 := fun h => hz (this.2 h)
      generalize B (ι (frameQ (complB outT3 outT4) o m i.1) - ι o)
          (ι (frameQ (complB outT3 outT4) o m j.1) - ι o) = b at hne ⊢
      fin_cases b
      · exact absurd rfl hne
      · rfl
  have hBD : BD Gm = formComp B P.M := by
    refine LinearMap.BilinForm.ext_basis (Pi.basisFun (ZMod 2) (Fin m)) fun i j => ?_
    simp only [Pi.basisFun_apply, formComp_apply, hMs]
    rw [BD_basis]
    split_ifs with h1 h2'
    · exact hgram i j
    · rw [hgram j i, ← LinearMap.BilinForm.IsAlt.neg_eq hBa, h2]
    · have : i = j := le_antisymm (not_lt.1 h2') (not_lt.1 h1)
      subst this
      exact (hBa _).symm
  have hB''n : (formComp B P.M).Nondegenerate := formComp_nondegenerate hBn P.M
  unfold check2
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨fun x _ => ?_, fun x _ => ?_⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and]
    by_cases hxo : x = o
    · exact Or.inl hxo
    · refine Or.inr ?_
      by_contra hcon
      push Not at hcon
      have hx0 : cc (complB outT3 outT4) o m x ≠ 0 := fun e => hxo (cc_injective P (by rw [e, cc_origin P]))
      apply hx0
      apply hB''n.1
      intro w
      obtain ⟨y, rfl⟩ := cc_surjective P w
      have := hcon y
      rw [← hBD, BD_apply]
      have h01 : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
      exact h01 _ this
  · rw [List.all_eq_true]
    intro y _
    simp only [decide_eq_true_eq]
    rw [hzr x y]
    unfold PO
    rw [← form2_cc P B x y, ← hBD, BD_apply]

end GaloisGroups.E2E.Geometry
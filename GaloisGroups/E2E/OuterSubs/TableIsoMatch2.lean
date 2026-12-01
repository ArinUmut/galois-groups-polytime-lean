import GaloisGroups.E2E.OuterSubs.TableIsoExists2

/-!
# Matching the two-line table isomorphism with the `PData` maps

The transport of `σr` through the inverse of the found table isomorphism gives a table map `σc'` on
the complex base line with `σc' (φ x) = σr x`; this is the table map used by `pdata_of_table` for
the complex coordinatization.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- The cardinality of the residue base subtype is `|K|`. -/
theorem card_base_subtype_R2 {nr k : ℕ} [NeZero nr]
    {Lr : Fin nr → Fin nr → Fin nr → Bool} {Fr : FrameC nr k} {K : Type} [Field K] [Fintype K]
    {σr : Fin nr → K} {ιr : Fin nr ≃ ℙ K (Fin (k + 3) → K)}
    (Dr : PData Lr Fr σr ιr) :
    Fintype.card {x // x ∈ baseList Lr Fr} = Fintype.card K := by
  classical
  rw [Fintype.card_subtype]
  have hnodup : (baseList Lr Fr).Nodup := by
    show (baseList Lr Fr).Nodup
    rw [baseList]
    exact List.Nodup.filter _ (List.nodup_finRange nr)
  rw [show (Finset.filter (fun x => x ∈ baseList Lr Fr) Finset.univ) =
    (baseList Lr Fr).toFinset from by
      ext x; simp [List.mem_toFinset]]
  rw [List.toFinset_card_of_nodup hnodup]
  exact (pdata_card_base Dr).symm

/-- The cardinality of the complex base subtype is `|K|`. -/
theorem card_base_subtype_C2 {nc k : ℕ} [NeZero nc]
    {Lc : Fin nc → Fin nc → Fin nc → Bool} {Fc : FrameC nc k} {K : Type} [Field K] [Fintype K]
    {σc : Fin nc → K} {ιc : Fin nc ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData Lc Fc σc ιc) :
    Fintype.card {x // x ∈ baseList Lc Fc} = Fintype.card K := by
  classical
  rw [Fintype.card_subtype]
  have hnodup : (baseList Lc Fc).Nodup := by
    show (baseList Lc Fc).Nodup
    rw [baseList]
    exact List.Nodup.filter _ (List.nodup_finRange nc)
  rw [show (Finset.filter (fun x => x ∈ baseList Lc Fc) Finset.univ) =
    (baseList Lc Fc).toFinset from by
      ext x; simp [List.mem_toFinset]]
  rw [List.toFinset_card_of_nodup hnodup]
  exact (pdata_card_base Dc).symm

/-- A table isomorphism is surjective on the base lines. -/
theorem exists_preimage_of_tableIso2 {nr nc k : ℕ} [NeZero nr] [NeZero nc]
    {Lc : Fin nc → Fin nc → Fin nc → Bool} {Lr : Fin nr → Fin nr → Fin nr → Bool}
    {Fc : FrameC nc k} {Fr : FrameC nr k} {K : Type} [Field K] [Fintype K]
    {σc : Fin nc → K} {ιc : Fin nc ≃ ℙ K (Fin (k + 3) → K)}
    {σr : Fin nr → K} {ιr : Fin nr ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr) {φ : Fin nr → Fin nc}
    (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ)
    {x : Fin nc} (hx : x ∈ baseList Lc Fc) :
    ∃ y, y ∈ baseList Lr Fr ∧ φ y = x := by
  classical
  have hcard : Fintype.card {y // y ∈ baseList Lr Fr} =
      Fintype.card {z // z ∈ baseList Lc Fc} := by
    rw [card_base_subtype_R2 Dr, card_base_subtype_C2 Dc]
  let f : {y // y ∈ baseList Lr Fr} → {z // z ∈ baseList Lc Fc} :=
    fun y => ⟨φ y.1, (hφ.2.2 y.1 y.2 y.1 y.2).1.1.1⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact (hφ.2.2 a.1 a.2 b.1 b.2).1.1.2 (congrArg Subtype.val h)
  obtain ⟨e⟩ := Fintype.card_eq.1 hcard
  have hsurj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv e).1 hinj
  obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

/-- The inverse of `φ` on the complex base line. -/
noncomputable def invTableIso2 {nr nc k : ℕ} [NeZero nr] [NeZero nc]
    {Lc : Fin nc → Fin nc → Fin nc → Bool} {Lr : Fin nr → Fin nr → Fin nr → Bool}
    {Fc : FrameC nc k} {Fr : FrameC nr k} {K : Type} [Field K] [Fintype K]
    {σc : Fin nc → K} {ιc : Fin nc ≃ ℙ K (Fin (k + 3) → K)}
    {σr : Fin nr → K} {ιr : Fin nr ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr) {φ : Fin nr → Fin nc}
    (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) (x : Fin nc) : Fin nr :=
  if hx : x ∈ baseList Lc Fc then
    (exists_preimage_of_tableIso2 Dc Dr hφ hx).choose
  else zeroP Fr

theorem invTableIso2_spec {nr nc k : ℕ} [NeZero nr] [NeZero nc]
    {Lc : Fin nc → Fin nc → Fin nc → Bool} {Lr : Fin nr → Fin nr → Fin nr → Bool}
    {Fc : FrameC nc k} {Fr : FrameC nr k} {K : Type} [Field K] [Fintype K]
    {σc : Fin nc → K} {ιc : Fin nc ≃ ℙ K (Fin (k + 3) → K)}
    {σr : Fin nr → K} {ιr : Fin nr ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr) {φ : Fin nr → Fin nc}
    (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ)
    {x : Fin nc} (hx : x ∈ baseList Lc Fc) :
    invTableIso2 Dc Dr hφ x ∈ baseList Lr Fr ∧ φ (invTableIso2 Dc Dr hφ x) = x := by
  classical
  have h := (exists_preimage_of_tableIso2 Dc Dr hφ hx).choose_spec
  simp only [invTableIso2, dif_pos hx]
  exact h

/-- The table map `σr ∘ φ⁻¹` on the complex base line. -/
noncomputable def matchTableMap2 {nr nc k : ℕ} [NeZero nr] [NeZero nc]
    {Lc : Fin nc → Fin nc → Fin nc → Bool} {Lr : Fin nr → Fin nr → Fin nr → Bool}
    {Fc : FrameC nc k} {Fr : FrameC nr k} {K : Type} [Field K] [Fintype K]
    {σc : Fin nc → K} {ιc : Fin nc ≃ ℙ K (Fin (k + 3) → K)}
    {σr : Fin nr → K} {ιr : Fin nr ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr) {φ : Fin nr → Fin nc}
    (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) (x : Fin nc) : K :=
  if hx : x ∈ baseList Lc Fc then σr (invTableIso2 Dc Dr hφ x) else 0

theorem matchTableMap2_apply {nr nc k : ℕ} [NeZero nr] [NeZero nc]
    {Lc : Fin nc → Fin nc → Fin nc → Bool} {Lr : Fin nr → Fin nr → Fin nr → Bool}
    {Fc : FrameC nc k} {Fr : FrameC nr k} {K : Type} [Field K] [Fintype K]
    {σc : Fin nc → K} {ιc : Fin nc ≃ ℙ K (Fin (k + 3) → K)}
    {σr : Fin nr → K} {ιr : Fin nr ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr) {φ : Fin nr → Fin nc}
    (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ)
    {x : Fin nr} (hx : x ∈ baseList Lr Fr) :
    matchTableMap2 Dc Dr hφ (φ x) = σr x := by
  classical
  have hφx : φ x ∈ baseList Lc Fc := (hφ.2.2 x hx x hx).1.1.1
  rw [matchTableMap2, dif_pos hφx]
  have hspec := invTableIso2_spec Dc Dr hφ hφx
  have hpre : invTableIso2 Dc Dr hφ (φ x) = x :=
    (hφ.2.2 _ hspec.1 x hx).1.1.2 hspec.2
  rw [hpre]


/-- **The matched table map is a table isomorphism.** -/
theorem matchTableMap2_isTableIso {nr nc k : ℕ} [NeZero nr] [NeZero nc]
    {Lc : Fin nc → Fin nc → Fin nc → Bool} {Lr : Fin nr → Fin nr → Fin nr → Bool}
    {Fc : FrameC nc k} {Fr : FrameC nr k} {K : Type} [Field K] [Fintype K]
    {σc : Fin nc → K} {ιc : Fin nc ≃ ℙ K (Fin (k + 3) → K)}
    {σr : Fin nr → K} {ιr : Fin nr ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr) {φ : Fin nr → Fin nc}
    (hφ : IsTableIso2 (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) :
    GaloisGroups.E2E.Geometry.IsTableIso (LR Lc) Fc.e Fc.u (matchTableMap2 Dc Dr hφ) where
  bij := by
    classical
    refine ⟨?_, ?_, ?_⟩
    · intro a _
      exact Set.mem_univ _
    · intro a ha b hb h
      have ha' : a ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 ha
      have hb' : b ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 hb
      have hxa : invTableIso2 Dc Dr hφ a ∈ baseList Lr Fr :=
        (invTableIso2_spec Dc Dr hφ ha').1
      have hφa : φ (invTableIso2 Dc Dr hφ a) = a :=
        (invTableIso2_spec Dc Dr hφ ha').2
      have hxb : invTableIso2 Dc Dr hφ b ∈ baseList Lr Fr :=
        (invTableIso2_spec Dc Dr hφ hb').1
      have hφb : φ (invTableIso2 Dc Dr hφ b) = b :=
        (invTableIso2_spec Dc Dr hφ hb').2
      have h1 : matchTableMap2 Dc Dr hφ a = σr (invTableIso2 Dc Dr hφ a) := by
        have h := matchTableMap2_apply Dc Dr hφ hxa
        rwa [hφa] at h
      have h2 : matchTableMap2 Dc Dr hφ b = σr (invTableIso2 Dc Dr hφ b) := by
        have h := matchTableMap2_apply Dc Dr hφ hxb
        rwa [hφb] at h
      rw [h1, h2] at h
      have hinv : invTableIso2 Dc Dr hφ a = invTableIso2 Dc Dr hφ b :=
        Dr.inj _ _ ((mem_baseList Lr Fr).1 hxa) ((mem_baseList Lr Fr).1 hxb) h
      calc a = φ (invTableIso2 Dc Dr hφ a) := hφa.symm
        _ = φ (invTableIso2 Dc Dr hφ b) := by rw [hinv]
        _ = b := hφb
    · intro c _
      obtain ⟨y, hy, hc⟩ := Dr.surj c
      have hyB : y ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hy
      refine ⟨φ y, (mem_baseList Lc Fc).1 ((hφ.2.2 y hyB y hyB).1.1.1), ?_⟩
      rw [matchTableMap2_apply Dc Dr hφ hyB, hc]
  add := by
    classical
    intro a b ha hb
    have ha' : a ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 ha
    have hb' : b ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 hb
    have hxa : invTableIso2 Dc Dr hφ a ∈ baseList Lr Fr :=
      (invTableIso2_spec Dc Dr hφ ha').1
    have hφa : φ (invTableIso2 Dc Dr hφ a) = a :=
      (invTableIso2_spec Dc Dr hφ ha').2
    have hxb : invTableIso2 Dc Dr hφ b ∈ baseList Lr Fr :=
      (invTableIso2_spec Dc Dr hφ hb').1
    have hφb : φ (invTableIso2 Dc Dr hφ b) = b :=
      (invTableIso2_spec Dc Dr hφ hb').2
    have hbaseR : ∀ x, x ∈ baseList Lr Fr → OnBase (LR Lr) Fr.e x :=
      fun x hx => (mem_baseList Lr Fr).1 hx
    have hadd := (hφ.2.2 (invTableIso2 Dc Dr hφ a) hxa
      (invTableIso2 Dc Dr hφ b) hxb).1.2
    have hmem : addP Lr Fr (invTableIso2 Dc Dr hφ a) (invTableIso2 Dc Dr hφ b) ∈
        baseList Lr Fr :=
      (mem_baseList Lr Fr).2 (Dr.closed _ _ (hbaseR _ hxa) (hbaseR _ hxb)).1
    rw [← vsAddC_eq, ← hφa, ← hφb]
    change matchTableMap2 Dc Dr hφ (addP Lc Fc (φ (invTableIso2 Dc Dr hφ a))
        (φ (invTableIso2 Dc Dr hφ b))) =
      matchTableMap2 Dc Dr hφ (φ (invTableIso2 Dc Dr hφ a)) +
        matchTableMap2 Dc Dr hφ (φ (invTableIso2 Dc Dr hφ b))
    rw [← hadd,
      matchTableMap2_apply Dc Dr hφ hmem,
      matchTableMap2_apply Dc Dr hφ hxa, matchTableMap2_apply Dc Dr hφ hxb,
      Dr.add _ _ (hbaseR _ hxa) (hbaseR _ hxb)]
  mul := by
    classical
    intro a b ha hb
    have ha' : a ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 ha
    have hb' : b ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 hb
    have hxa : invTableIso2 Dc Dr hφ a ∈ baseList Lr Fr :=
      (invTableIso2_spec Dc Dr hφ ha').1
    have hφa : φ (invTableIso2 Dc Dr hφ a) = a :=
      (invTableIso2_spec Dc Dr hφ ha').2
    have hxb : invTableIso2 Dc Dr hφ b ∈ baseList Lr Fr :=
      (invTableIso2_spec Dc Dr hφ hb').1
    have hφb : φ (invTableIso2 Dc Dr hφ b) = b :=
      (invTableIso2_spec Dc Dr hφ hb').2
    have hbaseR : ∀ x, x ∈ baseList Lr Fr → OnBase (LR Lr) Fr.e x :=
      fun x hx => (mem_baseList Lr Fr).1 hx
    have hmul := (hφ.2.2 (invTableIso2 Dc Dr hφ a) hxa
      (invTableIso2 Dc Dr hφ b) hxb).2
    have hmem : mulP Lr Fr (invTableIso2 Dc Dr hφ a) (invTableIso2 Dc Dr hφ b) ∈
        baseList Lr Fr :=
      (mem_baseList Lr Fr).2 (Dr.closed _ _ (hbaseR _ hxa) (hbaseR _ hxb)).2
    rw [← vsMulC_eq, ← hφa, ← hφb]
    change matchTableMap2 Dc Dr hφ (mulP Lc Fc (φ (invTableIso2 Dc Dr hφ a))
        (φ (invTableIso2 Dc Dr hφ b))) =
      matchTableMap2 Dc Dr hφ (φ (invTableIso2 Dc Dr hφ a)) *
        matchTableMap2 Dc Dr hφ (φ (invTableIso2 Dc Dr hφ b))
    rw [← hmul,
      matchTableMap2_apply Dc Dr hφ hmem,
      matchTableMap2_apply Dc Dr hφ hxa, matchTableMap2_apply Dc Dr hφ hxb,
      Dr.mul _ _ (hbaseR _ hxa) (hbaseR _ hxb)]

end GaloisGroups.E2E.OuterSubs

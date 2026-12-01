import GaloisGroups.E2E.OuterSubs.TableIsoExists
import GaloisGroups.E2E.OuterSubs.PDataLine

/-!
# Matching a table isomorphism with the `PData` maps

A table isomorphism `φ` between the two computed base lines is bijective (both base lines have
`|K|` elements). Transporting `σr` through `φ⁻¹` gives a table map `σc'` on the complex base line
with `σc' (φ x) = σr x`; this is the table map used by `pdata_of_table` for the complex
coordinatization.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

variable {n k : ℕ} [NeZero n] {Lc Lr : Fin n → Fin n → Fin n → Bool}
  {Fc Fr : FrameC n k} {K : Type} [Field K] [Finite K] [Fintype K]
  {σc σr : Fin n → K}
  {ιc : Fin n ≃ ℙ K (Fin (k + 3) → K)} {ιr : Fin n ≃ ℙ K (Fin (k + 3) → K)}

/-- The cardinality of the residue base subtype is `|K|`. -/
theorem card_base_subtype_R (Dr : PData Lr Fr σr ιr) :
    Fintype.card {x // x ∈ baseList Lr Fr} = Fintype.card K := by
  classical
  rw [Fintype.card_subtype]
  have hnodup : (baseList Lr Fr).Nodup := by
    show (baseList Lr Fr).Nodup
    rw [baseList]
    exact List.Nodup.filter _ (List.nodup_finRange n)
  rw [show (Finset.filter (fun x => x ∈ baseList Lr Fr) Finset.univ) =
    (baseList Lr Fr).toFinset from by
      ext x; simp [List.mem_toFinset]]
  rw [List.toFinset_card_of_nodup hnodup]
  exact (pdata_card_base Dr).symm

/-- The cardinality of the complex base subtype is `|K|`. -/
theorem card_base_subtype_C (Dc : PData Lc Fc σc ιc) :
    Fintype.card {x // x ∈ baseList Lc Fc} = Fintype.card K := by
  classical
  rw [Fintype.card_subtype]
  have hnodup : (baseList Lc Fc).Nodup := by
    show (baseList Lc Fc).Nodup
    rw [baseList]
    exact List.Nodup.filter _ (List.nodup_finRange n)
  rw [show (Finset.filter (fun x => x ∈ baseList Lc Fc) Finset.univ) =
    (baseList Lc Fc).toFinset from by
      ext x; simp [List.mem_toFinset]]
  rw [List.toFinset_card_of_nodup hnodup]
  exact (pdata_card_base Dc).symm

/-- A table isomorphism is surjective on the base lines. -/
theorem exists_preimage_of_tableIso (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin n → Fin n}
    (hφ : IsTableIso (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ)
    {x : Fin n} (hx : x ∈ baseList Lc Fc) :
    ∃ y, y ∈ baseList Lr Fr ∧ φ y = x := by
  classical
  have hcard : Fintype.card {y // y ∈ baseList Lr Fr} =
      Fintype.card {z // z ∈ baseList Lc Fc} := by
    rw [card_base_subtype_R Dr, card_base_subtype_C Dc]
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
noncomputable def invTableIso (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin n → Fin n}
    (hφ : IsTableIso (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) (x : Fin n) : Fin n :=
  if hx : x ∈ baseList Lc Fc then
    (exists_preimage_of_tableIso Dc Dr hφ hx).choose
  else x

theorem invTableIso_spec (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin n → Fin n}
    (hφ : IsTableIso (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ)
    {x : Fin n} (hx : x ∈ baseList Lc Fc) :
    invTableIso Dc Dr hφ x ∈ baseList Lr Fr ∧ φ (invTableIso Dc Dr hφ x) = x := by
  classical
  have h := (exists_preimage_of_tableIso Dc Dr hφ hx).choose_spec
  simp only [invTableIso, dif_pos hx]
  exact h

/-- The table map `σr ∘ φ⁻¹` on the complex base line. -/
noncomputable def matchTableMap (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin n → Fin n}
    (hφ : IsTableIso (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) (x : Fin n) : K :=
  if hx : x ∈ baseList Lc Fc then σr (invTableIso Dc Dr hφ x) else 0

theorem matchTableMap_apply (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin n → Fin n}
    (hφ : IsTableIso (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ)
    {x : Fin n} (hx : x ∈ baseList Lr Fr) :
    matchTableMap Dc Dr hφ (φ x) = σr x := by
  classical
  have hφx : φ x ∈ baseList Lc Fc := (hφ.2.2 x hx x hx).1.1.1
  rw [matchTableMap, dif_pos hφx]
  have hspec := invTableIso_spec Dc Dr hφ hφx
  have hpre : invTableIso Dc Dr hφ (φ x) = x := by
    exact (hφ.2.2 _ hspec.1 x hx).1.1.2 hspec.2
  rw [hpre]

/-- **The matched table map is a table isomorphism.** -/
theorem matchTableMap_isTableIso (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin n → Fin n}
    (hφ : IsTableIso (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ) :
    GaloisGroups.E2E.Geometry.IsTableIso (LR Lc) Fc.e Fc.u (matchTableMap Dc Dr hφ) where
  bij := by
    classical
    refine ⟨?_, ?_, ?_⟩
    · intro a _
      exact Set.mem_univ _
    · intro a ha b hb h
      have ha' : a ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 ha
      have hb' : b ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 hb
      have hxa : invTableIso Dc Dr hφ a ∈ baseList Lr Fr :=
        (invTableIso_spec Dc Dr hφ ha').1
      have hφa : φ (invTableIso Dc Dr hφ a) = a :=
        (invTableIso_spec Dc Dr hφ ha').2
      have hxb : invTableIso Dc Dr hφ b ∈ baseList Lr Fr :=
        (invTableIso_spec Dc Dr hφ hb').1
      have hφb : φ (invTableIso Dc Dr hφ b) = b :=
        (invTableIso_spec Dc Dr hφ hb').2
      have h1 : matchTableMap Dc Dr hφ a = σr (invTableIso Dc Dr hφ a) := by
        have h := matchTableMap_apply Dc Dr hφ hxa
        rwa [hφa] at h
      have h2 : matchTableMap Dc Dr hφ b = σr (invTableIso Dc Dr hφ b) := by
        have h := matchTableMap_apply Dc Dr hφ hxb
        rwa [hφb] at h
      rw [h1, h2] at h
      have hinv : invTableIso Dc Dr hφ a = invTableIso Dc Dr hφ b :=
        Dr.inj _ _ ((mem_baseList Lr Fr).1 hxa) ((mem_baseList Lr Fr).1 hxb) h
      calc a = φ (invTableIso Dc Dr hφ a) := hφa.symm
        _ = φ (invTableIso Dc Dr hφ b) := by rw [hinv]
        _ = b := hφb
    · intro c _
      obtain ⟨y, hy, hc⟩ := Dr.surj c
      have hyB : y ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 hy
      refine ⟨φ y, (mem_baseList Lc Fc).1 ((hφ.2.2 y hyB y hyB).1.1.1), ?_⟩
      rw [matchTableMap_apply Dc Dr hφ hyB, hc]
  add := by
    classical
    intro a b ha hb
    have ha' : a ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 ha
    have hb' : b ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 hb
    have hxa : invTableIso Dc Dr hφ a ∈ baseList Lr Fr :=
      (invTableIso_spec Dc Dr hφ ha').1
    have hφa : φ (invTableIso Dc Dr hφ a) = a :=
      (invTableIso_spec Dc Dr hφ ha').2
    have hxb : invTableIso Dc Dr hφ b ∈ baseList Lr Fr :=
      (invTableIso_spec Dc Dr hφ hb').1
    have hφb : φ (invTableIso Dc Dr hφ b) = b :=
      (invTableIso_spec Dc Dr hφ hb').2
    have hbaseR : ∀ x, x ∈ baseList Lr Fr → OnBase (LR Lr) Fr.e x :=
      fun x hx => (mem_baseList Lr Fr).1 hx
    have hadd := (hφ.2.2 (invTableIso Dc Dr hφ a) hxa (invTableIso Dc Dr hφ b) hxb).1.2
    have hmem : addP Lr Fr (invTableIso Dc Dr hφ a) (invTableIso Dc Dr hφ b) ∈ baseList Lr Fr :=
      (mem_baseList Lr Fr).2 (Dr.closed _ _ (hbaseR _ hxa) (hbaseR _ hxb)).1
    rw [← vsAddC_eq, ← hφa, ← hφb]
    change matchTableMap Dc Dr hφ (addP Lc Fc (φ (invTableIso Dc Dr hφ a))
        (φ (invTableIso Dc Dr hφ b))) =
      matchTableMap Dc Dr hφ (φ (invTableIso Dc Dr hφ a)) +
        matchTableMap Dc Dr hφ (φ (invTableIso Dc Dr hφ b))
    rw [← hadd,
      matchTableMap_apply Dc Dr hφ hmem,
      matchTableMap_apply Dc Dr hφ hxa, matchTableMap_apply Dc Dr hφ hxb,
      Dr.add _ _ (hbaseR _ hxa) (hbaseR _ hxb)]
  mul := by
    classical
    intro a b ha hb
    have ha' : a ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 ha
    have hb' : b ∈ baseList Lc Fc := (mem_baseList Lc Fc).2 hb
    have hxa : invTableIso Dc Dr hφ a ∈ baseList Lr Fr :=
      (invTableIso_spec Dc Dr hφ ha').1
    have hφa : φ (invTableIso Dc Dr hφ a) = a :=
      (invTableIso_spec Dc Dr hφ ha').2
    have hxb : invTableIso Dc Dr hφ b ∈ baseList Lr Fr :=
      (invTableIso_spec Dc Dr hφ hb').1
    have hφb : φ (invTableIso Dc Dr hφ b) = b :=
      (invTableIso_spec Dc Dr hφ hb').2
    have hbaseR : ∀ x, x ∈ baseList Lr Fr → OnBase (LR Lr) Fr.e x :=
      fun x hx => (mem_baseList Lr Fr).1 hx
    have hmul := (hφ.2.2 (invTableIso Dc Dr hφ a) hxa (invTableIso Dc Dr hφ b) hxb).2
    have hmem : mulP Lr Fr (invTableIso Dc Dr hφ a) (invTableIso Dc Dr hφ b) ∈ baseList Lr Fr :=
      (mem_baseList Lr Fr).2 (Dr.closed _ _ (hbaseR _ hxa) (hbaseR _ hxb)).2
    rw [← vsMulC_eq, ← hφa, ← hφb]
    change matchTableMap Dc Dr hφ (mulP Lc Fc (φ (invTableIso Dc Dr hφ a))
        (φ (invTableIso Dc Dr hφ b))) =
      matchTableMap Dc Dr hφ (φ (invTableIso Dc Dr hφ a)) *
        matchTableMap Dc Dr hφ (φ (invTableIso Dc Dr hφ b))
    rw [← hmul,
      matchTableMap_apply Dc Dr hφ hmem,
      matchTableMap_apply Dc Dr hφ hxa, matchTableMap_apply Dc Dr hφ hxb,
      Dr.mul _ _ (hbaseR _ hxa) (hbaseR _ hxb)]

end GaloisGroups.E2E.OuterSubs

import GaloisGroups.E2E.OuterSubs.ModelDecompP
import GaloisGroups.E2E.OuterSubs.ModelDecompL
import GaloisGroups.E2E.OuterSubs.ModelDecompY
import GaloisGroups.E2E.OuterSubs.RecognitionFamily
import GaloisGroups.E2E.Geometry.YComplete

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

/-!
# List-level `ModelDecomp` for the recognition output

The five family theorems. For (Y2) and (Q) the two lists generate the same group, so
`modelDecomp_one` applies to the family data directly. For (P), (L) and (Y) the recursion output is
identified with the concrete lists of `RecognitionExact.lean` / `RecognitionExactY.lean`, and the
concrete list-level theorems `modelDecompP_concrete`, `modelDecompL_concrete`,
`modelDecompY_concrete` are applied to a `PData`/`CoordPack` obtained from the model data.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
  GaloisGroups.E2E.NumberTheoryProg

open scoped LinearAlgebra.Projectivization

/-- **Family (Y2)**: both lists generate `G`. -/
theorem modelDecomp_Y2 {n : ℕ} {G : Subgroup (Perm (Fin n))} {gS gA : List (Perm (Fin n))}
    (hfam : FamY2Data G gS gA) : ModelDecomp gS gA := by
  obtain ⟨p, e, m, hp, he, hm, hq, B, hBa, hBn, ι, hS, hA, hgenS, hgenA⟩ := hfam
  exact modelDecomp_one hgenS hgenA

/-- **Family (Q)**: both lists generate `G`. -/
theorem modelDecomp_Q {n : ℕ} {G : Subgroup (Perm (Fin n))} {gS gA : List (Perm (Fin n))}
    (hfam : FamQData G gS gA) : ModelDecomp gS gA := by
  obtain ⟨d, ε, hd, hε, ι, hG, hgenS, hgenA⟩ := hfam
  exact modelDecomp_one hgenS hgenA

/-- **Family (P)**: the recognition output is the `transvList`/`gensA` pair, and the concrete
list-level theorem applies. -/
theorem modelDecomp_P {f : ℤ[X]} [NeZero f.natDegree] {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {O : GOracle} (hO : Level0Spec O) (hPSL : PSLTransNoncollinear) (hOQ : OuterQuotientSpec)
    (hg : GoodInput f a ℓ) {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamPData (GalLab f ℓ) gS gA) : ModelDecomp gS gA := by
  obtain ⟨p, e, d, hp, he, hd, ψ, hS, hA, hgenS, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  have hout : OrbitOK (GalLab f ℓ) ((setOrbP f a 3).run O) := by
    have h := setOrb_spec hO hg 3
    exact ⟨h.1, h.2.2⟩
  have hrec : recogLocal f.natDegree ((setOrbP f a 3).run O) ((tupleOrbP f a 3).run O)
      ((tupleOrbP f a 4).run O) = some (gS, gA) := by
    simpa [recogMain, Geometry.recogProg_run] using hrun
  obtain ⟨k, hk, hrunP, -, -⟩ := recogLocal_P_exact hPSL hOQ hout p he hd ψ hS hA
  subst hk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrunP.symm.trans hrec))
  have hψ : IsLineIso (LR (lineB ((setOrbP f a 3).run O))) OnLine ψ := by
    rw [LR_lineB hout]
    exact isLineIso_P hPSL (by omega) ψ hS hA
  obtain ⟨σ, ι, D, -, -⟩ := exists_pdata (K := GaloisField p e)
    (Lb := lineB ((setOrbP f a 3).run O)) (F := gFrame (lineB ((setOrbP f a 3).run O)) k)
    ψ hψ (isFrame_greedy _ hψ) (thirdPts_yfC _ hψ)
  exact modelDecompP_concrete D p

/-- **Family (L)**: the recognition output is the `gensSA`/`gensAA` pair, and the concrete
list-level theorem applies. -/
theorem modelDecomp_L {f : ℤ[X]} [NeZero f.natDegree] {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {O : GOracle} (hO : Level0Spec O) (hSL : SLTransIndepPairs) (hOQ : OuterQuotientSpec)
    (hg : GoodInput f a ℓ) {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamLData (GalLab f ℓ) gS gA) : ModelDecomp gS gA := by
  obtain ⟨p, e, a₀, hp, he, ha, hK, ι, hS, hA, hgenS, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  have hout : OrbitOK (GalLab f ℓ) ((setOrbP f a 3).run O) := by
    have h := setOrb_spec hO hg 3
    exact ⟨h.1, h.2.2⟩
  have hrec : recogLocal f.natDegree ((setOrbP f a 3).run O) ((tupleOrbP f a 3).run O)
      ((tupleOrbP f a 4).run O) = some (gS, gA) := by
    simpa [recogMain, Geometry.recogProg_run] using hrun
  obtain ⟨k, hk, hrunL, -, -⟩ := recogLocal_L_exact hSL hOQ hout p he ha hK ι hS hA
  subst hk
  have h3 : ∃ μ : GaloisField p e, μ ≠ 0 ∧ μ ≠ 1 := exists_three_of_card hK
  -- in the (L) branch the (Y) test rejects every candidate
  have hnone : foundT ((setOrbP f a 3).run O) k (dflt : Fin f.natDegree) = none := by
    unfold foundT
    rw [List.find?_eq_none]
    intro T hT
    have hrej := compL_reject hSL hout (k := k) (by omega : 1 ≤ k) h3 ι hS hA
      (bs := sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
        (dflt : Fin f.natDegree))
      (heads_card hout hT)
    unfold passY
    cases hi : indepB (lineB ((setOrbP f a 3).run O))
        (sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
          (dflt : Fin f.natDegree)) (k + 2)
    · simp
    · simp [hrej hi]
  have haff : affGens ((setOrbP f a 3).run O) k (dflt : Fin f.natDegree) =
      (gensSA (lineB ((setOrbP f a 3).run O)) (gseq (lineB ((setOrbP f a 3).run O))) (k := k),
        gensAA (lineB ((setOrbP f a 3).run O)) (gseq (lineB ((setOrbP f a 3).run O))) (k := k)) := by
    unfold affGens
    rw [hnone]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrunL.symm.trans hrec))
  simp only [hnone]
  -- the affine coordinate data of the computed table
  have hι : IsLineIso (LR (lineB ((setOrbP f a 3).run O)))
      (AffOnLine (K := GaloisField p e)) ι := by
    rw [LR_lineB hout]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_L hSL (by omega : 3 ≤ k + 2) ι hS hA hxy hxz hyz
  obtain ⟨σ, ιp, D, ρ, α, hα, hco, h0, hax⟩ :=
    exists_adata (lineB ((setOrbP f a 3).run O)) (gseq (lineB ((setOrbP f a 3).run O)))
      (K := GaloisField p e) (k := k) (ι := ι) h3 hι
      (gseq_aff_indep (lineB ((setOrbP f a 3).run O)) h3 hι (k + 2) le_rfl)
  have hκ : ∀ x, ((ι.trans α).trans (vmap ρ (k + 2))) x =
      sva σ (acoord (lineB ((setOrbP f a 3).run O))
        (gseq (lineB ((setOrbP f a 3).run O))) x) := fun x => (hco x).symm
  exact modelDecompL_concrete D hκ p

/-- **Family (Y)**: if `|K| = 2` the two lists generate the same group, otherwise the recognition
output is the `gensSY`/`gensAY` pair of the passing candidate and the concrete list-level theorem
applies. -/
theorem modelDecomp_Y {f : ℤ[X]} [NeZero f.natDegree] {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {O : GOracle} (hO : Level0Spec O) (hSp : SpTransPairs)
    (hSG : SymplecticTransvectionsGenerate) (hg : GoodInput f a ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamYData (GalLab f ℓ) gS gA) : ModelDecomp gS gA := by
  obtain ⟨p, e, m, hp, he, hm, hK3, B, hBa, hBn, ι, hS, hA, hgenS, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hout : OrbitOK (GalLab f ℓ) ((setOrbP f a 3).run O) := by
    have h := setOrb_spec hO hg 3
    exact ⟨h.1, h.2.2⟩
  have hrec : recogLocal f.natDegree ((setOrbP f a 3).run O) ((tupleOrbP f a 3).run O)
      ((tupleOrbP f a 4).run O) = some (gS, gA) := by
    simpa [recogMain, Geometry.recogProg_run] using hrun
  by_cases hq2 : Nat.card (GaloisField p e) = 2
  · -- the two-recognition branch: both lists generate the same group
    have hAG : AGammaSp (GaloisField p e) B = ASp (GaloisField p e) B :=
      AGammaSp_eq_ASp_two hq2 B
    refine modelDecomp_one (G := tr ι.symm (ASp (GaloisField p e) B)) hgenS ?_
    rw [hgenA, hAG]
  · -- the `q ≥ 3` branch
    have hK : 3 ≤ Nat.card (GaloisField p e) := by
      have h2 : 2 ≤ Nat.card (GaloisField p e) := Finite.one_lt_card
      omega
    have h3 : ∃ μ : GaloisField p e, μ ≠ 0 ∧ μ ≠ 1 := exists_three_of_card hK
    obtain ⟨k, hk, hrunY, -, -⟩ := recogLocal_Y3_exact hSp hSG hout p hm hK hBa hBn ι hS hA
    subst hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrunY.symm.trans hrec))
    -- a passing candidate exists, and the chosen one is `some T`
    have hfound : ∃ T, foundT ((setOrbP f a 3).run O) k (dflt : Fin f.natDegree) = some T := by
      obtain ⟨T₀, hT₀, hc1, hi1, hck1⟩ := compY_complete hSp hout (by omega : 2 ≤ k) h3 hBa hBn
        ι hS hA (dflt : Fin f.natDegree)
      have hpass : passY ((setOrbP f a 3).run O) k (dflt : Fin f.natDegree) T₀ = true := by
        unfold passY
        simp [hi1, hck1]
      unfold foundT
      rcases hf : (List.filterMap List.head? ((setOrbP f a 3).run O)).find?
          (passY ((setOrbP f a 3).run O) k (dflt : Fin f.natDegree)) with _ | T
      · exfalso
        exact (List.find?_eq_none.1 hf) T₀ hT₀ (by simp [hpass])
      · exact ⟨T, rfl⟩
    obtain ⟨T, hT⟩ := hfound
    have hmem : T ∈ List.filterMap List.head? ((setOrbP f a 3).run O) :=
      List.mem_of_find?_eq_some hT
    have hp0 : passY ((setOrbP f a 3).run O) k (dflt : Fin f.natDegree) T = true :=
      List.find?_some hT
    unfold passY at hp0
    rw [Bool.and_eq_true] at hp0
    obtain ⟨hind, hchk⟩ := hp0
    -- the affine lists of the chosen candidate
    simp only [hT]
    -- the coordinate package of the passing candidate
    have hψ : IsLineIso (LR (lineB ((setOrbP f a 3).run O))) (AffOnLine (K := GaloisField p e)) ι := by
      rw [LR_lineB hout]
      exact isLineIso_aff ι fun x y z hxy hxz hyz =>
        cstar_iff_Y hSp (by omega : 4 ≤ k + 2) hBa hBn ι hS hA hxy hxz hyz
    have hw := seq_aff_indep (lineB ((setOrbP f a 3).run O)) h3 hψ
      (sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
        (dflt : Fin f.natDegree))
      ((indepB_iff _ _ _).1 hind) (k + 2) le_rfl
    obtain ⟨P⟩ := exists_coordPack (lineB ((setOrbP f a 3).run O))
      (sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
        (dflt : Fin f.natDegree)) h3 hψ hw
    obtain ⟨-, hnz, hzr⟩ := checkG_unpack hchk
    -- the `β`-hypotheses of the concrete theorem
    have hβ : ∀ i, Bse (Lb := lineB ((setOrbP f a 3).run O))
        (bs := sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
          (dflt : Fin f.natDegree)) (k := k)
        (gramB (lineB ((setOrbP f a 3).run O))
          (sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
            (dflt : Fin f.natDegree)) (k := k) ((setOrbP f a 3).run O) T i) :=
      gramB_base0 P.D ((setOrbP f a 3).run O) T
    have hβn : ∀ i, Bse (Lb := lineB ((setOrbP f a 3).run O))
        (bs := sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
          (dflt : Fin f.natDegree)) (k := k)
        (gramN (lineB ((setOrbP f a 3).run O))
          (sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
            (dflt : Fin f.natDegree)) (k := k) ((setOrbP f a 3).run O) T i) :=
      gramN_base0 P.D ((setOrbP f a 3).run O) T
    have hneg : ∀ i, i < (k + 2) / 2 →
        P.σ (gramN (lineB ((setOrbP f a 3).run O))
          (sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
            (dflt : Fin f.natDegree)) (k := k) ((setOrbP f a 3).run O) T i) =
        - P.σ (gramB (lineB ((setOrbP f a 3).run O))
          (sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
            (dflt : Fin f.natDegree)) (k := k) ((setOrbP f a 3).run O) T i) :=
      fun i _ => gramN_neg P.D ((setOrbP f a 3).run O) T i
    have hβ0 : ∀ i, i < (k + 2) / 2 →
        P.σ (gramB (lineB ((setOrbP f a 3).run O))
          (sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
            (dflt : Fin f.natDegree)) (k := k) ((setOrbP f a 3).run O) T i) ≠ 0 :=
      fun i hi h0 => hnz i hi (P.D.inj _ _
        (gramB_base0 P.D ((setOrbP f a 3).run O) T i) (zP_base P.D)
        (by rw [h0, σ_zP P.D]))
    have hmeven : (k + 2) % 2 = 0 := by
      have := even_finrank hBa hBn
      rwa [Module.finrank_fin_fun] at this
    have hκ : ∀ x, kvE P x = sva P.σ (acoord (lineB ((setOrbP f a 3).run O))
        (sseq (zrB ((setOrbP f a 3).run O) T (dflt : Fin f.natDegree))
          (dflt : Fin f.natDegree)) x) := fun x => rfl
    exact modelDecompY_concrete P.D hβ hβn hneg hβ0 hmeven hκ hSG p

end GaloisGroups.E2E.OuterSubs

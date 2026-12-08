import GaloisGroups.E2E.Primitive.Main.Common
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Preds
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassGeom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSpPOmega
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Algebra

/-!
# Layer 3 Coverage of the Primitive Dispatch (`Main.Coverage`)

The branch predicates of the full dispatch table, and the part of the coverage theorem that the
published-literature structures `Literature` and `PrimitiveLiterature` prove.

* `coverageTable`: the entries of `qrhFreeEntries` together with the QRH branches (`G3`, `G4`,
  `F2.L`, `F3.cl`), the `2`-transitive branch (Theorem A4), the types `HS`, `TW`, `HC`, `CD`,
  Cameron groups, the `PA` groups with an `F1` component, and the bounded `PSp`/`PΩ` branch.
* `CoverageDomain f ℓ`: some entry of `coverageTable` holds for `GalLab f ℓ`.
* `coverage_or_residual`: every primitive `GalLab f ℓ` lies in `CoverageDomain` or in
  `UncoveredPrimitive`, an explicit class of large non-Cameron groups of type `HA`, `PA` or
  standard `AS` that no entry of the table contains.
-/

namespace GaloisGroups.E2E.Primitive.Main

open Polynomial MulAction Equiv
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive

/-! ### The table -/

/-- The entries of the full dispatch table that are not already in `qrhFreeEntries`. -/
def coverageExtraEntries : List (∀ f : ℤ[X], Labelling f → Prop) :=
  [ fun f ℓ => IsHSType (GalLab f ℓ),
    fun f ℓ => IsTWType (GalLab f ℓ),
    fun f ℓ => IsHCType (GalLab f ℓ),
    fun f ℓ => IsCDType (GalLab f ℓ),
    fun f ℓ => IsCameronGroup (GalLab f ℓ),
    fun f ℓ => PhaseB_PA_Cameron_F1.IsPAF1Comp f ℓ,
    fun f _ => IsKTransitiveGal f 2,
    fun f ℓ => IsG3Flag f ℓ,
    fun f ℓ => IsF2P_G4_ComplexPoly f.natDegree (GalLab f ℓ),
    fun f ℓ => IsF2LKSpaceNormal f ℓ,
    fun f ℓ => IsF2LKSpaceComplexPoly f ℓ,
    fun f ℓ => PhaseC_HA.IsF3ClB1Gal f ℓ,
    fun f ℓ => PhaseC_HA.IsF3ClBGe2Gal f ℓ,
    fun f ℓ => PhaseB_PA_Classical.IsPAClassicalPSpPOmegaBounded f ℓ ]

/-- The branch predicates of the full table. -/
def coverageTable : List (∀ f : ℤ[X], Labelling f → Prop) :=
  qrhFreeEntries.map Prod.fst ++ coverageExtraEntries

/-- The primitive domain covered by the full table. -/
def CoverageDomain (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ P ∈ coverageTable, P f ℓ

theorem cov_of_qrhFree {f : ℤ[X]} {ℓ : Labelling f} (h : QRHFreeDomain f ℓ) :
    CoverageDomain f ℓ := by
  obtain ⟨e, he, hP⟩ := h
  exact ⟨e.1, List.mem_append_left _ (List.mem_map_of_mem he), hP⟩

theorem cov_of_extra {f : ℤ[X]} {ℓ : Labelling f} {P : ∀ f : ℤ[X], Labelling f → Prop}
    (hP : P ∈ coverageExtraEntries) (h : P f ℓ) : CoverageDomain f ℓ :=
  ⟨P, List.mem_append_right _ hP, h⟩

theorem cov_of_frontEnd {f : ℤ[X]} {ℓ : Labelling f} (h : FrontEndCovered f ℓ) :
    CoverageDomain f ℓ :=
  cov_of_qrhFree ⟨(FrontEndCovered, frontEndP), by simp [qrhFreeEntries], h⟩

theorem cov_of_cameron {f : ℤ[X]} {ℓ : Labelling f} (h : IsCameronGroup (GalLab f ℓ)) :
    CoverageDomain f ℓ :=
  cov_of_extra (P := fun f ℓ => IsCameronGroup (GalLab f ℓ)) (by simp [coverageExtraEntries]) h

theorem cov_of_twoTrans {f : ℤ[X]} {ℓ : Labelling f} (h : IsKTransitiveGal f 2) :
    CoverageDomain f ℓ :=
  cov_of_extra (P := fun f _ => IsKTransitiveGal f 2) (by simp [coverageExtraEntries]) h

theorem cov_of_TW {f : ℤ[X]} {ℓ : Labelling f} (h : IsTWType (GalLab f ℓ)) :
    CoverageDomain f ℓ :=
  cov_of_extra (P := fun f ℓ => IsTWType (GalLab f ℓ)) (by simp [coverageExtraEntries]) h

theorem cov_of_HC {f : ℤ[X]} {ℓ : Labelling f} (h : IsHCType (GalLab f ℓ)) :
    CoverageDomain f ℓ :=
  cov_of_extra (P := fun f ℓ => IsHCType (GalLab f ℓ)) (by simp [coverageExtraEntries]) h

theorem cov_of_CD {f : ℤ[X]} {ℓ : Labelling f} (h : IsCDType (GalLab f ℓ)) :
    CoverageDomain f ℓ :=
  cov_of_extra (P := fun f ℓ => IsCDType (GalLab f ℓ)) (by simp [coverageExtraEntries]) h

theorem cov_of_SD {f : ℤ[X]} {ℓ : Labelling f} (h : IsSDType (GalLab f ℓ)) :
    CoverageDomain f ℓ :=
  cov_of_qrhFree ⟨(fun f ℓ => IsSDType (GalLab f ℓ), phaseASDProg), by simp [qrhFreeEntries], h⟩

theorem cov_of_F3ClB1 {f : ℤ[X]} {ℓ : Labelling f} (h : PhaseC_HA.IsF3ClB1Gal f ℓ) :
    CoverageDomain f ℓ :=
  cov_of_extra (P := fun f ℓ => PhaseC_HA.IsF3ClB1Gal f ℓ) (by simp [coverageExtraEntries]) h

theorem cov_of_F3ClBGe2 {f : ℤ[X]} {ℓ : Labelling f} (h : PhaseC_HA.IsF3ClBGe2Gal f ℓ) :
    CoverageDomain f ℓ :=
  cov_of_extra (P := fun f ℓ => PhaseC_HA.IsF3ClBGe2Gal f ℓ) (by simp [coverageExtraEntries]) h

theorem cov_of_F3AltB1 {f : ℤ[X]} {ℓ : Labelling f} (hA : IsAffineType (GalLab f ℓ))
    (h : PhaseC_HA.IsF3AltGalB1 f ℓ) : CoverageDomain f ℓ :=
  cov_of_qrhFree ⟨(fun f ℓ => IsAffineType (GalLab f ℓ) ∧ PhaseC_HA.IsF3AltGalB1 f ℓ,
    PhaseC_HA.f3AltB1P frontEndP), by simp [qrhFreeEntries], hA, h⟩

theorem cov_of_F3AltBGe2 {f : ℤ[X]} {ℓ : Labelling f} (hA : IsAffineType (GalLab f ℓ))
    (h : PhaseC_HA.IsF3AltGalBGe2 f ℓ) : CoverageDomain f ℓ :=
  cov_of_qrhFree ⟨(fun f ℓ => IsAffineType (GalLab f ℓ) ∧ PhaseC_HA.IsF3AltGalBGe2 f ℓ,
    PhaseC_HA.f3AltBGe2P frontEndP), by simp [qrhFreeEntries], hA, h⟩

theorem cov_of_PAF1 {f : ℤ[X]} {ℓ : Labelling f} (h : PhaseB_PA_Cameron_F1.IsPAF1Comp f ℓ) :
    CoverageDomain f ℓ :=
  cov_of_extra (P := fun f ℓ => PhaseB_PA_Cameron_F1.IsPAF1Comp f ℓ)
    (by simp [coverageExtraEntries]) h

theorem cov_of_PABounded {f : ℤ[X]} {ℓ : Labelling f} (hPA : IsPAType (GalLab f ℓ))
    (h : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 10) : CoverageDomain f ℓ :=
  cov_of_qrhFree ⟨(fun f ℓ => IsPAType (GalLab f ℓ) ∧ Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 10,
    PhaseB_PA_Classical.paPSLPSUBoundedProg), by simp [qrhFreeEntries], hPA, h⟩

theorem cov_of_F1AS {f : ℤ[X]} {ℓ : Labelling f} (hAS : IsAlmostSimple (GalLab f ℓ))
    (h : IsF1PartitionAS (GalLab f ℓ)) : CoverageDomain f ℓ :=
  cov_of_qrhFree ⟨(fun f ℓ => IsAlmostSimple (GalLab f ℓ) ∧ IsF1PartitionAS (GalLab f ℓ),
    f1BranchP), by simp [qrhFreeEntries], hAS, h⟩

theorem cov_of_G5 {f : ℤ[X]} {ℓ : Labelling f} (hAS : IsAlmostSimple (GalLab f ℓ))
    (h : IsF2Q_G5 (GalLab f ℓ)) : CoverageDomain f ℓ :=
  cov_of_qrhFree ⟨(fun f ℓ => IsAlmostSimple (GalLab f ℓ) ∧ IsF2Q_G5 (GalLab f ℓ),
    f2Q_G5BranchP), by simp [qrhFreeEntries], hAS, h⟩

theorem cov_of_F2L {f : ℤ[X]} {ℓ : Labelling f} (h : IsF2LKSpaceComplexPoly f ℓ) :
    CoverageDomain f ℓ :=
  cov_of_extra (P := fun f ℓ => IsF2LKSpaceComplexPoly f ℓ) (by simp [coverageExtraEntries]) h

theorem cov_of_G3 {f : ℤ[X]} {ℓ : Labelling f} (h : IsG3Flag f ℓ) : CoverageDomain f ℓ :=
  cov_of_extra (P := fun f ℓ => IsG3Flag f ℓ) (by simp [coverageExtraEntries]) h

theorem cov_of_G4 {f : ℤ[X]} {ℓ : Labelling f}
    (h : IsF2P_G4_ComplexPoly f.natDegree (GalLab f ℓ)) : CoverageDomain f ℓ :=
  cov_of_extra (P := fun f ℓ => IsF2P_G4_ComplexPoly f.natDegree (GalLab f ℓ))
    (by simp [coverageExtraEntries]) h

/-! ### Order reduction from Maróti's theorem -/

theorem card_le_pow_log_succ_of_maroti {n : ℕ} {G : Subgroup (Perm (Fin n))}
    (h : Nat.card G ≤ Fintype.card (Fin n) *
      ∏ i ∈ Finset.range (Nat.log 2 (Fintype.card (Fin n))), (Fintype.card (Fin n) - 2 ^ i)) :
    Nat.card G ≤ n ^ (Nat.log 2 n + 1) := by
  rw [Fintype.card_fin] at h
  have hprod : ∏ i ∈ Finset.range (Nat.log 2 n), (n - 2 ^ i) ≤ n ^ Nat.log 2 n := by
    calc ∏ i ∈ Finset.range (Nat.log 2 n), (n - 2 ^ i)
        ≤ n ^ (Finset.range (Nat.log 2 n)).card :=
          Finset.prod_le_pow_card _ _ _ (fun i _ => Nat.sub_le _ _)
      _ = n ^ Nat.log 2 n := by rw [Finset.card_range]
  calc Nat.card G ≤ n * ∏ i ∈ Finset.range (Nat.log 2 n), (n - 2 ^ i) := h
    _ ≤ n * n ^ Nat.log 2 n := Nat.mul_le_mul_left _ hprod
    _ = n ^ (Nat.log 2 n + 1) := by rw [pow_succ']

theorem card_le_pow_eight_of_lt_256 {n : ℕ} {G : Subgroup (Perm (Fin n))} (hn0 : 0 < n)
    (h256 : n < 256) (h : Nat.card G ≤ n ^ (Nat.log 2 n + 1)) : Nat.card G ≤ n ^ 8 := by
  have hlog : Nat.log 2 n < 8 := Nat.log_lt_of_lt_pow hn0.ne' (by omega)
  exact h.trans (Nat.pow_le_pow_right hn0 (by omega))

/-! ### The residual classes -/

/-- Large affine groups outside `F3.cl` and `F3.alt` and not `2`-transitive. -/
def ResidualHA (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsAffineType (GalLab f ℓ) ∧ ¬ PhaseC_HA.IsF3ClB1Gal f ℓ ∧ ¬ PhaseC_HA.IsF3ClBGe2Gal f ℓ ∧
    ¬ PhaseC_HA.IsF3AltGalB1 f ℓ ∧ ¬ PhaseC_HA.IsF3AltGalBGe2 f ℓ

/-- Large product-action groups without an `F1` component. -/
def ResidualPA (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsPAType (GalLab f ℓ) ∧ f.natDegree ^ 10 < Nat.card (GalLab f ℓ) ∧
    ¬ PhaseB_PA_Cameron_F1.IsPAF1Comp f ℓ

/-- Standard almost simple groups outside `F1`, `F2.L`, `G3`, `G4`, `G5`. -/
def ResidualAS (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsAlmostSimple (GalLab f ℓ) ∧ IsStandardAS (GalLab f ℓ) ∧
    ¬ IsF1PartitionAS (GalLab f ℓ) ∧ ¬ IsF2Q_G5 (GalLab f ℓ) ∧
    ¬ IsF2LKSpaceComplexPoly f ℓ ∧ ¬ IsG3Flag f ℓ ∧
    ¬ IsF2P_G4_ComplexPoly f.natDegree (GalLab f ℓ)

/-- The primitive groups of degree `n ≥ 256` and order in `(n^8, n^(⌊log₂ n⌋ + 1)]` that are neither
giants, Cameron groups, `2`- nor `3`-transitive, and that lie in no entry of `coverageTable`; each is
of type `HA`, `PA` or standard `AS`. -/
def UncoveredPrimitive (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  256 ≤ f.natDegree ∧ f.natDegree ^ 8 < Nat.card (GalLab f ℓ) ∧
    Nat.card (GalLab f ℓ) ≤ f.natDegree ^ (Nat.log 2 f.natDegree + 1) ∧
    ¬ IsGiant (GalLab f ℓ) ∧ ¬ IsCameronGroup (GalLab f ℓ) ∧
    ¬ IsKTransitiveGal f 2 ∧ ¬ IsKTransitiveGal f 3 ∧
    (ResidualHA f ℓ ∨ ResidualPA f ℓ ∨ ResidualAS f ℓ)

/-- A good input has positive degree. -/
theorem one_le_natDegree_of_goodInput {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) : 1 ≤ f.natDegree := by
  have hirr := irreducible_map_rat hg.1.isPrimitive hg.2.1
  have hpos := hirr.natDegree_pos
  have hdeg : (fQ f).natDegree = f.natDegree := hg.1.natDegree_map (Int.castRingHom ℚ)
  rw [hdeg] at hpos
  omega

/-! ### Coverage up to the residual classes -/

/-- **Structure of the uncovered set.** Under `Literature` and `PrimitiveLiterature`, a primitive
labelled Galois group of degree `≥ 1` that satisfies no branch predicate of `coverageTable` lies in
the explicit class `UncoveredPrimitive`. -/
theorem uncovered_of_not_coverage (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} (ℓ : Labelling f) (hprim : IsPrimitiveGal f) (hn : 1 ≤ f.natDegree)
    (hc : ¬ CoverageDomain f ℓ) : UncoveredPrimitive f ℓ := by
  classical
  have hpp : IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) := (isPrimitiveGal_iff ℓ).1 hprim
  have h25 : 25 ≤ f.natDegree := by
    by_contra h
    exact hc (cov_of_frontEnd (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  have hnotGiant : ¬ IsGiant (GalLab f ℓ) := fun h => hc (cov_of_frontEnd (Or.inr (Or.inl h)))
  have hnotCam : ¬ IsCameronGroup (GalLab f ℓ) := fun h => hc (cov_of_cameron h)
  have hn8 : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by
    by_contra h
    exact hc (cov_of_frontEnd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (not_lt.1 h)))))))
  have h3 : ¬ IsKTransitiveGal f 3 := fun h =>
    hc (cov_of_frontEnd (Or.inr (Or.inr (Or.inl h))))
  have h2 : ¬ IsKTransitiveGal f 2 := fun h => hc (cov_of_twoTrans h)
  have hbound : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ (Nat.log 2 f.natDegree + 1) := by
    rcases hLit.maroti (Fin f.natDegree) (GalLab f ℓ) hpp with hg | hcam | hmat | hbound
    · exact absurd hg hnotGiant
    · exact absurd hcam hnotCam
    · rw [Fintype.card_fin] at hmat
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmat
      omega
    · exact card_le_pow_log_succ_of_maroti hbound
  have h256 : 256 ≤ f.natDegree := by
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (card_le_pow_eight_of_lt_256 (by omega) hlt hbound) (not_le.2 hn8)
  refine ⟨h256, hn8, hbound, hnotGiant, hnotCam, h2, h3, ?_⟩
  rcases hPrimLit.onanScott (Fin f.natDegree) (GalLab f ℓ)
      (by rw [Fintype.card_fin]; omega) hpp with
    hHA | hHS | hHC | hSD | hCD | hTW | hPA | hAS
  · exact Or.inl ⟨hHA, fun h => hc (cov_of_F3ClB1 h), fun h => hc (cov_of_F3ClBGe2 h),
      fun h => hc (cov_of_F3AltB1 hHA h), fun h => hc (cov_of_F3AltBGe2 hHA h)⟩
  · exact absurd (cov_of_frontEnd (Or.inl hHS)) hc
  · exact absurd (cov_of_HC hHC) hc
  · exact absurd (cov_of_SD hSD) hc
  · exact absurd (cov_of_CD hCD) hc
  · exact absurd (cov_of_TW hTW) hc
  · refine Or.inr (Or.inl ⟨hPA, ?_, fun h => hc (cov_of_PAF1 h)⟩)
    by_contra h
    exact hc (cov_of_PABounded hPA (not_lt.1 h))
  · have hstd : IsStandardAS (GalLab f ℓ) := by
      by_contra h
      exact hc (cov_of_frontEnd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hAS, h⟩))))))
    exact Or.inr (Or.inr ⟨hAS, hstd, fun h => hc (cov_of_F1AS hAS h),
      fun h => hc (cov_of_G5 hAS h), fun h => hc (cov_of_F2L h), fun h => hc (cov_of_G3 h),
      fun h => hc (cov_of_G4 h)⟩)

/-- **Coverage of the primitive dispatch up to `UncoveredPrimitive`.** Every primitive labelled
Galois group of degree `≥ 1` satisfies a branch predicate of `coverageTable`, or lies in the explicit
class `UncoveredPrimitive` and in no entry of the table. -/
theorem coverage_or_residual (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} (ℓ : Labelling f) (hprim : IsPrimitiveGal f) (hn : 1 ≤ f.natDegree) :
    CoverageDomain f ℓ ∨ (¬ CoverageDomain f ℓ ∧ UncoveredPrimitive f ℓ) := by
  by_cases hc : CoverageDomain f ℓ
  · exact Or.inl hc
  · exact Or.inr ⟨hc, uncovered_of_not_coverage hLit hPrimLit ℓ hprim hn hc⟩

/-- **List form of the coverage statement.** For every primitive labelled group of degree `≥ 1`,
some entry of `coverageTable` holds, or the group lies in `UncoveredPrimitive`. -/
theorem coverage_list_or_residual (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} (ℓ : Labelling f) (hprim : IsPrimitiveGal f) (hn : 1 ≤ f.natDegree) :
    (∃ P ∈ coverageTable, P f ℓ) ∨ UncoveredPrimitive f ℓ :=
  (coverage_or_residual hLit hPrimLit ℓ hprim hn).imp id And.right

/-- The form used by `hcover` of the dispatch wrappers: a primitive `GoodInput` is covered by the
table or lies in `UncoveredPrimitive`. -/
theorem coverage_of_goodInput (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {g : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling g} (hg : GoodInput g a ℓ)
    (hprim : IsPrimitiveGal g) :
    (∃ P ∈ coverageTable, P g ℓ) ∨ UncoveredPrimitive g ℓ :=
  coverage_list_or_residual hLit hPrimLit ℓ hprim (one_le_natDegree_of_goodInput hg)

/-- Every primitive labelled group of degree `< 256` lies in the table. -/
theorem coverage_of_natDegree_lt_256 (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} (ℓ : Labelling f) (hprim : IsPrimitiveGal f) (hn : 1 ≤ f.natDegree)
    (h256 : f.natDegree < 256) : CoverageDomain f ℓ := by
  rcases coverage_or_residual hLit hPrimLit ℓ hprim hn with h | ⟨-, hU⟩
  · exact h
  · exact absurd hU.1 (not_le.2 h256)

end GaloisGroups.E2E.Primitive.Main

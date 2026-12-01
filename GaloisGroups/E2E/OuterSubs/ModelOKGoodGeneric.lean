import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.SpecGood
import GaloisGroups.E2E.OuterSubs.ModelOKGeneric

/-!
# `ModelOKGood` from the common recognition data

The `ModelOKGeneric.modelOK_of_data` assembly with the coordinatization clause replaced by the
`p ∉ S` clause of `ModelOKGood`. The recognition clauses, the `ψ`-conditions of the found model and
the group data are unchanged; the family-specific input is still only the element-order bound on
`A = ⟨gA⟩`, plus the finite set `S` and the coordinatization clause guarded by `p ∉ S`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry
  GaloisGroups.E2E.Core

variable {n : ℕ}

theorem conjSub_one'' (H : Subgroup (Perm (Fin n))) : conjSub 1 H = H := by
  ext x
  simp [conjSub]

/-- **`ModelOKGood` from the recognition run and the order bound.** -/
theorem modelOK_of_data_good {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    {M : OuterModel f.natDegree} (hM : findModel gS gA = some M)
    (hord : ∀ x ∈ Subgroup.closure {g | g ∈ gA}, orderOf x ≤ f.natDegree ^ 2)
    {S : Finset ℕ}
    (hco : ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a M p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA}) :
    (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S := by
  classical
  have hMrun : (modelMain f a).run O = some M := by
    simp [modelMain, Prog.run_bind, hrun, hM, modelOf]
  obtain ⟨z1, z0, hz1, hz0, hnorm, hgen, heM, hMeq⟩ := findModel_spec hM
  have hMs : M.sGens = gS := by rw [hMeq]
  have hcl := (isRecognitionAlg_recogMain hSG O hO).1 lit f a ℓ hg
  obtain ⟨hSGle, hSnormG, hGA, hSnorm, hder, hidx⟩ := hcl.2 gS gA hrun h45
  have hSleA : ∀ s, s ∈ gS → memGenP gA s = true := by
    intro s hs
    exact memGenP_iff.2 (hGA (hSGle (Subgroup.subset_closure hs)))
  have hpsi := findModel_psi_spec hM hSleA hSnorm
  refine ⟨hMrun, ?_⟩
  refine ⟨Subgroup.closure {g | g ∈ gA}, 1, hpsi.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMs]
    exact hSGle.trans hGA
  · intro g hg s hs
    rw [hMs] at hs ⊢
    haveI := hSnorm
    exact conj_mem_of_normal (S := genGroup gS) (A := genGroup gA)
      (hSGle.trans hGA) hg hs
  · intro x hx y hy
    exact hpsi.2.1 x (memGenP_iff.2 hx) y (memGenP_iff.2 hy)
  · intro s hs
    rw [hMs] at hs
    exact hpsi.2.2.1 s (memGenP_iff.2 hs)
  · rw [hMs]
    obtain ⟨z, hz, hz0, hker⟩ := hpsi.2.2.2
    refine ⟨z, memGenP_iff.1 hz, hz0, ?_⟩
    intro x hx hx0
    obtain ⟨j, hj⟩ := hker x (memGenP_iff.2 hx) hx0
    exact ⟨j, memGenP_iff.1 hj⟩
  · intro x hx
    exact hord x hx
  · rw [hMs]
    exact hidx
  · rw [hMs, conjSub_one'']
    exact hSGle
  · rw [conjSub_one'']
    exact hGA
  · exact hco

end GaloisGroups.E2E.OuterSubs

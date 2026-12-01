import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.ModelDecomp
import GaloisGroups.E2E.OuterSubs.RecognitionFamily
import GaloisGroups.E2E.OuterSubs.OrderBounds
import GaloisGroups.E2E.NumberTheoryProg.P49Res2
import GaloisGroups.E2E.NumberTheoryProg.P49Spec

/-!
# `ModelOK` for family (P)
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

theorem conjSub_one {n : ℕ} (H : Subgroup (Perm (Fin n))) : conjSub 1 H = H := by
  ext x
  simp [conjSub]

/-- **`ModelOK` for family (P)**, from the recognition run, the family data, the decomposition and
the coordinatization clause. -/
theorem modelOK_P {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamPData (GalLab f ℓ) gS gA)
    (hdec : ModelDecomp gS gA)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOK f ℓ M (fun p m R => (coordMain f a M p m R).run O) := by
  classical
  obtain ⟨M, hM⟩ := findModel_exists_of_decomp hdec
  have hMo : modelOf gS gA = M := by
    unfold modelOf
    rw [hM]
    rfl
  have hMrun : (modelMain f a).run O = some M := by
    simp [modelMain, Prog.run_bind, hrun, hM, modelOf]
  obtain ⟨z1, z0, hz1, hz0, hnorm, hgen, heM, hMeq⟩ := findModel_spec hM
  have hMs : M.sGens = gS := by rw [hMeq]
  -- recognition clauses
  have hcl := (isRecognitionAlg_recogMain hSG O hO).1 lit f a ℓ hg
  obtain ⟨hSGle, hSnormG, hGA, hSnorm, hder, hidx⟩ := hcl.2 gS gA hrun h45
  have hSleA : ∀ s, s ∈ gS → memGenP gA s = true := by
    intro s hs
    exact memGenP_iff.2 (hGA (hSGle (Subgroup.subset_closure hs)))
  -- family data
  obtain ⟨p, e, d, hp, he, hd, ψ, hPSL, hPΓL, hgenS, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  -- ψ conditions
  have hpsi := findModel_psi_spec hM hSleA hSnorm
  -- order bound
  have hord : ∀ x ∈ Subgroup.closure {g | g ∈ gA}, orderOf x ≤ f.natDegree ^ 2 := by
    intro x hx
    have hx' : x ∈ genGroup gA := hx
    rw [hgenA] at hx'
    exact orderOf_mem_tr_PGammaL_le he hd ψ hx'
  refine ⟨M, hMrun, ?_⟩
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
  · rw [hMs, conjSub_one]
    exact hSGle
  · rw [conjSub_one]
    exact hGA
  · intro p' _ hp'd m R hR
    have h := hco p' hp'd m R hR
    rw [hMo] at h
    exact h

end GaloisGroups.E2E.OuterSubs

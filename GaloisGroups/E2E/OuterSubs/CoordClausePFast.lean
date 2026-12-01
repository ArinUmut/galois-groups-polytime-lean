import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.CoordGoodP2
import GaloisGroups.E2E.OuterSubs.ResidueLineIso
import GaloisGroups.E2E.OuterSubs.ResidueFacts
import GaloisGroups.E2E.OuterSubs.CoordRun
import GaloisGroups.E2E.OuterSubs.RecognitionFamily
import GaloisGroups.E2E.Geometry.DispatchCorrect1
import GaloisGroups.E2E.Geometry.CompP6
import GaloisGroups.E2E.NumberTheory.FrobLab
import GaloisGroups.E2E.NumberTheoryProg.P49Read
import GaloisGroups.E2E.NumberTheoryProg.P49Correct

/-!
# Family (P): the coordinatization clause with the polynomial coordinate search

At a good prime of family (P) the computed line structure is the projective plane over
`GaloisField p e`, so the program takes the projective branch and returns `coordFastP`. The two
coordinatizations (complex and residue) place the output in `PΓL = A`, which is the coord clause.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory
  GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}

/-- The change of labels is inverted by swapping the two labellings. -/
theorem relab_symm (ℓ ℓ' : Labelling f) : (relab ℓ' ℓ).symm = relab ℓ ℓ' := rfl

/-- **Family (P): the coordinatization clause at good primes, projective branch.** -/
theorem coordClause_P_good_fast {p : ℕ} [Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (lit : Literature) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hfam : FamPData (GalLab f ℓ) gS gA)
    (hd : ¬ (p : ℤ) ∣ f.discr) (hR : ResRootsOK f p m R)
    (c3 c4 : ℕ)
    (hc3 : ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true))
    (hc4 : ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true))
    (hinj3 : Function.Injective fun x : Fin 3 ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c3 x))
    (hinj4 : Function.Injective fun x : Fin 4 ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c4 x))
    {R3c : ℤ[X]} {F3 : List ℤ[X]}
    (hR3 : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c)
    (hF3 : (factorQP R3c).run O = F3) (hdR3 : ¬ (p : ℤ) ∣ R3c.discr)
    {R4c : ℤ[X]} {F4 : List ℤ[X]}
    (hR4 : (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c)
    (hF4 : (factorQP R4c).run O = F4) (hdR4 : ¬ (p : ℤ) ∣ R4c.discr) :
    ∃ ιp : Perm (Fin f.natDegree),
      (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA} := by
  classical
  -- positivity and the separability test
  have hn : f.natDegree ≠ 0 := by have := h45.2.2.1; omega
  haveI : NeZero f.natDegree := ⟨hn⟩
  have hsep3 : sepModB (coeffs R3c) p = true := by
    obtain ⟨hRm3, hRsplit3⟩ := resolvent_spec (t := 3) hO hg c3 hR3
    have hpos3 : 0 < R3c.natDegree := by
      rw [resolvent_natDegree c3 hRsplit3]
      exact Fintype.card_pos_iff.2 ⟨Fin.castLEEmb (by have := h45.2.2.1; omega)⟩
    exact (sepModB_iff hRm3 hpos3 p).2 hdR3
  have hsep4 : sepModB (coeffs R4c) p = true := by
    obtain ⟨hRm4, hRsplit4⟩ := resolvent_spec (t := 4) hO hg c4 hR4
    have hpos4 : 0 < R4c.natDegree := by
      rw [resolvent_natDegree c4 hRsplit4]
      exact Fintype.card_pos_iff.2 ⟨Fin.castLEEmb (by have := h45.2.2.1; omega)⟩
    exact (sepModB_iff hRm4 hpos4 p).2 hdR4
  have hsep : (sepModB (coeffs R3c) p && sepModB (coeffs R4c) p) = true := by
    rw [hsep3, hsep4]
    rfl
  -- the complex 3-set orbit partition and its line relation
  have houtT : OuterSubs.TupOK 3 (GalLab f ℓ) ((tupleOrbP f a 3).run O) :=
    tupleOrb_spec hO hg 3
  have hout3 : OrbitOK (GalLab f ℓ) (setBlocks3 ((tupleOrbP f a 3).run O)) :=
    setBlocks3_spec houtT
  have hLc : LR (lineB (setBlocks3 ((tupleOrbP f a 3).run O))) = lineRel (GalLab f ℓ) :=
    LR_lineB hout3
  -- the family data
  have hfamKeep := hfam
  obtain ⟨pF, e, d, hpF, he, hdF, ψ, hSfam, hAfam, -, -⟩ := hfamKeep
  haveI : Fact pF.Prime := ⟨hpF⟩
  have : Finite (GaloisField pF e) := inferInstance
  haveI : Fintype (GaloisField pF e) := Fintype.ofFinite _
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have hψ : IsLineIso (LR (lineB (setBlocks3 ((tupleOrbP f a 3).run O)))) OnLine ψ := by
    rw [hLc]
    exact isLineIso_P pslTransNoncollinear (by omega) ψ hSfam hAfam
  -- the projective cardinality and the dispatcher's tests
  have hcard' := Projectivization.card' (GaloisField pF e) (Fin (k + 3) → GaloisField pF e)
  have hVcard : Nat.card (Fin (k + 3) → GaloisField pF e) =
      Nat.card (GaloisField pF e) ^ (k + 3) := by
    simp [Nat.card_fun]
  have hnP : f.natDegree = Nat.card (ℙ (GaloisField pF e) (Fin (k + 3) → GaloisField pF e)) := by
    rw [← Nat.card_congr ψ]; simp
  have hq2 : 2 ≤ Nat.card (GaloisField pF e) := Finite.one_lt_card
  have h2n : 2 ≤ f.natDegree := by
    by_contra hlt
    have hn1 : f.natDegree ≤ 1 := by omega
    have hle : f.natDegree * (Nat.card (GaloisField pF e) - 1) ≤
        1 * (Nat.card (GaloisField pF e) - 1) := Nat.mul_le_mul_right _ hn1
    rw [hVcard, ← hnP] at hcard'
    have hq2' : Nat.card (GaloisField pF e) ^ 2 ≤ Nat.card (GaloisField pF e) ^ (k + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : Nat.card (GaloisField pF e) ^ 2 =
        Nat.card (GaloisField pF e) * Nat.card (GaloisField pF e) := by ring
    have h5 : Nat.card (GaloisField pF e) ^ (k + 3) ≤ Nat.card (GaloisField pF e) := by omega
    have h6 : Nat.card (GaloisField pF e) * Nat.card (GaloisField pF e) ≤
        Nat.card (GaloisField pF e) := by rw [← hsq]; omega
    nlinarith [hq2]
  have h01 : (⟨0, by omega⟩ : Fin f.natDegree) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hline : Nat.card {c : ℙ (GaloisField pF e) (Fin (k + 3) → GaloisField pF e) //
      OnLine (ψ ⟨0, by omega⟩) (ψ ⟨1, by omega⟩) c} = Nat.card (GaloisField pF e) + 1 :=
    card_line (ψ.injective.ne h01)
  have hNE : cstarNEB (setBlocks3 ((tupleOrbP f a 3).run O)) = true :=
    three_le_of_collinear h2n ψ hψ (by rw [hline]; omega)
  have hvy : vyB (lineB (setBlocks3 ((tupleOrbP f a 3).run O))) = true :=
    (vyB_iff _).2 ((hψ.vy_iff).2 vy_proj)
  have hsize : lineSizeB (setBlocks3 ((tupleOrbP f a 3).run O)) =
      Nat.card (GaloisField pF e) + 1 := by
    rw [lineSizeB_eq h2n ψ hψ, hline]
  have hk : projK (setBlocks3 ((tupleOrbP f a 3).run O)) = k := by
    unfold projK
    rw [hsize]
    have e1 : Nat.card (GaloisField pF e) + 1 - 1 = Nat.card (GaloisField pF e) := by omega
    have e2 : Nat.card (GaloisField pF e) + 1 - 2 = Nat.card (GaloisField pF e) - 1 := by omega
    rw [e1, e2]
    have e3 : f.natDegree * (Nat.card (GaloisField pF e) - 1) + 1 =
        Nat.card (GaloisField pF e) ^ (k + 3) := by
      rw [hVcard, ← hnP] at hcard'
      exact hcard'.symm
    rw [e3, Nat.log_pow (by omega)]
    omega
  subst hk
  -- the program takes the projective branch
  have hrun := coordMain_run_proj (O := O) (f := f) (a := a) (M := modelOf gS gA) (p := p) (m := m)
    (R := R) hn (out3 := (tupleOrbP f a 3).run O)
    (out4 := (tupleOrbP f a 4).run O) c3 c4 R3c F3 R4c F4 rfl rfl hc3 hc4 hR3 hF3 hR4 hF4
    hsep hNE hvy
  -- a residue-compatible labelling, to produce the output
  obtain ⟨π, hπG, hπfr⟩ := exists_frobLab hg.1 ℓ hd
  obtain ⟨σ, 𝔓, h𝔓, hp𝔓, hσπ, hcong⟩ := frob_of_frobLab ℓ hπG hπfr
  haveI := h𝔓
  haveI := isMaximal_quot hg.1 𝔓 hp𝔓
  haveI : CharP (rootRing f ⧸ 𝔓) p := charP_quot 𝔓 hp𝔓
  letI : Algebra (ZMod p) (rootRing f ⧸ 𝔓) := (ZMod.castHom (dvd_refl p) _).toAlgebra
  obtain ⟨φ₀, ℓ₀, -, hcomp₀⟩ := exists_compat hg.1 ℓ hd 𝔓 hp𝔓 hR
  -- the output from the reference labelling
  have facts₀ := residueBlocks_good_facts (t := 3) hO hg hR hd hcomp₀ c3 hc3 hinj3
    hR3 hF3 hdR3
  obtain ⟨-, hne₀, hdisj₀, hnod₀, hcov₀, hlen₀, hstruct₀⟩ := facts₀
  have hρ₀ : IsLineIso (LR (lineB (setBlocks3
        (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3))))
      (LR (lineB (setBlocks3 ((tupleOrbP f a 3).run O)))) (relab ℓ₀ ℓ) :=
    lineIso_residue (out := (tupleOrbP f a 3).run O)
      (res := residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3) hstruct₀ hcov₀ hne₀ hdisj₀
      hnod₀ hlen₀
  obtain ⟨ιp, hfast, hmem⟩ := coordFastP_exists_good_P
    (O3 := setBlocks3 ((tupleOrbP f a 3).run O))
    (R3 := setBlocks3 (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3))
    lit hfam hψ (hρ₀.trans hψ) hLc hρ₀
  refine ⟨ιp, ?_, ?_⟩
  · rw [hrun, hfast]
  · intro φ ℓ' hcomp
    -- the same output for the given labelling
    have facts := residueBlocks_good_facts (t := 3) hO hg hR hd hcomp c3 hc3 hinj3
      hR3 hF3 hdR3
    obtain ⟨-, hne, hdisj, hnod, hcov, hlen, hstruct⟩ := facts
    have hρ : IsLineIso (LR (lineB (setBlocks3
          (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3))))
        (LR (lineB (setBlocks3 ((tupleOrbP f a 3).run O)))) (relab ℓ' ℓ) :=
      lineIso_residue (out := (tupleOrbP f a 3).run O)
        (res := residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3) hstruct hcov hne hdisj hnod
        hlen
    obtain ⟨ιp', hfast', hmem'⟩ := coordFastP_exists_good_P
      (O3 := setBlocks3 ((tupleOrbP f a 3).run O))
      (R3 := setBlocks3 (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3))
      lit hfam hψ (hρ.trans hψ) hLc hρ
    have hEq : ιp' = ιp := Option.some.inj (hfast'.symm.trans hfast)
    rw [hEq] at hmem'
    simpa [genGroup, relab_symm] using hmem'

end GaloisGroups.E2E.OuterSubs

import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.CoordGoodL
import GaloisGroups.E2E.OuterSubs.CoordRun
import GaloisGroups.E2E.OuterSubs.ResidueFacts
import GaloisGroups.E2E.OuterSubs.ResidueLineIso
import GaloisGroups.E2E.OuterSubs.CoordClause
import GaloisGroups.E2E.OuterSubs.RecognitionExact
import GaloisGroups.E2E.OuterSubs.CoordGuard
import GaloisGroups.E2E.NumberTheory.FrobLab
import GaloisGroups.E2E.NumberTheoryProg.P49Read
import GaloisGroups.E2E.NumberTheoryProg.P49Correct

/-!
# Family (L): the coordinatization clause with the polynomial affine search

At a good prime of family (L) the program takes the affine branch (`affOnlyB` holds: there are
collinear triples, no projective line, and the symplectic candidate search fails). The complex and
residue 3-set orbit partitions are line isomorphic via the change of labels; the affine
coordinatization `coordFastAff` succeeds and its output differs from the residue labelling by an
element of `AΓL`. The proof follows `coordClause_P_good_fast`, with the affine good-prime theorem
`coordFastAff_exists_good_L` in place of the projective one.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory
  GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}

/-- **Family (L): the coordinatization clause at good primes, affine branch.** -/
theorem coordClause_L_good_fast {p : ℕ} [Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (lit : Literature) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hfam : FamLData (GalLab f ℓ) gS gA)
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
  obtain ⟨pF, e, a₀, hpF, he, ha, hK, ι, hASL, hAGL, hgenS, hgenA⟩ := hfam
  obtain ⟨k, rfl⟩ : ∃ k, a₀ = k + 2 := ⟨a₀ - 2, by omega⟩
  haveI : Fact pF.Prime := ⟨hpF⟩
  haveI : Finite (GaloisField pF e) := inferInstance
  haveI : NeZero f.natDegree := ⟨by have := h45.2.2.1; omega⟩
  -- the complex orbit partition and its line relation
  have houtT : TupOK 3 (GalLab f ℓ) ((tupleOrbP f a 3).run O) := tupleOrb_spec hO hg 3
  have hout : OrbitOK (GalLab f ℓ) (setBlocks3 ((tupleOrbP f a 3).run O)) :=
    setBlocks3_spec houtT
  have hLc : LR (lineB (setBlocks3 ((tupleOrbP f a 3).run O))) = lineRel (GalLab f ℓ) :=
    LR_lineB hout
  have hιc : IsLineIso (LR (lineB (setBlocks3 ((tupleOrbP f a 3).run O))))
      (AffOnLine (K := GaloisField pF e)) ι := by
    rw [LR_lineB hout]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_L slTransIndepPairs (by omega) ι hASL hAGL hxy hxz hyz
  -- the dimension
  have hcard := card_fin_arrow (GaloisField pF e) (k + 2) ι
  have h2n : 2 ≤ f.natDegree := by
    rw [hcard]
    calc 2 ≤ Nat.card (GaloisField pF e) := by omega
      _ = Nat.card (GaloisField pF e) ^ 1 := (pow_one _).symm
      _ ≤ Nat.card (GaloisField pF e) ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h01 : (⟨0, by omega⟩ : Fin f.natDegree) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hline : Nat.card {c : Fin (k + 2) → GaloisField pF e //
      AffOnLine (K := GaloisField pF e) (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) c} =
      Nat.card (GaloisField pF e) :=
    card_affLine (ι.injective.ne h01)
  have hsize : lineSizeB (setBlocks3 ((tupleOrbP f a 3).run O)) =
      Nat.card (GaloisField pF e) := by
    rw [lineSizeB_eq h2n ι hιc, hline]
  have hk : affK (setBlocks3 ((tupleOrbP f a 3).run O)) + 2 = k + 2 := by
    unfold affK
    rw [hsize, hcard, Nat.log_pow (by omega)]
    omega
  -- the affine branch test
  have hNE : cstarNEB (setBlocks3 ((tupleOrbP f a 3).run O)) = true :=
    three_le_of_collinear h2n ι hιc (by rw [hline]; exact hK)
  have hvy : vyB (lineB (setBlocks3 ((tupleOrbP f a 3).run O))) = false := by
    by_contra hne
    have hv := (vyB_iff _).1 (by simpa using hne)
    exact not_vy_aff (exists_three_of_card hK) (by omega) ((hιc.vy_iff).1 hv)
  have hfound : foundT (setBlocks3 ((tupleOrbP f a 3).run O))
      (affK (setBlocks3 ((tupleOrbP f a 3).run O))) (dflt : Fin f.natDegree) = none := by
    have hk' : affK (setBlocks3 ((tupleOrbP f a 3).run O)) = k := by omega
    rw [hk']
    unfold foundT
    rw [List.find?_eq_none]
    intro T hT
    have hrej := compL_reject (k := k) slTransIndepPairs hout (by omega : 1 ≤ k)
      (exists_three_of_card hK) ι hASL hAGL
      (bs := sseq (zrB (setBlocks3 ((tupleOrbP f a 3).run O)) T (dflt : Fin f.natDegree))
        (dflt : Fin f.natDegree)) (heads_card hout hT)
    unfold passY
    cases hi : indepB (lineB (setBlocks3 ((tupleOrbP f a 3).run O)))
        (sseq (zrB (setBlocks3 ((tupleOrbP f a 3).run O)) T (dflt : Fin f.natDegree))
          (dflt : Fin f.natDegree)) (k + 2)
    · simp
    · simp [hrej hi]
  have hfound' : (foundT (setBlocks3 ((tupleOrbP f a 3).run O))
      (affK (setBlocks3 ((tupleOrbP f a 3).run O))) (dflt : Fin f.natDegree)).isSome = false := by
    rw [hfound]
    rfl
  -- separability of the two resolvents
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
  -- the run
  have hrun := coordMain_run_L (O := O) (f := f) (a := a) (M := modelOf gS gA) (p := p) (m := m)
    (R := R) (out3 := (tupleOrbP f a 3).run O) (out4 := (tupleOrbP f a 4).run O)
    (by omega) c3 c4 R3c F3 R4c F4 rfl rfl hc3 hc4 hR3 hF3 hR4 hF4 hsep
    hNE hvy hfound'
  -- a prime above `p` and a residue-compatible labelling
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
  obtain ⟨ιp, hfast, hmem₀⟩ := coordFastAff_exists_good_L (f := f) (ℓ := ℓ) (gS := gS) (gA := gA)
    (p := pF) (e := e) (a₀ := k + 2) he (by omega) hK hASL hAGL hgenA lit hk hLc hιc hρ₀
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
    obtain ⟨ιp', hfast', hmem'⟩ := coordFastAff_exists_good_L (f := f) (ℓ := ℓ) (gS := gS)
      (gA := gA) (p := pF) (e := e) (a₀ := k + 2) he (by omega) hK hASL hAGL hgenA lit hk hLc
      hιc hρ
    have hEq : ιp' = ιp := Option.some.inj (hfast'.symm.trans hfast)
    rw [hEq] at hmem'
    have hrel : (relab ℓ' ℓ).symm = relab ℓ ℓ' := rfl
    simpa [genGroup, hrel] using hmem'

end GaloisGroups.E2E.OuterSubs

import GaloisGroups.E2E.OuterSubs.CoordGoodY2
import GaloisGroups.E2E.OuterSubs.CoordRun
import GaloisGroups.E2E.OuterSubs.ResidueStruct
import GaloisGroups.E2E.OuterSubs.CoordPow2
import GaloisGroups.E2E.OuterSubs.CoordClause
import GaloisGroups.E2E.OuterSubs.CoordGuard
import GaloisGroups.E2E.NumberTheory.FrobLab
import GaloisGroups.E2E.NumberTheoryProg.P49Read
import GaloisGroups.E2E.NumberTheoryProg.P49Correct

/-!
# Family (Y2): the coordinatization clause

At a good prime of family (Y2) (`q = 2`) the program takes the (Y2) branch (`C_* = ∅`,
`isPow2`). The polynomial search `coordFastY2` returns `some ιp` with `ιp * relab ℓ ℓ' ∈ genGroup gA`
by `coordFastY2_exists_good`; the residue orbit structures are `ResidueStruct.residue_tupOK` and
`residue_orbitOK`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory
  GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}

/-- **Family (Y2): the coordinatization clause at good primes.** -/
theorem coordClause_Y2_good_fast {p : ℕ} [Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (lit : Literature) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hfam : FamY2Data (GalLab f ℓ) gS gA)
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
  obtain ⟨pF, e, m', hpF, he, hm, hK, B, hBa, hBn, ι, hASp, hASpG, hgenS, hgenA⟩ := hfam
  haveI : Fact pF.Prime := ⟨hpF⟩
  haveI : Finite (GaloisField pF e) := inferInstance
  haveI : NeZero f.natDegree := ⟨by have := h45.2.2.1; omega⟩
  -- the complex orbit partitions
  have houtT3 : TupOK 3 (GalLab f ℓ) ((tupleOrbP f a 3).run O) := tupleOrb_spec hO hg 3
  have houtT4 : TupOK 4 (GalLab f ℓ) ((tupleOrbP f a 4).run O) := tupleOrb_spec hO hg 4
  have hO3 : OrbitOK (GalLab f ℓ) (setBlocks3 ((tupleOrbP f a 3).run O)) := setBlocks3_spec houtT3
  -- the branch tests
  have hcstar : cstarNEB (setBlocks3 ((tupleOrbP f a 3).run O)) = false :=
    cstar_empty_to_false hO3 fun s =>
      cstar_empty_Y2 (spTransPairs_of_witt lit.wittSymplectic) hm hK hBa hBn ι hASp hASpG s
  have hpow : isPow2 f.natDegree = true := isPow2_of_y2 hK ι (by omega)
  -- the (Y2) family is contained in `Sp(V,B)`
  have hGι : tr ι (GalLab f ℓ) = ASp (GaloisField pF e) B :=
    le_antisymm (hASpG.trans (AGammaSp_eq_ASp_two hK B).le) hASp
  have hgenA' : genGroup gA = tr ι.symm (AGammaSp (GaloisField pF e) B) := by
    rw [hgenA]
    have htr : tr ι (GalLab f ℓ) = AGammaSp (GaloisField pF e) B := by
      rw [hGι, AGammaSp_eq_ASp_two hK B]
    exact tr_eq_iff.1 htr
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
  have hcard := card_fin_arrow (GaloisField pF e) m' ι
  have hn : f.natDegree ≠ 0 := by rw [hcard]; positivity
  -- the run
  have hrun := coordMain_run_Y2 (O := O) (f := f) (a := a) (M := modelOf gS gA) (p := p) (m := m)
    (R := R) (out3 := (tupleOrbP f a 3).run O) (out4 := (tupleOrbP f a 4).run O)
    hn c3 c4 R3c F3 R4c F4 rfl rfl hc3 hc4 hR3 hF3 hR4 hF4 hsep hcstar hpow
  -- a prime above `p`, a compatible labelling, and the output
  obtain ⟨π, hπG, hπfr⟩ := exists_frobLab hg.1 ℓ hd
  obtain ⟨σ, 𝔓, h𝔓, hp𝔓, hσπ, hcong⟩ := frob_of_frobLab ℓ hπG hπfr
  haveI := h𝔓
  haveI := isMaximal_quot hg.1 𝔓 hp𝔓
  haveI : CharP (rootRing f ⧸ 𝔓) p := charP_quot 𝔓 hp𝔓
  letI : Algebra (ZMod p) (rootRing f ⧸ 𝔓) := (ZMod.castHom (dvd_refl p) _).toAlgebra
  obtain ⟨φ₀, ℓ₀, -, hcomp₀⟩ := exists_compat hg.1 ℓ hd 𝔓 hp𝔓 hR
  have hresT3₀ : TupOK 3 (GalLab f ℓ₀) (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3) :=
    residue_tupOK hO hg hR hd hcomp₀ 3 c3 hc3 hinj3 hR3 hF3 hdR3
  have hresT4₀ : TupOK 4 (GalLab f ℓ₀) (residueBlocksT 4 f.natDegree p (modBE p m) c4 R F4) :=
    residue_tupOK hO hg hR hd hcomp₀ 4 c4 hc4 hinj4 hR4 hF4 hdR4
  have hR3₀ : OrbitOK (GalLab f ℓ₀) (setBlocks3
      (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3)) := setBlocks3_spec hresT3₀
  obtain ⟨ιp, hfast, hmem₀⟩ := coordFastY2_exists_good (f := f) (ℓ := ℓ) (ℓ' := ℓ₀) (gS := gS)
    (gA := gA) (p := pF) (e := e) (m := m') he hm hK hBa hBn hASp hASpG hgenA' lit
    hO3 hR3₀ houtT3 houtT4 hresT3₀ hresT4₀
  refine ⟨ιp, ?_, ?_⟩
  · rw [hrun, hfast]
  · intro φ ℓ' hcomp
    have hresT3 : TupOK 3 (GalLab f ℓ') (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3) :=
      residue_tupOK hO hg hR hd hcomp 3 c3 hc3 hinj3 hR3 hF3 hdR3
    have hresT4 : TupOK 4 (GalLab f ℓ') (residueBlocksT 4 f.natDegree p (modBE p m) c4 R F4) :=
      residue_tupOK hO hg hR hd hcomp 4 c4 hc4 hinj4 hR4 hF4 hdR4
    have hR3' : OrbitOK (GalLab f ℓ') (setBlocks3
        (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3)) := setBlocks3_spec hresT3
    obtain ⟨ιp', hfast', hmem'⟩ := coordFastY2_exists_good (f := f) (ℓ := ℓ) (ℓ' := ℓ') (gS := gS)
      (gA := gA) (p := pF) (e := e) (m := m') he hm hK hBa hBn hASp hASpG hgenA' lit
      hO3 hR3' houtT3 houtT4 hresT3 hresT4
    have hEq : ιp' = ιp := Option.some.inj (hfast'.symm.trans hfast)
    rw [hEq] at hmem'
    simpa [genGroup, show (relab ℓ' ℓ).symm = relab ℓ ℓ' from rfl] using hmem'

end GaloisGroups.E2E.OuterSubs

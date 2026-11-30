import Mathlib
import GaloisGroups.E2E.NumberTheory.C2Final
import GaloisGroups.E2E.NumberTheory.PrimeDegreeCert
import GaloisGroups.E2E.Interface.Statements

/-!
# Theorem C2

* `c2_part1`: a certificate proves that `G` is not solvable (from WP-7's
  `galois_not_solvable_of_certificate`, the repository's `certificate_not_solvable'`);
* `c2_part2`: under [JZ23] it proves `A_p ≤ G` (the dichotomy `PrimeDegreeDichotomy`, transported
  from `Fin p` to `ZMod p`);
* `c2SpecQRH`: part (3), WP-7's `c2SpecDelta`;
* `theoremC2`: **`TheoremC2`** of `Statements.lean`.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv

theorem irreducible_fQ_of_monic {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have := (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
  rwa [algebraMap_int_eq] at this

/-- **Theorem C2 (1)** on labelled roots. -/
theorem c2_part1 (f : ℤ[X]) (ℓ : Labelling f) (q : ℕ) [Fact q.Prime] (hf : f.Monic)
    (hirr : Irreducible f) (hp : f.natDegree.Prime) (hc : IsC2Certificate f q) :
    ¬ Group.IsSolvable (GalLab f ℓ) := by
  haveI : Fact f.natDegree.Prime := ⟨hp⟩
  obtain ⟨hq, h2, hle⟩ := hc
  rw [NumberTheory.rootCountMod_eq_natCard] at h2 hle
  have hns := NumberTheory.galois_not_solvable_of_certificate (p := f.natDegree) hf rfl
    (irreducible_fQ_of_monic hf hirr) hq h2 hle
  intro hsol
  exact hns (solvable_of_surjective (f := (galLabEquiv ℓ).symm.toMonoidHom)
    (galLabEquiv ℓ).symm.surjective)

/-- **Theorem C2 (2)** on labelled roots, under [JZ23]. -/
theorem c2_part2 (hJZ : JZ23PrimeDegree) (f : ℤ[X]) (ℓ : Labelling f) (q : ℕ) [Fact q.Prime]
    (hf : f.Monic) (hirr : Irreducible f) (hp : f.natDegree.Prime) (h11 : f.natDegree ≠ 11)
    (h23 : f.natDegree ≠ 23)
    (hproj : ∀ l d : ℕ, IsPrimePow l → 2 ≤ d → f.natDegree * (l - 1) ≠ l ^ d - 1)
    (hc : IsC2Certificate f q) : IsGiant (GalLab f ℓ) := by
  haveI : Fact f.natDegree.Prime := ⟨hp⟩
  set p := f.natDegree
  have hdich := hJZ p h11 h23 hproj
  have hcard : Fintype.card (Fin p) = Fintype.card (ZMod p) := by rw [ZMod.card, Fintype.card_fin]
  set c : Fin p ≃ ZMod p := Fintype.equivOfCardEq hcard
  set H : Subgroup (Perm (ZMod p)) := (GalLab f ℓ).map (permCongrHom c).toMonoidHom
  have hinj : Function.Injective (permCongrHom c).toMonoidHom := (permCongrHom c).injective
  have htrans : ∀ x y : ZMod p, ∃ g ∈ H, g x = y := by
    intro x y
    haveI := galLab_isPretransitive hf hirr ℓ
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GalLab f ℓ) (c.symm x) (c.symm y)
    refine ⟨(permCongrHom c).toMonoidHom g, Subgroup.mem_map_of_mem _ g.2, ?_⟩
    change c ((g : Perm (Fin p)) (c.symm x)) = y
    rw [show (g : Perm (Fin p)) (c.symm x) = c.symm y from hg, Equiv.apply_symm_apply]
  have hns : ¬ Group.IsSolvable H := by
    intro hsol
    have e := Subgroup.equivMapOfInjective (GalLab f ℓ) _ hinj
    exact c2_part1 f ℓ q hf hirr hp hc 
      (solvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)
  rcases hdich H htrans with hsol | halt
  · exact absurd hsol hns
  · intro σ hσ
    have hσ' : (permCongrHom c).toMonoidHom σ ∈ alternatingGroup (ZMod p) := by
      rw [Equiv.Perm.mem_alternatingGroup] at hσ ⊢
      change Perm.sign (c.permCongr σ) = 1
      rw [Perm.sign_permCongr, hσ]
    obtain ⟨g, hg, hge⟩ := halt hσ'
    rwa [← hinj hge]

/-- **Theorem C2 (3)** (`C2SpecQRH`), WP-7's `c2SpecDelta`. -/
theorem c2SpecQRH : C2SpecQRH := NumberTheory.c2SpecDelta

/-- **Theorem C2** (`Statements.lean`). -/
theorem theoremC2 : TheoremC2 :=
  ⟨fun f ℓ q _ hf hirr hp hc => c2_part1 f ℓ q hf hirr hp hc,
    fun hJZ f ℓ q _ hf hirr hp h11 h23 hproj hc => c2_part2 hJZ f ℓ q hf hirr hp h11 h23 hproj hc,
    c2SpecQRH⟩

end GaloisGroups.E2E

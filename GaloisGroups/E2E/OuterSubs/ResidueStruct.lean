import GaloisGroups.E2E.OuterSubs.TupOKConj
import GaloisGroups.E2E.OuterSubs.ResidueFacts
import GaloisGroups.E2E.OuterSubs.SetBlocks

/-!
# The residue orbit structure of the tuples and of the 3-sets

At a good prime, `residueBlocksT` is the orbit partition of the conjugate group `GalLab f ℓ'` on
the injective tuples (for `t = 3, 4`), and `setBlocks3` of it is the orbit partition of the 3-sets.
This bundles `residueBlocks_good_facts` with the transport `tupOK_of_structureOKT`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory
  GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
  {p : ℕ} [Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}

/-- **The residue tuple partition is the orbit partition of `GalLab f ℓ'`.** -/
theorem residue_tupOK (hO : Level0Spec O) (hg : GoodInput f a ℓ) (hR : ResRootsOK f p m R)
    (hd : ¬ (p : ℤ) ∣ f.discr)
    {ℓ' : Labelling f} {φ : rootRing f →+* AdjoinRoot (mP p m)}
    (hcomp : ResidueCompatible ℓ' φ (fun i =>
      AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))))
    (t c : ℕ) (hc : ((candsP f a t).run O).find? (fun q => q.2) = some (c, true))
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x))
    {Rc : ℤ[X]} (hRc : (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O = Rc)
    {F : List ℤ[X]} (hF : (factorQP Rc).run O = F) (hdR : ¬ (p : ℤ) ∣ Rc.discr) :
    TupOK t (GalLab f ℓ') (residueBlocksT t f.natDegree p (modBE p m) c R F) := by
  obtain ⟨houtT, hne, hdisj, hnodup, hcov, hlen, hstruct⟩ :=
    residueBlocks_good_facts hO hg hR hd hcomp t c hc hinj hRc hF hdR
  have hgroup : GalLab f ℓ' = (GalLab f ℓ).map (MulAut.conj (relab ℓ' ℓ).symm) := by
    rw [galLab_eq_conjSub ℓ ℓ']
    rfl
  rw [hgroup]
  exact tupOK_of_structureOKT houtT hcov hne hdisj hnodup hlen hstruct

/-- **The residue 3-set partition is the orbit partition of `GalLab f ℓ'`.** -/
theorem residue_orbitOK (hO : Level0Spec O) (hg : GoodInput f a ℓ) (hR : ResRootsOK f p m R)
    (hd : ¬ (p : ℤ) ∣ f.discr)
    {ℓ' : Labelling f} {φ : rootRing f →+* AdjoinRoot (mP p m)}
    (hcomp : ResidueCompatible ℓ' φ (fun i =>
      AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))))
    (c : ℕ) (hc : ((candsP f a 3).run O).find? (fun q => q.2) = some (c, true))
    (hinj : Function.Injective fun x : Fin 3 ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x))
    {Rc : ℤ[X]} (hRc : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c))).run O = Rc)
    {F : List ℤ[X]} (hF : (factorQP Rc).run O = F) (hdR : ¬ (p : ℤ) ∣ Rc.discr) :
    OrbitOK (GalLab f ℓ') (setBlocks3 (residueBlocksT 3 f.natDegree p (modBE p m) c R F)) :=
  setBlocks3_spec (residue_tupOK hO hg hR hd hcomp 3 c hc hinj hRc hF hdR)

end GaloisGroups.E2E.OuterSubs

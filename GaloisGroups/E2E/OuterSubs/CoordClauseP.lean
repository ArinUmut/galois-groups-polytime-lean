import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.CoordClause
import GaloisGroups.E2E.OuterSubs.CoordClauseLFast
import GaloisGroups.E2E.OuterSubs.CoordClauseYFast
import GaloisGroups.E2E.OuterSubs.CoordClauseY2Fast
import GaloisGroups.E2E.OuterSubs.CoordClauseQFast
import GaloisGroups.E2E.OuterSubs.CoordPow2
import GaloisGroups.E2E.OuterSubs.CoordClausePFast
import GaloisGroups.E2E.OuterSubs.CoordGuard
import GaloisGroups.E2E.OuterSubs.AutP
import GaloisGroups.E2E.OuterSubs.AutL
import GaloisGroups.E2E.OuterSubs.AutY
import GaloisGroups.E2E.OuterSubs.AutY2
import GaloisGroups.E2E.OuterSubs.AutQ
import GaloisGroups.E2E.OuterSubs.RecognitionFamily
import GaloisGroups.E2E.Geometry.DispatchCorrect2
import GaloisGroups.E2E.Geometry.QCstar
import GaloisGroups.E2E.Geometry.CollinearFam

/-!
# The coordinatization clause at good primes, family by family

The fast good-prime theorem of each family (`coordClause_*_good_fast`) gives a solution and the
corresponding change of labels in the model group; the automorphism theorems (D) put it in `A`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}

/-- The change of labels in the orientation of the coord clause. -/
theorem relab_inv (ℓ ℓ' : Labelling f) : (relab ℓ' ℓ)⁻¹ = relab ℓ ℓ' := rfl

/-- **Family (P): the coordinatization clause at good primes.** -/
theorem coordClause_P_good {p : ℕ} [Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}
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
  exact coordClause_P_good_fast hO hg lit h45 hfam hd hR c3 c4 hc3 hc4 hinj3 hinj4
    hR3 hF3 hdR3 hR4 hF4 hdR4

/-- **Family (L): the coordinatization clause at good primes.** -/
theorem coordClause_L_good {p : ℕ} [Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}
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
  exact coordClause_L_good_fast hO hg lit h45 hfam hd hR c3 c4 hc3 hc4 hinj3 hinj4
    hR3 hF3 hdR3 hR4 hF4 hdR4

/-- **Family (Y): the coordinatization clause at good primes.** -/
theorem coordClause_Y_good {p : ℕ} [Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (lit : Literature) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hfam : FamYData (GalLab f ℓ) gS gA)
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
  exact coordClause_Y_good_fast hO hg lit h45 hfam hd hR c3 c4 hc3 hc4 hinj3 hinj4
    hR3 hF3 hdR3 hR4 hF4 hdR4

/-- **Family (Y2): the coordinatization clause at good primes.** -/
theorem coordClause_Y2_good {p : ℕ} [Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}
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
  exact coordClause_Y2_good_fast hO hg lit h45 hfam hd hR c3 c4 hc3 hc4 hinj3 hinj4
    hR3 hF3 hdR3 hR4 hF4 hdR4

/-- **Family (Q): the coordinatization clause at good primes.** -/
theorem coordClause_Q_good {p : ℕ} [Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (lit : Literature) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hfam : FamQData (GalLab f ℓ) gS gA)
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
  exact coordClause_Q_good_fast (R3c := R3c) (F3 := F3) (R4c := R4c) (F4 := F4)
    hO hg lit h45 hfam hd hR c3 c4 hc3 hc4 hinj3 hinj4 hR3 hF3 hdR3 hR4 hF4 hdR4

end GaloisGroups.E2E.OuterSubs

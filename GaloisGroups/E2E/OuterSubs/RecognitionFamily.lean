import GaloisGroups.E2E.OuterSubs.RecognitionExact
import GaloisGroups.E2E.OuterSubs.RecognitionExactY
import GaloisGroups.E2E.Main.Recognition
import GaloisGroups.E2E.OuterSubs.QDim

/-!
# The family data of the recognition output

Under `Prop45Hyp`, `prop45` puts `GalLab f ℓ` in one of the families (P), (L), (Y), (Q). Combining
this with the exact form of the recognition output (`recogLocal_P_exact`, …, `recogLocal_Q_exact`)
gives the family data of the pair `(gS, gA)` returned by `recogMain`: the named classical groups that
the two generator lists generate.
-/

open Polynomial Equiv

open scoped LinearAlgebra.Projectivization

namespace GaloisGroups.E2E.OuterSubs

open MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

/-- Family (P) data of the recognition output: `gS` generates `PSL_d(q)` and `gA` generates
`PΓL_d(q)` in the coordinates `ψ`. -/
def FamPData {n : ℕ} (G : Subgroup (Perm (Fin n))) (gS gA : List (Perm (Fin n))) : Prop :=
  ∃ (p e d : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 3 ≤ d ∧ ∃ ψ : Fin n ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
      PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ G ∧
        tr ψ G ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e) ∧
        genGroup gS = tr ψ.symm (PSL (GaloisField p e) (Fin d → GaloisField p e)) ∧
        genGroup gA = tr ψ.symm (PGammaL (GaloisField p e) (Fin d → GaloisField p e))

/-- Family (L) data of the recognition output. -/
def FamLData {n : ℕ} (G : Subgroup (Perm (Fin n))) (gS gA : List (Perm (Fin n))) : Prop :=
  ∃ (p e a : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 3 ≤ a ∧ 3 ≤ Nat.card (GaloisField p e) ∧ ∃ ι : Fin n ≃ (Fin a → GaloisField p e),
      ASL (GaloisField p e) (Fin a → GaloisField p e) ≤ tr ι G ∧
        tr ι G ≤ AGammaL (GaloisField p e) (Fin a → GaloisField p e) ∧
        genGroup gS = tr ι.symm (ASL (GaloisField p e) (Fin a → GaloisField p e)) ∧
        genGroup gA = tr ι.symm (AGammaL (GaloisField p e) (Fin a → GaloisField p e))

/-- Family (Y) data of the recognition output. -/
def FamYData {n : ℕ} (G : Subgroup (Perm (Fin n))) (gS gA : List (Perm (Fin n))) : Prop :=
  ∃ (p e m : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 4 ≤ m ∧ 3 ≤ Nat.card (GaloisField p e) ∧
      ∃ (B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)),
      B.IsAlt ∧ B.Nondegenerate ∧
      ∃ ι : Fin n ≃ (Fin m → GaloisField p e),
        ASp (GaloisField p e) B ≤ tr ι G ∧ tr ι G ≤ AGammaSp (GaloisField p e) B ∧
          genGroup gS = tr ι.symm (ASp (GaloisField p e) B) ∧
          genGroup gA = tr ι.symm (AGammaSp (GaloisField p e) B)

/-- Family (Y2) data of the recognition output: the group itself is `ASp(B)`. -/
def FamY2Data {n : ℕ} (G : Subgroup (Perm (Fin n))) (gS gA : List (Perm (Fin n))) : Prop :=
  ∃ (p e m : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 4 ≤ m ∧ Nat.card (GaloisField p e) = 2 ∧ ∃ (B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)),
      B.IsAlt ∧ B.Nondegenerate ∧
      ∃ ι : Fin n ≃ (Fin m → GaloisField p e),
        ASp (GaloisField p e) B ≤ tr ι G ∧ tr ι G ≤ AGammaSp (GaloisField p e) B ∧
          genGroup gS = G ∧ genGroup gA = G

/-- Family (Q) data of the recognition output: the group itself is `Sp_{2d}(2)`. -/
def FamQData {n : ℕ} (G : Subgroup (Perm (Fin n))) (gS gA : List (Perm (Fin n))) : Prop :=
  ∃ (d : ℕ) (ε : ℤ), 4 ≤ d ∧ (ε = 1 ∨ ε = -1) ∧
    ∃ ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε,
      tr ι G = Sp2dOmega d ε ∧ genGroup gS = G ∧ genGroup gA = G

set_option maxHeartbeats 20000000 in
/-- **The family data of `recogMain`.** Under `Prop45Hyp`, the output `(gS, gA)` of `recogMain` is in
one of the five families, with the named classical groups. -/
theorem recogMain_family (hSG : SymplecticTransvectionsGenerate) {O : GOracle} (hO : Level0Spec O)
    (lit : Literature) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ) {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA)) :
    FamPData (GalLab f ℓ) gS gA ∨ FamLData (GalLab f ℓ) gS gA ∨
      FamYData (GalLab f ℓ) gS gA ∨ FamY2Data (GalLab f ℓ) gS gA ∨
      FamQData (GalLab f ℓ) gS gA := by
  classical
  haveI : NeZero f.natDegree := ⟨by have := h45.2.2.1; omega⟩
  have hout3 : OrbitOK (GalLab f ℓ) ((setOrbP f a 3).run O) := by
    have h := setOrb_spec hO hg 3
    exact ⟨h.1, h.2.2⟩
  have houtT3 : TupOK (GalLab f ℓ) 3 ((tupleOrbP f a 3).run O) := tupleOrb_spec hO hg 3
  have houtT4 : TupOK (GalLab f ℓ) 4 ((tupleOrbP f a 4).run O) := tupleOrb_spec hO hg 4
  have hrec : recogLocal f.natDegree ((setOrbP f a 3).run O) ((tupleOrbP f a 3).run O)
      ((tupleOrbP f a 4).run O) = some (gS, gA) := by
    simpa [recogMain, Geometry.recogProg_run] using hrun
  have h2tr : IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 2 :=
    (isKTransitiveGal_iff ℓ 2).1 h45.1
  have h3tr : ¬ IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 3 := by
    intro h
    exact h45.2.1 ((isKTransitiveGal_iff ℓ 3).2 h)
  have hn3481 : 3481 < f.natDegree := by simpa using h45.2.2.1
  have hGcard : f.natDegree ^ 4 < Nat.card (GalLab f ℓ) := by simpa using h45.2.2.2
  have hfam := prop45 lit.burnside lit.twoTransitiveList lit.hering gammaLOrderBound
    pGammaL2OrderBound hyperplanePointIso slTransIndepPairs (GalLab f ℓ) h2tr h3tr (by simpa using hn3481) (by simpa using hGcard)
  rcases hfam with ⟨p, hp, e, d, he, hd, ψ, hS, hA⟩ |
      ⟨p, hp, e, a₀, he, ha, hK, ι, hS, hA⟩ |
      ⟨p, hp, e, m, he, hm, hmEven, B, hBa, hBn, ι, hS, hA⟩ |
      ⟨d, ε, hd, hε, ι, hGι⟩
  · haveI : Fact p.Prime := hp
    obtain ⟨k, hk, hrunP, hgenS, hgenA⟩ :=
      recogLocal_P_exact pslTransNoncollinear outerQuotientSpec hout3 p he hd ψ hS hA
    subst hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrunP.symm.trans hrec))
    exact Or.inl ⟨p, e, k + 3, hp.out, he, by omega, ψ, hS, hA, hgenS, hgenA⟩
  · haveI : Fact p.Prime := hp
    obtain ⟨k, hk, hrunL, hgenS, hgenA⟩ :=
      recogLocal_L_exact slTransIndepPairs outerQuotientSpec hout3 p he ha hK ι hS hA
    subst hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrunL.symm.trans hrec))
    exact Or.inr (Or.inl ⟨p, e, k + 2, hp.out, he, by omega, by omega, ι, hS, hA, hgenS, hgenA⟩)
  · haveI : Fact p.Prime := hp
    by_cases hq2 : Nat.card (GaloisField p e) = 2
    · obtain ⟨hrunY2, L, hY2, hgen⟩ :=
        recogLocal_Y2_exact (spTransPairs_of_witt lit.wittSymplectic) hSG hout3 houtT3 houtT4 p hm hq2 hBa hBn ι hS hA
      have hrec' : y2Gens ((setOrbP f a 3).run O) ((tupleOrbP f a 3).run O)
          ((tupleOrbP f a 4).run O) (Nat.log 2 f.natDegree) (dflt : Fin f.natDegree) =
          some (gS, gA) :=
        hrunY2.symm.trans hrec
      rw [hY2] at hrec'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrec')
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, e, m, hp.out, he, hm, hq2, B, hBa, hBn, ι, hS, hA,
        hgen, hgen⟩)))
    · have hK3 : 3 ≤ Nat.card (GaloisField p e) := by
        have : 2 ≤ Nat.card (GaloisField p e) := Finite.one_lt_card
        omega
      obtain ⟨k, hk, hrunY3, hgenS, hgenA⟩ :=
        recogLocal_Y3_exact (spTransPairs_of_witt lit.wittSymplectic) hSG hout3 p hm hK3 hBa hBn ι hS hA
      subst hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrunY3.symm.trans hrec))
      exact Or.inr (Or.inr (Or.inl ⟨p, e, k + 2, hp.out, he, by omega, hK3, B, hBa, hBn, ι,
        hS, hA, hgenS, hgenA⟩))
  · obtain ⟨hrunQ, hgen⟩ :=
      recogLocal_Q_exact lit.wittQuadratic quadFormFacts hSG hn3481 hout3 houtT3 houtT4 (by omega) hε ι hGι
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrunQ.symm.trans hrec))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, ε, q_dim_ge_four hd hε ι hn3481, hε, ι, hGι, hgen, hgen⟩)))

end GaloisGroups.E2E.OuterSubs

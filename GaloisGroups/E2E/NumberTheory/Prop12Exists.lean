import GaloisGroups.E2E.NumberTheory.Prop12Arith
import GaloisGroups.E2E.NumberTheory.Prop12Final

/-!
# Proposition 1.2: a Galois number field containing the roots of `g^σ`

Paper reference: proof of Proposition 1.2, "Its Galois group": `L` is a compositum of `L_h` and the
splitting field of `N_{F/ℚ}(g)`. Here `L` is the normal closure over `ℚ` of the splitting field of
`g` over `F`; `exists_galois_ctx` produces `L`, an embedding `ι₀ : F → L` and the data `Ctx`.
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.NumberTheory

section Exists

variable {F : Type} [Field F] [NumberField F]

/-- The splitting field of `g` over `F`, as a number field. -/
noncomputable abbrev SplitField (g : F[X]) : Type := g.SplittingField

theorem exists_galois_embedding (g : F[X]) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (ι₀ : F →ₐ[ℚ] L),
      (g.map (ι₀ : F →+* L)).Splits := by
  classical
  let M₀ : Type := g.SplittingField
  haveI : NumberField M₀ := by
    haveI : FiniteDimensional ℚ M₀ := Module.Finite.trans F M₀
    exact ⟨⟩
  haveI : Algebra.IsAlgebraic ℚ M₀ := inferInstance
  let φ : M₀ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  haveI : IsGalois ℚ (normalClosure ℚ M₀ (AlgebraicClosure ℚ)) := inferInstance
  haveI : FiniteDimensional ℚ (normalClosure ℚ M₀ (AlgebraicClosure ℚ)) := inferInstance
  haveI : NumberField (normalClosure ℚ M₀ (AlgebraicClosure ℚ)) := ⟨⟩
  let ι : M₀ →ₐ[ℚ] normalClosure ℚ M₀ (AlgebraicClosure ℚ) :=
    (normalClosure.algHomEquiv ℚ M₀ (AlgebraicClosure ℚ)).symm φ
  let ι₀ : F →ₐ[ℚ] normalClosure ℚ M₀ (AlgebraicClosure ℚ) :=
    ι.comp (IsScalarTower.toAlgHom ℚ F M₀)
  refine ⟨normalClosure ℚ M₀ (AlgebraicClosure ℚ), inferInstance, inferInstance, inferInstance, ι₀, ?_⟩
  have h1 : (g.map (algebraMap F M₀)).Splits := SplittingField.splits g
  have h2 := h1.map (ι : M₀ →ₐ[ℚ] _).toRingHom
  rw [Polynomial.map_map] at h2
  exact h2


/-- **A Galois number field `L` and `ι₀ : F → L` with the data `Ctx`.** -/
theorem exists_galois_ctx (S : QSetup F) (hgsep : (S.g.map (algebraMap (𝓞 F) F)).Separable)
    (hsymm : ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
      [Fact (((S.g.map (algebraMap (𝓞 F) F)).map (algebraMap F M)).Splits)],
      Function.Surjective (Polynomial.Gal.galActionHom (S.g.map (algebraMap (𝓞 F) F)) M)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (ι₀ : F →ₐ[ℚ] L),
      Nonempty (Ctx S ι₀) := by
  obtain ⟨L, _, _, _, ι₀, hspl⟩ := exists_galois_embedding (S.g.map (algebraMap (𝓞 F) F))
  refine ⟨L, inferInstance, inferInstance, inferInstance, ι₀, ⟨{
    hspl := hspl
    hgsep := hgsep
    hsymm := ?_ }⟩⟩
  letI : Algebra F L := ι₀.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq (fun x => (ι₀.commutes x).symm)
  haveI : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  intro hF
  exact hsymm L



variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem natCard_embeddings (θ : 𝓞 F) (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤) (ι₀ : F →ₐ[ℚ] L) :
    Nat.card (F →ₐ[ℚ] L) = (minpoly ℤ θ).natDegree := by
  classical
  have hint : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  set pb := PowerBasis.ofAdjoinEqTop (hint.tower_top (A := ℚ)) hθ
  have hgen : pb.gen = (θ : F) := PowerBasis.ofAdjoinEqTop_gen _ _
  have hminZ : minpoly ℤ (θ : F) = minpoly ℤ θ := RingOfIntegers.minpoly_coe θ
  have hmQ : minpoly ℚ pb.gen = (minpoly ℤ θ).map (Int.castRingHom ℚ) := by
    rw [hgen, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hminZ]; rfl
  obtain ⟨hcard, hnd⟩ := minpoly_roots_in_L θ ι₀
  rw [Nat.card_congr pb.liftEquiv', ← hcard]
  have hroots : (minpoly ℚ pb.gen).aroots L = (minpoly ℤ θ).aroots L := by
    rw [hmQ, aroots_map_int]
  rw [hroots]
  rw [← Multiset.toFinset_card_of_nodup hnd, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => Multiset.mem_toFinset.symm)



open GaloisGroups.E2E in
/-- **Proposition 1.2, the mathematical core.** From the quintic data (`QSetup`) there is a monic
`f ∈ ℤ[X]` of degree `5^k`, `k = [F : ℚ]`, with primitive Galois group. -/
theorem prop12_math (S : QSetup F) (hgsep : (S.g.map (algebraMap (𝓞 F) F)).Separable)
    (hsymm : ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
      [Fact (((S.g.map (algebraMap (𝓞 F) F)).map (algebraMap F M)).Splits)],
      Function.Surjective (Polynomial.Gal.galActionHom (S.g.map (algebraMap (𝓞 F) F)) M)) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = 5 ^ (minpoly ℤ S.θ).natDegree ∧ IsPrimitiveGal f := by
  obtain ⟨L, _, _, _, ι₀, ⟨C⟩⟩ := exists_galois_ctx S hgsep hsymm
  classical
  have hk := natCard_embeddings S.θ S.hθ ι₀
  have hintξ : ∀ i j, IsIntegral ℤ (C.blocks.ξ i j) := fun i j => by
    obtain ⟨y, hy, -⟩ := exists_lift_root S.hgm (embEquiv F L i) (C.isRoot_xi i j)
    have : C.blocks.ξ i j = (y : L) := hy.symm
    rw [this]
    exact y.isIntegral_coe
  obtain ⟨c, -, -, hinj⟩ := C.blocks.exists_Phi_injective
  obtain ⟨f, hfm, hfd, hf⟩ := exists_f C.blocks (2 * Nat.card (F →ₐ[ℚ] L)) c hintξ hinj
  refine ⟨f, hfm, by rw [hfd, hk], ?_⟩
  exact isPrimitiveGal_of_blocks C.blocks _ c hf hinj ((embEquiv F L).symm ι₀) C.htop
    (fun a _ => C.hcoord a) C.hinert

end Exists

end GaloisGroups.E2E.NumberTheory
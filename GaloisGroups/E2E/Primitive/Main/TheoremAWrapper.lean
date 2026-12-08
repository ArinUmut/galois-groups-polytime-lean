import GaloisGroups.E2E.Primitive.Main.QRHFree
import GaloisGroups.E2E.Primitive.Main.FullProgLen
import GaloisGroups.E2E.Primitive.Cost

/-!
# Layer 3 Theorem A Wrapper (`Main.TheoremAWrapper`)

Wraps the QRH-free primitive program into the `TheoremAProg` shape of `Interface/Statements.lean`
and proves the `PrimitiveTheoremAClauses` contract on a domain `U` covering the verified branches.
The two remaining inputs are the domain-coverage hypothesis and a polynomial bound on the number
of generators returned by the branch dispatch; both are discharged per branch once the full
O'Nan–Scott coverage is available.
-/

namespace GaloisGroups.E2E.Primitive.Main

open Polynomial
open GaloisGroups.E2E GaloisGroups.E2E.Primitive

/-- The `TheoremAProg` wrapper around the QRH-free primitive dispatch. -/
def primitiveMainQRHFreeProg : TheoremAProg :=
  mkPrimitiveMainProg primitiveQRHFreeProg

/-- **`PrimitiveTheoremAClauses` on a covered domain.**  If every primitive `GoodInput` lies in
`U` and `U` is contained in `QRHFreeDomain`, and if the dispatch returns polynomially many
generators, then the wrapped program decides primitivity, returns labelled generators and the
group order, and runs in polynomial time. -/
theorem primitiveMainQRHFreeProg_primitiveTheoremAClauses_of_domain
    {U : ∀ f : ℤ[X], Labelling f → Prop}
    (hU : ∀ f ℓ, U f ℓ → QRHFreeDomain f ℓ)
    (hcover : ∀ g a ℓ, GoodInput g a ℓ → IsPrimitiveGal g → U g ℓ)
    (hlen : ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ Kl : ℕ, ∀ g a,
        ((primitiveQRHFreeProg g a).run O).length ≤ Kl * (inSize g a + 2) ^ Kl)
    (hSG : SymplecticTransvectionsGenerate) (hAut : AutAlternating) (hLit : Literature)
    (hPrimLit : PrimitiveLiterature) :
    PrimitiveTheoremAClauses primitiveMainQRHFreeProg := by
  intro O hO
  refine ⟨fun f hf => ?_, fun hA => ?_⟩
  · refine mkPrimitiveMainProg_correct_of_prepared hO hf ?_
    intro g a ℓg hgood hpg _ _
    exact (primitiveQRHFreeProg_isPrimitivePolyQRHFreeOn_domain
      hSG hAut hLit hPrimLit O hO).1 g a ℓg hgood hpg (hU g ℓg (hcover g a ℓg hgood hpg))
  · obtain ⟨Kp, hKp⟩ :=
      GaloisGroups.E2E.Primitive.Cost.primitiveQRHFreeProg_cost
        hSG hAut hLit hPrimLit hO hA
    obtain ⟨Kl, hKl⟩ := hlen O hO hA
    exact mkPrimitiveMainProg_poly_cost hO hA hKp hKl

/-- **`PrimitiveTheoremAClauses` from coverage alone.** The generator-count bound is
`primitiveQRHFreeProg_len_le`, so the single remaining input is that every primitive good input
lies in `QRHFreeDomain`. -/
theorem primitiveMainQRHFreeProg_primitiveTheoremAClauses_of_cover
    (hcover : ∀ g a ℓ, GoodInput g a ℓ → IsPrimitiveGal g → QRHFreeDomain g ℓ)
    (hSG : SymplecticTransvectionsGenerate) (hAut : AutAlternating) (hLit : Literature)
    (hPrimLit : PrimitiveLiterature) :
    PrimitiveTheoremAClauses primitiveMainQRHFreeProg :=
  primitiveMainQRHFreeProg_primitiveTheoremAClauses_of_domain (U := QRHFreeDomain)
    (fun _ _ h => h) hcover primitiveQRHFreeProg_len_le hSG hAut hLit hPrimLit

/-- **`IsPrimitiveMainTheoremA` on a covered domain.** -/
theorem primitiveMainQRHFreeProg_isPrimitiveMainTheoremA_of_domain
    {U : ∀ f : ℤ[X], Labelling f → Prop}
    (hU : ∀ f ℓ, U f ℓ → QRHFreeDomain f ℓ)
    (hcover : ∀ g a ℓ, GoodInput g a ℓ → IsPrimitiveGal g → U g ℓ)
    (hlen : ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ Kl : ℕ, ∀ g a,
        ((primitiveQRHFreeProg g a).run O).length ≤ Kl * (inSize g a + 2) ^ Kl) :
    IsPrimitiveMainTheoremA (fun _ => primitiveMainQRHFreeProg) := by
  intro hSG hAut hLit hPrimLit _hAn _δ _hδ _hδ' _hQRH
  exact ⟨0, primitiveMainQRHFreeProg_primitiveTheoremAClauses_of_domain
    hU hcover hlen hSG hAut hLit hPrimLit⟩

end GaloisGroups.E2E.Primitive.Main

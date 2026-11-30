import GaloisGroups.E2E.NumberTheory.RelRoots
import GaloisGroups.E2E.NumberTheory.Reduction

/-!
# Full symmetric Galois group from two Frobenius elements (Proposition 1.2, the quintic)

Paper reference: Proposition 1.2, proof, "The quintic" (E.5): "The Frobenius elements at `𝔭₂`
and `𝔭₃` are a `5`-cycle and a transposition, so `Gal(g/F) = S_5`."

`galActionHom_surjective_of_frob`: let `F ⊆ M` be number fields with `M/F` Galois, and let
`g ∈ 𝓞 F[X]` be monic of prime degree `p`, splitting in `M`. If `g` is irreducible modulo a
nonzero prime `𝔭₂`, and separable modulo a nonzero prime `𝔭₃` with exactly `p - 2` roots in the
residue field, then `Gal(g/F)` acts on the roots of `g` in `M` as the full symmetric group.
-/

open Polynomial NumberField

namespace GaloisGroups.E2E.NumberTheory

section Sp

variable {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
  [IsGalois F M]

/-- Reduction modulo a prime of `𝓞 M` above `𝔭` factors through `𝓞 F ⧸ 𝔭`. -/
theorem mk_comp_algebraMap_rel (Q : Ideal (𝓞 M)) :
    (Ideal.Quotient.mk Q).comp (algebraMap (𝓞 F) (𝓞 M)) =
      (algebraMap (𝓞 F ⧸ Q.under (𝓞 F)) (𝓞 M ⧸ Q)).comp (Ideal.Quotient.mk (Q.under (𝓞 F))) :=
  RingHom.ext fun _ => rfl

/-- **E.5.** `Gal(g/F)` is the full symmetric group on the roots of `g` in `M` when `g` has prime
degree `p`, is irreducible modulo `𝔭₂`, and is separable modulo `𝔭₃` with `p - 2` roots in
`𝓞 F ⧸ 𝔭₃`. -/
theorem galActionHom_surjective_of_frob {g : (𝓞 F)[X]} (hg : g.Monic) {p : ℕ} (hp : p.Prime)
    (hdeg : g.natDegree = p)
    [hsplitM : Fact (((g.map (algebraMap (𝓞 F) F)).map (algebraMap F M)).Splits)]
    (𝔭₂ 𝔭₃ : Ideal (𝓞 F)) [𝔭₂.IsMaximal] [𝔭₃.IsMaximal] (h₂ : 𝔭₂ ≠ ⊥) (h₃ : 𝔭₃ ≠ ⊥)
    (hirr : Irreducible (g.map (Ideal.Quotient.mk 𝔭₂)))
    (hsep₃ : (g.map (Ideal.Quotient.mk 𝔭₃)).Separable)
    (hroots₃ : Nat.card (g.rootSet (𝓞 F ⧸ 𝔭₃)) + 2 = p) :
    Function.Surjective (Polynomial.Gal.galActionHom (g.map (algebraMap (𝓞 F) F)) M) := by
  classical
  set gF := g.map (algebraMap (𝓞 F) F) with hgF
  -- separability over the residue field `𝓞 F ⧸ 𝔭₂`, hence over `F`
  letI := Ideal.Quotient.field 𝔭₂
  have hsep₂ : (g.map (Ideal.Quotient.mk 𝔭₂)).Separable := by
    haveI : Finite (𝓞 F ⧸ 𝔭₂) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭₂ h₂
    haveI : Fintype (𝓞 F ⧸ 𝔭₂) := Fintype.ofFinite _
    exact PerfectField.separable_of_irreducible hirr
  have hpos : 0 < g.natDegree := by rw [hdeg]; exact hp.pos
  have hdisc : g.discr ≠ 0 := fun h0 =>
    discr_map_ne_zero_of_separable hg (Ideal.Quotient.mk 𝔭₂) hsep₂ hpos (by rw [h0, map_zero])
  have hsepF : gF.Separable := separable_map_of_discr hg _ (by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]; exact hdisc)
  -- the roots in `M` and in `𝓞 M`
  have hrootsM : g.aroots M = gF.aroots M := (aroots_map_relRingOfIntegers g).symm
  have hgFdeg : gF.natDegree = g.natDegree := hg.natDegree_map _
  have hcardM : Multiset.card (g.aroots M) = g.natDegree := by
    rw [hrootsM, aroots_def, splits_iff_card_roots.1 hsplitM.out, natDegree_map, hgFdeg]
  have hndM : (g.aroots M).Nodup := by
    rw [hrootsM]; exact nodup_roots hsepF.map
  have hsplitO := card_aroots_relRingOfIntegers hg hcardM hndM
  have hcardR : Fintype.card (gF.rootSet M) = p := by
    rw [card_rootSet_eq_natDegree hsepF hsplitM.out, hgFdeg, hdeg]
  let E0 : g.rootSet (𝓞 M) ≃ gF.rootSet M :=
    (relRootSetEquiv (M := M) hg).trans
      (Equiv.subtypeEquivRight fun x => by
        rw [rootSet_def, rootSet_def, Finset.mem_coe, Finset.mem_coe, hrootsM])
  haveI := IsGaloisGroup.of_isFractionRing (M ≃ₐ[F] M) (𝓞 F) (𝓞 M) F M
  -- Frobenius elements, transported to `Gal(g/F)` acting on the roots in `M`
  have hπ : ∀ σ : M ≃ₐ[F] M, ∀ a, E0 (rootPerm (M ≃ₐ[F] M) g σ a) =
      Polynomial.Gal.galActionHom gF M (Polynomial.Gal.restrict gF M σ) (E0 a) := fun σ a =>
    Subtype.ext (by rw [Polynomial.Gal.galActionHom_restrict]; rfl)
  -- the prime `𝔭₂`: a cycle through all roots
  obtain ⟨Q₂, hQ₂, hQ₂u⟩ := exists_prime_over_rel (M := M) 𝔭₂
  haveI := hQ₂
  haveI : Finite (𝓞 M ⧸ Q₂) := Ideal.finiteQuotientOfFreeOfNeBot Q₂ (ne_bot_of_under_ne_bot hQ₂u h₂)
  obtain ⟨σ₂, hσ₂⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) (M ≃ₐ[F] M) Q₂
  have hnod₂ : ((g.aroots (𝓞 M)).map (Ideal.Quotient.mk Q₂)).Nodup := by
    apply nodup_aroots_map_of_separable hg hsplitO
    rw [mk_comp_algebraMap_rel, ← Polynomial.map_map]
    subst hQ₂u
    exact hsep₂.map
  have hirr₂ : Irreducible (g.map (algebraMap (𝓞 F) (𝓞 F ⧸ Q₂.under (𝓞 F)))) := by
    subst hQ₂u
    rwa [Ideal.Quotient.algebraMap_eq]
  have hcyc : (Polynomial.Gal.galActionHom gF M (Polynomial.Gal.restrict gF M σ₂)).IsCycle ∧
      (Polynomial.Gal.galActionHom gF M (Polynomial.Gal.restrict gF M σ₂)).support =
        Finset.univ := by
    have hne : Nonempty (g.rootSet (𝓞 M)) := by
      rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card,
        natCard_rootSet Q₂ hsplitO hnod₂, hdeg]
      exact hp.pos
    obtain ⟨a⟩ := hne
    apply isCycle_of_minimalPeriod_eq_card _ (x := E0 a) _ (by rw [hcardR]; exact hp.two_le)
    rw [← minimalPeriod_eq_of_semiconj E0.injective (fun b => hπ σ₂ b) a,
      frob_minimalPeriod_of_irreducible Q₂ hg hnod₂ hσ₂ hirr₂ a, hcardR, hdeg]
  -- the prime `𝔭₃`: a transposition
  obtain ⟨Q₃, hQ₃, hQ₃u⟩ := exists_prime_over_rel (M := M) 𝔭₃
  haveI := hQ₃
  haveI : Finite (𝓞 M ⧸ Q₃) := Ideal.finiteQuotientOfFreeOfNeBot Q₃ (ne_bot_of_under_ne_bot hQ₃u h₃)
  obtain ⟨σ₃, hσ₃⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) (M ≃ₐ[F] M) Q₃
  have hnod₃ : ((g.aroots (𝓞 M)).map (Ideal.Quotient.mk Q₃)).Nodup := by
    apply nodup_aroots_map_of_separable hg hsplitO
    rw [mk_comp_algebraMap_rel, ← Polynomial.map_map]
    subst hQ₃u
    exact hsep₃.map
  have hfix₃ := card_frob_fixed Q₃ hg hsplitO hnod₃ hσ₃
  have hswap : (Polynomial.Gal.galActionHom gF M (Polynomial.Gal.restrict gF M σ₃)).IsSwap := by
    apply isSwap_of_natCard_fixed
    rw [← natCard_fixed_congr E0 _ _ (hπ σ₃), hfix₃, hcardR]
    subst hQ₃u
    exact hroots₃
  -- generation
  have hcl := Equiv.Perm.closure_prime_cycle_swap (by rw [hcardR]; exact hp) hcyc.1 hcyc.2 hswap
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hcl, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end Sp

end GaloisGroups.E2E.NumberTheory

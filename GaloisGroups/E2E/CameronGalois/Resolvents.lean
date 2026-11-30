import Mathlib
import GaloisGroups.E2E.CameronGalois.GalTransport
import GaloisGroups.E2E.CameronGalois.TopGalois

/-!
# Labelled Galois groups of resolvents

Let `L/K` be a finite Galois extension, `act : Gal(L/K) →* Sym(Ω)` an action on a finite set and
`v : Ω → L` injective and equivariant, `σ(v_ω) = v_{act(σ) ω}`. A polynomial `P ∈ K[X]` with
`P = ∏_ω (X - v_ω)` has Galois group `act(Gal(L/K))` on the labels `ω ↦ v_ω`
(`mem_galPermGroup_resolvent`). The same holds for the roots in a larger field `E` reached by an
embedding of `L` (`mem_galPermGroup_resolvent_of_tower`), for instance `E = ℂ`, with the labels
enumerated by any bijection `Fin N ≃ Ω`.

In §3.3–§3.5 the resolvents are `h` (`Ω = [r] × [m]`, `v = θ`, `act` = `blockAct`),
`∏_c (X - η_c)` (`Ω = [r]`, the top action) and `U` (`Ω = [r] × {±1}`, `symAct ∘ signHom`).
-/

namespace GaloisGroups

open Polynomial Equiv

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {Ω : Type*} [Fintype Ω] (act : Gal(L/K) →* Perm Ω) (v : Ω → L) (hv : Function.Injective v)
  (hveq : ∀ σ ω, v (act σ ω) = σ (v ω)) (P : K[X])
  (hP : P.map (algebraMap K L) = ∏ ω, (X - C (v ω)))

include hveq in
/-- **The Galois group of a resolvent is the image of the action.** -/
theorem mem_galPermGroup_resolvent [Fact ((P.map (algebraMap K L)).Splits)]
    (π : Perm Ω) : π ∈ galPermGroup P L (prodLabel P v hv hP) ↔ ∃ σ, act σ = π := by
  rw [mem_galPermGroup_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨φ, rfl⟩ := Gal.restrict_surjective P L τ
    refine ⟨φ, Equiv.ext fun ω => hv ?_⟩
    have h := congrArg Subtype.val (hτ ω)
    rw [Gal.restrict_smul, prodLabel_val, prodLabel_val] at h
    rw [hveq]
    exact h
  · rintro ⟨σ, rfl⟩
    refine ⟨Gal.restrict P L σ, fun ω => Subtype.ext ?_⟩
    rw [Gal.restrict_smul, prodLabel_val, prodLabel_val, hveq]

include hv hveq hP in
/-- **The same for the roots in a field `E ⊇ L`**, labelled through a bijection `en : ι ≃ Ω`. -/
theorem mem_galPermGroup_resolvent_of_tower {E : Type*} [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] [Fact ((P.map (algebraMap K E)).Splits)] {ι : Type*} (en : ι ≃ Ω)
    (ℓ : ι ≃ P.rootSet E) (hℓ : ∀ i, (ℓ i : E) = algebraMap L E (v (en i))) (π : Perm ι) :
    π ∈ galPermGroup P E ℓ ↔ ∃ σ, ∀ i, act σ (en i) = en (π i) := by
  haveI : Fact ((P.map (algebraMap K L)).Splits) := ⟨by rw [hP]; exact prodSplits _⟩
  have h1 : galPermGroup P E ℓ = galPermGroup P L (en.trans (prodLabel P v hv hP)) := by
    refine (galPermGroup_eq_of_map (RingEquiv.refl K) (algebraMap L E) (fun a => ?_) P P
      (en.trans (prodLabel P v hv hP)) ℓ fun i => ?_).symm
    · simp [IsScalarTower.algebraMap_apply K L E]
    · rw [hℓ]
      rfl
  rw [h1, mem_galPermGroup_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨φ, rfl⟩ := Gal.restrict_surjective P L τ
    refine ⟨φ, fun i => hv ?_⟩
    have h := congrArg Subtype.val (hτ i)
    simp only [Equiv.trans_apply] at h
    rw [Gal.restrict_smul, prodLabel_val, prodLabel_val] at h
    rw [hveq]
    exact h
  · rintro ⟨σ, hσ⟩
    refine ⟨Gal.restrict P L σ, fun i => Subtype.ext ?_⟩
    simp only [Equiv.trans_apply]
    rw [Gal.restrict_smul, prodLabel_val, prodLabel_val, ← hveq, hσ]

end GaloisGroups

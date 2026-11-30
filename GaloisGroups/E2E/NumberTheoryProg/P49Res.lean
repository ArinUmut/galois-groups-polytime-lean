import GaloisGroups.E2E.NumberTheoryProg.P49Arith
import GaloisGroups.E2E.NumberTheory.FrobLab
import GaloisGroups.E2E.NumberTheory.ScanQuot

/-!
# Proposition 4.9: residue fields of `ℤ[α_1, …, α_n]`

Let `f` be monic, `p ∤ disc f` prime, and `𝔓` a prime of `rootRing f = ℤ[α_1, …, α_n]` containing `p`.

* `exists_over`: a prime `Q` of `𝓞 L` (`L` the splitting field) lies over `𝔓`;
* **`exists_frob_at`**: some `σ ∈ Gal(f)` is a Frobenius element at `𝔓`:
  `σ α ≡ α^p (mod 𝔓)` for every root `α`;
* `finite_quot`, `isField_quot`: `rootRing f ⧸ 𝔓` is a finite field;
* `quot_induction`: a property of `rootRing f ⧸ 𝔓` closed under `+`, `·`, holding on the integers
  and on the images of the roots, holds everywhere.
-/

open Polynomial NumberField

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

variable {f : ℤ[X]}

/-- A prime of `𝓞 L` over a prime `𝔓` of `rootRing f`. -/
theorem exists_over (hf : f.Monic) (𝔓 : Ideal (rootRing f)) [𝔓.IsPrime] :
    ∃ Q : Ideal (𝓞 (fQ f).SplittingField), Q.IsPrime ∧
      Q.comap (rootRingToO f hf).toRingHom = 𝔓 := by
  letI : Algebra (rootRing f) (𝓞 (fQ f).SplittingField) := (rootRingToO f hf).toRingHom.toAlgebra
  haveI : IsScalarTower ℤ (rootRing f) (𝓞 (fQ f).SplittingField) :=
    IsScalarTower.of_algebraMap_eq fun x => by simp
  haveI : Algebra.IsIntegral (rootRing f) (𝓞 (fQ f).SplittingField) :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral (R := ℤ) x).tower_top⟩
  have hinj : Function.Injective (rootRingToO f hf) := by
    intro x y hxy
    apply Subtype.ext
    rw [← embO_rootRingToO f hf x, ← embO_rootRingToO f hf y, hxy]
  obtain ⟨Q, -, hQ, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔓
    (⊥ : Ideal (𝓞 (fQ f).SplittingField)) (by
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := hinj (by rw [map_zero]; exact hx)
      rw [this]; exact 𝔓.zero_mem)
  exact ⟨Q, hQ, hQu⟩

/-- **Frobenius at a given prime.** -/
theorem exists_frob_at (hf : f.Monic) {p : ℕ} [hp : Fact p.Prime] (hd : ¬ (p : ℤ) ∣ f.discr)
    (𝔓 : Ideal (rootRing f)) [𝔓.IsPrime] (hp𝔓 : (p : rootRing f) ∈ 𝔓) :
    ∃ σ : (fQ f).Gal, ∀ α : (fQ f).rootSet ℂ, rootElt (σ • α) - rootElt α ^ p ∈ 𝔓 := by
  set L := (fQ f).SplittingField
  have hsep : (fQ f).Separable := separable_of_not_dvd_discr hf hd
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  obtain ⟨Q, hQ, hQu⟩ := exists_over hf 𝔓
  haveI := hQ
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have : (p : rootRing f) ∈ Q.comap (rootRingToO f hf).toRingHom := hQu ▸ hp𝔓
    rwa [Ideal.mem_comap, map_natCast] at this
  have hQu' : Q.under ℤ = Ideal.span {(p : ℤ)} := under_eq_span_of_mem Q hp.out hpQ
  have hQb : Q ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hpQ
    exact hp.out.ne_zero (by exact_mod_cast hpQ)
  haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQb
  haveI := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hq : Nat.card (ℤ ⧸ Q.under ℤ) = p := natCard_residue_int Q p hQu'
  let σ' : (fQ f).Gal := σ
  refine ⟨σ', fun α => ?_⟩
  rw [← hQu, Ideal.mem_comap]
  change rootRingToO f hf (rootElt (σ' • α) - rootElt α ^ p) ∈ Q
  rw [map_sub, map_pow, rootRingToO_smul]
  have := hσ (rootRingToO f hf (rootElt α))
  rw [hq] at this
  exact this

/-- `rootRing f ⧸ 𝔓` is finite. -/
theorem finite_quot (hf : f.Monic) {p : ℕ} [hp : Fact p.Prime] (𝔓 : Ideal (rootRing f)) [𝔓.IsPrime]
    (hp𝔓 : (p : rootRing f) ∈ 𝔓) : Finite (rootRing f ⧸ 𝔓) := by
  set L := (fQ f).SplittingField
  obtain ⟨Q, hQ, hQu⟩ := exists_over hf 𝔓
  haveI := hQ
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have : (p : rootRing f) ∈ Q.comap (rootRingToO f hf).toRingHom := hQu ▸ hp𝔓
    rwa [Ideal.mem_comap, map_natCast] at this
  have hQb : Q ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hpQ
    exact hp.out.ne_zero (by exact_mod_cast hpQ)
  haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQb
  have hle : 𝔓 ≤ Q.comap (rootRingToO f hf).toRingHom := hQu.ge
  exact Finite.of_injective (Ideal.quotientMap Q (rootRingToO f hf).toRingHom hle)
    (Ideal.quotientMap_injective' hQu.le)

theorem charP_quot {p : ℕ} [hp : Fact p.Prime] (𝔓 : Ideal (rootRing f)) [𝔓.IsPrime]
    (hp𝔓 : (p : rootRing f) ∈ 𝔓) : CharP (rootRing f ⧸ 𝔓) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hp𝔓)

/-- **Induction on `rootRing f ⧸ 𝔓`.** -/
theorem quot_induction (𝔓 : Ideal (rootRing f)) (P : rootRing f ⧸ 𝔓 → Prop)
    (hroot : ∀ α : (fQ f).rootSet ℂ, P (Ideal.Quotient.mk 𝔓 (rootElt α)))
    (hint : ∀ z : ℤ, P (z : rootRing f ⧸ 𝔓)) (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) (x : rootRing f ⧸ 𝔓) : P x := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction hz using Algebra.adjoin_induction with
  | mem w hw => exact hroot ⟨w, hw⟩
  | algebraMap r =>
    have : (⟨algebraMap ℤ ℂ r, Subalgebra.algebraMap_mem _ r⟩ : rootRing f) = (r : rootRing f) := by
      apply Subtype.ext; simp
    rw [this, map_intCast]; exact hint r
  | add a b ha hb iha ihb =>
    have : (⟨a + b, Subalgebra.add_mem _ ha hb⟩ : rootRing f) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add]; exact hadd _ _ iha ihb
  | mul a b ha hb iha ihb =>
    have : (⟨a * b, Subalgebra.mul_mem _ ha hb⟩ : rootRing f) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul]; exact hmul _ _ iha ihb

end GaloisGroups.E2E.NumberTheoryProg

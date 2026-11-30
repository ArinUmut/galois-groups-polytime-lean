import Mathlib

/-!
# Proposition 1.2, step E.7: the roots of the conjugates `g^σ` are distinct

Paper reference: proof of Proposition 1.2, "Its Galois group". "A root of `g^{σ_1}` generates a
ramified extension of the completion of `L_h` at `𝔔`, and a root of `g^{σ_i}` with `i ≠ 1` an
unramified one, so `g^{σ_1}` shares no root with the other conjugates."

The completions are replaced by multiplicities in the Dedekind domain `𝓞 L`: for a root `x ∈ 𝔔`
of a monic `g` that is Eisenstein at `𝔔 ∩ R`, `deg g · v_𝔔(x) = e(𝔔|R)` (`eisenstein_exp`); for a
root `x ∈ 𝔔` of a monic `g'` over `R'` that is separable modulo `𝔔 ∩ R'`, `v_𝔔(x)` is a multiple
of `e(𝔔|R')` (`separable_exp`). If `e(𝔔|R) = e(𝔔|R')` and `deg g ≥ 2`, the two cannot hold for one
root (`no_common_root`).
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheory

section Mult

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.IsTorsionFree R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]

/-- `v_Q(x) = e(Q|𝔭) v_𝔭(x)` for `x ∈ R` nonzero. -/
theorem emult_algebraMap {𝔭 : Ideal R} {Q : Ideal S} [𝔭.IsPrime] [Q.IsPrime] [Q.LiesOver 𝔭]
    (h𝔭 : 𝔭 ≠ ⊥) (hQ : Q ≠ ⊥) {x : R} (hx : x ≠ 0) :
    emultiplicity Q (Ideal.span {algebraMap R S x}) =
      (Q.ramificationIdx R : ℕ∞) * emultiplicity 𝔭 (Ideal.span {x}) := by
  have hspan : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hv : Irreducible 𝔭 := (Ideal.prime_of_isPrime h𝔭 inferInstance).irreducible
  have hw : Irreducible Q := (Ideal.prime_of_isPrime hQ inferInstance).irreducible
  have hmul := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul (S := S) hspan hv
    hw hQ
  rw [Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 Q h𝔭, Ideal.map_span,
    Set.image_singleton] at hmul
  exact hmul

/-- `a ∈ 𝔭` gives `a ∈ Q^e`. -/
theorem algebraMap_mem_pow {𝔭 : Ideal R} {Q : Ideal S} [𝔭.IsPrime] [Q.IsPrime] [Q.LiesOver 𝔭]
    (h𝔭 : 𝔭 ≠ ⊥) {a : R} (ha : a ∈ 𝔭) : algebraMap R S a ∈ Q ^ Q.ramificationIdx R := by
  have := Ideal.le_pow_ramificationIdx' (R := R) (S := S) (p := 𝔭) (P := Q)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 Q h𝔭] at this
  exact this (Ideal.mem_map_of_mem _ ha)



theorem pow_dvd_span_iff {T : Type*} [CommRing T] [IsDedekindDomain T] (I : Ideal T) (m : ℕ) (y : T) :
    I ^ m ∣ Ideal.span {y} ↔ y ∈ I ^ m := by
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]

/-- **Eisenstein valuation.** If `g` is monic and Eisenstein at `Q ∩ R` and `x ∈ Q` is a root of
`g` in `S`, then `x ≠ 0` and `deg g · v_Q(x) = e(Q|R)`. -/
theorem eisenstein_exp (Q : Ideal S) [Q.IsPrime] (hQ : Q ≠ ⊥) {g : R[X]} (hg : g.Monic)
    (hn : 0 < g.natDegree) (heis : g.IsEisensteinAt (Q.under R)) {x : S} (hx : aeval x g = 0)
    (hxQ : x ∈ Q) :
    x ≠ 0 ∧ (g.natDegree : ℕ∞) * emultiplicity Q (Ideal.span {x}) = (Q.ramificationIdx R : ℕ∞) := by
  classical
  set P := Q.under R with hPdef
  haveI : Q.LiesOver P := ⟨rfl⟩
  have hP : P ≠ ⊥ := Ideal.under_ne_bot R hQ
  set e := Q.ramificationIdx R with hedef
  set n := g.natDegree with hndef
  have hQprime : Prime Q := Ideal.prime_of_isPrime hQ inferInstance
  have ha0 : g.coeff 0 ≠ 0 := fun h0 => heis.notMem (by rw [h0]; exact Ideal.zero_mem _)
  have ha0P : g.coeff 0 ∈ P := heis.mem hn
  -- `v_P (a₀) = 1`
  have hP1 : emultiplicity P (Ideal.span {g.coeff 0}) = ((1 : ℕ) : ℕ∞) := by
    rw [emultiplicity_eq_coe]
    refine ⟨(pow_dvd_span_iff P 1 _).2 (by rwa [pow_one]), ?_⟩
    rw [pow_dvd_span_iff]
    exact heis.notMem
  have hA : emultiplicity Q (Ideal.span {algebraMap R S (g.coeff 0)}) = ((e : ℕ) : ℕ∞) := by
    rw [emult_algebraMap hP hQ ha0, hP1, Nat.cast_one, mul_one]
  rw [emultiplicity_eq_coe, pow_dvd_span_iff, pow_dvd_span_iff] at hA
  obtain ⟨hAm, hAn⟩ := hA
  -- the equation
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hsum := aeval_eq_sum_range (p := g) x
  rw [Finset.sum_range_succ, hg.coeff_natDegree, one_smul, hx] at hsum
  rw [← hndef, hm, Finset.sum_range_succ'] at hsum
  simp only [Algebra.smul_def, pow_zero, mul_one] at hsum
  set Rr : S := ∑ i ∈ Finset.range m, algebraMap R S (g.coeff (i + 1)) * x ^ (i + 1) with hRr
  have hRrmem : Rr ∈ Q ^ (e + 1) := by
    apply Ideal.sum_mem
    intro i hi
    have h1 : algebraMap R S (g.coeff (i + 1)) ∈ Q ^ e :=
      algebraMap_mem_pow hP (heis.mem (by rw [← hndef, hm]; exact Nat.succ_lt_succ (Finset.mem_range.1 hi)))
    have h2 : x ^ (i + 1) ∈ Q := Ideal.pow_mem_of_mem Q hxQ _ (Nat.succ_pos i)
    rw [pow_succ]
    exact Ideal.mul_mem_mul h1 h2
  have hxn1 : x ^ (m + 1) = -(algebraMap R S (g.coeff 0) + Rr) := by
    linear_combination (-1 : S) * hsum
  have hxn : x ^ n = -(algebraMap R S (g.coeff 0) + Rr) := by
    rw [hm]; exact hxn1
  have hxn_mem : x ^ n ∈ Q ^ e := by
    rw [hxn]
    exact Ideal.neg_mem_iff (Q ^ e) |>.2 (Ideal.add_mem _ hAm
      (Ideal.pow_le_pow_right (Nat.le_succ e) hRrmem))
  have hxn_nmem : x ^ n ∉ Q ^ (e + 1) := by
    intro h
    apply hAn
    have : algebraMap R S (g.coeff 0) = -x ^ n - Rr := by rw [hxn]; ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.neg_mem_iff (Q ^ (e + 1)) |>.2 h) hRrmem
  have hspan : emultiplicity Q (Ideal.span {x ^ n}) = ((e : ℕ) : ℕ∞) := by
    rw [emultiplicity_eq_coe, pow_dvd_span_iff, pow_dvd_span_iff]
    exact ⟨hxn_mem, hxn_nmem⟩
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hxn_nmem (by rw [zero_pow hn.ne']; exact Ideal.zero_mem _)
  · rw [← Ideal.span_singleton_pow, emultiplicity_pow hQprime] at hspan
    exact hspan



theorem coeff_one_ne_zero_of_separable {k : Type*} [Field k] {p : k[X]} (hp : p.Separable)
    (h0 : p.coeff 0 = 0) : p.coeff 1 ≠ 0 := by
  intro h1
  have hX : (X : k[X]) ∣ p := by rw [X_dvd_iff]; exact h0
  have hX' : (X : k[X]) ∣ derivative p := by
    rw [X_dvd_iff, coeff_derivative]; simpa using h1
  exact not_isUnit_X (((separable_def p).1 hp : IsCoprime p (derivative p)).isUnit_of_dvd' hX hX')

/-- **Unramified valuation.** If `g` is monic of degree `≥ 2`, separable modulo `Q ∩ R`, and
`x ∈ Q` is a nonzero root of `g` in `S`, then `v_Q(x)` is a multiple of `e(Q|R)`. -/
theorem separable_exp (Q : Ideal S) [Q.IsPrime] (hQ : Q ≠ ⊥) {g : R[X]} (hg : g.Monic)
    (hn : 2 ≤ g.natDegree) (hsep : (g.map (Ideal.Quotient.mk (Q.under R))).Separable) {x : S}
    (hx : aeval x g = 0) (hxQ : x ∈ Q) (hx0 : x ≠ 0) :
    ∃ m : ℕ, emultiplicity Q (Ideal.span {x}) = ((Q.ramificationIdx R * m : ℕ) : ℕ∞) := by
  classical
  set P := Q.under R with hPdef
  haveI : Q.LiesOver P := ⟨rfl⟩
  have hP : P ≠ ⊥ := Ideal.under_ne_bot R hQ
  haveI hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  have hQprime : Prime Q := Ideal.prime_of_isPrime hQ inferInstance
  have hPprime : Prime P := Ideal.prime_of_isPrime hP inferInstance
  obtain ⟨m, hm⟩ : ∃ m, g.natDegree = m + 2 := ⟨g.natDegree - 2, by omega⟩
  have hsum := aeval_eq_sum_range (p := g) x
  rw [Finset.sum_range_succ, hg.coeff_natDegree, one_smul, hx, hm] at hsum
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
  simp only [Algebra.smul_def, pow_zero, mul_one, pow_one, zero_add] at hsum
  set T : S := ∑ i ∈ Finset.range m, algebraMap R S (g.coeff (i + 1 + 1)) * x ^ i + x ^ m with hT
  set B : S := algebraMap R S (g.coeff 1) + x * T with hB
  have hrel : algebraMap R S (g.coeff 0) = -(x * B) := by
    rw [hB, hT]
    have : ∑ i ∈ Finset.range m, algebraMap R S (g.coeff (i + 1 + 1)) * x ^ (i + 1 + 1) =
        x * (x * ∑ i ∈ Finset.range m, algebraMap R S (g.coeff (i + 1 + 1)) * x ^ i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linear_combination (-1 : S) * hsum - this
  have hc0Q : algebraMap R S (g.coeff 0) ∈ Q := by
    rw [hrel]; exact Q.neg_mem (Q.mul_mem_right _ hxQ)
  have hc0P : g.coeff 0 ∈ P := hc0Q
  have hmap0 : (g.map (Ideal.Quotient.mk P)).coeff 0 = 0 := by
    rw [coeff_map]; exact Ideal.Quotient.eq_zero_iff_mem.2 hc0P
  letI := Ideal.Quotient.field P
  have h1 := coeff_one_ne_zero_of_separable hsep hmap0
  rw [coeff_map] at h1
  have hc1 : algebraMap R S (g.coeff 1) ∉ Q := fun h =>
    h1 (Ideal.Quotient.eq_zero_iff_mem.2 h)
  have hBQ : B ∉ Q := by
    intro h
    apply hc1
    have : algebraMap R S (g.coeff 1) = B - x * T := by rw [hB]; ring
    rw [this]
    exact Q.sub_mem h (Q.mul_mem_right _ hxQ)
  have hB0 : B ≠ 0 := fun h => hBQ (h ▸ Q.zero_mem)
  have hc0 : g.coeff 0 ≠ 0 := by
    intro h0
    have : algebraMap R S (g.coeff 0) = 0 := by rw [h0, map_zero]
    rw [hrel] at this
    exact mul_ne_zero hx0 hB0 (neg_eq_zero.1 this)
  have hBm : emultiplicity Q (Ideal.span {B}) = 0 := by
    rw [emultiplicity_eq_zero, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hBQ
  have hxm : emultiplicity Q (Ideal.span {algebraMap R S (g.coeff 0)}) =
      emultiplicity Q (Ideal.span {x}) := by
    rw [hrel, Ideal.span_singleton_neg, ← Ideal.span_singleton_mul_span_singleton,
      emultiplicity_mul hQprime, hBm, add_zero]
  rw [emult_algebraMap hP hQ hc0] at hxm
  have hfin : FiniteMultiplicity P (Ideal.span {g.coeff 0}) :=
    FiniteMultiplicity.of_prime_left hPprime (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hc0)
  refine ⟨multiplicity P (Ideal.span {g.coeff 0}), ?_⟩
  rw [← hxm, hfin.emultiplicity_eq_multiplicity]
  push_cast
  rfl



end Mult

section Common

variable {R₁ R₂ S : Type*} [CommRing R₁] [CommRing R₂] [CommRing S] [IsDedekindDomain R₁]
  [IsDedekindDomain R₂] [IsDedekindDomain S] [Algebra R₁ S] [Algebra R₂ S]
  [Module.IsTorsionFree R₁ S] [FaithfulSMul R₁ S] [Algebra.IsIntegral R₁ S]
  [Module.IsTorsionFree R₂ S] [FaithfulSMul R₂ S] [Algebra.IsIntegral R₂ S]

/-- **E.7: no common root.** Let `x ∈ Q` be a root of `g₁` (monic of degree `≥ 2`, Eisenstein at
`Q ∩ R₁`) and of `g₂` (monic of degree `≥ 2`, separable modulo `Q ∩ R₂`). If
`e(Q|R₁) = e(Q|R₂)`, this is impossible. -/
theorem no_common_root (Q : Ideal S) [Q.IsPrime] (hQ : Q ≠ ⊥) {g₁ : R₁[X]} {g₂ : R₂[X]}
    (hg₁ : g₁.Monic) (hg₂ : g₂.Monic) (hn₁ : 2 ≤ g₁.natDegree) (hn₂ : 2 ≤ g₂.natDegree)
    (heis : g₁.IsEisensteinAt (Q.under R₁))
    (hsep : (g₂.map (Ideal.Quotient.mk (Q.under R₂))).Separable)
    (hee : Q.ramificationIdx R₁ = Q.ramificationIdx R₂) {x : S}
    (hx₁ : aeval x g₁ = 0) (hx₂ : aeval x g₂ = 0) (hxQ : x ∈ Q) : False := by
  obtain ⟨hx0, h1⟩ := eisenstein_exp Q hQ hg₁ (by omega) heis hx₁ hxQ
  obtain ⟨m, h2⟩ := separable_exp Q hQ hg₂ hn₂ hsep hx₂ hxQ hx0
  rw [h2, ← hee] at h1
  have hv : 1 ≤ emultiplicity Q (Ideal.span {x}) := by
    have : Q ^ 1 ∣ Ideal.span {x} := by rw [pow_dvd_span_iff, pow_one]; exact hxQ
    exact_mod_cast pow_dvd_iff_le_emultiplicity.1 this
  rw [h2, ← hee] at hv
  have h1' : g₁.natDegree * (Q.ramificationIdx R₁ * m) = Q.ramificationIdx R₁ := by
    exact_mod_cast h1
  have hpos : Q.ramificationIdx R₁ ≠ 0 := by
    intro h0
    rw [h0] at hv
    simp at hv
  have : g₁.natDegree * m = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpos)
    linarith [h1']
  have := Nat.eq_one_of_mul_eq_one_right this
  omega



end Common

section RingHom

variable {R₁ R₂ S : Type*} [CommRing R₁] [CommRing R₂] [CommRing S] [IsDedekindDomain R₁]
  [IsDedekindDomain R₂] [IsDedekindDomain S]

/-- **E.7 for two ring homomorphisms `ψ₁, ψ₂ : R → S`.** -/
theorem no_common_root_hom (ψ₁ : R₁ →+* S) (ψ₂ : R₂ →+* S) (hψ₁ : Function.Injective ψ₁)
    (hψ₂ : Function.Injective ψ₂) (hi₁ : ψ₁.IsIntegral) (hi₂ : ψ₂.IsIntegral)
    (Q : Ideal S) [Q.IsPrime] (hQ : Q ≠ ⊥) {g₁ : R₁[X]} {g₂ : R₂[X]}
    (hg₁ : g₁.Monic) (hg₂ : g₂.Monic) (hn₁ : 2 ≤ g₁.natDegree) (hn₂ : 2 ≤ g₂.natDegree)
    (heis : g₁.IsEisensteinAt (Q.comap ψ₁))
    (hsep : (g₂.map (Ideal.Quotient.mk (Q.comap ψ₂))).Separable)
    (hee : (letI := ψ₁.toAlgebra; Q.ramificationIdx R₁) =
      (letI := ψ₂.toAlgebra; Q.ramificationIdx R₂)) {x : S}
    (hx₁ : eval₂ ψ₁ x g₁ = 0) (hx₂ : eval₂ ψ₂ x g₂ = 0) (hxQ : x ∈ Q) : False := by
  letI := ψ₁.toAlgebra
  letI := ψ₂.toAlgebra
  haveI : Algebra.IsIntegral R₁ S := ⟨hi₁⟩
  haveI : Algebra.IsIntegral R₂ S := ⟨hi₂⟩
  haveI : FaithfulSMul R₁ S := (faithfulSMul_iff_algebraMap_injective R₁ S).2 hψ₁
  haveI : FaithfulSMul R₂ S := (faithfulSMul_iff_algebraMap_injective R₂ S).2 hψ₂
  exact no_common_root (R₁ := R₁) (R₂ := R₂) Q hQ hg₁ hg₂ hn₁ hn₂ heis hsep hee hx₁ hx₂ hxQ



end RingHom

section RootMem

/-- Roots of a monic polynomial that is Eisenstein at `Q ∩ R` lie in `Q` (general rings). -/
theorem root_mem_of_eis {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (Q : Ideal S)
    [Q.IsPrime] {g : R[X]} (hg : g.Monic) (heis : g.IsEisensteinAt (Q.under R)) {x : S}
    (hx : aeval x g = 0) : x ∈ Q := by
  apply (‹Q.IsPrime›).mem_of_pow_mem g.natDegree
  have hsum := aeval_eq_sum_range (p := g) x
  rw [Finset.sum_range_succ, hg.coeff_natDegree, one_smul, hx] at hsum
  have hrest : ∑ i ∈ Finset.range g.natDegree, g.coeff i • x ^ i ∈ Q := by
    apply Ideal.sum_mem
    intro i hi
    rw [Algebra.smul_def]
    exact Q.mul_mem_right _ (Ideal.mem_comap.1 (heis.mem (Finset.mem_range.1 hi)))
  have : x ^ g.natDegree = -∑ i ∈ Finset.range g.natDegree, g.coeff i • x ^ i := by
    linear_combination (-1 : S) * hsum
  rw [this]
  exact Q.neg_mem hrest



end RootMem

section DoubleRoot

/-- Two distinct roots of `P` in a domain that agree modulo `π` make `P.map π` non-separable. -/
theorem eq_of_isRoot_of_map_eq {R k : Type*} [CommRing R] [IsDomain R] [Field k] (π : R →+* k)
    {P : R[X]} (hsep : (P.map π).Separable) {y z : R} (hy : P.IsRoot y) (hz : P.IsRoot z)
    (h : π y = π z) : y = z := by
  by_contra hne
  obtain ⟨P₁, hP₁⟩ := dvd_iff_isRoot.2 hy
  have hz1 : P₁.IsRoot z := by
    have := hz
    rw [IsRoot.def, hP₁, eval_mul] at this
    simp only [eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨P₂, hP₂⟩ := dvd_iff_isRoot.2 hz1
  have hmap : P.map π = (X - C (π y)) * ((X - C (π y)) * P₂.map π) := by
    rw [hP₁, hP₂, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
      map_X, map_C, map_C, ← h]
  have hsq : (X - C (π y)) * (X - C (π y)) ∣ P.map π :=
    ⟨P₂.map π, by rw [hmap]; ring⟩
  exact not_isUnit_X_sub_C _ (hsep.squarefree _ hsq)

end DoubleRoot

end GaloisGroups.E2E.NumberTheory
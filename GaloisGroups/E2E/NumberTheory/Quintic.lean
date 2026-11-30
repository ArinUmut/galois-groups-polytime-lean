import Mathlib
import GaloisGroups.E2E.NumberTheory.C2Count
import GaloisGroups.E2E.NumberTheory.GaloisSp
import GaloisGroups.E2E.NumberTheory.Reduction

/-!
# Proposition 1.2, step E.4: the quintic `g` by the Chinese remainder theorem

Paper reference: proof of Proposition 1.2, "The quintic". Choose a monic quintic
`g ∈ 𝓞_F[X]` that is Eisenstein at `𝔭₁`, separable modulo every other prime above `ℓ₁`,
irreducible modulo `𝔭₂`, and congruent modulo `𝔭₃` to `u λ₁ λ₂ λ₃`.

* `exists_monic_irreducible`: monic irreducible polynomials of every degree over a finite field.
* `exists_monic_crt`: a monic quintic with prescribed coefficients modulo finitely many prime
  powers of a Dedekind domain.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheory

section FiniteField

variable (k : Type*) [Field k] [Finite k]

/-- A finite field has a monic irreducible polynomial of every positive degree. -/
theorem exists_monic_irreducible (n : ℕ) (hn : n ≠ 0) :
    ∃ q : k[X], q.Monic ∧ Irreducible q ∧ q.natDegree = n := by
  obtain ⟨p, hp⟩ := CharP.exists k
  haveI := hp
  haveI : Fact p.Prime :=
    ⟨(CharP.char_is_prime_or_zero k p).resolve_right (CharP.char_ne_zero_of_finite k p)⟩
  haveI : NeZero n := ⟨hn⟩
  haveI : Fintype (FiniteField.Extension k p n) := Fintype.ofFinite _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k (FiniteField.Extension k p n)
  have hint : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly k α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
    FiniteField.finrank_extension]

end FiniteField

section CRT

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- **CRT for monic quintics.** For finitely many distinct nonzero primes `I` with exponents `e I`
and targets `t I i ∈ R`, there is a monic quintic with `g_i ≡ t I i (mod I^{e I})`. -/
theorem exists_monic_crt (s : Finset (Ideal R)) (hprime : ∀ I ∈ s, Prime I) (e : Ideal R → ℕ)
    (t : Ideal R → Fin 5 → R) :
    ∃ g : R[X], g.Monic ∧ g.natDegree = 5 ∧ ∀ I ∈ s, ∀ i : Fin 5, g.coeff i - t I i ∈ I ^ e I := by
  have hy : ∀ i : Fin 5, ∃ y : R, ∀ I (hI : I ∈ s), y - t I i ∈ I ^ e I := fun i => by
    obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) (fun I => I) e hprime
      (fun I _ J _ h => h) (fun I => t I.1 i)
    exact ⟨y, fun I hI => hy I hI⟩
  choose y hy using hy
  have hdeg : (∑ i : Fin 5, C (y i) * X ^ (i : ℕ)).degree < 5 := by
    exact_mod_cast degree_sum_fin_lt y
  have hcoeff : ∀ i : Fin 5, (X ^ 5 + ∑ j : Fin 5, C (y j) * X ^ (j : ℕ)).coeff i = y i := by
    intro i
    fin_cases i <;> simp [coeff_X_pow, Fin.sum_univ_five]
  refine ⟨X ^ 5 + ∑ i : Fin 5, C (y i) * X ^ (i : ℕ), monic_X_pow_add hdeg, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · intro I hI i
    rw [hcoeff]; exact hy i I hI



end CRT

section Quintic

open NumberField

variable {F : Type*} [Field F] [NumberField F]

theorem eq_of_coeff_quintic {S : Type*} [Semiring S] {p q : S[X]} (hp : p.Monic) (hq : q.Monic)
    (dp : p.natDegree = 5) (dq : q.natDegree = 5) (h : ∀ i : Fin 5, p.coeff i = q.coeff i) :
    p = q := by
  ext n
  rcases lt_trichotomy n 5 with hn | rfl | hn
  · exact h ⟨n, hn⟩
  · have e1 := hp.coeff_natDegree
    have e2 := hq.coeff_natDegree
    rw [dp] at e1
    rw [dq] at e2
    rw [e1, e2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- **E.4: the quintic.** For three distinct maximal ideals `𝔭₁, 𝔭₂, 𝔭₃` of `𝓞 F`, a prime
`ℓ₁ ≠ 5` in `𝔭₁` and not in `𝔭₂, 𝔭₃`, and `|𝓞 F / 𝔭₃| ≥ 3`, there is a monic quintic
`g ∈ 𝓞 F [X]` that is Eisenstein at `𝔭₁`, separable modulo every other prime above `ℓ₁`,
irreducible modulo `𝔭₂`, and `≡ u λ₁ λ₂ λ₃` modulo `𝔭₃` with `u` an irreducible quadratic and the
`λ_i = X - a_i` distinct. -/
theorem exists_quintic (𝔭₁ 𝔭₂ 𝔭₃ : Ideal (𝓞 F)) [h1 : 𝔭₁.IsMaximal] [h2 : 𝔭₂.IsMaximal]
    [h3 : 𝔭₃.IsMaximal] (n1 : 𝔭₁ ≠ ⊥) (n2 : 𝔭₂ ≠ ⊥) (n3 : 𝔭₃ ≠ ⊥) (d12 : 𝔭₁ ≠ 𝔭₂)
    (d13 : 𝔭₁ ≠ 𝔭₃) (d23 : 𝔭₂ ≠ 𝔭₃) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ5 : ℓ ≠ 5)
    (hℓ1 : (ℓ : 𝓞 F) ∈ 𝔭₁) (hℓ2 : (ℓ : 𝓞 F) ∉ 𝔭₂) (hℓ3 : (ℓ : 𝓞 F) ∉ 𝔭₃)
    (hcard : 3 ≤ Nat.card (𝓞 F ⧸ 𝔭₃)) :
    ∃ g : (𝓞 F)[X], g.Monic ∧ g.natDegree = 5 ∧ g.IsEisensteinAt 𝔭₁ ∧
      (∀ 𝔮 : Ideal (𝓞 F), 𝔮.IsMaximal → 𝔮 ≠ 𝔭₁ → (ℓ : 𝓞 F) ∈ 𝔮 →
        (g.map (Ideal.Quotient.mk 𝔮)).Separable) ∧
      Irreducible (g.map (Ideal.Quotient.mk 𝔭₂)) ∧
      ∃ (u : (𝓞 F ⧸ 𝔭₃)[X]) (a : Fin 3 → 𝓞 F ⧸ 𝔭₃), u.Monic ∧ Irreducible u ∧
        u.natDegree = 2 ∧ Function.Injective a ∧
        g.map (Ideal.Quotient.mk 𝔭₃) = u * ∏ i, (X - C (a i)) := by
  classical
  -- residue data
  letI := Ideal.Quotient.field 𝔭₂
  letI := Ideal.Quotient.field 𝔭₃
  haveI : Finite (𝓞 F ⧸ 𝔭₂) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭₂ n2
  haveI : Finite (𝓞 F ⧸ 𝔭₃) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭₃ n3
  obtain ⟨q2, hq2m, hq2i, hq2d⟩ := exists_monic_irreducible (𝓞 F ⧸ 𝔭₂) 5 (by norm_num)
  obtain ⟨u, hum, hui, hud⟩ := exists_monic_irreducible (𝓞 F ⧸ 𝔭₃) 2 (by norm_num)
  haveI : Fintype (𝓞 F ⧸ 𝔭₃) := Fintype.ofFinite _
  obtain ⟨a⟩ : Nonempty (Fin 3 ↪ 𝓞 F ⧸ 𝔭₃) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hcard)
  have hℓne : (ℓ : 𝓞 F) ≠ 0 := natCast_ne_zero_ringOfIntegers hℓ.ne_zero
  -- the target polynomial modulo `𝔭₃`
  set Q3 : (𝓞 F ⧸ 𝔭₃)[X] := u * ∏ i, (X - C (a i)) with hQ3
  have hprodm : (∏ i : Fin 3, (X - C (a i))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hQ3m : Q3.Monic := hum.mul hprodm
  have hQ3d : Q3.natDegree = 5 := by
    rw [hQ3, hum.natDegree_mul hprodm, hud, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  -- an element of `𝔭₁ ∖ 𝔭₁²`
  obtain ⟨π, hπ1, hπ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ 𝔭₁ n1 h1.ne_top 1
  rw [pow_one] at hπ1
  -- lifts
  choose l2 hl2 using fun i : Fin 5 => Ideal.Quotient.mk_surjective (q2.coeff i)
  choose l3 hl3 using fun i : Fin 5 => Ideal.Quotient.mk_surjective (Q3.coeff i)
  -- the other primes above `ℓ`
  haveI hmaxZ : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).2
      (Nat.prime_iff_prime_int.1 hℓ)).isMaximal (by simpa using hℓ.ne_zero)
  have hfin : {𝔮 : Ideal (𝓞 F) | 𝔮.IsMaximal ∧ (ℓ : 𝓞 F) ∈ 𝔮 ∧ 𝔮 ≠ 𝔭₁}.Finite := by
    refine ((IsDedekindDomain.primesOver_finite (Ideal.span {(ℓ : ℤ)}) (𝓞 F))).subset ?_
    rintro 𝔮 ⟨hm, hq, -⟩
    haveI := hm
    exact ⟨hm.isPrime, ⟨(under_eq_span_of_mem' 𝔮 hℓ hq).symm⟩⟩
  set others := hfin.toFinset with hothers
  set s : Finset (Ideal (𝓞 F)) := insert 𝔭₁ (insert 𝔭₂ (insert 𝔭₃ others)) with hs
  let t : Ideal (𝓞 F) → Fin 5 → 𝓞 F := fun I i =>
    if I = 𝔭₁ then (if i = 0 then π else 0) else if I = 𝔭₂ then l2 i
    else if I = 𝔭₃ then l3 i else (if i = 0 then -1 else 0)
  let e : Ideal (𝓞 F) → ℕ := fun I => if I = 𝔭₁ then 2 else 1
  have hmem_others : ∀ I ∈ others, I.IsMaximal ∧ (ℓ : 𝓞 F) ∈ I ∧ I ≠ 𝔭₁ := fun I hI => by
    rw [hothers, Set.Finite.mem_toFinset] at hI; exact hI
  have hprime : ∀ I ∈ s, Prime I := by
    intro I hI
    have hmax : I.IsMaximal ∧ I ≠ ⊥ := by
      rw [hs, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at hI
      rcases hI with rfl | rfl | rfl | hI
      · exact ⟨h1, n1⟩
      · exact ⟨h2, n2⟩
      · exact ⟨h3, n3⟩
      · obtain ⟨hm, hq, -⟩ := hmem_others I hI
        exact ⟨hm, fun h0 => hℓne (by rw [h0] at hq; exact (Ideal.mem_bot.1 hq))⟩
    exact Ideal.prime_of_isPrime hmax.2 hmax.1.isPrime
  obtain ⟨g, hgm, hgd, hg⟩ := exists_monic_crt s hprime e t
  have hpow : ∀ I, I ^ e I ≤ I := fun I => Ideal.pow_le_self (by simp only [e]; split_ifs <;> norm_num)
  have hcoef : ∀ I ∈ s, ∀ i : Fin 5, (g.map (Ideal.Quotient.mk I)).coeff i =
      Ideal.Quotient.mk I (t I i) := by
    intro I hI i
    rw [coeff_map]
    exact Ideal.Quotient.eq.2 (hpow I (hg I hI i))
  have hs1 : 𝔭₁ ∈ s := by simp [hs]
  have hs2 : 𝔭₂ ∈ s := by simp [hs]
  have hs3 : 𝔭₃ ∈ s := by simp [hs]
  have hmapm : ∀ I : Ideal (𝓞 F), I.IsMaximal → (g.map (Ideal.Quotient.mk I)).Monic :=
    fun I _ => hgm.map _
  have hmapd : ∀ I : Ideal (𝓞 F), I.IsMaximal → (g.map (Ideal.Quotient.mk I)).natDegree = 5 :=
    fun I _ => by rw [hgm.natDegree_map, hgd]
  refine ⟨g, hgm, hgd, ?_, ?_, ?_, u, a, hum, hui, hud, a.injective, ?_⟩
  · -- Eisenstein at `𝔭₁`
    have hd1 : ∀ i : Fin 5, g.coeff i - t 𝔭₁ i ∈ 𝔭₁ ^ 2 := fun i => by
      have := hg 𝔭₁ hs1 i
      simpa [e] using this
    have ht1 : ∀ i : Fin 5, t 𝔭₁ i ∈ 𝔭₁ := fun i => by
      simp only [t, if_true]; split_ifs
      · exact hπ1
      · exact Submodule.zero_mem _
    refine ⟨?_, ?_, ?_⟩
    · rw [hgm.leadingCoeff]; exact (Ideal.ne_top_iff_one _).1 h1.ne_top
    · intro n hn
      rw [hgd] at hn
      have h2 := Ideal.add_mem 𝔭₁ (Ideal.pow_le_self (by norm_num) (hd1 ⟨n, hn⟩)) (ht1 ⟨n, hn⟩)
      simpa using h2
    · intro hmem
      apply hπ2
      have h0 := hd1 ⟨0, by norm_num⟩
      have : g.coeff 0 - t 𝔭₁ ⟨0, by norm_num⟩ ∈ 𝔭₁ ^ 2 := h0
      have hπ' : π = g.coeff 0 - (g.coeff 0 - t 𝔭₁ ⟨0, by norm_num⟩) := by
        simp [t]
      rw [hπ']
      exact Ideal.sub_mem _ hmem h0
  · -- separable modulo the other primes above `ℓ`
    intro 𝔮 hm hne hq
    haveI := hm
    letI := Ideal.Quotient.field 𝔮
    have hs𝔮 : 𝔮 ∈ s := by
      simp only [hs, Finset.mem_insert, hothers, Set.Finite.mem_toFinset]
      exact Or.inr (Or.inr (Or.inr ⟨hm, hq, hne⟩))
    have h𝔮2 : 𝔮 ≠ 𝔭₂ := fun h => hℓ2 (h ▸ hq)
    have h𝔮3 : 𝔮 ≠ 𝔭₃ := fun h => hℓ3 (h ▸ hq)
    have heq : g.map (Ideal.Quotient.mk 𝔮) = X ^ 5 - C (1 : 𝓞 F ⧸ 𝔮) := by
      apply eq_of_coeff_quintic (hmapm 𝔮 hm) (monic_X_pow_sub_C _ (by norm_num))
        (hmapd 𝔮 hm) (by rw [natDegree_X_pow_sub_C])
      intro i
      rw [hcoef 𝔮 hs𝔮 i]
      simp only [t, if_neg hne, if_neg h𝔮2, if_neg h𝔮3]
      fin_cases i <;> simp only [coeff_sub, coeff_X_pow, coeff_C] <;> simp
    rw [heq]
    have h5 : ((5 : ℕ) : 𝓞 F ⧸ 𝔮) ≠ 0 := by
      intro h0
      have hmem : ((5 : ℕ) : 𝓞 F) ∈ 𝔮 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact h0
      have hu := under_eq_span_of_mem' 𝔮 hℓ hq
      have h5' : ((5 : ℕ) : ℤ) ∈ 𝔮.under ℤ := by
        rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hmem
      rw [hu, Ideal.mem_span_singleton] at h5'
      exact hℓ5 ((Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).1 (by exact_mod_cast h5'))
    exact separable_X_pow_sub_C (1 : 𝓞 F ⧸ 𝔮) h5 one_ne_zero
  · -- irreducible modulo `𝔭₂`
    have heq : g.map (Ideal.Quotient.mk 𝔭₂) = q2 := by
      apply eq_of_coeff_quintic (hmapm 𝔭₂ h2) hq2m (hmapd 𝔭₂ h2) (by rw [hq2d])
      intro i
      rw [hcoef 𝔭₂ hs2 i]
      simp only [t, if_neg d12.symm, if_true]
      exact hl2 i
    rw [heq]; exact hq2i
  · -- `≡ u λ₁ λ₂ λ₃` modulo `𝔭₃`
    have heq : g.map (Ideal.Quotient.mk 𝔭₃) = Q3 := by
      apply eq_of_coeff_quintic (hmapm 𝔭₃ h3) hQ3m (hmapd 𝔭₃ h3) hQ3d
      intro i
      rw [hcoef 𝔭₃ hs3 i]
      simp only [t, if_neg d13.symm, if_neg d23.symm, if_true]
      exact hl3 i
    rw [heq]



end Quintic

section Factorization

variable {k : Type*} [Field k] [Finite k]

theorem separable_u_mul_lin (u : k[X]) (a : Fin 3 → k) (hui : Irreducible u)
    (hud : u.natDegree = 2) (ha : Function.Injective a) :
    (u * ∏ i, (X - C (a i))).Separable := by
  have hsu : u.Separable := PerfectField.separable_of_irreducible hui
  have hsp : (∏ i, (X - C (a i))).Separable :=
    (separable_prod_X_sub_C_iff' (s := Finset.univ) (f := a)).2 (fun i _ j _ h => ha h)
  have hcop : IsCoprime u (∏ i, (X - C (a i))) := by
    apply IsCoprime.prod_right
    intro i _
    apply (Irreducible.coprime_iff_not_dvd hui).2
    intro hdvd
    have hdeg := natDegree_le_of_dvd hdvd (X_sub_C_ne_zero (a i))
    rw [hud, natDegree_X_sub_C] at hdeg
    omega
  exact hsu.mul hsp hcop

omit [Finite k] in
theorem isRoot_u_mul_lin (u : k[X]) (a : Fin 3 → k) (hui : Irreducible u)
    (hud : u.natDegree = 2) (x : k) :
    (u * ∏ i, (X - C (a i))).IsRoot x ↔ ∃ i, x = a i := by
  rw [IsRoot.def, eval_mul, mul_eq_zero, eval_prod]
  constructor
  · rintro (h | h)
    · exfalso
      have := degree_eq_one_of_irreducible_of_root hui h
      rw [degree_eq_natDegree hui.ne_zero, hud] at this
      norm_num at this
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
      exact ⟨i, by simpa [sub_eq_zero] using hi⟩
  · rintro ⟨i, rfl⟩
    right
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)



end Factorization

section Symm

open NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- **E.4 and E.5 together.** The quintic `g` of `exists_quintic` has Galois group `S₅` over `F`:
in every Galois extension `M/F` in which `g` splits, `Gal(g/F)` acts on the roots as the full
symmetric group. -/
theorem exists_quintic_symm (𝔭₁ 𝔭₂ 𝔭₃ : Ideal (𝓞 F)) [h1 : 𝔭₁.IsMaximal] [h2 : 𝔭₂.IsMaximal]
    [h3 : 𝔭₃.IsMaximal] (n1 : 𝔭₁ ≠ ⊥) (n2 : 𝔭₂ ≠ ⊥) (n3 : 𝔭₃ ≠ ⊥) (d12 : 𝔭₁ ≠ 𝔭₂)
    (d13 : 𝔭₁ ≠ 𝔭₃) (d23 : 𝔭₂ ≠ 𝔭₃) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ5 : ℓ ≠ 5)
    (hℓ1 : (ℓ : 𝓞 F) ∈ 𝔭₁) (hℓ2 : (ℓ : 𝓞 F) ∉ 𝔭₂) (hℓ3 : (ℓ : 𝓞 F) ∉ 𝔭₃)
    (hcard : 3 ≤ Nat.card (𝓞 F ⧸ 𝔭₃)) :
    ∃ g : (𝓞 F)[X], g.Monic ∧ g.natDegree = 5 ∧ g.IsEisensteinAt 𝔭₁ ∧
      (∀ 𝔮 : Ideal (𝓞 F), 𝔮.IsMaximal → 𝔮 ≠ 𝔭₁ → (ℓ : 𝓞 F) ∈ 𝔮 →
        (g.map (Ideal.Quotient.mk 𝔮)).Separable) ∧
      (g.map (algebraMap (𝓞 F) F)).Separable ∧
      ∀ (M : Type*) [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
        [Fact (((g.map (algebraMap (𝓞 F) F)).map (algebraMap F M)).Splits)],
        Function.Surjective (Polynomial.Gal.galActionHom (g.map (algebraMap (𝓞 F) F)) M) := by
  classical
  obtain ⟨g, hgm, hgd, hE, hsep, hirr, u, a, hum, hui, hud, ha, hg3⟩ :=
    exists_quintic 𝔭₁ 𝔭₂ 𝔭₃ n1 n2 n3 d12 d13 d23 hℓ hℓ5 hℓ1 hℓ2 hℓ3 hcard
  have hgsepF : (g.map (algebraMap (𝓞 F) F)).Separable := by
    letI := Ideal.Quotient.field 𝔭₂
    haveI : Finite (𝓞 F ⧸ 𝔭₂) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭₂ n2
    have hs2 : (g.map (Ideal.Quotient.mk 𝔭₂)).Separable := PerfectField.separable_of_irreducible hirr
    have hd := discr_map_ne_zero_of_separable hgm (Ideal.Quotient.mk 𝔭₂) hs2 (by rw [hgd]; norm_num)
    have hd' : g.discr ≠ 0 := fun h0 => hd (by rw [h0, map_zero])
    apply separable_map_of_discr hgm
    intro h0
    exact hd' ((FaithfulSMul.algebraMap_injective (𝓞 F) F) (by rw [h0, map_zero]))
  refine ⟨g, hgm, hgd, hE, hsep, hgsepF, fun M _ _ _ _ hspl => ?_⟩
  letI := Ideal.Quotient.field 𝔭₃
  haveI : Finite (𝓞 F ⧸ 𝔭₃) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭₃ n3
  have hsep3 : (g.map (Ideal.Quotient.mk 𝔭₃)).Separable := by
    rw [hg3]; exact separable_u_mul_lin u a hui hud ha
  have hroots : Nat.card (g.rootSet (𝓞 F ⧸ 𝔭₃)) + 2 = 5 := by
    have hset : g.rootSet (𝓞 F ⧸ 𝔭₃) = Set.range a := by
      ext x
      rw [mem_rootSet', Set.mem_range]
      constructor
      · rintro ⟨-, hx⟩
        have : (g.map (Ideal.Quotient.mk 𝔭₃)).IsRoot x := by
          rw [IsRoot.def, ← eval₂_id, eval₂_map]
          simpa [aeval_def, Ideal.Quotient.algebraMap_eq] using hx
        rw [hg3, isRoot_u_mul_lin u a hui hud] at this
        obtain ⟨i, hi⟩ := this
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, rfl⟩
        refine ⟨(hgm.map _).ne_zero, ?_⟩
        have : (g.map (Ideal.Quotient.mk 𝔭₃)).IsRoot (a i) := by
          rw [hg3, isRoot_u_mul_lin u a hui hud]; exact ⟨i, rfl⟩
        simpa [aeval_def, Ideal.Quotient.algebraMap_eq, IsRoot.def, eval₂_eq_eval_map] using this
    rw [hset, Nat.card_range_of_injective ha]
    simp
  exact galActionHom_surjective_of_frob hgm (by norm_num) hgd 𝔭₂ 𝔭₃ n2 n3 hirr hsep3 hroots

end Symm

end GaloisGroups.E2E.NumberTheory
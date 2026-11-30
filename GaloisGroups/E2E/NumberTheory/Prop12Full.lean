import GaloisGroups.E2E.NumberTheory.Prop12Exists
import GaloisGroups.E2E.NumberTheory.E3Primes

/-!
# Proposition 1.2: the number-theoretic reduction, from `e3_primes` to a primitive `f`

Paper reference: proof of Proposition 1.2. From three primes `ℓ_j ∤ 30 disc h` at which `h` has a
root (`e3_primes`), construct degree-one primes `𝔭_j` of `F = ℚ(γ)`, the quintic `g`
(`exists_quintic_symm`), and apply `prop12_math`.

* `exists_degOne_prime`: a root of `h mod ℓ` gives a degree-one prime of `𝓞 F` above `ℓ`.
* `exists_int_sub_mem`: for a degree-one prime every element is congruent to a rational integer.
-/

open Polynomial NumberField

namespace GaloisGroups.E2E.NumberTheory

section Primes

variable {F : Type*} [Field F] [NumberField F]

/-- A root of `h mod ℓ` gives a degree-one prime above `ℓ` (Kummer–Dedekind). -/
theorem exists_degOne_prime (θ : 𝓞 F) (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤) (ℓ : ℕ)
    [Fact ℓ.Prime] (hl : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr)
    (hroot : 0 < ((minpoly ℤ θ).map (Int.castRingHom (ZMod ℓ))).roots.toFinset.card) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ (ℓ : 𝓞 F) ∈ P ∧ P.inertiaDeg ℤ = 1 := by
  have hpe := not_dvd_exponent_of_not_dvd_discr θ hθ hl
  have hcard := card_degOne_primesOver hpe
  rw [← hcard] at hroot
  obtain ⟨⟨⟨P, hP⟩, hdeg⟩⟩ := Nat.card_pos_iff.1 hroot |>.1
  haveI := hP.1
  have hu : P.under ℤ = Ideal.span {(ℓ : ℤ)} := hP.2.over.symm
  have hmem : (ℓ : 𝓞 F) ∈ P := by
    have : (ℓ : ℤ) ∈ P.under ℤ := by rw [hu]; exact Ideal.subset_span rfl
    rwa [Ideal.under, Ideal.mem_comap, map_natCast] at this
  have hne : P ≠ ⊥ := fun h0 => natCast_ne_zero_ringOfIntegers (Fact.out : ℓ.Prime).ne_zero
    (by rw [h0] at hmem; exact Ideal.mem_bot.1 hmem)
  exact ⟨P, Ideal.IsPrime.isMaximal hP.1 hne, hmem, hdeg⟩

/-- For a prime of degree one over `ℓ`, every algebraic integer is congruent to a rational
integer. -/
theorem exists_int_sub_mem (P : Ideal (𝓞 F)) [P.IsMaximal] {ℓ : ℕ} [Fact ℓ.Prime]
    (hmem : (ℓ : 𝓞 F) ∈ P) (hdeg : P.inertiaDeg ℤ = 1) (x : 𝓞 F) :
    ∃ a : ℤ, x - (a : 𝓞 F) ∈ P := by
  classical
  have hu : P.under ℤ = Ideal.span {(ℓ : ℤ)} := under_eq_span_of_mem' P (Fact.out) hmem
  haveI : (P.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ P
  haveI : P.LiesOver (P.under ℤ) := ⟨rfl⟩
  have hfin : Module.finrank (ℤ ⧸ P.under ℤ) (𝓞 F ⧸ P) = 1 := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal (P.under ℤ) P]; exact hdeg
  letI := Ideal.Quotient.field (P.under ℤ)
  letI := Ideal.Quotient.field P
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 hfin
  obtain ⟨c₀, h1⟩ := hv 1
  obtain ⟨c, hc⟩ := hv (Ideal.Quotient.mk P x)
  have hc₀ : c₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1
    exact one_ne_zero h1.symm
  have hx : Ideal.Quotient.mk P x = (c * c₀⁻¹) • (1 : 𝓞 F ⧸ P) := by
    rw [← h1, ← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀, mul_one]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (c * c₀⁻¹)
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq, hx, ← ha]
  simp [Algebra.smul_def]


end Primes


section Main

open GaloisGroups.E2E in
/-- **Proposition 1.2 from `θ` and three primes.** -/
theorem prop12_of_theta {F : Type} [Field F] [NumberField F] (θ : 𝓞 F)
    (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤) {ℓ₁ ℓ₂ ℓ₃ : ℕ} [Fact ℓ₁.Prime] [Fact ℓ₂.Prime]
    [Fact ℓ₃.Prime] (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    (h30₁ : ¬ ℓ₁ ∣ 30) (h30₃ : ¬ ℓ₃ ∣ 30)
    (hd₁ : ¬ (ℓ₁ : ℤ) ∣ (minpoly ℤ θ).discr) (hd₂ : ¬ (ℓ₂ : ℤ) ∣ (minpoly ℤ θ).discr)
    (hd₃ : ¬ (ℓ₃ : ℤ) ∣ (minpoly ℤ θ).discr)
    (hr₁ : 0 < ((minpoly ℤ θ).map (Int.castRingHom (ZMod ℓ₁))).roots.toFinset.card)
    (hr₂ : 0 < ((minpoly ℤ θ).map (Int.castRingHom (ZMod ℓ₂))).roots.toFinset.card)
    (hr₃ : 0 < ((minpoly ℤ θ).map (Int.castRingHom (ZMod ℓ₃))).roots.toFinset.card) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = 5 ^ (minpoly ℤ θ).natDegree ∧ IsPrimitiveGal f := by
  classical
  obtain ⟨P₁, m₁, mem₁, deg₁⟩ := exists_degOne_prime θ hθ ℓ₁ hd₁ hr₁
  obtain ⟨P₂, m₂, mem₂, deg₂⟩ := exists_degOne_prime θ hθ ℓ₂ hd₂ hr₂
  obtain ⟨P₃, m₃, mem₃, deg₃⟩ := exists_degOne_prime θ hθ ℓ₃ hd₃ hr₃
  have hne : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {P : Ideal (𝓞 F)}, (ℓ : 𝓞 F) ∈ P → P ≠ ⊥ :=
    fun {ℓ} _ {P} hm h0 => natCast_ne_zero_ringOfIntegers (Fact.out : ℓ.Prime).ne_zero
      (by rw [h0] at hm; exact Ideal.mem_bot.1 hm)
  have hdist : ∀ {ℓ ℓ' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime] {P Q : Ideal (𝓞 F)} [P.IsMaximal],
      ℓ ≠ ℓ' → (ℓ : 𝓞 F) ∈ P → (ℓ' : 𝓞 F) ∈ Q → P ≠ Q := by
    intro ℓ ℓ' _ _ P Q _ hne hm hm' hPQ
    subst hPQ
    exact hne (eq_of_mem_of_mem P Fact.out Fact.out hm hm')
  have hnot : ∀ {ℓ ℓ' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime] {P : Ideal (𝓞 F)} [P.IsMaximal],
      ℓ ≠ ℓ' → (ℓ' : 𝓞 F) ∈ P → (ℓ : 𝓞 F) ∉ P := by
    intro ℓ ℓ' _ _ P _ hne hm' hm
    exact hne (eq_of_mem_of_mem P Fact.out Fact.out hm hm')
  haveI := m₁
  haveI := m₂
  haveI := m₃
  have hcard : 3 ≤ Nat.card (𝓞 F ⧸ P₃) := by
    have h1 := absNorm_eq_pow_of_mem P₃ (Fact.out : ℓ₃.Prime) mem₃
    rw [deg₃, pow_one] at h1
    have h2 : Nat.card (𝓞 F ⧸ P₃) = Ideal.absNorm P₃ := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [h2, h1]
    have h2le := (Fact.out : ℓ₃.Prime).two_le
    have : ℓ₃ ≠ 2 := fun h => h30₃ (h ▸ (by norm_num : 2 ∣ 30))
    omega
  have h5 : ℓ₁ ≠ 5 := fun h => h30₁ (h ▸ (by norm_num : 5 ∣ 30))
  obtain ⟨g, hgm, hgd, hE, hsepo, hgsep, hsymm⟩ := exists_quintic_symm P₁ P₂ P₃ (hne mem₁)
    (hne mem₂) (hne mem₃) (hdist h12 mem₁ mem₂) (hdist h13 mem₁ mem₃) (hdist h23 mem₂ mem₃)
    (Fact.out : ℓ₁.Prime) h5 mem₁ (hnot h12 mem₂) (hnot h13 mem₃) hcard
  have hdF : ¬ (ℓ₁ : ℤ) ∣ NumberField.discr F := fun hdv =>
    hd₁ (hdv.trans (discr_dvd_discr_minpoly θ hθ))
  have hunr : ∀ 𝔮 : Ideal (𝓞 F), 𝔮.IsPrime → (ℓ₁ : 𝓞 F) ∈ 𝔮 → 𝔮.ramificationIdx ℤ = 1 := by
    intro 𝔮 h𝔮 hm
    have := (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F)
      (Nat.prime_iff_prime_int.1 (Fact.out : ℓ₁.Prime))).1 hdF 𝔮 h𝔮 (by simpa using hm)
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := ℤ)
  let S : QSetup F :=
    { θ := θ, hθ := hθ, g := g, hgm := hgm, hgd := hgd, 𝔭₁ := P₁, max1 := m₁, ne1 := hne mem₁
      ℓ := ℓ₁, hℓ := Fact.out, hℓ𝔭 := mem₁
      hres := exists_int_sub_mem P₁ mem₁ deg₁
      heis := hE, hsep := hsepo, hunr := hunr, hdisc := hd₁ }
  exact prop12_math S hgsep hsymm



open GaloisGroups.E2E in
/-- **Proposition 1.2, from three primes (no choice of field).** Let `h ∈ ℤ[X]` be monic
irreducible and `ℓ₁, ℓ₂, ℓ₃` distinct primes not dividing `30 disc h` at which `h` has a root.
Then there is a monic `f ∈ ℤ[X]` of degree `5^{deg h}` with primitive Galois group. -/
theorem prop12_of_primes {h : ℤ[X]} (hh : h.Monic) (hirr : Irreducible h) (hk : 2 ≤ h.natDegree)
    {ℓ₁ ℓ₂ ℓ₃ : ℕ} (hp₁ : ℓ₁.Prime) (hp₂ : ℓ₂.Prime) (hp₃ : ℓ₃.Prime)
    (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    (hn₁ : ¬ ℓ₁ ∣ 30 * h.discr.natAbs) (hn₂ : ¬ ℓ₂ ∣ 30 * h.discr.natAbs)
    (hn₃ : ¬ ℓ₃ ∣ 30 * h.discr.natAbs)
    (hr₁ : @rootCountMod h ℓ₁ ⟨hp₁⟩ ≠ 0) (hr₂ : @rootCountMod h ℓ₂ ⟨hp₂⟩ ≠ 0)
    (hr₃ : @rootCountMod h ℓ₃ ⟨hp₃⟩ ≠ 0) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = 5 ^ h.natDegree ∧ IsPrimitiveGal f := by
  classical
  haveI : Fact ℓ₁.Prime := ⟨hp₁⟩
  haveI : Fact ℓ₂.Prime := ⟨hp₂⟩
  haveI : Fact ℓ₃.Prime := ⟨hp₃⟩
  have hirrQ : Irreducible (fQ h) := by
    have := (hh.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
    rwa [algebraMap_int_eq] at this
  have hsep : (fQ h).Separable := hirrQ.separable
  set L := (fQ h).SplittingField
  haveI : NumberField L := ⟨⟩
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  haveI hfact : Fact (((fQ h).map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits _⟩
  obtain ⟨β, hβQ⟩ : ∃ β : L, aeval β (fQ h) = 0 := by
    have hcard : 0 < Multiset.card ((fQ h).aroots L) := by
      rw [Polynomial.aroots_def, splits_iff_card_roots.1 hfact.out, natDegree_map,
        hh.natDegree_map]
      omega
    obtain ⟨β, hβ⟩ := Multiset.card_pos_iff_exists_mem.1 hcard
    exact ⟨β, (mem_aroots.1 hβ).2⟩
  have hβ : aeval β h = 0 := by
    have : aeval β (h.map (algebraMap ℤ ℚ)) = 0 := by rw [algebraMap_int_eq]; exact hβQ
    rw [aeval_map_algebraMap] at this
    exact this
  obtain ⟨θ, hθ, hmin⟩ := exists_gen_fixedField hh hirrQ hβ
  have hdz : ∀ {ℓ : ℕ}, ¬ ℓ ∣ 30 * h.discr.natAbs → ¬ (ℓ : ℤ) ∣ h.discr := fun {ℓ} hn hdv =>
    hn (dvd_mul_of_dvd_right (Int.natCast_dvd.1 hdv) 30)
  have h30 : ∀ {ℓ : ℕ}, ¬ ℓ ∣ 30 * h.discr.natAbs → ¬ ℓ ∣ 30 := fun {ℓ} hn hdv =>
    hn (dvd_mul_of_dvd_left hdv _)
  have key := prop12_of_theta θ hθ (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) h12 h13 h23 (h30 hn₁) (h30 hn₃)
    (by rw [hmin]; exact hdz hn₁) (by rw [hmin]; exact hdz hn₂) (by rw [hmin]; exact hdz hn₃)
    (by rw [hmin]; exact Nat.pos_of_ne_zero hr₁) (by rw [hmin]; exact Nat.pos_of_ne_zero hr₂)
    (by rw [hmin]; exact Nat.pos_of_ne_zero hr₃)
  rw [hmin] at key
  exact key



open GaloisGroups.E2E in
/-- **Proposition 1.2, mathematical content under QRH.** Under `QRH δ` and `AnalyticLiterature`
there is `K` such that for every monic irreducible `h ∈ ℤ[X]` of degree `k ≥ 2` and size `s` there are
three distinct primes `ℓ_j ≤ K (k+s+2)^{K/δ}`, `ℓ_j ∤ 30 disc h`, at each of which `h` has a root,
and a monic `f ∈ ℤ[X]` of degree `5^k` with primitive Galois group. -/
theorem prop12_math_full {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) :
    ∃ K : ℕ, ∀ h : ℤ[X], h.Monic → Irreducible h → 2 ≤ h.natDegree →
      (∃ l₁ l₂ l₃ : ℕ, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
        ∀ l ∈ ({l₁, l₂, l₃} : Set ℕ), l.Prime ∧ ¬ l ∣ 30 * h.discr.natAbs ∧
          (l : ℝ) ≤ K * (((h.natDegree + polySize h + 2 : ℕ)) : ℝ) ^ ((K : ℝ) / δ) ∧
          ∃ _ : Fact l.Prime, 0 < rootCountMod h l) ∧
      ∃ f : ℤ[X], f.Monic ∧ f.natDegree = 5 ^ h.natDegree ∧ IsPrimitiveGal f := by
  obtain ⟨K, hK⟩ := e3_primes hδ0 hδ hQRH hlit
  refine ⟨K, fun h hh hirr hk => ?_⟩
  obtain ⟨l₁, l₂, l₃, h12, h13, h23, hl⟩ := hK h hh hirr hk
  refine ⟨⟨l₁, l₂, l₃, h12, h13, h23, hl⟩, ?_⟩
  obtain ⟨hp₁, hn₁, -, F₁, hr₁⟩ := hl l₁ (by simp)
  obtain ⟨hp₂, hn₂, -, F₂, hr₂⟩ := hl l₂ (by simp)
  obtain ⟨hp₃, hn₃, -, F₃, hr₃⟩ := hl l₃ (by simp)
  exact prop12_of_primes hh hirr hk hp₁ hp₂ hp₃ h12 h13 h23 hn₁ hn₂ hn₃ (by
    have : F₁ = ⟨hp₁⟩ := Subsingleton.elim _ _
    subst this; exact hr₁.ne') (by
    have : F₂ = ⟨hp₂⟩ := Subsingleton.elim _ _
    subst this; exact hr₂.ne') (by
    have : F₃ = ⟨hp₃⟩ := Subsingleton.elim _ _
    subst this; exact hr₃.ne')

end Main

end GaloisGroups.E2E.NumberTheory
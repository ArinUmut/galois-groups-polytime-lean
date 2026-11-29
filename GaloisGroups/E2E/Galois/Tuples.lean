import GaloisGroups.E2E.Galois.Lemma25

/-!
# Lemma 2.5 for ordered tuples

The proof of Lemma 2.5 replaces a tuple `(a_1, …, a_t)` of distinct roots by the set
`{α_{a_i} + iB : 1 ≤ i ≤ t}` for an integer `B` larger than `2 max |α_i| + 2`.

* `tupleSet B a`: the set `{a_i + iB}`; `TupleSep S t B`: `x + iB ≠ y + jB` for `x, y ∈ S` and
  `i ≠ j`. Under `TupleSep`, the encoding is injective on tuples with values in `S`
  (`tupleSet_injective`) and gives `t`-sets (`card_tupleSet`); it commutes with field homomorphisms
  (`image_tupleSet`).
* `tupleSep_of_norm_lt`, `exists_tupleSep_cauchyBound`: in `ℂ`, `‖x‖ < B/2` on `S` implies
  `TupleSep S t B`, and for the roots of a nonzero polynomial such a `B` exists by Cauchy's bound.
  `TupleSep.of_map` transports the condition along an injective field homomorphism, for instance
  from the complex roots to the splitting field.
* `exists_tuplePhi_injective`, `lemma_2_5_tuples`: Lemma 2.5 for the action of the labelled Galois
  group on injective tuples `Fin t ↪ ι` of labels.
-/

namespace GaloisGroups

open Polynomial

open scoped Pointwise

section TupleSet

variable {L : Type*} [Field L] [DecidableEq L]

/-- The set `{a_i + iB : 1 ≤ i ≤ t}` encoding the tuple `a`. -/
def tupleSet {t : ℕ} (B : ℕ) (a : Fin t → L) : Finset L :=
  Finset.univ.image fun i : Fin t => a i + (((i : ℕ) + 1 : ℕ) : L) * (B : L)

/-- The separation condition on `B`: `x + iB ≠ y + jB` for `x, y ∈ S` and `i ≠ j`. -/
def TupleSep (S : Set L) (t B : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i j : Fin t, i ≠ j →
    x + (((i : ℕ) + 1 : ℕ) : L) * (B : L) ≠ y + (((j : ℕ) + 1 : ℕ) : L) * (B : L)

theorem card_tupleSet {S : Set L} {t B : ℕ} (hB : TupleSep S t B) {a : Fin t → L}
    (ha : ∀ i, a i ∈ S) : (tupleSet B a).card = t := by
  rw [tupleSet, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  by_contra hij
  exact hB _ (ha i) _ (ha j) i j hij h

/-- **Distinct tuples give distinct sets** (proof of Lemma 2.5). -/
theorem tupleSet_injective {S : Set L} {t B : ℕ} (hB : TupleSep S t B) {a a' : Fin t → L}
    (ha : ∀ i, a i ∈ S) (ha' : ∀ i, a' i ∈ S) (h : tupleSet B a = tupleSet B a') : a = a' := by
  funext i
  have hmem : a i + (((i : ℕ) + 1 : ℕ) : L) * (B : L) ∈ tupleSet B a' := by
    rw [← h]
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
  by_cases hij : j = i
  · subst hij
    exact (add_right_cancel hj).symm
  · exact absurd hj (hB _ (ha' j) _ (ha i) j i hij)

/-- The encoding commutes with field homomorphisms, which fix the integers `iB`. -/
theorem image_tupleSet {L' : Type*} [Field L'] [DecidableEq L'] (σ : L →+* L') {t : ℕ} (B : ℕ)
    (a : Fin t → L) : (tupleSet B a).image σ = tupleSet B fun i => σ (a i) := by
  rw [tupleSet, tupleSet, Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp

omit [DecidableEq L] in
/-- `TupleSep` can be checked after an injective field homomorphism. -/
theorem TupleSep.of_map {L' : Type*} [Field L'] (σ : L →+* L') {S : Set L} {t B : ℕ}
    (h : TupleSep (σ '' S) t B) : TupleSep S t B := by
  intro x hx y hy i j hij hxy
  apply h (σ x) ⟨x, hx, rfl⟩ (σ y) ⟨y, hy, rfl⟩ i j hij
  have := congrArg σ hxy
  simpa using this

end TupleSet

section Complex

/-- **The paper's choice of `B`.** If all elements of `S ⊆ ℂ` have absolute value less than `B/2`,
then `B` separates tuples. -/
theorem tupleSep_of_norm_lt {S : Set ℂ} {t B : ℕ} (hS : ∀ x ∈ S, ‖x‖ < B / 2) :
    TupleSep S t B := by
  intro x hx y hy i j hij h
  set k : ℤ := ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) with hk
  have hxy : x - y = (k : ℂ) * (B : ℂ) := by
    rw [hk]
    push_cast at h ⊢
    linear_combination h
  have h1 : ‖x - y‖ < B := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ < B / 2 + B / 2 := add_lt_add (hS x hx) (hS y hy)
      _ = B := by ring
  have hk0 : k ≠ 0 := by
    intro h0
    apply hij
    ext
    omega
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have := Int.one_le_abs hk0
    exact_mod_cast this
  rw [hxy, norm_mul, Complex.norm_intCast, Complex.norm_natCast] at h1
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  nlinarith

/-- For the roots of a nonzero complex polynomial, Cauchy's bound gives a separating `B`. -/
theorem exists_tupleSep_cauchyBound {p : ℂ[X]} (hp : p ≠ 0) (t : ℕ) :
    ∃ B : ℕ, TupleSep {x | p.IsRoot x} t B := by
  refine ⟨⌈2 * (p.cauchyBound : ℝ)⌉₊ + 1, tupleSep_of_norm_lt fun x hx => ?_⟩
  have h1 : ‖x‖ < (p.cauchyBound : ℝ) := by
    have := IsRoot.norm_lt_cauchyBound hp hx
    exact_mod_cast this
  have h2 : 2 * (p.cauchyBound : ℝ) ≤ ⌈2 * (p.cauchyBound : ℝ)⌉₊ := Nat.le_ceil _
  push_cast
  linarith

end Complex

section Labelled

variable {K : Type*} [Field K] (f : K[X]) (E : Type*) [Field E] [Algebra K E]
  [Fact ((f.map (algebraMap K E)).Splits)] {ι : Type*} (e : ι ≃ f.rootSet E)

open scoped Classical

/-- `φ_c` of the set encoding the tuple `a` of labels. -/
noncomputable def tuplePhi (t B c : ℕ) (a : Fin t ↪ ι) : f.SplittingField :=
  phi (2 * t) (c : f.SplittingField) (tupleSet B fun i => labelRoot f E e (a i))

theorem tuplePhi_smul (t B c : ℕ) (π : galPermGroup f E e) (a : Fin t ↪ ι) :
    tuplePhi f E e t B c (π • a) = labelRho f E e π (tuplePhi f E e t B c a) := by
  have h := map_phi ((labelRho f E e π : Gal(f.SplittingField/K)) :
    f.SplittingField →+* f.SplittingField) (2 * t) c (tupleSet B fun i => labelRoot f E e (a i))
  rw [RingHom.coe_coe] at h
  have h2 := image_tupleSet ((labelRho f E e π : Gal(f.SplittingField/K)) :
    f.SplittingField →+* f.SplittingField) B fun i => labelRoot f E e (a i)
  rw [RingHom.coe_coe] at h2
  rw [tuplePhi, tuplePhi, h, h2]
  congr 2
  funext i
  rw [smul_apply, labelRoot_smul]

/-- The labelled roots satisfy `TupleSep` in the splitting field when their images in `E` do. -/
theorem tupleSep_labelRoot {t B : ℕ}
    (h : TupleSep (Set.range fun i => (e i : E)) t B) :
    TupleSep (Set.range (labelRoot f E e)) t B := by
  apply TupleSep.of_map (algebraMap f.SplittingField E)
  convert h using 1
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (algebraMap_splittingFieldLabel f E e i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, algebraMap_splittingFieldLabel f E e i⟩

variable [Fintype ι] [CharZero K]

/-- **The separating integer for tuples.** -/
theorem exists_tuplePhi_injective {t B : ℕ} (hB : TupleSep (Set.range (labelRoot f E e)) t B) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 2 * t * (Fintype.card (Fin t ↪ ι)).choose 2 + 1 ∧
      Function.Injective (tuplePhi f E e t B c) := by
  have hmem : ∀ (a : Fin t ↪ ι) i, labelRoot f E e (a i) ∈ Set.range (labelRoot f E e) :=
    fun a i => ⟨a i, rfl⟩
  have hinj : Function.Injective fun a : Fin t ↪ ι => tupleSet B fun i => labelRoot f E e (a i) := by
    intro a a' h
    have h' := tupleSet_injective hB (hmem a) (hmem a') h
    ext i
    exact labelRoot_injective f E e (congrFun h' i)
  obtain ⟨c, h1, h2, h3⟩ := exists_separating_nat (L := f.SplittingField)
    (fun a : Fin t ↪ ι => tupleSet B fun i => labelRoot f E e (a i)) hinj
    (fun a => card_tupleSet hB (hmem a)) le_rfl
  exact ⟨c, h1, h2, fun a a' h => h3 h⟩

omit [CharZero K] in
/-- **Lemma 2.5 for ordered tuples.** For `B` with `TupleSep` and `c` making `φ_c` injective on the
encoded tuples, the resolvent over the injective tuples `Fin t ↪ ι` has coefficients in `K`, its
monic irreducible factors correspond to the orbits of the labelled Galois group on tuples, and
`φ_c(a)` is a root of the factor of the orbit of `a'` exactly when `a` lies in that orbit. -/
theorem lemma_2_5_tuples (hf : f.Separable) (t B c : ℕ)
    (hc : Function.Injective (tuplePhi f E e t B c)) :
    ∃ R : K[X], R.map (algebraMap K f.SplittingField) = ∏ a, (X - C (tuplePhi f E e t B c a)) ∧
      Nonempty (MulAction.orbitRel.Quotient (galPermGroup f E e) (Fin t ↪ ι) ≃
        {p : K[X] // p.Monic ∧ Irreducible p ∧ p ∣ R}) ∧
      (∀ a a' : Fin t ↪ ι, aeval (tuplePhi f E e t B c a) (minpoly K (tuplePhi f E e t B c a')) = 0 ↔
        a ∈ MulAction.orbit (galPermGroup f E e) a') := by
  have : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hf
  obtain ⟨R, hR⟩ := exists_resolvent (labelRho f E e) (tuplePhi f E e t B c)
    (labelRho_surjective f E e) (tuplePhi_smul f E e t B c)
  exact ⟨R, hR, ⟨orbitFactorEquiv (labelRho f E e) (tuplePhi f E e t B c) hR
    (labelRho_surjective f E e) hc (tuplePhi_smul f E e t B c)⟩,
    aeval_minpoly_eq_zero_iff (labelRho f E e) (tuplePhi f E e t B c)
      (labelRho_surjective f E e) hc (tuplePhi_smul f E e t B c)⟩

end Labelled

end GaloisGroups

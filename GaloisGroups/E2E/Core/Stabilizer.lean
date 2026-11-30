import Mathlib
import GaloisGroups.E2E.Core.Primitivity
import GaloisGroups.E2E.Galois.Lemma23

/-!
# Orbits and factors; the fields `K_t`; the `(t+1)`-transitivity test (B.14, B.15)

* `minpoly_eq_iff_exists_smul`, `orbitsFactors`: two roots of `g ∈ F[X]` have the same minimal
  polynomial over `F` iff they lie in one `Gal(g/F)`-orbit; over number fields `F ⊆ ℂ` this is the
  contract `OrbitsFactors`.
* `finrank_adjoin_roots_le` (B.14): adjoining `t` roots of a nonzero `f` gives a field of degree
  at most `(deg f)^t`; `K_t = F(α_1, …, α_t)` has degree at most `n^t`.
* `isMultiplyPretransitive_iff_fix` (group theory): for distinct points `a_0, …, a_{k-1}`, the
  action is `k`-transitive iff for every `s < k` the pointwise stabilizer of `a_0, …, a_{s-1}` is
  transitive on the remaining points.
* `transitive_iff_irreducible` (field side of Lemma 2.3): the pointwise stabilizer of
  `α_0, …, α_{s-1}` is transitive on the other roots iff the cofactor
  `f_s = ∏_{β ≠ α_i} (X - β)` lies in `K_s[X]` and is irreducible there.
* `transitivity_test` (Lemma 2.3, B.15): `Gal(L/F)` is `k`-transitive on the roots iff every
  iterated cofactor `f_s`, `s < k`, is irreducible over `K_s`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

section Orbits

variable {F : Type*} [Field F] (g : F[X]) (E : Type*) [Field E] [Algebra F E]
  [Fact ((g.map (algebraMap F E)).Splits)]

theorem minpoly_eq_sfRoot (x : g.rootSet E) :
    minpoly F (x : E) = minpoly F (sfRoot g E x) := by
  conv_lhs => rw [← sfEmb_rootsEquivRootsAux_symm g E x]
  exact minpoly.algHom_eq (sfEmb g E) (sfEmb g E).injective _

/-- **Orbits and factors.** Two roots of `g` have the same minimal polynomial over `F` iff an
element of `Gal(g/F)` maps the first to the second. -/
theorem minpoly_eq_iff_exists_smul (α β : g.rootSet E) :
    minpoly F (α : E) = minpoly F (β : E) ↔ ∃ σ : g.Gal, σ • α = β := by
  rw [minpoly_eq_sfRoot g E α, minpoly_eq_sfRoot g E β, eq_comm, Normal.minpoly_eq_iff_mem_orbit,
    MulAction.mem_orbit_iff]
  exact exists_congr fun σ => (galSMul_eq_iff g E σ α β).symm

end Orbits

/-- **Contract `OrbitsFactors`** (B.15). -/
theorem orbitsFactors : OrbitsFactors := fun _ g _ α β => minpoly_eq_iff_exists_smul g ℂ α β

/-! ### B.14: the degree of `K_t` -/

section Degree

variable {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]

/-- Adjoining `|S|` roots of a nonzero `f` gives a finite extension of degree at most
`(deg f)^|S|`. -/
theorem finrank_adjoin_roots_le (f : F[X]) (hf : f ≠ 0) (S : Finset E)
    (hS : ∀ x ∈ S, aeval x f = 0) :
    FiniteDimensional F (adjoin F (S : Set E)) ∧
      Module.finrank F (adjoin F (S : Set E)) ≤ f.natDegree ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : adjoin F ((∅ : Finset E) : Set E) = ⊥ := by simp
    rw [h]
    exact ⟨inferInstance, by simp⟩
  | insert a S ha ih =>
    obtain ⟨hfd, hle⟩ := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have haf : aeval a f = 0 := hS a (Finset.mem_insert_self a S)
    have hint : IsIntegral F a := (IsAlgebraic.isIntegral ⟨f, hf, haf⟩)
    have hfa : FiniteDimensional F F⟮a⟯ := adjoin.finiteDimensional hint
    have hdeg : Module.finrank F F⟮a⟯ ≤ f.natDegree := by
      rw [adjoin.finrank hint]
      exact natDegree_le_of_dvd (minpoly.dvd F a haf) hf
    have heq : adjoin F ((insert a S : Finset E) : Set E) = F⟮a⟯ ⊔ adjoin F (S : Set E) := by
      rw [Finset.coe_insert, Set.insert_eq, adjoin_union]
    rw [heq, Finset.card_insert_of_notMem ha, pow_succ']
    exact ⟨inferInstance, (finrank_sup_le _ _).trans (Nat.mul_le_mul hdeg hle)⟩

/-- `[K_t : F] ≤ n^t` for `K_t = F(α_1, …, α_t)`, `α_i` roots of `f`. -/
theorem finrank_adjoinFamily_le (f : F[X]) (hf : f ≠ 0) {t : ℕ} (α : Fin t → E)
    (hα : ∀ i, aeval (α i) f = 0) :
    Module.finrank F (adjoin F (Set.range α)) ≤ f.natDegree ^ t := by
  classical
  have h := finrank_adjoin_roots_le f hf (Finset.univ.image α) (by simpa using hα)
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
  · have ht : t = 0 := by
      by_contra ht
      have := hα ⟨0, Nat.pos_of_ne_zero ht⟩
      rw [eq_C_of_natDegree_eq_zero h0, aeval_C,
        map_eq_zero_iff _ (algebraMap F E).injective] at this
      exact hf (by rw [eq_C_of_natDegree_eq_zero h0, this, C_0])
    subst ht
    simpa using h.2
  · exact h.2.trans (Nat.pow_le_pow_right h0 ((Finset.card_image_le).trans (by simp)))
end Degree

/-! ### Multiple transitivity through pointwise stabilizers -/

section Group

variable {G X : Type*} [Group G] [MulAction G X]

/-- The hypothesis of the transitivity test: for each `s < k`, the pointwise stabilizer of
`a_0, …, a_{s-1}` is transitive on the other points. -/
def StabTransitive (G : Type*) [Group G] [MulAction G X] {k : ℕ} (a : Fin k ↪ X) : Prop :=
  ∀ s : ℕ, s < k → ∀ y z : X, (∀ i : Fin k, (i : ℕ) < s → a i ≠ y) →
    (∀ i : Fin k, (i : ℕ) < s → a i ≠ z) →
    ∃ g : G, (∀ i : Fin k, (i : ℕ) < s → g • a i = a i) ∧ g • y = z

theorem exists_smul_eq_prefix {k : ℕ} (a x : Fin k ↪ X) (h : StabTransitive G a) :
    ∀ s ≤ k, ∃ g : G, ∀ i : Fin k, (i : ℕ) < s → g • x i = a i := by
  intro s
  induction s with
  | zero => intro _; exact ⟨1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ s ih =>
    intro hs
    obtain ⟨g, hg⟩ := ih (by omega)
    let j : Fin k := ⟨s, by omega⟩
    have hy : ∀ i : Fin k, (i : ℕ) < s → a i ≠ g • x j := by
      intro i hi heq
      rw [← hg i hi] at heq
      have h2 := congrArg Fin.val (x.injective (MulAction.injective g heq))
      simp only [j] at h2
      omega
    have hz : ∀ i : Fin k, (i : ℕ) < s → a i ≠ a j := by
      intro i hi heq
      have h2 := congrArg Fin.val (a.injective heq)
      simp only [j] at h2
      omega
    obtain ⟨g', hfix, hmove⟩ := h s (by omega) _ _ hy hz
    refine ⟨g' * g, fun i hi => ?_⟩
    rw [mul_smul]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [hg i hi, hfix i hi]
    · have : i = j := Fin.ext hi
      rw [this, hmove]

/-- `k`-transitivity is the transitivity of the iterated pointwise stabilizers. -/
theorem isMultiplyPretransitive_iff_fix [Finite X] {k : ℕ} (a : Fin k ↪ X) :
    MulAction.IsMultiplyPretransitive G X k ↔ StabTransitive G a := by
  constructor
  · intro hk s hs y z hy hz
    have hcard : k ≤ Nat.card X := by
      have := Finite.card_le_of_embedding a
      simpa using this
    haveI : MulAction.IsMultiplyPretransitive G X (s + 1) :=
      MulAction.isMultiplyPretransitive_of_le (by omega) hcard
    have inj : ∀ w : X, (∀ i : Fin k, (i : ℕ) < s → a i ≠ w) →
        Function.Injective
          (fun i : Fin (s + 1) => if h : (i : ℕ) < s then a ⟨i, by omega⟩ else w) := by
      intro w hw i j hij
      simp only at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by simpa using congrArg Fin.val (a.injective hij))
      · exact absurd hij (hw _ hi)
      · exact absurd hij.symm (hw _ hj)
      · apply Fin.ext; omega
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (⟨_, inj y hy⟩ : Fin (s + 1) ↪ X) ⟨_, inj z hz⟩
    refine ⟨g, fun i hi => ?_, ?_⟩
    · have h2 := congrArg (fun e : Fin (s + 1) ↪ X => e ⟨i, by omega⟩) hg
      simpa [hi] using h2
    · have h2 := congrArg (fun e : Fin (s + 1) ↪ X => e ⟨s, by omega⟩) hg
      simpa using h2
  · intro h
    refine ⟨fun x y => ?_⟩
    obtain ⟨gx, hgx⟩ := exists_smul_eq_prefix a x h k le_rfl
    obtain ⟨gy, hgy⟩ := exists_smul_eq_prefix a y h k le_rfl
    refine ⟨gy⁻¹ * gx, ?_⟩
    ext i
    rw [smul_apply, mul_smul, hgx i i.2, inv_smul_eq_iff, hgy i i.2]

end Group

/-! ### The field side: transitive stabilizer ⇔ irreducible cofactor -/

section FieldSide

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
  [IsGalois F L] (f : F[X]) {s : ℕ} (α : Fin s → L)

open Classical in
/-- The roots of `f` other than `α_0, …, α_{s-1}`. -/
noncomputable def restRoots : Finset (f.rootSet L) :=
  Finset.univ.filter fun β => ∀ i, (β : L) ≠ α i

theorem mem_restRoots (β : f.rootSet L) : β ∈ restRoots F f α ↔ ∀ i, (β : L) ≠ α i := by
  simp [restRoots]

theorem aeval_eq_zero_of_map_eq_prod {p : (adjoinFamily F α)[X]}
    (hp : p.map (algebraMap (adjoinFamily F α) L) = ∏ β ∈ restRoots F f α, (X - C (β : L)))
    {β : f.rootSet L} (hβ : β ∈ restRoots F f α) : aeval (β : L) p = 0 := by
  rw [aeval_def, ← eval_map, hp, eval_prod]
  exact Finset.prod_eq_zero hβ (by simp)

/-- **Lemma 2.3, field side.** For monic separable `f` split in `L` and `s` elements `α_i` of `L`
such that some root differs from all `α_i`: the pointwise stabilizer of the `α_i` is transitive on
the other roots iff the cofactor `∏_{β ≠ α_i} (X - β)` is an irreducible polynomial over
`K_s = F(α_0, …, α_{s-1})`. -/
theorem transitive_iff_irreducible (hmon : f.Monic) (hsep : f.Separable)
    (hspl : (f.map (algebraMap F L)).Splits) (hne : (restRoots F f α).Nonempty) :
    (∀ β ∈ restRoots F f α, ∀ β' ∈ restRoots F f α,
        ∃ σ : Gal(L/F), (∀ i, σ (α i) = α i) ∧ σ (β : L) = β') ↔
      ∃ p : (adjoinFamily F α)[X], Irreducible p ∧
        p.map (algebraMap (adjoinFamily F α) L) = ∏ β ∈ restRoots F f α, (X - C (β : L)) := by
  obtain ⟨_, h2, h3⟩ := lemma_2_3 F α f hmon hsep hspl
  have hint : ∀ β : f.rootSet L, IsIntegral (adjoinFamily F α) (β : L) := fun β =>
    (Algebra.IsIntegral.isIntegral (R := F) (β : L)).tower_top
  constructor
  · intro htr
    obtain ⟨β₀, hβ₀⟩ := hne
    refine ⟨minpoly _ (β₀ : L), minpoly.irreducible (hint β₀), ?_⟩
    rw [h2 β₀]
    congr 1
    ext β'
    rw [mem_orbitFinset, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨σ, rfl⟩
      rw [mem_restRoots] at hβ₀ ⊢
      intro i heq
      have hσ := (mem_pointwiseStab_iff F α σ).1 σ.2 i
      apply hβ₀ i
      apply (σ : Gal(L/F)).injective
      rw [hσ, ← heq]
      rfl
    · intro hβ'
      obtain ⟨σ, hσα, hσβ⟩ := htr β₀ hβ₀ β' hβ'
      exact ⟨⟨σ, (mem_pointwiseStab_iff F α σ).2 hσα⟩, Subtype.ext hσβ⟩
  · rintro ⟨p, hirr, hp⟩ β hβ β' hβ'
    have e1 := minpoly.eq_of_irreducible hirr (aeval_eq_zero_of_map_eq_prod F f α hp hβ)
    have e2 := minpoly.eq_of_irreducible hirr (aeval_eq_zero_of_map_eq_prod F f α hp hβ')
    exact (h3 β' β).1 (e2.symm.trans e1)

end FieldSide

/-! ### The `(t+1)`-transitivity test -/

section Test

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
  [IsGalois F L] (f : F[X])

/-- The first `s` points of `a`, as elements of `L`. -/
def prefixRoots {k : ℕ} (a : Fin k ↪ f.rootSet L) (s : ℕ) (hs : s ≤ k) : Fin s → L :=
  fun i => (a (Fin.castLE hs i) : L)

/-- **Lemma 2.3, the transitivity test (B.15).** For distinct roots `a_0, …, a_{k-1}` of a monic
separable `f` split in `L`, `Gal(L/F)` acts `k`-transitively on the roots iff for every `s < k`
the cofactor `f_s = ∏_{β ≠ a_0, …, a_{s-1}} (X - β)` is an irreducible polynomial over
`K_s = F(a_0, …, a_{s-1})`. -/
theorem transitivity_test (hmon : f.Monic) (hsep : f.Separable)
    (hspl : (f.map (algebraMap F L)).Splits) {k : ℕ} (a : Fin k ↪ f.rootSet L) :
    MulAction.IsMultiplyPretransitive Gal(L/F) (f.rootSet L) k ↔
      ∀ s (hs : s < k), ∃ p : (adjoinFamily F (prefixRoots F f a s hs.le))[X], Irreducible p ∧
        p.map (algebraMap _ L) =
          ∏ β ∈ restRoots F f (prefixRoots F f a s hs.le), (X - C (β : L)) := by
  rw [isMultiplyPretransitive_iff_fix a]
  refine forall_congr' fun s => ?_
  refine ⟨fun h hs => ?_, fun h hs => ?_⟩
  all_goals
    have hne : (restRoots F f (prefixRoots F f a s hs.le)).Nonempty := by
      refine ⟨a ⟨s, hs⟩, (mem_restRoots F f _ _).2 fun i heq => ?_⟩
      have h2 := congrArg Fin.val (a.injective (Subtype.ext heq))
      have h3 : (i : ℕ) < s := i.2
      simp only [Fin.val_castLE] at h2 <;> omega
  · rw [← transitive_iff_irreducible F f _ hmon hsep hspl hne]
    intro β hβ β' hβ'
    rw [mem_restRoots] at hβ hβ'
    obtain ⟨g, hg, hgβ⟩ := h hs β β'
      (fun i hi heq => hβ ⟨i, hi⟩ (by rw [← heq]; rfl))
      (fun i hi heq => hβ' ⟨i, hi⟩ (by rw [← heq]; rfl))
    refine ⟨g, fun i => ?_, congrArg Subtype.val hgβ⟩
    have := congrArg Subtype.val (hg (Fin.castLE hs.le i) i.2)
    exact this
  · have h' := (transitive_iff_irreducible F f _ hmon hsep hspl hne).2 (h hs)
    intro y z hy hz
    obtain ⟨σ, hσ, hσy⟩ := h' y ((mem_restRoots F f _ _).2 fun i heq =>
        hy (Fin.castLE hs.le i) i.2 (Subtype.ext heq.symm))
      z ((mem_restRoots F f _ _).2 fun i heq => hz (Fin.castLE hs.le i) i.2 (Subtype.ext heq.symm))
    refine ⟨σ, fun i hi => Subtype.ext ?_, Subtype.ext hσy⟩
    exact hσ ⟨i, hi⟩

end Test

end GaloisGroups.E2E.Core

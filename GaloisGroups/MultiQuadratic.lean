import Mathlib
import GaloisGroups.LemmaS

/-!
# Kummer theory for multi-quadratic extensions

Let `K ⊆ E` be fields with `2 ≠ 0`, let `δ : ι → K` be nonzero and let `r i ∈ E` with
`r i ^ 2 = δ i`. Put `M = K(r i : i ∈ ι)`.

* **Square test** (`exists_sq_mem_adjoin_image_iff`): `d ∈ K` is a square in `K(r j : j ∈ s)` iff
  `d * ∏ j ∈ t, δ j` is a square in `K` for some `t ⊆ s`.
* **Degree formula** (`finrank_mul_card_relations`): `[K(r j : j ∈ s) : K]` times the number of
  `t ⊆ s` with `∏ j ∈ t, δ j` a square is `2 ^ #s`.
* **Relation module** (`relationModule`): the `𝔽₂`-subspace of `v : ι → ZMod 2` with
  `∏ i, δ i ^ v i` a square in `K`. Then `[M : K] = 2 ^ (#ι - dim R)` (`finrank_adjoin_range`).
* **Norm test** (`relationModule_ne_bot_iff`): if a finite 2-group acts transitively on `ι` and
  `δ` is equivariant for an action on `K` by ring automorphisms, then `R ≠ 0` iff the norm
  `∏ i, δ i` is a square in `K` (via Lemma S).

The single quadratic step is `exists_sq_mem_adjoin_iff`: for `x ^ 2 ∈ F` and `d ∈ F`, `d` is a
square in `F⟮x⟯` iff `d` or `d * x ^ 2` is a square in `F`.
-/

open IntermediateField Module Polynomial

namespace GaloisGroups

section QuadraticStep

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem isIntegral_of_sq_mem {F : IntermediateField K E} {x : E} (hx : x ^ 2 ∈ F) :
    IsIntegral F x := by
  have h2 : IsIntegral F (x ^ 2) := by
    have : x ^ 2 = algebraMap F E ⟨x ^ 2, hx⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  exact IsIntegral.of_pow (by norm_num : 0 < 2) h2

/-- Elements of `F⟮x⟯` with `x ^ 2 ∈ F` have the form `f + g * x` with `f, g ∈ F`. -/
theorem exists_eq_add_mul_of_mem_adjoin {F : IntermediateField K E} {x : E} (hx : x ^ 2 ∈ F)
    {z : E} (hz : z ∈ adjoin F {x}) : ∃ f ∈ F, ∃ g ∈ F, z = f + g * x := by
  let T : Subalgebra F E :=
    { carrier := {z | ∃ f ∈ F, ∃ g ∈ F, z = f + g * x}
      mul_mem' := by
        rintro _ _ ⟨f, hf, g, hg, rfl⟩ ⟨f', hf', g', hg', rfl⟩
        refine ⟨f * f' + g * g' * x ^ 2, ?_, f * g' + g * f', ?_, by ring⟩
        · exact F.add_mem (F.mul_mem hf hf') (F.mul_mem (F.mul_mem hg hg') hx)
        · exact F.add_mem (F.mul_mem hf hg') (F.mul_mem hg hf')
      add_mem' := by
        rintro _ _ ⟨f, hf, g, hg, rfl⟩ ⟨f', hf', g', hg', rfl⟩
        exact ⟨f + f', F.add_mem hf hf', g + g', F.add_mem hg hg', by ring⟩
      algebraMap_mem' := fun c => ⟨c, c.2, 0, F.zero_mem, by simp⟩ }
  have hle : Algebra.adjoin F {x} ≤ T :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨0, F.zero_mem, 1, F.one_mem, by ring⟩)
  have hz' : z ∈ Algebra.adjoin F {x} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (isIntegral_of_sq_mem hx).isAlgebraic]
    exact hz
  obtain ⟨f, hf, g, hg, h⟩ := hle hz'
  exact ⟨f, hf, g, hg, h⟩

/-- **Quadratic step.** For `x ^ 2 ∈ F` and `d ∈ F`: `d` is a square in `F⟮x⟯` iff `d` or
`d * x ^ 2` is a square in `F`. -/
theorem exists_sq_mem_adjoin_iff {F : IntermediateField K E} {x : E} (hx : x ^ 2 ∈ F)
    (hx0 : x ≠ 0) (h2 : (2 : E) ≠ 0) {d : E} (hd : d ∈ F) :
    (∃ z ∈ adjoin F {x}, z ^ 2 = d) ↔ (∃ y ∈ F, y ^ 2 = d) ∨ (∃ y ∈ F, y ^ 2 = d * x ^ 2) := by
  constructor
  · rintro ⟨z, hz, hzd⟩
    obtain ⟨f, hf, g, hg, rfl⟩ := exists_eq_add_mul_of_mem_adjoin hx hz
    by_cases hxF : x ∈ F
    · exact Or.inl ⟨f + g * x, F.add_mem hf (F.mul_mem hg hxF), hzd⟩
    · have hfg : f * g + f * g = 0 := by
        by_contra hne
        apply hxF
        have hxe : x = (d - f ^ 2 - g ^ 2 * x ^ 2) / (f * g + f * g) := by
          rw [eq_div_iff hne]
          linear_combination hzd
        rw [hxe]
        exact F.div_mem (F.sub_mem (F.sub_mem hd (pow_mem hf 2)) (F.mul_mem (pow_mem hg 2) hx))
          (F.add_mem (F.mul_mem hf hg) (F.mul_mem hf hg))
      have hfg' : 2 * (f * g) = 0 := by rw [two_mul]; exact hfg
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hfg').resolve_left h2) with h | h
      · refine Or.inr ⟨g * x ^ 2, F.mul_mem hg hx, ?_⟩
        rw [← hzd, h]
        ring
      · refine Or.inl ⟨f, hf, ?_⟩
        rw [← hzd, h]
        ring
  · rintro (⟨y, hy, hyd⟩ | ⟨y, hy, hyd⟩)
    · exact ⟨y, IntermediateField.algebraMap_mem (adjoin F {x}) (⟨y, hy⟩ : F), hyd⟩
    · refine ⟨y / x, div_mem (IntermediateField.algebraMap_mem (adjoin F {x}) (⟨y, hy⟩ : F))
        (mem_adjoin_simple_self F x), ?_⟩
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
      rw [div_pow, hyd, mul_div_assoc, div_self hx2, mul_one]

/-- **Degree of a quadratic step**, nontrivial case: for `x ^ 2 ∈ F` and `x ∉ F`,
`[F⟮x⟯ : F] = 2`. -/
theorem finrank_adjoin_of_sq_mem_of_notMem {F : IntermediateField K E} {x : E} (hx : x ^ 2 ∈ F)
    (hxF : x ∉ F) : finrank F (adjoin F {x}) = 2 := by
  have hint := isIntegral_of_sq_mem hx
  rw [adjoin.finrank hint]
  have hdvd : minpoly F x ∣ X ^ 2 - C (⟨x ^ 2, hx⟩ : F) := minpoly.dvd F x (by simp)
  have hle : (minpoly F x).natDegree ≤ 2 := by
    have := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero (by norm_num) _)
    rwa [natDegree_X_pow_sub_C] at this
  have := (minpoly.two_le_natDegree_iff hint).mpr (by rintro ⟨y, rfl⟩; exact hxF y.2)
  omega

/-- **Degree of a quadratic step**, trivial case: `x ∈ F` gives `[F⟮x⟯ : F] = 1`. -/
theorem finrank_adjoin_of_mem {F : IntermediateField K E} {x : E} (hxF : x ∈ F) :
    finrank F (adjoin F {x}) = 1 := by
  rw [IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff]
  exact ⟨⟨x, hxF⟩, rfl⟩

end QuadraticStep


section MultiQuadratic

open scoped Classical Finset

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {ι : Type*}

/-- `z ∈ K(S ∪ {x})` iff `z ∈ K(S)(x)`. -/
theorem mem_adjoin_insert_iff (S : Set E) (x z : E) :
    z ∈ adjoin K (insert x S) ↔ z ∈ adjoin (adjoin K S) {x} := by
  rw [← Set.union_singleton, ← adjoin_adjoin_left]
  rfl

theorem isSquare_of_mul_sq {x c : K} (hc : c ≠ 0) (h : IsSquare (x * c ^ 2)) : IsSquare x := by
  have := h.div (⟨c, sq c⟩ : IsSquare (c ^ 2))
  rwa [mul_div_cancel_right₀ x (pow_ne_zero 2 hc)] at this

/-- `∏ (s ∆ t) * (∏ (s ∩ t)) ^ 2 = ∏ s * ∏ t`. -/
theorem prod_symmDiff_mul_sq (s t : Finset ι) (f : ι → K) :
    (∏ j ∈ symmDiff s t, f j) * (∏ j ∈ s ∩ t, f j) ^ 2 = (∏ j ∈ s, f j) * ∏ j ∈ t, f j := by
  rw [← Finset.prod_union_inter]
  have hu : symmDiff s t ∪ s ∩ t = s ∪ t := by
    ext x
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
    tauto
  have hd : Disjoint (symmDiff s t) (s ∩ t) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_symmDiff, Finset.mem_inter] at h1 h2
    tauto
  rw [← hu, Finset.prod_union hd, sq, mul_assoc]

variable (δ : ι → K) (r : ι → E)

/-- **Square test in a multi-quadratic extension.** `d ∈ K` is a square in `K(r j : j ∈ s)` iff
`d * ∏ j ∈ t, δ j` is a square in `K` for some `t ⊆ s`. -/
theorem exists_sq_mem_adjoin_image_iff (hr : ∀ i, r i ^ 2 = algebraMap K E (δ i))
    (hδ : ∀ i, δ i ≠ 0) (h2 : (2 : E) ≠ 0) (s : Finset ι) (d : K) :
    (∃ z ∈ adjoin K (r '' (s : Set ι)), z ^ 2 = algebraMap K E d) ↔
      ∃ t ⊆ s, IsSquare (d * ∏ j ∈ t, δ j) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.coe_empty, Set.image_empty, adjoin_empty, Finset.subset_empty,
      exists_eq_left, Finset.prod_empty, mul_one]
    constructor
    · rintro ⟨z, hz, hzd⟩
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hz
      refine ⟨c, (algebraMap K E).injective ?_⟩
      rw [map_mul, ← hzd, sq]
    · rintro ⟨c, rfl⟩
      exact ⟨algebraMap K E c, IntermediateField.algebraMap_mem _ c, by rw [map_mul, sq]⟩
  | insert i s hi ih =>
    have hri : r i ^ 2 ∈ adjoin K (r '' (s : Set ι)) := by
      rw [hr]; exact IntermediateField.algebraMap_mem _ _
    have hri0 : r i ≠ 0 := by
      intro h0
      have h1 : algebraMap K E (δ i) = 0 := by rw [← hr i, h0]; ring
      exact hδ i ((map_eq_zero_iff _ (algebraMap K E).injective).mp h1)
    rw [Finset.coe_insert, Set.image_insert_eq]
    simp_rw [mem_adjoin_insert_iff]
    rw [exists_sq_mem_adjoin_iff hri hri0 h2 (IntermediateField.algebraMap_mem _ d), hr i,
      ← map_mul, ih d, ih (d * δ i)]
    constructor
    · rintro (⟨t, hts, ht⟩ | ⟨t, hts, ht⟩)
      · exact ⟨t, hts.trans (Finset.subset_insert i s), ht⟩
      · refine ⟨insert i t, Finset.insert_subset_insert i hts, ?_⟩
        rw [Finset.prod_insert (fun h => hi (hts h)), ← mul_assoc]
        exact ht
    · rintro ⟨t, hts, ht⟩
      by_cases hit : i ∈ t
      · right
        refine ⟨t.erase i, ?_, ?_⟩
        · intro j hj
          have hj' := Finset.mem_erase.mp hj
          exact (Finset.mem_insert.mp (hts hj'.2)).resolve_left hj'.1
        · rw [← Finset.mul_prod_erase t δ hit] at ht
          rw [mul_assoc]
          exact ht
      · left
        refine ⟨t, ?_, ht⟩
        intro j hj
        exact (Finset.mem_insert.mp (hts hj)).resolve_left (fun h => hit (h ▸ hj))

/-- Multiplying by a square class `a ≡ ∏ t₀` permutes the subsets: `t ↦ t ∆ t₀` is a bijection from
`{t ⊆ s : ∏ t ∈ K^{×2}}` onto `{t ⊆ s : a ∏ t ∈ K^{×2}}`. -/
theorem card_filter_isSquare_mul (hδ : ∀ i, δ i ≠ 0) (s : Finset ι) {a : K} (ha0 : a ≠ 0)
    {t₀ : Finset ι} (ht₀ : t₀ ⊆ s) (ha : IsSquare (a * ∏ j ∈ t₀, δ j)) :
    #(s.powerset.filter (fun t => IsSquare (a * ∏ j ∈ t, δ j))) =
      #(s.powerset.filter (fun t => IsSquare (∏ j ∈ t, δ j))) := by
  have hP : ∀ t : Finset ι, ∏ j ∈ t, δ j ≠ 0 := fun t =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hδ j
  have hsub : ∀ t, t ⊆ s → symmDiff t t₀ ⊆ s := fun t ht =>
    (Finset.symmDiff_subset_union).trans (Finset.union_subset ht ht₀)
  apply Finset.card_nbij' (fun t => symmDiff t t₀) (fun t => symmDiff t t₀)
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at ht ⊢
    refine ⟨hsub t ht.1, ?_⟩
    have key := prod_symmDiff_mul_sq t t₀ δ
    have h1 : IsSquare ((∏ j ∈ symmDiff t t₀, δ j) * (a * ∏ j ∈ t ∩ t₀, δ j) ^ 2) := by
      have := ht.2.mul ha
      have e : (a * ∏ j ∈ t, δ j) * (a * ∏ j ∈ t₀, δ j) =
          (∏ j ∈ symmDiff t t₀, δ j) * (a * ∏ j ∈ t ∩ t₀, δ j) ^ 2 := by
        linear_combination (-a ^ 2) * key
      rwa [e] at this
    exact isSquare_of_mul_sq (mul_ne_zero ha0 (hP _)) h1
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at ht ⊢
    refine ⟨hsub t ht.1, ?_⟩
    have key := prod_symmDiff_mul_sq t t₀ δ
    have h1 : IsSquare ((a * ∏ j ∈ symmDiff t t₀, δ j) * (∏ j ∈ t ∩ t₀, δ j) ^ 2) := by
      have := ht.2.mul ha
      have e : (∏ j ∈ t, δ j) * (a * ∏ j ∈ t₀, δ j) =
          (a * ∏ j ∈ symmDiff t t₀, δ j) * (∏ j ∈ t ∩ t₀, δ j) ^ 2 := by
        linear_combination (-a) * key
      rwa [e] at this
    exact isSquare_of_mul_sq (hP _) h1
  · intro t _
    exact symmDiff_symmDiff_cancel_right t₀ t
  · intro t _
    exact symmDiff_symmDiff_cancel_right t₀ t

/-- **Degree formula.** `[K(r j : j ∈ s) : K] · #{t ⊆ s : ∏ j ∈ t, δ j ∈ K^{×2}} = 2 ^ #s`. -/
theorem finrank_mul_card_relations (hr : ∀ i, r i ^ 2 = algebraMap K E (δ i))
    (hδ : ∀ i, δ i ≠ 0) (h2 : (2 : E) ≠ 0) (s : Finset ι) :
    finrank K (adjoin K (r '' (s : Set ι))) *
      #(s.powerset.filter (fun t => IsSquare (∏ j ∈ t, δ j))) = 2 ^ #s := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Finset.filter_singleton]
  | insert i s hi ih =>
    have hAB : adjoin K (r '' (s : Set ι)) ≤ adjoin K (r '' ((insert i s : Finset ι) : Set ι)) :=
      adjoin.mono _ _ _ (Set.image_mono (by simp))
    have hext : adjoin (adjoin K (r '' (s : Set ι))) (r '' ((insert i s : Finset ι) : Set ι)) =
        adjoin (adjoin K (r '' (s : Set ι))) {r i} := by
      apply le_antisymm
      · rw [adjoin_le_iff]
        rintro _ ⟨j, hj, rfl⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact mem_adjoin_simple_self _ (r j)
        · exact IntermediateField.algebraMap_mem _
            (⟨r j, subset_adjoin K _ ⟨j, hjs, rfl⟩⟩ : adjoin K (r '' (s : Set ι)))
      · exact adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr ⟨i, by simp, rfl⟩)
    have hdeg : finrank K (adjoin K (r '' ((insert i s : Finset ι) : Set ι))) =
        finrank K (adjoin K (r '' (s : Set ι))) *
          finrank (adjoin K (r '' (s : Set ι))) (adjoin (adjoin K (r '' (s : Set ι))) {r i}) := by
      rw [← finrank_bot_mul_relfinrank hAB, relfinrank_eq_finrank_of_le hAB,
        extendScalars_adjoin hAB, hext]
    have hri : r i ^ 2 ∈ adjoin K (r '' (s : Set ι)) := by
      rw [hr]; exact IntermediateField.algebraMap_mem _ _
    have hmem : r i ∈ adjoin K (r '' (s : Set ι)) ↔ ∃ t ⊆ s, IsSquare (δ i * ∏ j ∈ t, δ j) := by
      rw [← exists_sq_mem_adjoin_image_iff δ r hr hδ h2 s (δ i)]
      constructor
      · intro h
        exact ⟨r i, h, hr i⟩
      · rintro ⟨y, hy, hyd⟩
        have hprod : (y - r i) * (y + r i) = 0 := by linear_combination hyd - hr i
        rcases mul_eq_zero.mp hprod with h | h
        · have e : r i = y := by linear_combination -h
          rw [e]
          exact hy
        · have e : r i = -y := by linear_combination h
          rw [e]
          exact neg_mem hy
    have hcount : #((insert i s).powerset.filter (fun t => IsSquare (∏ j ∈ t, δ j))) =
        #(s.powerset.filter (fun t => IsSquare (∏ j ∈ t, δ j))) +
          #(s.powerset.filter (fun t => IsSquare (δ i * ∏ j ∈ t, δ j))) := by
      rw [Finset.powerset_insert, Finset.filter_union, Finset.card_union_of_disjoint]
      · congr 1
        rw [Finset.filter_image, Finset.card_image_of_injOn]
        · congr 1
          apply Finset.filter_congr
          intro t ht
          rw [Finset.prod_insert (fun h => hi (Finset.mem_powerset.mp ht h))]
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at ht₁ ht₂
          have h₁ : i ∉ t₁ := fun h => hi (ht₁.1 h)
          have h₂ : i ∉ t₂ := fun h => hi (ht₂.1 h)
          rw [← Finset.erase_insert h₁, ← Finset.erase_insert h₂]
          exact congrArg (fun u => Finset.erase u i) heq
      · rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image] at ht₁ ht₂
        obtain ⟨⟨u, _, rfl⟩, _⟩ := ht₂
        exact hi (ht₁.1 (Finset.mem_insert_self i u))
    rw [hdeg, hcount, Finset.card_insert_of_notMem hi, pow_succ]
    by_cases hA : ∃ t ⊆ s, IsSquare (δ i * ∏ j ∈ t, δ j)
    · obtain ⟨t₀, ht₀, hsq⟩ := hA
      rw [finrank_adjoin_of_mem (hmem.mpr ⟨t₀, ht₀, hsq⟩),
        card_filter_isSquare_mul δ hδ s (hδ i) ht₀ hsq, ← ih]
      ring
    · have hempty : s.powerset.filter (fun t => IsSquare (δ i * ∏ j ∈ t, δ j)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t ht hsq
        exact hA ⟨t, Finset.mem_powerset.mp ht, hsq⟩
      rw [finrank_adjoin_of_sq_mem_of_notMem hri (fun h => hA (hmem.mp h)), hempty,
        Finset.card_empty, add_zero, ← ih]
      ring

/-! ### The relation module -/

theorem pow_val_add_mul (x : K) (a b : ZMod 2) :
    x ^ (a + b).val * (x ^ (a.val * b.val)) ^ 2 = x ^ a.val * x ^ b.val := by
  have h : ∀ a b : ZMod 2, (a + b).val + a.val * b.val * 2 = a.val + b.val := by decide
  rw [← pow_mul, ← pow_add, ← pow_add, h]

theorem pow_val_eq_ite (x : K) (a : ZMod 2) : x ^ a.val = if a ≠ 0 then x else 1 := by
  have hval : ∀ a : ZMod 2, a.val = if a ≠ 0 then 1 else 0 := by decide
  rw [hval a]
  split_ifs <;> simp

/-- `∏ i, δ i ^ v i = ∏ i ∈ supp v, δ i`. -/
theorem prod_pow_val_eq_prod_filter [Fintype ι] (v : ι → ZMod 2) :
    ∏ i, δ i ^ (v i).val = ∏ i ∈ Finset.univ.filter (fun i => v i ≠ 0), δ i := by
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun i _ => pow_val_eq_ite (δ i) (v i)

/-- The **relation module** `R = {v ∈ 𝔽₂^ι : ∏ i, δ i ^ v i ∈ K^{×2}}`. -/
def relationModule [Fintype ι] (hδ : ∀ i, δ i ≠ 0) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | IsSquare (∏ i, δ i ^ (v i).val)}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    have key : (∏ i, δ i ^ ((v + w) i).val) * (∏ i, δ i ^ ((v i).val * (w i).val)) ^ 2 =
        (∏ i, δ i ^ (v i).val) * ∏ i, δ i ^ (w i).val := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => pow_val_add_mul (δ i) (v i) (w i)
    have h := IsSquare.mul hv hw
    rw [← key] at h
    exact isSquare_of_mul_sq (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hδ i)) h
  smul_mem' := by
    intro c v hv
    have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hc c with rfl | rfl
    · simp
    · simpa using hv

theorem mem_relationModule [Fintype ι] (hδ : ∀ i, δ i ≠ 0) (v : ι → ZMod 2) :
    v ∈ relationModule δ hδ ↔ IsSquare (∏ i, δ i ^ (v i).val) := Iff.rfl

/-- `|R|` is the number of subsets `t` with `∏ j ∈ t, δ j` a square. -/
theorem card_relationModule [Fintype ι] (hδ : ∀ i, δ i ≠ 0) :
    Nat.card (relationModule δ hδ) =
      #((Finset.univ : Finset ι).powerset.filter (fun t => IsSquare (∏ j ∈ t, δ j))) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_nbij' (fun v => Finset.univ.filter (fun i => v i ≠ 0))
    (fun t i => if i ∈ t then 1 else 0)
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset, Finset.subset_univ] at hv ⊢
    rwa [mem_relationModule, prod_pow_val_eq_prod_filter] at hv
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset, Finset.subset_univ] at ht ⊢
    rw [mem_relationModule, prod_pow_val_eq_prod_filter]
    have e : Finset.univ.filter (fun i => (if i ∈ t then (1 : ZMod 2) else 0) ≠ 0) = t := by
      ext i
      by_cases hi : i ∈ t <;> simp [hi]
    rw [e]
    exact ht
  · intro v _
    funext i
    have : ∀ a : ZMod 2, (if a ≠ 0 then (1 : ZMod 2) else 0) = a := by decide
    simpa using this (v i)
  · intro t _
    ext i
    by_cases hi : i ∈ t <;> simp [hi]

/-- `[K(r i : i ∈ ι) : K] · |R| = 2 ^ #ι`. -/
theorem finrank_mul_card_relationModule [Fintype ι] (hr : ∀ i, r i ^ 2 = algebraMap K E (δ i))
    (hδ : ∀ i, δ i ≠ 0) (h2 : (2 : E) ≠ 0) :
    finrank K (adjoin K (Set.range r)) * Nat.card (relationModule δ hδ) = 2 ^ Fintype.card ι := by
  have h := finrank_mul_card_relations δ r hr hδ h2 Finset.univ
  rw [Finset.coe_univ, Set.image_univ, Finset.card_univ] at h
  rw [card_relationModule]
  exact h

/-- **Multi-quadratic degree formula.** `[K(r i : i ∈ ι) : K] = 2 ^ (#ι - dim R)`. -/
theorem finrank_adjoin_range [Fintype ι] (hr : ∀ i, r i ^ 2 = algebraMap K E (δ i))
    (hδ : ∀ i, δ i ≠ 0) (h2 : (2 : E) ≠ 0) :
    finrank K (adjoin K (Set.range r)) =
      2 ^ (Fintype.card ι - finrank (ZMod 2) (relationModule δ hδ)) := by
  have h := finrank_mul_card_relationModule δ r hr hδ h2
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at h
  have hk : finrank (ZMod 2) (relationModule δ hδ) ≤ Fintype.card ι :=
    (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (Dvd.intro_left _ h)
  rw [← Nat.pow_div hk (by norm_num), ← h, Nat.mul_div_cancel _ (by positivity)]

/-- **Square test, vector form.** `d ∈ K` is a square in `K(r i : i ∈ ι)` iff
`d * ∏ i, δ i ^ v i` is a square in `K` for some `v : ι → ZMod 2`. -/
theorem exists_sq_mem_adjoin_range_iff [Fintype ι] (hr : ∀ i, r i ^ 2 = algebraMap K E (δ i))
    (hδ : ∀ i, δ i ≠ 0) (h2 : (2 : E) ≠ 0) (d : K) :
    (∃ z ∈ adjoin K (Set.range r), z ^ 2 = algebraMap K E d) ↔
      ∃ v : ι → ZMod 2, IsSquare (d * ∏ i, δ i ^ (v i).val) := by
  have h := exists_sq_mem_adjoin_image_iff δ r hr hδ h2 Finset.univ d
  rw [Finset.coe_univ, Set.image_univ] at h
  rw [h]
  constructor
  · rintro ⟨t, _, ht⟩
    refine ⟨fun i => if i ∈ t then 1 else 0, ?_⟩
    rw [prod_pow_val_eq_prod_filter]
    have e : Finset.univ.filter (fun i => (if i ∈ t then (1 : ZMod 2) else 0) ≠ 0) = t := by
      ext i
      by_cases hi : i ∈ t <;> simp [hi]
    rwa [e]
  · rintro ⟨v, hv⟩
    rw [prod_pow_val_eq_prod_filter] at hv
    exact ⟨_, Finset.subset_univ _, hv⟩

end MultiQuadratic

/-! ### Relation modules of conjugates: the norm test (via Lemma S) -/

section NormTest

open MulAction

variable {G Ω : Type*} [Group G] [MulAction G Ω]

variable {K : Type*} [Field K] [Fintype Ω] (δ : Ω → K)

/-- If a group acts on `K` by ring automorphisms and `δ` is equivariant, `g • δ ω = δ (g • ω)`,
then the relation module of `δ` is invariant under the permutation action. -/
theorem permAct_mem_relationModule [MulSemiringAction G K] (hδ : ∀ ω, δ ω ≠ 0)
    (hequiv : ∀ (g : G) ω, g • δ ω = δ (g • ω)) (g : G) {v : Ω → ZMod 2}
    (hv : v ∈ relationModule δ hδ) : permAct g v ∈ relationModule δ hδ := by
  rw [mem_relationModule] at hv ⊢
  obtain ⟨c, hc⟩ := hv
  refine ⟨g • c, ?_⟩
  have hre : ∏ ω, δ ω ^ (permAct g v ω).val = ∏ ω, δ (g • ω) ^ (v ω).val := by
    rw [← Equiv.prod_comp (MulAction.toPerm g : Equiv.Perm Ω)]
    refine Finset.prod_congr rfl fun ω _ => ?_
    simp [permAct]
  rw [hre]
  have : ∏ ω, δ (g • ω) ^ (v ω).val = g • ∏ ω, δ ω ^ (v ω).val := by
    rw [Finset.smul_prod']
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [smul_pow', hequiv]
  rw [this, hc, smul_mul']

/-- **Norm test** (paper, Corollary of Lemma S). Let a finite `2`-group act transitively on `Ω`
and let `δ : Ω → K` be equivariant for an action on `K` by ring automorphisms. Then the relation
module of `δ` is nonzero iff the norm `∏ ω, δ ω` is a square in `K`. -/
theorem relationModule_ne_bot_iff [Finite G] [IsPretransitive G Ω] [Nonempty Ω]
    [MulSemiringAction G K] (hG : IsPGroup 2 G) (hδ : ∀ ω, δ ω ≠ 0)
    (hequiv : ∀ (g : G) ω, g • δ ω = δ (g • ω)) :
    relationModule δ hδ ≠ ⊥ ↔ IsSquare (∏ ω, δ ω) := by
  have hone : ∏ ω, δ ω ^ ((fun _ : Ω => (1 : ZMod 2)) ω).val = ∏ ω, δ ω := by
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
  constructor
  · intro hne
    have h1 := lemmaS hG (relationModule δ hδ)
      (fun g v hv => permAct_mem_relationModule δ hδ hequiv g hv) hne
    rwa [mem_relationModule, hone] at h1
  · intro hsq hbot
    have h1 : (fun _ : Ω => (1 : ZMod 2)) ∈ relationModule δ hδ := by
      rw [mem_relationModule, hone]
      exact hsq
    rw [hbot, Submodule.mem_bot] at h1
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    exact one_ne_zero (congrFun h1 ω)

/-- **Maximality test.** Under the hypotheses of `relationModule_ne_bot_iff`, the multi-quadratic
extension `K(r ω : ω ∈ Ω)` has the maximal degree `2 ^ #Ω` iff the norm `∏ ω, δ ω` is not a square
in `K`. -/
theorem finrank_adjoin_range_eq_two_pow_iff {E : Type*} [Field E] [Algebra K E] (r : Ω → E)
    [Finite G] [IsPretransitive G Ω] [Nonempty Ω] [MulSemiringAction G K] (hG : IsPGroup 2 G)
    (hr : ∀ ω, r ω ^ 2 = algebraMap K E (δ ω)) (hδ : ∀ ω, δ ω ≠ 0) (h2 : (2 : E) ≠ 0)
    (hequiv : ∀ (g : G) ω, g • δ ω = δ (g • ω)) :
    finrank K (adjoin K (Set.range r)) = 2 ^ Fintype.card Ω ↔ ¬ IsSquare (∏ ω, δ ω) := by
  rw [← relationModule_ne_bot_iff δ hG hδ hequiv, not_not, finrank_adjoin_range δ r hr hδ h2,
    ← Submodule.finrank_eq_zero (R := ZMod 2)]
  have hk : finrank (ZMod 2) (relationModule δ hδ) ≤ Fintype.card Ω :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
  have hpos : 0 < Fintype.card Ω := Fintype.card_pos
  constructor
  · intro h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  · intro h
    rw [h, Nat.sub_zero]

end NormTest

end GaloisGroups

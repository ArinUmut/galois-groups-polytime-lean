import Mathlib
import GaloisGroups.E2E.Towers.TowerGalois

/-!
# The labelling of a concrete quadratic tower (Section 6, setting; plan item G.1)

A quadratic tower over a field `F` of characteristic `0` (in the paper `F = ℚ`) inside a field `E`
(for instance `E = ℂ`) is given by elements `s 0, s 1, …` with `K_0 = F`, `K_{j+1} = K_j(s_j)`,
`s_j^2 = δ_j ∈ K_j` and `s_j ∉ K_j` (`QTower`). Then `[K_j : F] = 2^j` (`finrank_K`). The base field
is a parameter (as in `tower_gal_le_W`); this avoids the two `ℚ`-algebra structures on an
intermediate field of a `ℚ`-algebra.

Embeddings of `K_j` into a field `Ω` are labelled by the leaves `Fin j → 𝔽₂` of the binary tree:
for each embedding `ρ` of `K_i`, a square root `root i ρ` of `ρ(δ_i)` is chosen once and for all,
and the `i`-th coordinate of an embedding `τ` of `K_j` (`i < j`) is `0` iff `τ(s_i)` is the chosen
square root over `τ|K_i`, i.e. iff `τ|K_{i+1}` is the `0`-child of `τ|K_i`; the two extensions of
`τ|K_i` to `K_{i+1}` send `s_i` to `± root i (τ|K_i)` (`gen_eq_root_or_neg`).

* `lab_injective`: an embedding is determined by its label;
* `agreeBelow_lab_iff`: two embeddings have labels that agree below level `i` iff their
  restrictions to `K_i` coincide (the hypothesis `hlab` of `tower_gal_le_W`);
* `labEquiv`: if the minimal polynomials of the elements of `K_j` split in `Ω`, the labelling is a
  bijection onto `𝔽₂^j` (both sides have `2^j` elements).
-/

namespace GaloisGroups.E2E.TowersField

open IntermediateField Polynomial GaloisGroups

section Fields

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- `K_j = F(s_0, …, s_{j-1})`. -/
def towerField (s : ℕ → E) (j : ℕ) : IntermediateField F E := adjoin F (s '' Set.Iio j)

theorem towerField_mono (s : ℕ → E) {i j : ℕ} (h : i ≤ j) :
    towerField F s i ≤ towerField F s j :=
  adjoin.mono _ _ _ (Set.image_mono fun _ hx => lt_of_lt_of_le hx h)

theorem mem_towerField (s : ℕ → E) {i j : ℕ} (h : i < j) : s i ∈ towerField F s j :=
  subset_adjoin _ _ ⟨i, h, rfl⟩

theorem towerField_zero (s : ℕ → E) : towerField F s 0 = ⊥ := by
  have : s '' Set.Iio 0 = ∅ := by
    ext x; simp
  rw [towerField, this, adjoin_empty]

theorem image_Iio_succ (s : ℕ → E) (j : ℕ) : s '' Set.Iio (j + 1) = s '' Set.Iio j ∪ {s j} := by
  ext x
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨j, by omega, rfl⟩

theorem towerField_succ (s : ℕ → E) (j : ℕ) :
    towerField F s (j + 1) = (adjoin (towerField F s j) {s j}).restrictScalars F := by
  rw [towerField, towerField, adjoin_adjoin_left, image_Iio_succ]

end Fields

/-- **A quadratic tower over `F` of height `r` inside `E`**: `K_{j+1} = K_j(s_j)` with
`s_j^2 ∈ K_j` and `s_j ∉ K_j` for `j < r`. -/
structure QTower (F E : Type*) [Field F] [Field E] [Algebra F E] (r : ℕ) where
  /-- the generators `s_j = √δ_j` -/
  s : ℕ → E
  sq_mem : ∀ i < r, s i ^ 2 ∈ towerField F s i
  not_mem : ∀ i < r, s i ∉ towerField F s i

namespace QTower

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {r : ℕ} (T : QTower F E r)

/-- The field `K_j`. -/
abbrev K (j : ℕ) : IntermediateField F E := towerField F T.s j

/-- `δ_i = s_i^2 ∈ K_i`. -/
def δ (i : ℕ) (hi : i < r) : T.K i := ⟨T.s i ^ 2, T.sq_mem i hi⟩

/-- `s_i` as an element of `K_j`, `i < j`. -/
def gen {i j : ℕ} (h : i < j) : T.K j := ⟨T.s i, mem_towerField T.s h⟩

theorem isIntegral_s (i : ℕ) (hi : i < r) : IsIntegral (T.K i) (T.s i) := by
  refine ⟨X ^ 2 - C (T.δ i hi), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  rw [sub_eq_zero]; rfl

theorem natDegree_minpoly (i : ℕ) (hi : i < r) : (minpoly (T.K i) (T.s i)).natDegree = 2 := by
  apply le_antisymm
  · have hdvd : minpoly (T.K i) (T.s i) ∣ X ^ 2 - C (T.δ i hi) :=
      minpoly.dvd _ _ (by simp only [map_sub, map_pow, aeval_X, aeval_C]; rw [sub_eq_zero]; rfl)
    have hne : (X ^ 2 - C (T.δ i hi) : (T.K i)[X]) ≠ 0 := (monic_X_pow_sub_C _ two_ne_zero).ne_zero
    calc (minpoly (T.K i) (T.s i)).natDegree ≤ (X ^ 2 - C (T.δ i hi) : (T.K i)[X]).natDegree :=
          natDegree_le_of_dvd hdvd hne
      _ = 2 := natDegree_X_pow_sub_C _
  · rw [minpoly.two_le_natDegree_iff (T.isIntegral_s i hi)]
    rintro ⟨x, hx⟩
    apply T.not_mem i hi
    rw [← hx]
    exact x.2

theorem relfinrank_succ (i : ℕ) (hi : i < r) :
    relfinrank (T.K i) (T.K (i + 1)) = 2 := by
  have hle : T.K i ≤ T.K (i + 1) := towerField_mono T.s (Nat.le_succ i)
  rw [relfinrank_eq_finrank_of_le hle]
  have hext : extendScalars hle = adjoin (T.K i) {T.s i} := by
    apply restrictScalars_injective F
    rw [extendScalars_restrictScalars]
    exact towerField_succ T.s i
  rw [hext, adjoin.finrank (T.isIntegral_s i hi), T.natDegree_minpoly i hi]

/-- **`[K_j : F] = 2^j`.** -/
theorem finrank_K {j : ℕ} (hj : j ≤ r) : Module.finrank F (T.K j) = 2 ^ j := by
  induction j with
  | zero =>
    rw [K, towerField_zero]
    simp
  | succ j ih =>
    have h1 := relfinrank_mul_relfinrank (bot_le : (⊥ : IntermediateField F E) ≤ T.K j)
      (towerField_mono T.s (Nat.le_succ j))
    rw [relfinrank_bot_left, relfinrank_bot_left, T.relfinrank_succ j (by omega),
      ih (by omega)] at h1
    rw [← h1, pow_succ]

theorem finiteDimensional_K {j : ℕ} (hj : j ≤ r) : FiniteDimensional F (T.K j) :=
  Module.finite_of_finrank_pos (by rw [T.finrank_K hj]; positivity)

/-! ### Embeddings and their labels -/

variable {Ω : Type*} [Field Ω] [Algebra F Ω]

/-- Restriction of an embedding of `K_j` to `K_i`, `i ≤ j`. -/
def res {i j : ℕ} (h : i ≤ j) (τ : T.K j →ₐ[F] Ω) : T.K i →ₐ[F] Ω :=
  τ.comp (inclusion (towerField_mono T.s h))

@[simp] theorem res_apply {i j : ℕ} (h : i ≤ j) (τ : T.K j →ₐ[F] Ω) (x : T.K i) :
    T.res h τ x = τ (inclusion (towerField_mono T.s h) x) := rfl

@[simp] theorem res_self {j : ℕ} (τ : T.K j →ₐ[F] Ω) : T.res le_rfl τ = τ := by
  ext x; rfl

@[simp] theorem res_res {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (τ : T.K k →ₐ[F] Ω) :
    T.res hij (T.res hjk τ) = T.res (hij.trans hjk) τ := by
  ext x; rfl

@[simp] theorem res_gen {i j k : ℕ} (hij : i < j) (hjk : j ≤ k) (τ : T.K k →ₐ[F] Ω) :
    T.res hjk τ (T.gen hij) = τ (T.gen (lt_of_lt_of_le hij hjk)) := rfl

/-- Two embeddings of `K_i` that agree on the generators `s_l`, `l < i`, are equal. -/
theorem emb_ext {i : ℕ} {ρ ρ' : T.K i →ₐ[F] Ω}
    (h : ∀ l (hl : l < i), ρ (T.gen hl) = ρ' (T.gen hl)) : ρ = ρ' := by
  apply adjoin_algHom_ext F
  rintro x ⟨l, hl, rfl⟩
  exact h l hl

/-- `τ(s_i)^2 = (τ|K_i)(δ_i)`. -/
theorem sq_gen {i j : ℕ} (hij : i < j) (hi : i < r) (τ : T.K j →ₐ[F] Ω) :
    τ (T.gen hij) ^ 2 = T.res hij.le τ (T.δ i hi) := by
  rw [← map_pow]
  rfl

open Classical in
/-- The chosen square root of `ρ(δ_i)` over an embedding `ρ` of `K_i` (`0` if there is none). -/
noncomputable def root (i : ℕ) (hi : i < r) (ρ : T.K i →ₐ[F] Ω) : Ω :=
  if h : ∃ t : Ω, t ^ 2 = ρ (T.δ i hi) then h.choose else 0

theorem root_sq {i : ℕ} (hi : i < r) {ρ : T.K i →ₐ[F] Ω} (h : ∃ t : Ω, t ^ 2 = ρ (T.δ i hi)) :
    T.root i hi ρ ^ 2 = ρ (T.δ i hi) := by
  rw [root, dif_pos h]
  exact h.choose_spec

/-- `τ(s_i)` is the chosen root over `τ|K_i` or its negative: the two extensions of `τ|K_i`. -/
theorem gen_eq_root_or_neg {i j : ℕ} (hij : i < j) (hi : i < r) (τ : T.K j →ₐ[F] Ω) :
    τ (T.gen hij) = T.root i hi (T.res hij.le τ) ∨
      τ (T.gen hij) = -T.root i hi (T.res hij.le τ) := by
  have h := T.root_sq hi ⟨_, T.sq_gen hij hi τ⟩
  rw [← T.sq_gen hij hi τ] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h.symm

open Classical in
/-- The label of an embedding `τ` of `K_j` (`j ≤ r`): coordinate `i` is `0` iff `τ(s_i)` is the
chosen square root of `(τ|K_i)(δ_i)`. -/
noncomputable def lab {j : ℕ} (hj : j ≤ r) (τ : T.K j →ₐ[F] Ω) (i : Fin j) : ZMod 2 :=
  if τ (T.gen i.2) = T.root i (lt_of_lt_of_le i.2 hj) (T.res (le_of_lt i.2) τ) then 0 else 1

theorem lab_eq_zero_iff {j : ℕ} (hj : j ≤ r) (τ : T.K j →ₐ[F] Ω) (i : Fin j) :
    T.lab hj τ i = 0 ↔
      τ (T.gen i.2) = T.root i (lt_of_lt_of_le i.2 hj) (T.res (le_of_lt i.2) τ) := by
  unfold lab
  split_ifs with h
  · simpa using h
  · simp only [one_ne_zero, false_iff]; exact h

/-- The label of a restriction is the prefix of the label. -/
theorem lab_res {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) (τ : T.K j →ₐ[F] Ω) (l : Fin i) :
    T.lab (hij.trans hj) (T.res hij τ) l = T.lab hj τ (Fin.castLE hij l) := by
  have key : T.lab (hij.trans hj) (T.res hij τ) l = 0 ↔ T.lab hj τ (Fin.castLE hij l) = 0 := by
    rw [lab_eq_zero_iff, lab_eq_zero_iff, res_res, res_gen]
    rfl
  have h01 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  exact h01 _ _ key

/-- Two embeddings whose labels agree up to `l` agree on `s_l`. -/
theorem gen_eq_of_lab {j : ℕ} (hj : j ≤ r) {τ τ' : T.K j →ₐ[F] Ω} :
    ∀ l (hl : l < j), (∀ m (hm : m ≤ l), T.lab hj τ ⟨m, by omega⟩ = T.lab hj τ' ⟨m, by omega⟩) →
      τ (T.gen hl) = τ' (T.gen hl) := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl hlab
    have hres : T.res hl.le τ = T.res hl.le τ' := by
      apply T.emb_ext
      intro m hm
      rw [res_gen, res_gen]
      exact ih m hm (by omega) fun m' hm' => hlab m' (by omega)
    have hb := hlab l le_rfl
    have hr := T.gen_eq_root_or_neg hl (by omega) τ
    have hr' := T.gen_eq_root_or_neg hl (by omega) τ'
    rw [← hres] at hr'
    by_cases h1 : T.lab hj τ ⟨l, hl⟩ = 0
    · have h2 : T.lab hj τ' ⟨l, hl⟩ = 0 := hb ▸ h1
      rw [lab_eq_zero_iff] at h1 h2
      rw [h1, h2, hres]
    · have h2 : T.lab hj τ' ⟨l, hl⟩ ≠ 0 := hb ▸ h1
      have h1' := (T.lab_eq_zero_iff hj τ ⟨l, hl⟩).not.1 h1
      have h2' := (T.lab_eq_zero_iff hj τ' ⟨l, hl⟩).not.1 h2
      rw [hr.resolve_left h1', hr'.resolve_left (by rwa [← hres] at h2')]

/-- **An embedding is determined by its label.** -/
theorem lab_injective {j : ℕ} (hj : j ≤ r) : Function.Injective (T.lab (Ω := Ω) hj) := by
  intro τ τ' h
  apply T.emb_ext
  intro l hl
  exact T.gen_eq_of_lab hj l hl fun m hm => by rw [h]

/-- **Agreement below level `i` is equality of the restrictions to `K_i`** (the hypothesis `hlab`
of `tower_gal_le_W`). -/
theorem agreeBelow_lab_iff {j : ℕ} (hj : j ≤ r) {i : ℕ} (hi : i ≤ j) (τ τ' : T.K j →ₐ[F] Ω) :
    AgreeBelow i (T.lab hj τ) (T.lab hj τ') ↔ T.res hi τ = T.res hi τ' := by
  constructor
  · intro h
    apply T.emb_ext
    intro l hl
    rw [res_gen, res_gen]
    exact T.gen_eq_of_lab hj l (by omega) fun m hm => h ⟨m, by omega⟩ (by simp; omega)
  · intro h l hl
    have e1 := T.lab_res hi hj τ ⟨l, hl⟩
    have e2 := T.lab_res hi hj τ' ⟨l, hl⟩
    rw [h] at e1
    have : (Fin.castLE hi ⟨l, hl⟩ : Fin j) = l := Fin.ext rfl
    rw [this] at e1 e2
    rw [← e1, e2]

/-- If the minimal polynomials of the elements of `K_j` split in `Ω`, `K_j` has `2^j` embeddings
into `Ω`. -/
theorem card_emb [CharZero F] {j : ℕ} (hj : j ≤ r)
    (hsplit : ∀ x : T.K j, ((minpoly F x).map (algebraMap F Ω)).Splits) :
    Nat.card (T.K j →ₐ[F] Ω) = 2 ^ j := by
  have := T.finiteDimensional_K hj
  rw [AlgHom.natCard_of_splits F (T.K j) Ω hsplit, T.finrank_K hj]

/-- **The labelling as a bijection** with the leaves `𝔽₂^j`. -/
noncomputable def labEquiv [CharZero F] {j : ℕ} (hj : j ≤ r)
    (hsplit : ∀ x : T.K j, ((minpoly F x).map (algebraMap F Ω)).Splits) :
    (T.K j →ₐ[F] Ω) ≃ (Fin j → ZMod 2) := by
  haveI : Finite (T.K j →ₐ[F] Ω) :=
    Nat.finite_of_card_ne_zero (by rw [T.card_emb hj hsplit]; positivity)
  refine Equiv.ofBijective (T.lab hj) ⟨T.lab_injective hj, ?_⟩
  have hc : Nat.card (T.K j →ₐ[F] Ω) = Nat.card (Fin j → ZMod 2) := by
    rw [T.card_emb hj hsplit, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  exact (Function.Injective.bijective_of_nat_card_le (T.lab_injective hj) hc.ge).2

theorem labEquiv_apply [CharZero F] {j : ℕ} (hj : j ≤ r)
    (hsplit : ∀ x : T.K j, ((minpoly F x).map (algebraMap F Ω)).Splits) (τ : T.K j →ₐ[F] Ω) :
    T.labEquiv hj hsplit τ = T.lab hj τ := rfl

end QTower

end GaloisGroups.E2E.TowersField

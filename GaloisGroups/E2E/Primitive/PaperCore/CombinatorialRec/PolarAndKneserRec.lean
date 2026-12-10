import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Polar Grassmannians and Kneser graphs: recursive structure

`GaloisGroups.E2E.Primitive.PaperCore.CombinatorialRec.PolarAndKneserRec`

This module formalizes the combinatorial and linear-algebra core of
`app_classical.tex` (Johnson graph reconstruction, `lem:cl-polar-stars`) together with the
Kneser-graph common-neighbour identity and the strict monotonicity of the binomial coefficient
that it rests on.

## Main results

* `kneserNeighbors`, `commonNeighbors`: the neighbourhood and the common neighbourhood in the
  Kneser graph `KG(k, a)`.
* `commonNeighbors_eq_powersetCard_sdiff`: a common neighbour of `A` and `B` is exactly an
  `a`-subset of the complement of `A ∪ B`.
* `card_commonNeighbors`: `|N(A) ∩ N(B)| = binom(k - 2a + |A ∩ B|, a)`.
* `choose_lt_choose_succ`, `choose_lt_choose_of_lt`: strict monotonicity of `n ↦ binom(n, a)` in
  `n` for `a ≤ n` and `a > 0`.
* `choose_kneser_strictMonoOn`, `kneser_common_neighbor_eq_iff`: for `k ≥ 3a` the map
  `r ↦ binom(k - 2a + r, a)` is strictly increasing on `{0, …, a}`, so the Johnson adjacency
  `|A ∩ B| = a - 1` is the unique intersection size whose common-neighbour count equals
  `binom(k - a - 1, a)`.
* `IsSingular`, `Perp`, `star`, `interiorNeighbors`: total singularity, orthogonality,
  stars and interior neighbours in a finite-dimensional polar space.
* `star_mem_iff`, `exists_eq_sup_span_of_mem_star`: every member of the star of `M` is
  `M ⊔ ⟨h⟩` for an isotropic `h` in the hyperbolic plane.
* `star_eq_pair_union_interior`: `S_M = {U, W} ∪ (N_int(U) ∩ N_int(W))`.
* `ncard_star_inter_eq_one_iff`: `|S_M ∩ S_M'| = 1 ↔ dim(M ∩ M') = j - 2` and `M ⟂ M'`.

## References

* `research/paper_m8/app_classical.tex`, `lem:cl-polar-stars` (and its proof).
* `research/paper_m8/ADVERSARIAL_REVIEW_V3_SYSTEMIC.md`, `ADVERSARIAL_REVIEW_V4_EXTERNAL.md`,
  `ADVERSARIAL_REVIEW_V5_EXTERNAL.md` (items `C-01`, `C-02`, `m-02`).
-/

noncomputable section

open Finset

namespace GaloisGroups.E2E.Primitive.PaperCore.CombinatorialRec

/-! ## 1. The Kneser graph `KG(k, a)` and its common-neighbour identity -/

variable {k : ℕ}

/-- The neighbourhood of `A` in the Kneser graph `KG(k, a)`: all `a`-subsets of `Fin k` that are
disjoint from `A`. -/
def kneserNeighbors (a : ℕ) (A : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  Finset.univ.filter fun C => C.card = a ∧ Disjoint A C

/-- The common neighbourhood `N(A) ∩ N(B)` in the Kneser graph `KG(k, a)`. -/
def commonNeighbors (a : ℕ) (A B : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  kneserNeighbors a A ∩ kneserNeighbors a B

/-- A common neighbour of `A` and `B` is exactly an `a`-subset of the complement of `A ∪ B`. -/
theorem commonNeighbors_eq_powersetCard_sdiff (a : ℕ) (A B : Finset (Fin k)) :
    commonNeighbors a A B = (Finset.univ \ (A ∪ B)).powersetCard a := by
  ext C
  simp only [commonNeighbors, kneserNeighbors, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hC, hA⟩, _, hB⟩
    refine ⟨fun x hx => ?_, hC⟩
    rw [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨Finset.mem_univ x,
      fun h => h.elim (Finset.disjoint_right.mp hA hx) (Finset.disjoint_right.mp hB hx)⟩
  · rintro ⟨hsub, hC⟩
    have h1 : ∀ x ∈ C, x ∉ A := by
      intro x hx
      have h := hsub hx
      rw [Finset.mem_sdiff, Finset.mem_union] at h
      exact fun hxA => h.2 (Or.inl hxA)
    have h2 : ∀ x ∈ C, x ∉ B := by
      intro x hx
      have h := hsub hx
      rw [Finset.mem_sdiff, Finset.mem_union] at h
      exact fun hxB => h.2 (Or.inr hxB)
    exact ⟨⟨hC, Finset.disjoint_right.mpr h1⟩, hC, Finset.disjoint_right.mpr h2⟩

/-- **Kneser common-neighbour identity**: for `a`-subsets `A`, `B` of `[k]` with `k ≥ 2a`,
`|N(A) ∩ N(B)| = binom(k - 2a + |A ∩ B|, a)`. -/
theorem card_commonNeighbors {a : ℕ} {A B : Finset (Fin k)} (hk : 2 * a ≤ k) (hA : A.card = a)
    (hB : B.card = a) :
    (commonNeighbors a A B).card = Nat.choose (k - 2 * a + (A ∩ B).card) a := by
  have hunion : (A ∪ B).card = 2 * a - (A ∩ B).card := by
    have h := Finset.card_union_add_card_inter A B
    omega
  have hle : (A ∪ B).card ≤ k := by
    simpa using Finset.card_le_univ (A ∪ B)
  have hle' : 2 * a - (A ∩ B).card ≤ k := by
    rw [← hunion]
    exact hle
  have hinter : (A ∩ B).card ≤ 2 * a := by
    have h := Finset.card_le_card (Finset.inter_subset_left : A ∩ B ⊆ A)
    omega
  rw [commonNeighbors_eq_powersetCard_sdiff, Finset.card_powersetCard, Finset.card_sdiff]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.inter_univ, hunion]
  congr 1
  omega

/-! ## 2. Strict monotonicity of `r ↦ binom(k - 2a + r, a)` -/

/-- Elementwise strict comparison of the range products `∏ i < a, (n - i)`. -/
theorem prod_range_sub_lt {a n n' : ℕ} (ha : 0 < a) (hn : a ≤ n) (hlt : n < n') :
    ∏ i ∈ Finset.range a, (n - i) < ∏ i ∈ Finset.range a, (n' - i) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  refine Finset.prod_lt_prod₀ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Nat.sub_le_sub_right hlt.le i
  · exact ⟨0, Finset.mem_range.mpr (by omega), by simpa using hlt⟩

/-- Strict monotonicity of the descending factorial `n ↦ n.descFactorial a`. -/
theorem descFactorial_lt_descFactorial {a n n' : ℕ} (ha : 0 < a) (hn : a ≤ n) (hlt : n < n') :
    n.descFactorial a < n'.descFactorial a := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  exact prod_range_sub_lt ha hn hlt

/-- Strict monotonicity of `n ↦ binom(n, a)` for `a > 0` and `a ≤ n`, via the descending
factorial `n ↦ n.descFactorial a = a! * binom(n, a)`. -/
theorem choose_lt_choose_of_lt {a n n' : ℕ} (ha : 0 < a) (hn : a ≤ n) (hlt : n < n') :
    n.choose a < n'.choose a := by
  have h := descFactorial_lt_descFactorial ha hn hlt
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  exact (Nat.mul_lt_mul_left (Nat.factorial_pos a)).mp h

/-- Pascal step: for `0 < a ≤ n`, `binom(n, a) < binom(n + 1, a)`. -/
theorem choose_lt_choose_succ {a n : ℕ} (ha : 0 < a) (hn : a ≤ n) :
    n.choose a < (n + 1).choose a :=
  choose_lt_choose_of_lt ha hn (Nat.lt_succ_self n)

/-- For `k ≥ 3a` and `0 < a`, the common-neighbour count `r ↦ binom(k - 2a + r, a)` is strictly
increasing. -/
theorem choose_kneser_strictMonoOn {k a : ℕ} (hk : 3 * a ≤ k) (ha : 0 < a) :
    StrictMonoOn (fun r => Nat.choose (k - 2 * a + r) a) (Set.Icc 0 a) := by
  intro r _ r' _ hr
  apply choose_lt_choose_of_lt ha (n := k - 2 * a + r)
  · omega
  · omega

/-- **Johnson adjacency is characterized by the common-neighbour count**: for `k ≥ 3a` and
`0 ≤ r ≤ a`, `binom(k - 2a + r, a) = binom(k - a - 1, a)` holds exactly at `r = a - 1`. -/
theorem kneser_common_neighbor_eq_iff {k a r : ℕ} (hk : 3 * a ≤ k) (hr : r ≤ a) :
    Nat.choose (k - 2 * a + r) a = Nat.choose (k - a - 1) a ↔ r = a - 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨fun _ => by omega, fun _ => by simp⟩
  have hmid : k - 2 * a + (a - 1) = k - a - 1 := by omega
  have hinj := (choose_kneser_strictMonoOn hk ha).injOn
    (show r ∈ Set.Icc 0 a from ⟨Nat.zero_le _, hr⟩)
    (show a - 1 ∈ Set.Icc 0 a from ⟨by omega, by omega⟩)
  constructor
  · intro h
    exact hinj (by rwa [hmid])
  · intro h
    rw [h, hmid]

/-! ## 3. Polar Grassmannians: stars and interior neighbours -/

section Polar

open LinearMap (BilinForm)
open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {B : BilinForm F V}

/-- A subspace is totally singular when every vector in it is orthogonal to every vector in it. -/
def IsSingular (B : BilinForm F V) (U : Submodule F V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, B x y = 0

/-- `M ⟂ N`: every vector of `N` is orthogonal to every vector of `M`. -/
def Perp (B : BilinForm F V) (M N : Submodule F V) : Prop :=
  ∀ x ∈ M, ∀ y ∈ N, B x y = 0

/-- The star `S_M` at a `(j-1)`-space `M`: the totally singular `j`-spaces meeting `M` in a
hyperplane of `M`. -/
def star (B : BilinForm F V) (M : Submodule F V) (j : ℕ) : Set (Submodule F V) :=
  {Z : Submodule F V | finrank F ↥Z = j ∧ IsSingular B Z ∧ finrank F ↥(Z ⊓ M) = j - 1}

/-- The interior neighbours `N_int(U)` of a `j`-space `U`: the totally singular `j`-spaces meeting
`U` in a hyperplane. -/
def interiorNeighbors (B : BilinForm F V) (U : Submodule F V) (j : ℕ) : Set (Submodule F V) :=
  {Z : Submodule F V | finrank F ↥Z = j ∧ IsSingular B Z ∧ finrank F ↥(Z ⊓ U) = j - 1}

variable {M H : Submodule F V}

omit [FiniteDimensional F V] in
/-- The alternating property makes `⟂` symmetric. -/
theorem perp_comm {M N : Submodule F V} (halt : B.IsAlt) (h : Perp B M N) : Perp B N M := by
  intro x hx y hy
  exact (LinearMap.BilinForm.IsAlt.eq_iff halt).mpr (h y hy x hx)

omit [FiniteDimensional F V] in
/-- In a direct sum `V = M ⊔ H`, for `h ∈ H` the span of `h` is `(M ⊔ ⟨h⟩) ∩ H`. -/
theorem sup_span_inf_eq_span (hcompl : IsCompl M H) {h : V} (hh : h ∈ H) :
    (M ⊔ Submodule.span F {h}) ⊓ H = Submodule.span F {h} := by
  apply le_antisymm ?_ (le_inf le_sup_right (Submodule.span_le.mpr (by simpa using hh)))
  rintro x ⟨hxM, hxH⟩
  change x ∈ M ⊔ Submodule.span F {h} at hxM
  rw [Submodule.mem_sup] at hxM
  obtain ⟨m, hm, y, hy, hxy⟩ := hxM
  rw [Submodule.mem_span_singleton] at hy ⊢
  obtain ⟨c, rfl⟩ := hy
  have hmH : m ∈ H := by
    have : m = x - c • h := by rw [← hxy]; abel
    rw [this]
    exact H.sub_mem hxH (H.smul_mem c hh)
  have hm0 : m = 0 := by
    have : m ∈ M ⊓ H := ⟨hm, hmH⟩
    rw [hcompl.inf_eq_bot] at this
    simpa using this
  exact ⟨c, by rw [← hxy, hm0, zero_add]⟩

omit [FiniteDimensional F V] in
/-- Two nonzero vectors in a line span the same line. -/
theorem span_eq_span_of_mem {h h' : V} (h0 : h ≠ 0) (h0' : h' ≠ 0)
    (hmem : h ∈ Submodule.span F {h'}) : Submodule.span F {h} = Submodule.span F {h'} := by
  apply Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hmem
  · rw [finrank_span_singleton h0, finrank_span_singleton h0']

variable (hcompl : IsCompl M H)

/-- The projection `V → H` along `M`, read as an endomorphism of `V` with range `H`. -/
def projH : V →ₗ[F] V := H.projection M hcompl.symm

omit [FiniteDimensional F V] in
theorem projH_apply_mem (x : V) : projH hcompl x ∈ H := Submodule.projection_apply_mem hcompl.symm x

omit [FiniteDimensional F V] in
theorem projH_eq_zero_of_mem {m : V} (hm : m ∈ M) : projH hcompl m = 0 := by
  have h : m ∈ LinearMap.ker (projH hcompl) := by
    rw [show LinearMap.ker (projH hcompl) = M from Submodule.ker_projection hcompl.symm]
    exact hm
  exact h

omit [FiniteDimensional F V] in
theorem projH_apply_of_mem {h : V} (hh : h ∈ H) : projH hcompl h = h :=
  Submodule.projection_apply_of_mem_left hcompl.symm hh

omit [FiniteDimensional F V] in
theorem sub_projH_mem (x : V) : x - projH hcompl x ∈ M := by
  have h := Submodule.projection_add_projection_eq_self (p := H) (q := M) hcompl.symm x
  have hm : M.projection H (hcompl.symm).symm x ∈ M := Submodule.projection_apply_mem _ x
  have hx : x - projH hcompl x = M.projection H (hcompl.symm).symm x := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact h.symm
  rw [hx]
  exact hm

/-- The projection onto `H` along `M` is an isometry for `B` when `M` is totally singular and
orthogonal to `H`. -/
theorem B_projH_projH (hMH : Perp B M H) (hM : IsSingular B M) (halt : B.IsAlt) (x y : V) :
    B (projH hcompl x) (projH hcompl y) = B x y := by
  have hx : x - (projH hcompl x) ∈ M := sub_projH_mem hcompl x
  have hy : y - (projH hcompl y) ∈ M := sub_projH_mem hcompl y
  have hx' : x = (projH hcompl x) + (x - (projH hcompl x)) :=
    (add_sub_cancel _ _).symm
  have hy' : y = (projH hcompl y) + (y - (projH hcompl y)) :=
    (add_sub_cancel _ _).symm
  have h1 : B (projH hcompl x) (y - (projH hcompl y)) = 0 :=
    (LinearMap.BilinForm.IsAlt.eq_iff halt).mpr (hMH _ hy _ (projH_apply_mem hcompl x))
  have h2 : B (x - (projH hcompl x)) (projH hcompl y) = 0 :=
    hMH _ hx _ (projH_apply_mem hcompl y)
  have h3 : B (x - (projH hcompl x)) (y - (projH hcompl y)) = 0 := hM _ hx _ hy
  conv_rhs => rw [hx', hy']
  rw [show B ((projH hcompl x) + (x - (projH hcompl x)))
        ((projH hcompl y) + (y - (projH hcompl y))) =
      B (projH hcompl x) (projH hcompl y) + B (projH hcompl x) (y - (projH hcompl y)) +
        B (x - (projH hcompl x)) (projH hcompl y) +
        B (x - (projH hcompl x)) (y - (projH hcompl y)) from by
    simp only [map_add, LinearMap.add_apply]
    ring]
  rw [h1, h2, h3]
  ring

include hcompl in
/-- The dimension of `M ⊔ ⟨h⟩` for `h ∈ H`, `h ≠ 0`. -/
theorem finrank_sup_span {h : V} (hh : h ∈ H) (h0 : h ≠ 0) :
    finrank F ↥(M ⊔ Submodule.span F {h}) = finrank F M + 1 := by
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq M (Submodule.span F {h})
  have hdis : M ⊓ Submodule.span F {h} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxH : x ∈ H := (Submodule.span_le.mpr (by simpa using hh)) hx.2
    have hxM : x ∈ M := hx.1
    have : x ∈ M ⊓ H := ⟨hxM, hxH⟩
    rw [hcompl.inf_eq_bot] at this
    simpa using this
  rw [hdis, finrank_span_singleton h0, finrank_bot] at hfr
  omega

/-- Membership in the star, in the `M ≤ Z` form. -/
theorem star_mem_iff {j : ℕ} (hj : j = finrank F M + 1) {Z : Submodule F V} :
    Z ∈ star B M j ↔ finrank F ↥Z = j ∧ IsSingular B Z ∧ M ≤ Z := by
  simp only [star, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hdim, hsing, hinter⟩
    refine ⟨hdim, hsing, ?_⟩
    rw [← inf_eq_right]
    apply Submodule.eq_of_le_of_finrank_eq inf_le_right
    rw [hinter, hj]
    omega
  · rintro ⟨hdim, hsing, hMZ⟩
    refine ⟨hdim, hsing, ?_⟩
    rw [inf_eq_right.mpr hMZ, hj]
    omega

include hcompl in
/-- Every member of the star of `M` is `M ⊔ ⟨h⟩` for an isotropic `h ∈ H`. -/
theorem exists_eq_sup_span_of_mem_star {j : ℕ} (hj : j = finrank F M + 1) (hMH : Perp B M H)
    (hM : IsSingular B M) (halt : B.IsAlt) {Z : Submodule F V} (hZ : Z ∈ star B M j) :
    ∃ h ∈ H, h ≠ 0 ∧ B h h = 0 ∧ Z = M ⊔ Submodule.span F {h} := by
  obtain ⟨hZdim, hZsing, hMZ⟩ := (star_mem_iff hj).mp hZ
  have hne : Z ≠ M := by
    intro h
    rw [h] at hZdim
    omega
  have hex : ∃ x ∈ Z, x ∉ M := by
    by_contra hcon
    push_neg at hcon
    exact hne (le_antisymm hcon hMZ)
  obtain ⟨x, hxZ, hxM⟩ := hex
  have hxπ : x - (projH hcompl x) ∈ M := sub_projH_mem hcompl x
  have hh0 : (projH hcompl x) ≠ 0 := by
    intro h0
    apply hxM
    have hx : x = x - (projH hcompl x) := by rw [h0, sub_zero]
    rw [hx]
    exact hxπ
  have hBhh : B (projH hcompl x) (projH hcompl x) = 0 := by
    rw [B_projH_projH hcompl hMH hM halt]
    exact hZsing x hxZ x hxZ
  refine ⟨(projH hcompl x), projH_apply_mem hcompl x, hh0, hBhh, ?_⟩
  have hspanZ : Submodule.span F {(projH hcompl x)} ≤ Z := by
    rw [Submodule.span_le]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hmZ : x - (projH hcompl x) ∈ Z := hMZ hxπ
    have hxy : (projH hcompl x) = x - (x - (projH hcompl x)) := by abel
    rw [hxy]
    exact Z.sub_mem hxZ hmZ
  have hle : M ⊔ Submodule.span F {(projH hcompl x)} ≤ Z := sup_le hMZ hspanZ
  have hfin : finrank F ↥(M ⊔ Submodule.span F {(projH hcompl x)}) = finrank F ↥Z := by
    rw [hZdim, finrank_sup_span hcompl (projH_apply_mem hcompl x) hh0, hj]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

include hcompl in
/-- `M ⊔ ⟨h⟩` is in the star for isotropic `h ∈ H`. -/
theorem mem_star_sup_span {j : ℕ} (hj : j = finrank F M + 1) (hMH : Perp B M H)
    (hM : IsSingular B M) (halt : B.IsAlt) {h : V} (hh : h ∈ H) (h0 : h ≠ 0)
    (hBh : B h h = 0) : M ⊔ Submodule.span F {h} ∈ star B M j := by
  rw [star_mem_iff hj]
  refine ⟨?_, ?_, le_sup_left⟩
  · rw [finrank_sup_span hcompl hh h0, hj]
  · intro x hx y hy
    rw [Submodule.mem_sup] at hx hy
    obtain ⟨m1, hm1, x1, hx1, rfl⟩ := hx
    obtain ⟨m2, hm2, y1, hy1, rfl⟩ := hy
    rw [Submodule.mem_span_singleton] at hx1 hy1
    obtain ⟨c1, rfl⟩ := hx1
    obtain ⟨c2, rfl⟩ := hy1
    have h11 : B m1 m2 = 0 := hM m1 hm1 m2 hm2
    have h12 : B m1 h = 0 := hMH m1 hm1 h hh
    have h21 : B h m2 = 0 := (LinearMap.BilinForm.IsAlt.eq_iff halt).mpr (hMH m2 hm2 h hh)
    have hexp : B (m1 + c1 • h) (m2 + c2 • h) =
        B m1 m2 + c2 * B m1 h + c1 * B h m2 + c1 * c2 * B h h := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hexp, h11, h12, h21, hBh]
    ring

include hcompl in
/-- The intersection of two `j`-spaces through `M` is `M` unless they share the same line
outside `M`. -/
theorem sup_span_inf_sup_span (halt : B.IsAlt) {h e : V} (hh : h ∈ H) (he : e ∈ H) (h0 : h ≠ 0)
    (he0 : e ≠ 0) :
    (M ⊔ Submodule.span F {h}) ⊓ (M ⊔ Submodule.span F {e}) = M ↔ h ∉ Submodule.span F {e} := by
  constructor
  · intro heq hmem
    have hspan : Submodule.span F {h} = Submodule.span F {e} := span_eq_span_of_mem h0 he0 hmem
    rw [hspan, inf_idem] at heq
    have hle : Submodule.span F {e} ≤ M := heq ▸ le_sup_right
    have heM : e ∈ M := hle (Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩)
    have : e ∈ M ⊓ H := ⟨heM, he⟩
    rw [hcompl.inf_eq_bot] at this
    exact he0 (by simpa using this)
  · intro hnot
    apply le_antisymm _ (le_inf le_sup_left le_sup_left)
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    change x ∈ M ⊔ Submodule.span F {h} at hx1
    change x ∈ M ⊔ Submodule.span F {e} at hx2
    rw [Submodule.mem_sup] at hx1 hx2
    obtain ⟨m1, hm1, y1, hy1, hxy1⟩ := hx1
    obtain ⟨m2, hm2, y2, hy2, hxy2⟩ := hx2
    rw [Submodule.mem_span_singleton] at hy1 hy2
    obtain ⟨c1, rfl⟩ := hy1
    obtain ⟨c2, rfl⟩ := hy2
    have heq : m1 + c1 • h = m2 + c2 • e := by rw [hxy1, hxy2]
    have hmemM : c1 • h - c2 • e ∈ M := by
      have hsub : c1 • h - c2 • e = m2 - m1 := by
        have hz : (c1 • h - c2 • e) - (m2 - m1) = 0 := by
          have h0 : (m1 + c1 • h) - (m2 + c2 • e) = 0 := by rw [heq, sub_self]
          calc (c1 • h - c2 • e) - (m2 - m1) = (m1 + c1 • h) - (m2 + c2 • e) := by abel
            _ = 0 := h0
        exact sub_eq_zero.mp hz
      rw [hsub]
      exact M.sub_mem hm2 hm1
    have hmemH : c1 • h - c2 • e ∈ H := H.sub_mem (H.smul_mem _ hh) (H.smul_mem _ he)
    have hzero : c1 • h - c2 • e = 0 := by
      have hbot : c1 • h - c2 • e ∈ (⊥ : Submodule F V) := by
        rw [← hcompl.inf_eq_bot]
        exact ⟨hmemM, hmemH⟩
      simpa using hbot
    have hc1 : c1 = 0 := by
      by_contra hc1
      apply hnot
      have h1 : c1 • h = c2 • e := sub_eq_zero.mp hzero
      rw [Submodule.mem_span_singleton]
      refine ⟨c1⁻¹ * c2, ?_⟩
      rw [mul_smul, ← h1, inv_smul_smul₀ hc1]
    rw [hc1, zero_smul, add_zero] at hxy1
    rw [← hxy1]
    exact hm1

/-- A hyperbolic plane contains no two-dimensional totally singular subspace. -/
theorem not_isSingular_of_hyperbolic_pair {e f : V} (heH : e ∈ H)
    (hfH : f ∈ H) (hef : B e f ≠ 0) : ¬ IsSingular B H := by
  intro hsing
  exact hef (hsing e heH f hfH)

include hcompl in
/-- A totally singular `j`-space meeting two `j`-spaces through `M` in hyperplanes already
contains `M`. -/
theorem mem_star_of_mem_interior {j : ℕ} (hj : j = finrank F M + 1) (hMH : Perp B M H)
    (hM : IsSingular B M) (halt : B.IsAlt) (hHdim : finrank F H = 2) {e f : V} (heH : e ∈ H)
    (hfH : f ∈ H) (hef : B e f ≠ 0) {Z : Submodule F V}
    (hZU : Z ∈ interiorNeighbors B (M ⊔ Submodule.span F {e}) j)
    (hZW : Z ∈ interiorNeighbors B (M ⊔ Submodule.span F {f}) j) : Z ∈ star B M j := by
  have he0 : e ≠ 0 := by rintro rfl; exact hef (by simp)
  have hf0 : f ≠ 0 := by rintro rfl; exact hef (by simp)
  have hfnot : f ∉ Submodule.span F {e} := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    apply hef
    rw [← hc]
    simp only [LinearMap.map_smul, smul_eq_mul, halt e, mul_zero]
  obtain ⟨hZdim, hZsing, hZintU⟩ := hZU
  obtain ⟨-, -, hZintW⟩ := hZW
  have hMinf : (M ⊔ Submodule.span F {e}) ⊓ (M ⊔ Submodule.span F {f}) = M := by
    rw [inf_comm]
    exact (sup_span_inf_sup_span hcompl halt hfH heH hf0 he0).mpr hfnot
  by_contra hnot
  have hMnotle : ¬ M ≤ Z := fun hle => hnot (star_mem_iff hj |>.mpr ⟨hZdim, hZsing, hle⟩)
  have hMpos : 0 < finrank F M := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply hMnotle
    have hbot : M = ⊥ := (Submodule.finrank_eq_zero).mp h0
    rw [hbot]
    exact bot_le
  have hMdim : finrank F M = j - 1 := by omega
  have hinf : (Z ⊓ (M ⊔ Submodule.span F {e})) ⊓ (Z ⊓ (M ⊔ Submodule.span F {f})) = Z ⊓ M := by
    have h1 : (Z ⊓ (M ⊔ Submodule.span F {e})) ⊓ (Z ⊓ (M ⊔ Submodule.span F {f})) =
        Z ⊓ ((M ⊔ Submodule.span F {e}) ⊓ (M ⊔ Submodule.span F {f})) := by
      apply le_antisymm
      · intro x hx
        exact ⟨hx.1.1, hx.1.2, hx.2.2⟩
      · intro x hx
        exact ⟨⟨hx.1, hx.2.1⟩, ⟨hx.1, hx.2.2⟩⟩
    rw [h1, hMinf]
  have hKle : finrank F ↥(Z ⊓ M) ≤ j - 2 := by
    have h1 : finrank F ↥(Z ⊓ M) ≤ finrank F M := Submodule.finrank_mono inf_le_right
    have h3 : finrank F ↥(Z ⊓ M) ≠ j - 1 := by
      intro heq
      apply hMnotle
      have hKM : Z ⊓ M = M := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq, hMdim])
      rw [← hKM]
      exact inf_le_left
    omega
  have hKge : j - 2 ≤ finrank F ↥(Z ⊓ M) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Z ⊓ (M ⊔ Submodule.span F {e})) (Z ⊓ (M ⊔ Submodule.span F {f}))
    rw [hinf, hZintU, hZintW] at hsup
    have hle : finrank F ↥((Z ⊓ (M ⊔ Submodule.span F {e})) ⊔
        (Z ⊓ (M ⊔ Submodule.span F {f}))) ≤ j := by
      have hsub : (Z ⊓ (M ⊔ Submodule.span F {e})) ⊔ (Z ⊓ (M ⊔ Submodule.span F {f})) ≤ Z :=
        sup_le inf_le_left inf_le_left
      calc finrank F ↥((Z ⊓ (M ⊔ Submodule.span F {e})) ⊔
            (Z ⊓ (M ⊔ Submodule.span F {f})))
          ≤ finrank F ↥Z := Submodule.finrank_mono hsub
        _ = j := hZdim
    omega
  have hKeq : finrank F ↥(Z ⊓ M) = j - 2 := le_antisymm hKle hKge
  have hZsup : Z = (Z ⊓ (M ⊔ Submodule.span F {e})) ⊔ (Z ⊓ (M ⊔ Submodule.span F {f})) := by
    apply (Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left) ?_).symm
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Z ⊓ (M ⊔ Submodule.span F {e})) (Z ⊓ (M ⊔ Submodule.span F {f}))
    rw [hinf, hKeq, hZintU, hZintW] at hsup
    rw [hZdim]
    omega
  have hespan : Submodule.span F {e} ≤ H := Submodule.span_le.mpr (by simpa using heH)
  have hfspan : Submodule.span F {f} ≤ H := Submodule.span_le.mpr (by simpa using hfH)
  have hZle : Z ≤ M ⊔ H := by
    rw [hZsup]
    exact sup_le (inf_le_right.trans (sup_le le_sup_left (hespan.trans le_sup_right)))
      (inf_le_right.trans (sup_le le_sup_left (hfspan.trans le_sup_right)))
  have hker : LinearMap.ker ((projH hcompl).comp Z.subtype) = Submodule.comap Z.subtype M := by
    rw [LinearMap.ker_comp]
    ext y
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker]
    have hmem : (y : V) ∈ LinearMap.ker (projH hcompl) ↔ (y : V) ∈ M := by
      rw [show LinearMap.ker (projH hcompl) = M from Submodule.ker_projection hcompl.symm]
    simpa using hmem
  have hfin : finrank F ↥(Submodule.comap Z.subtype M) = finrank F ↥(Z ⊓ M) := by
    rw [← Submodule.finrank_map_subtype_eq (p := Z) (q := Submodule.comap Z.subtype M),
      Submodule.map_comap_subtype]
  have hmapdim : finrank F ↥(Z.map (projH hcompl)) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker ((projH hcompl).comp Z.subtype)
    have hrange : LinearMap.range ((projH hcompl).comp Z.subtype) = Z.map (projH hcompl) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [hrange, hker, hfin, hKeq, hZdim] at h
    omega
  have hsing : IsSingular B (Z.map (projH hcompl)) := by
    intro x hx y hy
    rw [Submodule.mem_map] at hx hy
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', rfl⟩ := hy
    rw [B_projH_projH hcompl hMH hM halt]
    exact hZsing z hz z' hz'
  have hHeq : Z.map (projH hcompl) = H := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro x ⟨z, -, rfl⟩
      exact projH_apply_mem hcompl z
    · rw [hmapdim, hHdim]
  have hHsing : IsSingular B H := by
    have htop : IsSingular B (Z.map (projH hcompl)) := hsing
    rwa [hHeq] at htop
  exact not_isSingular_of_hyperbolic_pair heH hfH hef hHsing

omit [FiniteDimensional F V] in
/-- Uniqueness of the `M + H` decomposition. -/
theorem add_eq_zero_of_mem_of_mem (hcompl : IsCompl M H) {m h : V} (hm : m ∈ M) (hh : h ∈ H)
    (hsum : m + h = 0) : m = 0 ∧ h = 0 := by
  have hmH : m ∈ H := by
    rw [add_eq_zero_iff_eq_neg] at hsum
    rw [hsum]
    exact H.neg_mem hh
  have hm0 : m ∈ M ⊓ H := ⟨hm, hmH⟩
  rw [hcompl.inf_eq_bot] at hm0
  have hm_eq : m = 0 := by simpa using hm0
  subst hm_eq
  have hh_eq : h = 0 := by simpa using hsum
  exact ⟨rfl, hh_eq⟩

end Polar

end GaloisGroups.E2E.Primitive.PaperCore.CombinatorialRec
